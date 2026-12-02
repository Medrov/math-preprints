import CorollaryAlgebra
import CorollaryCover
import CorollaryScale

/-! The statement of Corollary 2 and its quantitative reduction to a finite
divisor-covering estimate. The estimate is an explicit premise of the reduction. -/

namespace EvenPowerWindows

/-- The bounds needed from the covering construction. The modulus for the
representative is \(4N\). The two logarithmic inequalities are weaker than
\(\log(4N)\sim w\), and the covering primes themselves can be forgotten here. -/
def FiniteCoverBound (d : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ T : ℝ, ∃ w : ℝ, T ≤ w ∧ ∃ N r H : ℕ,
    Odd N ∧ w / 2 ≤ Real.log (4 * (N : ℝ)) ∧ Real.log (8 * (N : ℝ)) ≤ 2 * w ∧
    c * windowScale (d.divisors.card + 1) (d + d.divisors.card + 4) w ≤ (H : ℝ) ∧
    ∀ m, 1 ≤ m → m ≤ H → ∃ p : ℕ, 2 ≤ p ∧ p ∣ N ∧ p ∣ m ^ d + r

/-- The printed bound, with unbounded positive coefficients and integer arguments
starting at zero. For the manuscript one takes any fixed even \(d\ge 2\). -/
def CorollaryTwoAt (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, ∃ a : ℕ, B < a ∧
    Irreducible (Polynomial.X ^ d + Polynomial.C (a : ℚ) : Polynomial ℚ) ∧
    ∀ m : ℕ, (m : ℝ) ≤ C * windowScale (d.divisors.card + 1)
      (d + d.divisors.card + 4) (Real.log a) →
      1 < m ^ d + a ∧ ¬ (m ^ d + a).Prime

theorem corollaryTwo_of_finiteCoverBound {d : ℕ} (hd : 0 < d)
    (h : FiniteCoverBound d) : CorollaryTwoAt d := by
  let i := d.divisors.card + 1
  let j := d + d.divisors.card + 4
  let K := 2 * (2 : ℝ) ^ i * 2 ^ j
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨c, hc, covers⟩ := h
  refine ⟨c / K, div_pos hc hK, ?_⟩
  intro B
  obtain ⟨w, hw, N, r, H, hN, hlo, hhi, hH, hcov⟩ :=
    covers (max (Real.exp 4) (2 * ((B : ℝ) + 1)))
  have hexp : Real.exp 4 ≤ w := (le_max_left ..).trans hw
  have hwpos : 0 < w := (Real.exp_pos _).trans_le hexp
  have hL : 4 ≤ Real.log w := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 4) hexp
  obtain ⟨a, ha₁, ha₂, _, _, hirr, allComposite⟩ :=
    EvenPowerCover.binomialOfFiniteCover hN hd hcov
  have hNpos : 0 < N := by obtain ⟨k, hk⟩ := hN; omega
  have ha₁' : 4 * (N : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha₁
  have ha₂' : (a : ℝ) < 2 * (4 * (N : ℝ)) := by exact_mod_cast ha₂
  have hNpos' : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hapos : 0 < (a : ℝ) := lt_of_lt_of_le (by positivity) ha₁'
  have hlo' : w / 2 ≤ Real.log a := hlo.trans (Real.log_le_log (by positivity) ha₁')
  have hhi' : Real.log a ≤ 2 * w :=
    (Real.log_le_log hapos (show (a : ℝ) ≤ 8 * N by linarith)).trans hhi
  have hB : 2 * ((B : ℝ) + 1) ≤ w := (le_max_right ..).trans hw
  have hBa : (B : ℝ) < a := by linarith [Real.log_le_self hapos.le]
  refine ⟨a, (by exact_mod_cast hBa), hirr, ?_⟩
  intro m hm
  have scale := windowScale_le_of_comparable i j hwpos hL hlo' hhi'
  have hab : c / K * windowScale i j (Real.log a) ≤ c * windowScale i j w := by
    calc
      _ ≤ (c / K) * (K * windowScale i j w) :=
        mul_le_mul_of_nonneg_left scale (div_nonneg hc.le hK.le)
      _ = c * windowScale i j w := by field_simp
  have hmH : (m : ℝ) ≤ (H : ℝ) := hm.trans (hab.trans hH)
  exact allComposite m (by exact_mod_cast hmH)

/-- The remaining quantitative estimate in terms of the prime cutoff \(x\).
The right side of the strict cardinal inequality counts the reserve primes.
The left side counts the positive arguments still lacking an assigned divisor.
Measuring the target interval directly at \(w=\log(4N)\) absorbs the comparison
between the odd primorial \(N\) and the cutoff into the estimate. -/
def ReserveOutnumbersSurvivors (d : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ T : ℝ, ∃ x H : ℕ, ∃ old : ℕ → ℕ,
    let P := (Nat.primesLE x).erase 2
    let N := ∏ p ∈ P, p
    let w := Real.log (4 * (N : ℝ))
    let pool := P.filter (fun p => x / 2 < p)
    let missed := (Finset.Icc 1 H).filter (fun m =>
      ∀ p ∈ P, p ∉ pool → ¬ p ∣ m ^ d + old p)
    T ≤ w ∧ c * windowScale (d.divisors.card + 1) (d + d.divisors.card + 4) w ≤ (H : ℝ)
      ∧ H ≤ (x / 2) ^ 2 ∧ missed.card < pool.card

theorem finiteCoverBound_of_reserve {d : ℕ} (h : ReserveOutnumbersSurvivors d) :
    FiniteCoverBound d := by
  classical
  obtain ⟨c, hc, covers⟩ := h
  refine ⟨c, hc, fun T => ?_⟩
  obtain ⟨x, H, old, hT, hH, hsize, hroom⟩ := covers T
  let P := (Nat.primesLE x).erase 2
  let N := ∏ p ∈ P, p
  let pool := P.filter (fun p => x / 2 < p)
  let missed := (Finset.Icc 1 H).filter (fun m =>
    ∀ p ∈ P, p ∉ pool → ¬ p ∣ m ^ d + old p)
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p ≠ 2 :=
    ⟨Nat.prime_of_mem_primesLE (Finset.mem_erase.mp hp).2, (Finset.mem_erase.mp hp).1⟩
  have hpool : pool ⊆ P := Finset.filter_subset _ _
  have hblocked (m : ℕ) (hm : m ∈ missed) : (pool.filter (fun p => p ∣ m)).card ≤ 1 := by
    have hmem := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
    exact EvenPowerCover.atMostOneReserveDivisor hmem.1 (hmem.2.trans hsize)
      (fun p hp => ⟨(hP p (hpool hp)).1, (Finset.mem_filter.mp hp).2⟩)
  have hpartial (m : ℕ) (hm : 1 ≤ m) (hmH : m ≤ H) (hmem : m ∉ missed) :
      ∃ p ∈ P, p ∉ pool ∧ p ∣ m ^ d + old p := by
    by_contra! hnone
    exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm, hmH⟩, hnone⟩)
  obtain ⟨hodd, r, _, _, complete⟩ :=
    EvenPowerCover.completeAdditiveCover P pool missed old d H hP hpool hroom hblocked hpartial
  have hN : 0 < N := Finset.prod_pos fun p hp => (hP p hp).1.pos
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : 0 ≤ Real.log (4 * (N : ℝ)) := Real.log_nonneg (by linarith)
  have hupper : Real.log (8 * (N : ℝ)) ≤ 2 * Real.log (4 * (N : ℝ)) := by
    rw [show 8 * (N : ℝ) = 2 * (4 * N) by ring, Real.log_mul (by norm_num) (by positivity)]
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (show 2 ≤ 4 * (N : ℝ) by linarith)
    linarith
  exact ⟨_, hT, N, r, H, hodd, by linarith, hupper, hH, complete⟩

theorem corollaryTwo_of_reserve {d : ℕ} (hd : 0 < d) (h : ReserveOutnumbersSurvivors d) :
    CorollaryTwoAt d :=
  corollaryTwo_of_finiteCoverBound hd (finiteCoverBound_of_reserve h)

#print axioms corollaryTwo_of_finiteCoverBound
#print axioms finiteCoverBound_of_reserve
#print axioms corollaryTwo_of_reserve

end EvenPowerWindows
