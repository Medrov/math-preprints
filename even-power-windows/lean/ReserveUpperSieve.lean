import Mathlib
import CorollarySieve

/-!
# An interval upper sieve by orthogonal products

A centered test at a prime takes value `-1` on the two forbidden classes
and `2/(p-2)` elsewhere. Products indexed by different subsets are orthogonal
over a complete period by the Chinese remainder theorem. Restricting the
products to small moduli controls the error on an incomplete period.
-/

namespace EvenPowerWindows.UpperSieve

open Finset Fin.NatCast
noncomputable section
set_option maxHeartbeats 1200000

private lemma finEquivVal (m : ℕ) [NeZero m] (i : Fin m) :
    (ZMod.finEquiv m) i = (i.val : ZMod m) := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ m => exact (Fin.cast_val_eq_self i).symm

private theorem zmodSum_eq_range {p : ℕ} [NeZero p] (f : ZMod p → ℝ) :
    (∑ x : ZMod p, f x) = ∑ n ∈ range p, f n := by
  rw [← (ZMod.finEquiv p).toEquiv.sum_comp, ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  change f ((ZMod.finEquiv p) i) = f (i.val : ℕ)
  exact congrArg f (finEquivVal p i)

/-- A complete period of a product of local functions factors into local sums. -/
theorem completePeriod (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    (f : (p : ℕ) → ZMod p → ℝ) :
    (∑ n ∈ range (∏ p ∈ P, p), ∏ p ∈ P, f p n) =
      ∏ p ∈ P, ∑ n ∈ range p, f p n := by
  classical
  let D := ∏ p : P, (p : ℕ)
  have hD : D = ∏ p ∈ P, p := prod_coe_sort P id
  let : NeZero D := ⟨(prod_pos (fun (p : P) _ => (hp _ p.prop).pos)).ne'⟩
  let z (p : P) : NeZero (p : ℕ) := ⟨(hp _ p.prop).ne_zero⟩
  have hc : Pairwise (fun i j : P => (i : ℕ).Coprime (j : ℕ)) := fun i j hij =>
    (Nat.coprime_primes (hp _ i.prop) (hp _ j.prop)).mpr fun hij' => hij (Subtype.ext hij')
  let e := (ZMod.finEquiv D).trans (ZMod.prodEquivPi (fun p : P => (p : ℕ)) hc)
  have hev (i : Fin D) (p : P) : e i p = (i.val : ZMod (p : ℕ)) := by
    change (ZMod.prodEquivPi _ hc ((ZMod.finEquiv D) i)) p = _
    rw [finEquivVal, map_natCast]
    rfl
  rw [← hD, ← Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ i : Fin D, ∏ p : P, f p (e i p) := by
      apply sum_congr rfl
      intro i _
      simp only [hev]
      exact (prod_coe_sort P (fun p => f p (i.val : ℕ))).symm
    _ = ∑ x : (∀ p : P, ZMod (p : ℕ)), ∏ p : P, f p (x p) :=
      e.toEquiv.sum_comp (fun x => ∏ p : P, f p (x p))
    _ = ∏ p : P, ∑ x : ZMod (p : ℕ), f p x := (Fintype.prod_sum _).symm
    _ = _ := by
      rw [← prod_coe_sort P (fun p => ∑ n ∈ range p, f p n)]
      exact prod_congr rfl fun p _ => zmodSum_eq_range (f p)

/-- On an interval starting at zero a bounded periodic summand incurs at most
one period in the upper bound. -/
theorem incompletePeriod (Y D : ℕ) (hD : 0 < D) (f : ℕ → ℝ) {μ : ℝ}
    (hper : ∀ q i : ℕ, f (q * D + i) = f i) (hf : ∀ i, f i ≤ 1)
    (hmean : (∑ i ∈ range D, f i) = D * μ) (hmu : 0 ≤ μ) :
    (∑ i ∈ range Y, f i) ≤ Y * μ + D := by
  have blocks (q : ℕ) : (∑ i ∈ range (q * D), f i) = (q * D : ℕ) * μ := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, sum_range_add, ih]
      simp only [hper, hmean, Nat.cast_add, add_mul]
  let q := Y / D
  let r := Y % D
  have hY : Y = q * D + r := by simpa [q, r, add_comm, mul_comm] using (Nat.mod_add_div Y D).symm
  have hr : r ≤ D := (Nat.mod_lt Y hD).le
  have tail : (∑ i ∈ range r, f (q * D + i)) ≤ r := by
    simpa using sum_le_sum (s := range r) (fun i _ => hf (q * D + i))
  have hYr : (q * D : ℕ) ≤ Y := by omega
  calc
    _ = (q * D : ℕ) * μ + ∑ i ∈ range r, f (q * D + i) := by
      conv_lhs => rw [hY, sum_range_add, blocks]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hYr) hmu)
      (tail.trans (by exact_mod_cast hr))

/-- Odds of a hit at a prime with two forbidden classes. -/
def odds (p : ℕ) : ℝ := 2 / ((p : ℝ) - 2)

/-- A single centered residue test. -/
def test (bad : (p : ℕ) → Finset (ZMod p)) (p : ℕ) (x : ZMod p) : ℝ :=
  if x ∈ bad p then -1 else odds p

private theorem odds_bounds {p : ℕ} (hp : 5 ≤ p) : 0 ≤ odds p ∧ odds p ≤ 1 := by
  have hp' : (5 : ℝ) ≤ p := by exact_mod_cast hp
  exact ⟨div_nonneg (by norm_num) (by linarith), (div_le_one (by linarith : 0 < (p:ℝ)-2)).mpr
    (by linarith)⟩

private theorem binary_sum {p : ℕ} (hp : 5 ≤ p) (B : Finset (ZMod p))
    (hB : B.card = 2) (a b : ℝ) :
    (∑ n ∈ range p, if (n : ZMod p) ∈ B then a else b) = 2*a + ((p:ℝ)-2)*b := by
  classical
  let : NeZero p := ⟨by omega⟩
  rw [← zmodSum_eq_range (f := fun n => if n ∈ B then a else b)]
  have he : (∑ x : ZMod p, if x ∈ B then a else b) =
      (∑ _ ∈ B, a) + ∑ _ ∈ Bᶜ, b := by
    rw [← sum_add_sum_compl B]
    congr 1
    · exact sum_congr rfl fun x hx => if_pos hx
    · exact sum_congr rfl fun x hx => if_neg (mem_compl.mp hx)
  rw [he]
  simp [card_compl, ZMod.card, hB, Nat.cast_sub (by omega : 2 ≤ p)]

private theorem centered (bad : (p : ℕ) → Finset (ZMod p)) {p : ℕ} (hp : 5 ≤ p)
    (hB : (bad p).card = 2) : (∑ n ∈ range p, test bad p n) = 0 := by
  unfold test
  rw [binary_sum hp _ hB]
  have hp' : (5 : ℝ) ≤ p := by exact_mod_cast hp
  unfold odds
  field_simp [show (p : ℝ) - 2 ≠ 0 by linarith]
  ring

private theorem variance (bad : (p : ℕ) → Finset (ZMod p)) {p : ℕ} (hp : 5 ≤ p)
    (hB : (bad p).card = 2) : (∑ n ∈ range p, (test bad p n)^2) = p * odds p := by
  simp only [test, apply_ite (fun x : ℝ => x^2)]
  rw [binary_sum hp _ hB]
  have hp' : (5 : ℝ) ≤ p := by exact_mod_cast hp
  unfold odds
  field_simp [show (p : ℝ) - 2 ≠ 0 by linarith]
  ring

/-- One basis function for the truncated squarefree expansion. -/
def basis (bad : (p : ℕ) → Finset (ZMod p)) (t : Finset ℕ) (n : ℕ) : ℝ :=
  ∏ p ∈ t, test bad p n

private def pairFactor (bad : (p : ℕ) → Finset (ZMod p)) (t u : Finset ℕ)
    (p : ℕ) (x : ZMod p) : ℝ :=
  (if p ∈ t then test bad p x else 1) * (if p ∈ u then test bad p x else 1)

private theorem pair_eq (bad : (p : ℕ) → Finset (ZMod p)) (t u : Finset ℕ) (n : ℕ) :
    basis bad t n * basis bad u n = ∏ p ∈ t ∪ u, pairFactor bad t u p n := by
  classical
  have extend (s U : Finset ℕ) (hs : s ⊆ U) :
      basis bad s n = ∏ p ∈ U, (if p ∈ s then test bad p n else 1) := by
    rw [← prod_filter]
    have he : U.filter (· ∈ s) = s := by ext p; simp; exact fun h => hs h
    rw [he, basis]
  rw [extend t (t ∪ u) subset_union_left, extend u (t ∪ u) subset_union_right,
    ← prod_mul_distrib]
  rfl

private theorem pair_mean (bad : (p : ℕ) → Finset (ZMod p)) (t u : Finset ℕ)
    (good : ∀ p ∈ t ∪ u, p.Prime ∧ 5 ≤ p ∧ (bad p).card = 2) :
    (∑ n ∈ range (∏ p ∈ t ∪ u, p), basis bad t n * basis bad u n) =
      (∏ p ∈ t ∪ u, p : ℕ) * (if t = u then ∏ p ∈ t, odds p else 0) := by
  classical
  simp_rw [pair_eq]
  rw [completePeriod _ (fun p hp => (good p hp).1)]
  by_cases he : t = u
  · subst u
    simp only [ite_true, union_idempotent, Nat.cast_prod, ← prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    have h := good p (mem_union_left _ hp)
    simpa only [pairFactor, hp, if_true, ← sq] using variance bad h.2.1 h.2.2
  · rw [if_neg he, mul_zero]
    have hex : ∃ p, ¬ (p ∈ t ↔ p ∈ u) := by
      by_contra! hh
      exact he (Finset.ext hh)
    obtain ⟨p, hdiff⟩ := hex
    have hin : p ∈ t ∪ u := by rw [mem_union]; tauto
    have h := good p hin
    apply prod_eq_zero hin
    have H := centered bad h.2.1 h.2.2
    by_cases ht : p ∈ t
    · have hu : p ∉ u := fun hpu => hdiff ⟨fun _ => hpu, fun _ => ht⟩
      simpa [pairFactor, ht, hu] using H
    · have hu : p ∈ u := by tauto
      simpa [pairFactor, ht, hu] using H

private theorem basis_abs_le (bad : (p : ℕ) → Finset (ZMod p)) (t : Finset ℕ)
    (ht : ∀ p ∈ t, 5 ≤ p) (n : ℕ) : |basis bad t n| ≤ 1 := by
  rw [basis, Finset.abs_prod]
  apply prod_le_one (fun _ _ => abs_nonneg _)
  intro p hp
  unfold test
  split_ifs
  · norm_num
  · rw [abs_of_nonneg (odds_bounds (ht p hp)).1]
    exact (odds_bounds (ht p hp)).2

/-- The off-diagonal correlations cost at most one period, and the diagonal
has the exact squarefree variance as its leading coefficient. -/
theorem correlationBound (Y : ℕ) (bad : (p : ℕ) → Finset (ZMod p)) (t u : Finset ℕ)
    (good : ∀ p ∈ t ∪ u, p.Prime ∧ 5 ≤ p ∧ (bad p).card = 2) :
    (∑ n ∈ range Y, basis bad t n * basis bad u n) ≤
      Y * (if t = u then ∏ p ∈ t, odds p else 0) + (∏ p ∈ t ∪ u, p : ℕ) := by
  let D := ∏ p ∈ t ∪ u, p
  have hD : 0 < D := prod_pos fun p hp => (good p hp).1.pos
  apply incompletePeriod Y D hD
  · intro q i
    rw [pair_eq, pair_eq]
    apply prod_congr rfl
    intro p hp
    have hzero : (D : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff ..).mpr (dvd_prod_of_mem id hp)
    simp [Nat.cast_add, Nat.cast_mul, hzero]
  · intro i
    have ht := basis_abs_le bad t (fun p hp => (good p (mem_union_left _ hp)).2.1) i
    have hu := basis_abs_le bad u (fun p hp => (good p (mem_union_right _ hp)).2.1) i
    calc
      _ ≤ |basis bad t i * basis bad u i| := le_abs_self _
      _ = _ := abs_mul _ _
      _ ≤ 1 := by nlinarith [mul_le_mul ht hu (abs_nonneg _) zero_le_one]
  · exact pair_mean bad t u good
  · split_ifs
    · exact prod_nonneg (fun p hp => (odds_bounds (good p (mem_union_left _ hp)).2.1).1)
    · exact le_rfl

/-- The small squarefree moduli are indexed by their sets of prime divisors. -/
def smallSupports (P : Finset ℕ) (R : ℕ) : Finset (Finset ℕ) :=
  P.powerset.filter fun t => (∏ p ∈ t, p) ≤ R

/-- The denominator of the upper sieve, truncated at modulus `R`. -/
def denominator (P : Finset ℕ) (R : ℕ) : ℝ :=
  ∑ t ∈ smallSupports P R, ∏ p ∈ t, odds p

private theorem supports_card (P : Finset ℕ) (R : ℕ) (hp : ∀ p ∈ P, p.Prime) :
    (smallSupports P R).card ≤ R+1 := by
  let m := fun t : Finset ℕ => ∏ p ∈ t, p
  have h (t : Finset ℕ) (ht : t ∈ smallSupports P R) : (m t).primeFactors = t :=
    Nat.primeFactors_prod fun p hpt => hp p (mem_powerset.mp (mem_filter.mp ht).1 hpt)
  have hinj : Set.InjOn m (smallSupports P R) := by
    intro t ht u hu e
    exact (h t ht).symm.trans ((congrArg Nat.primeFactors e).trans (h u hu))
  simpa only [card_range] using card_le_card_of_injOn (s := smallSupports P R) (t := range (R+1)) m
    (fun t ht => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp ht).2)) hinj

/-- An interval upper sieve with a polynomial error, uniform in the two excluded
residues at each prime. The same proof applies after translating all residues. -/
theorem intervalUpperSieve (Y R : ℕ) (hR : 1 ≤ R) (P : Finset ℕ)
    (bad : (p : ℕ) → Finset (ZMod p))
    (good : ∀ p ∈ P, p.Prime ∧ 5 ≤ p ∧ (bad p).card = 2) :
    ((range Y).filter (fun n => ∀ p ∈ P, (n : ZMod p) ∉ bad p)).card ≤
      (Y : ℝ) / denominator P R + (R+1 : ℝ)^4 := by
  classical
  let S := smallSupports P R
  let J := denominator P R
  let F := fun n => ∑ t ∈ S, basis bad t n
  let A := (range Y).filter (fun n => ∀ p ∈ P, (n : ZMod p) ∉ bad p)
  have sub {t : Finset ℕ} (ht : t ∈ S) : t ⊆ P := mem_powerset.mp (mem_filter.mp ht).1
  have sc {t : Finset ℕ} (ht : t ∈ S) : (∏ p ∈ t, p) ≤ R := (mem_filter.mp ht).2
  have hJ : 1 ≤ J := by
    have he : ∅ ∈ S := by simp [S, smallSupports, hR]
    change 1 ≤ ∑ t ∈ S, ∏ p ∈ t, odds p
    simpa using (single_le_sum (s := S) (f := fun t => ∏ p ∈ t, odds p)
      (fun t ht => prod_nonneg fun p hpt => (odds_bounds (good p (sub ht hpt)).2.1).1) he)
  have ident {n} (hn : n ∈ A) : F n = J := by
    apply sum_congr rfl
    intro t ht
    apply prod_congr rfl
    intro p hpt
    exact if_neg ((mem_filter.mp hn).2 p (sub ht hpt))
  have lower : (A.card : ℝ) * J^2 ≤ ∑ n ∈ range Y, (F n)^2 := by
    calc
      _ = ∑ n ∈ A, (F n)^2 := by
        rw [← sum_congr rfl (fun n hn => congrArg (· ^ 2) (ident hn).symm)]
        simp
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => sq_nonneg _)
  have expand : (∑ n ∈ range Y, (F n)^2) =
      ∑ t ∈ S, ∑ u ∈ S, ∑ n ∈ range Y, basis bad t n * basis bad u n := by
    simp only [F, sq, sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro t _
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _
  have pair {t u : Finset ℕ} (ht : t ∈ S) (hu : u ∈ S) :
      (∑ n ∈ range Y, basis bad t n * basis bad u n) ≤
        Y * (if t = u then ∏ p ∈ t, odds p else 0) + (R : ℝ)^2 := by
    have hgood := fun p (hp : p ∈ t ∪ u) => good p (union_subset (sub ht) (sub hu) hp)
    have hmul : (∏ p ∈ t ∪ u, p) ≤ R^2 := by
      calc
        _ ≤ (∏ p ∈ t ∪ u, p) * ∏ p ∈ t ∩ u, p := Nat.le_mul_of_pos_right _
          (prod_pos fun p hp => (good p (sub ht (mem_inter.mp hp).1)).1.pos)
        _ = _ := Finset.prod_union_inter
        _ ≤ R^2 := by rw [sq]; exact Nat.mul_le_mul (sc ht) (sc hu)
    exact (correlationBound Y bad t u hgood).trans (add_le_add (le_refl _) (by exact_mod_cast hmul))
  have hsc : (S.card : ℝ) ≤ R+1 := by
    exact_mod_cast supports_card P R (fun p hp => (good p hp).1)
  have upper : (A.card : ℝ) * J^2 ≤ Y * J + (R+1 : ℝ)^4 := by
    rw [expand] at lower
    calc
      _ ≤ _ := lower
      _ ≤ ∑ t ∈ S, ∑ u ∈ S, (Y * (if t = u then ∏ p ∈ t, odds p else 0) + (R : ℝ)^2) :=
        sum_le_sum fun t ht => sum_le_sum fun u hu => pair ht hu
      _ = Y * J + ((S.card : ℝ) * R)^2 := by
        simp only [sum_add_distrib, ← mul_sum, sum_ite_eq, sum_const, nsmul_eq_mul]
        have he : (∑ t ∈ S, if t ∈ S then ∏ p ∈ t, odds p else 0) = J :=
          sum_congr rfl fun _ ht => if_pos ht
        rw [he]
        ring
      _ ≤ _ := by
        apply add_le_add (le_refl _)
        calc
          _ ≤ (((R : ℝ)+1) * (R+1))^2 := by gcongr; linarith
          _ = _ := by ring
  have hJpos : 0 < J := by linarith
  change (A.card : ℝ) ≤ (Y : ℝ) / J + _
  apply (le_div_iff₀ (sq_pos_of_pos hJpos)).mpr at upper
  calc
    _ ≤ _ := upper
    _ = (Y : ℝ) / J + (R+1 : ℝ)^4 / J^2 := by field_simp
    _ ≤ _ := by
      apply add_le_add (le_refl _)
      exact div_le_self (by positivity) (by nlinarith)

/-- The explicit two-root sieve bound. Taking `R = z^10` in the preceding
bound costs a polynomial error and gives the full Euler product as the main
term, uniformly for every subset of the primes up to `z`. -/
theorem intervalUpperProduct (Y z : ℕ) (hz : 2 ≤ z) (P : Finset ℕ)
    (bad : (p : ℕ) → Finset (ZMod p))
    (good : ∀ p ∈ P, p.Prime ∧ 5 ≤ p ∧ p ≤ z ∧ (bad p).card = 2) :
    ((range Y).filter (fun n => ∀ p ∈ P, (n : ZMod p) ∉ bad p)).card ≤
      2 * Y * (∏ p ∈ P, (1 - 2/(p : ℝ))) + ((z : ℝ)^10+1)^4 := by
  have htr := EvenPowerSieve.twoRootSelbergTruncation P hz (fun p hp =>
    ⟨(good p hp).1, by have := (good p hp).2.1; omega, (good p hp).2.2.1⟩)
  change (∏ p ∈ P, (p : ℝ)/((p : ℝ)-2))/2 ≤ denominator P (z^10) at htr
  let E := ∏ p ∈ P, (1 - 2/(p : ℝ))
  have hE : 0 < E := prod_pos fun p hp =>
    sub_pos.mpr ((div_lt_one (by exact_mod_cast (good p hp).1.pos)).mpr
      (by
        have h5 : 5 ≤ (p : ℝ) := by exact_mod_cast (good p hp).2.1
        linarith))
  have hprod : (∏ p ∈ P, (p : ℝ)/((p:ℝ)-2)) = E⁻¹ := by
    rw [show E⁻¹ = ∏ p ∈ P, (1 - 2/(p : ℝ))⁻¹ by rw [prod_inv_distrib]]
    apply prod_congr rfl
    intro p hp
    have h5 : (5 : ℝ) ≤ p := by exact_mod_cast (good p hp).2.1
    have h0 : (p : ℝ) ≠ 0 := by linarith
    have h2 : (p : ℝ)-2 ≠ 0 := by linarith
    field_simp
  rw [hprod] at htr
  have hpos : 0 < E⁻¹ / 2 := by positivity
  have main : (Y : ℝ)/denominator P (z^10) ≤ 2*Y*E := by
    calc
      _ ≤ (Y : ℝ)/(E⁻¹/2) := div_le_div_of_nonneg_left (by positivity) hpos htr
      _ = _ := by field_simp
  have hR : 1 ≤ z^10 := Nat.one_le_pow _ _ (by omega)
  have h := intervalUpperSieve Y (z^10) hR P bad
    (fun p hp => ⟨(good p hp).1, (good p hp).2.1, (good p hp).2.2.2⟩)
  push_cast at h
  exact h.trans (add_le_add_left main _)

end
end EvenPowerWindows.UpperSieve
