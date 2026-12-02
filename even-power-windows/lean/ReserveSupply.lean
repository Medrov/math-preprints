import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! A cofinal supply of reserve primes, obtained from elementary Chebyshev bounds.
No prime number theorem in arithmetic progressions is used. -/

open Finset Filter Real
namespace EvenPowerWindows.Reserve

theorem theta_eventually_three_quarters : ∀ᶠ n : ℕ in atTop,
    (3 * Real.log 2 / 4) * n ≤ Chebyshev.theta n := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have little := (isLittleO_log_rpow_atTop (r := 1/2) (by norm_num)).bound
    (show 0 < Real.log 2 / 16 by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually little, eventually_ge_atTop 16]
    with n hs hn
  have hn' : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0 : ℝ) < n := by linarith
  have hlog : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hss := Real.sq_sqrt hnp.le
  have hsone : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by linarith)
  simp only [Real.norm_eq_abs, abs_of_nonneg hlog, ← Real.sqrt_eq_rpow,
    abs_of_nonneg (Real.sqrt_nonneg _)] at hs
  have hnext : Real.log ((n : ℝ) + 1) ≤ Real.log 2 + Real.log n := by
    rw [← Real.log_mul (by norm_num) hnp.ne']
    exact Real.log_le_log (by positivity) (by linarith)
  have hsmall : Real.log n ≤ (Real.log 2 / 16) * n :=
    hs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_self_iff.mpr (Or.inr (show (1:ℝ) ≤ n by linarith))) (by positivity))
  have hproduct := mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg (n : ℝ))
  have e : Real.sqrt n * (Real.log 2 / 16 * Real.sqrt n) = Real.log 2 / 16 * n := by
    calc
      _ = Real.log 2 / 16 * (Real.sqrt n ^ 2) := by ring
      _ = _ := by rw [hss]
  rw [e] at hproduct
  have := Chebyshev.theta_ge n
  nlinarith [mul_le_mul_of_nonneg_left hn' h2.le]

theorem theta_eventually_lower : ∀ᶠ n : ℕ in atTop,
    (Real.log 2 / 2) * n ≤ Chebyshev.theta n := by
  filter_upwards [theta_eventually_three_quarters] with n hn
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith [Real.log_pos (by norm_num : (1:ℝ)<2)])
    (Nat.cast_nonneg n)) hn

noncomputable def reservoir (x : ℕ) :=
  ((Nat.primesLE x).erase 2).filter (fun p => x / 2 < p)

private theorem interval_weight (n : ℕ) (hn : 2 ≤ n) :
    Chebyshev.theta (2*n) - Chebyshev.theta n ≤
      ((reservoir (2*n)).card : ℝ) * Real.log (2*n) := by
  let f : ℕ → ℝ := fun p => Real.log p
  have sub : n.primesLE ⊆ (2*n).primesLE := fun p hp =>
    Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans (by omega), (Nat.mem_primesLE.mp hp).2⟩
  have eqpool : reservoir (2*n) = (2*n).primesLE \ n.primesLE := by
    apply Finset.ext; intro p
    change (p ∈ ((2*n).primesLE.erase 2).filter (fun q => 2*n / 2 < q)) ↔ p ∈ ((2*n).primesLE \ n.primesLE)
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_erase]
    simp only [Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨_, h⟩, hk⟩; exact ⟨h, fun hh => by omega⟩
    · rintro ⟨h, hh⟩; exact ⟨⟨by rintro rfl; exact hh ⟨hn, Nat.prime_two⟩, h⟩, by
        have := h.2; by_contra! hle; exact hh ⟨by omega, this⟩⟩
  have h := sum_sdiff sub (f := f)
  rw [show (2 : ℝ)*n = (↑(2*n : ℕ) : ℝ) by norm_num, Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log]
  change (∑ p ∈ (2*n).primesLE, f p) - (∑ p ∈ n.primesLE, f p) ≤ _
  rw [← h, add_sub_cancel_right, ← eqpool]
  calc
    _ ≤ ∑ _p ∈ reservoir (2*n), Real.log (↑(2*n : ℕ)) := by
      apply sum_le_sum
      intro p hp
      have hpm := Nat.mem_primesLE.mp (mem_erase.mp (mem_filter.mp hp).1).2
      exact Real.log_le_log (by exact_mod_cast hpm.2.pos) (by exact_mod_cast hpm.1)
    _ = _ := by simp [nsmul_eq_mul]

/-- For arbitrarily large x the actual reserve in the covering construction has
at least (log 2 / 16) x / log x primes. -/
theorem cofinal_reservoir (B : ℕ) : ∃ x : ℕ, B ≤ x ∧ 4 ≤ x ∧
    Real.log 2 / 16 * x ≤ ((reservoir x).card : ℝ) * Real.log x := by
  obtain ⟨n₀, h₀⟩ := eventually_atTop.mp theta_eventually_lower
  let n := max (max B n₀) 4
  have hB : B ≤ n := (le_max_left ..).trans (le_max_left ..)
  have hn₀ : n₀ ≤ n := (le_max_right ..).trans (le_max_left ..)
  have hn : 4 ≤ n := le_max_right ..
  have npos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hl := h₀ (16*n) (by omega)
  have hu := Chebyshev.theta_le_log4_mul_x (x := (n : ℝ)) npos.le
  have h4 : Real.log 4 = Real.log 2 + Real.log 2 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [h4] at hu
  push_cast at hl
  by_contra! h
  have hstep (k : ℕ) (hk : n ≤ k) :
      Chebyshev.theta (↑(2*k : ℕ)) - Chebyshev.theta k < Real.log 2 / 16 * (2*k : ℕ) := by
    have ht := h (2*k) (by omega) (by omega)
    have hw := interval_weight k (by omega)
    push_cast at *
    exact hw.trans_lt ht
  have h1 := hstep n le_rfl
  have h2 := hstep (2*n) (by omega)
  have h3 := hstep (4*n) (by omega)
  have h4' := hstep (8*n) (by omega)
  push_cast at h1 h2 h3 h4'
  ring_nf at h1 h2 h3 h4' hu hl
  linarith [mul_pos (Real.log_pos (by norm_num : (1:ℝ)<2)) npos]

end EvenPowerWindows.Reserve
