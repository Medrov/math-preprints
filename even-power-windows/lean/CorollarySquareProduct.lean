import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic

/-!
# The small-prime product for squares

For degree two, each odd prime has two square roots of unity. The full
small-prime survival product is bounded using the ordinary finite Euler
product for the harmonic series. All prime cutoffs here are inclusive.
-/

namespace EvenPowerWindows

open Finset

/-- The finite Euler product on `p ≤ y` dominates the first `y` terms of
the harmonic series, since each integer in `[1,y]` is `(y+1)`-smooth. -/
theorem harmonic_le_finiteEulerProduct (y : ℕ) :
    (harmonic y : ℝ) ≤ ∏ p ∈ y.primesLE, (1 - (p : ℝ)⁻¹)⁻¹ := by
  let f : ℕ →* ℝ := {
    toFun := fun n => (n : ℝ)⁻¹
    map_one' := by simp
    map_mul' := by intro a b; simp [mul_comm] }
  have hf {p : ℕ} (hp : p.Prime) : ‖f p‖ < 1 := by
    change ‖(p : ℝ)⁻¹‖ < 1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  let S := (y + 1).smoothNumbers
  have hsum : HasSum (S.indicator fun n : ℕ => (n : ℝ)⁻¹)
      (∏ p ∈ y.primesLE, (1 - (p : ℝ)⁻¹)⁻¹) := by
    apply hasSum_subtype_iff_indicator.mp
    exact (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
      (f := f) hf (y+1)).2
  rw [harmonic_eq_sum_Icc, Rat.cast_sum]
  calc
    _ = ∑ n ∈ Icc 1 y, S.indicator (fun k : ℕ => (k : ℝ)⁻¹) n := by
      apply sum_congr rfl
      intro n hn
      obtain ⟨hpos, hle⟩ := mem_Icc.mp hn
      rw [Set.indicator_of_mem (Nat.mem_smoothNumbers_of_lt hpos (by omega : n < y+1))]
      simp
    _ ≤ _ := sum_le_hasSum _ (fun n _ => Set.indicator_nonneg (fun k _ => by positivity) n) hsum

/-- A one-sided Mertens product inequality with explicit constant one. -/
theorem finiteEulerProduct_le_inv_log (y : ℕ) (hy : 1 ≤ y) :
    (∏ p ∈ y.primesLE, (1 - (p : ℝ)⁻¹)) ≤ (Real.log (y+1 : ℕ))⁻¹ := by
  have hlog : 0 < Real.log (y+1 : ℕ) := Real.log_pos (by exact_mod_cast (show 1 < y+1 by omega))
  have h := (log_add_one_le_harmonic y).trans (harmonic_le_finiteEulerProduct y)
  rw [prod_inv_distrib] at h
  simpa using inv_anti₀ hlog h

/-- The local inequality that supplies two factors of the Mertens product. -/
theorem squareMissFactor_le {p : ℝ} (hp : 5 ≤ p) :
    0 ≤ 1 - 2 / (p - 1) ∧ 1 - 2 / (p - 1) ≤ (1 - p⁻¹)^2 := by
  have hpos : 0 < p := by linarith
  have hd : 0 < p - 1 := by linarith
  constructor
  · apply sub_nonneg.mpr
    exact (div_le_one hd).mpr (by linarith)
  · calc
      1 - 2 / (p - 1) ≤ 1 - 2 / p := by
        exact sub_le_sub_left (div_le_div_of_nonneg_left (by norm_num) hd (by linarith)) _
      _ ≤ (1 - p⁻¹)^2 := by rw [div_eq_mul_inv]; nlinarith [sq_nonneg p⁻¹]

/-- The full degree-two survival probability for all primes `5 ≤ p ≤ y`.
The loss from removing 2 and 3 is exactly `3²`. -/
theorem squareMissProduct_le {y : ℕ} (hy : 3 ≤ y) :
    (∏ p ∈ y.primesLE with 5 ≤ p, (1 - 2 / ((p : ℝ) - 1))) ≤
      9 / (Real.log (y+1 : ℕ))^2 := by
  let P := y.primesLE.filter (5 ≤ ·)
  let f := fun p : ℕ => 1 - (p : ℝ)⁻¹
  have hsplit : y.primesLE = insert 2 (insert 3 P) := by
    ext p
    simp only [Nat.mem_primesLE, mem_insert, P, mem_filter]
    constructor
    · rintro ⟨hpy, hp⟩
      by_cases hsmall : p < 5
      · interval_cases p <;> norm_num at *
      · exact Or.inr (Or.inr ⟨⟨hpy, hp⟩, by omega⟩)
    · rintro (rfl | rfl | ⟨h, _⟩)
      · exact ⟨by omega, Nat.prime_two⟩
      · exact ⟨hy, Nat.prime_three⟩
      · exact h
  have h2 : 2 ∉ insert 3 P := by simp [P]
  have h3 : 3 ∉ P := by simp [P]
  have hprod : 3 * (∏ p ∈ y.primesLE, f p) = ∏ p ∈ P, f p := by
    rw [hsplit, prod_insert h2, prod_insert h3]
    norm_num [f]
    ring
  have hnonneg : 0 ≤ ∏ p ∈ P, f p := prod_nonneg fun p hp => by
    have h5 : (5 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2
    dsimp [f]
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith))
  have hupper : (∏ p ∈ P, f p) ≤ 3 * (Real.log (y+1 : ℕ))⁻¹ := by
    rw [← hprod]
    exact mul_le_mul_of_nonneg_left (finiteEulerProduct_le_inv_log y (by omega)) (by norm_num)
  calc
    _ ≤ ∏ p ∈ P, (f p)^2 := by
      apply prod_le_prod
      · exact fun p hp => (squareMissFactor_le (by exact_mod_cast (mem_filter.mp hp).2)).1
      · exact fun p hp => (squareMissFactor_le (by exact_mod_cast (mem_filter.mp hp).2)).2
    _ = (∏ p ∈ P, f p)^2 := prod_pow ..
    _ ≤ (3 * (Real.log (y+1 : ℕ))⁻¹)^2 := by gcongr
    _ = _ := by ring

/-- The square-case product with the paper's original cutoff `2d + 2 < p`.
Omitting the factor at 5 costs a further factor of two. -/
theorem squareMissProduct_paperCutoff_le {y : ℕ} (hy : 5 ≤ y) :
    (∏ p ∈ y.primesLE with 6 < p, (1 - 2 / ((p : ℝ) - 1))) ≤
      18 / (Real.log (y+1 : ℕ))^2 := by
  let P := y.primesLE.filter (6 < ·)
  have hsplit : y.primesLE.filter (5 ≤ ·) = insert 5 P := by
    ext p
    simp only [P, mem_filter, mem_insert, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨hpy, hp⟩, h5⟩
      by_cases h6 : 6 < p
      · exact Or.inr ⟨⟨hpy, hp⟩, h6⟩
      · have hne : p ≠ 6 := fun he => (by decide : ¬ Nat.Prime 6) (he ▸ hp)
        exact Or.inl (by omega)
    · rintro (rfl | ⟨h, h6⟩)
      · exact ⟨⟨hy, by decide⟩, by decide⟩
      · exact ⟨h, by omega⟩
  have h5 : 5 ∉ P := by simp [P]
  have h := squareMissProduct_le (y := y) (by omega)
  rw [hsplit, prod_insert h5] at h
  norm_num at h
  change (∏ p ∈ P, _) ≤ _
  push_cast
  simp only [div_eq_mul_inv] at h ⊢
  linarith

/-- In the paper's notation the local numerator is `gcd(2,p-1)`.
This specialization states the full product with that numerator explicitly. -/
theorem squareGcdMissProduct_le {y : ℕ} (hy : 5 ≤ y) :
    (∏ p ∈ y.primesLE with 6 < p, (1 - (Nat.gcd 2 (p-1) : ℝ) / ((p : ℝ) - 1))) ≤
      18 / (Real.log (y+1 : ℕ))^2 := by
  refine le_trans (le_of_eq (Finset.prod_congr rfl (fun p hp => ?_)))
    (squareMissProduct_paperCutoff_le hy)
  have hgt := (mem_filter.mp hp).2
  have hprime := Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
  have hg : Nat.gcd 2 (p - 1) = 2 :=
    Nat.gcd_eq_left ((hprime.even_sub_one (by omega)).two_dvd)
  simp [hg]

end EvenPowerWindows
