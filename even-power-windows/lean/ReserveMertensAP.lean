import ReserveMertens
import ErdosStraus.Estimates.ReciprocalPrimes

/-!
# A one-sided Mertens theorem in each fixed reduced arithmetic progression

The analytic inputs are `reciprocalBV_unweighted` and `primeRecipWindow_rate`
from the Apache-2.0 formalization of the work of Sushaan Kandukoori,
Shrikrishna Ramesh and Pranava Kumar. The dependency is
https://github.com/sushaan-k/erdos-straus-lean/tree/f6c99eaaca6ec7a7226a7a16bef1cd2b09e36660 .
The upstream BV proof adapts `subfish-zhou/goldbach-lean` at `9d4c3a4`
(Copyright 2026 UyNewNas) and PNT+ from `AlexKontorovich/PrimeNumberTheoremAnd`,
both under Apache License 2.0. The transfer to a global bounded error uses `ReserveMertens`.
-/

namespace EvenPowerWindows

open scoped Classical

open Finset ErdosStraus ErdosStraus.Estimates ErdosStraus.PrimeEstimates

/-- Reciprocal mass of the primes up to a real cutoff in one residue class. -/
noncomputable def primeMassAP (q a : ℕ) (x : ℝ) : ℝ :=
  ∑ p ∈ (Icc 0 ⌊x⌋₊).filter (fun p : ℕ => Nat.Prime p ∧ congMod p a q), (1:ℝ)/p

private theorem mass_nonneg (q a : ℕ) (x : ℝ) : 0 ≤ primeMassAP q a x :=
  sum_nonneg (fun i _ => by positivity)

private theorem window_sub (P : Params) (q a : ℕ) {X : ℝ} (hX : 1 ≤ X) :
    btRecip P X q a = primeMassAP q a (X^(1-P.σ)) - primeMassAP q a (X^P.β) := by
  classical
  unfold btRecip primeMassAP
  rw [natWindow_eq_Ioc_floor (Real.rpow_nonneg (zero_le_one.trans hX) _)]
  simp only [Finset.sum_filter]
  exact sum_Ioc_eq_prefix_sub (fun p : ℕ => if p.Prime ∧ congMod p a q then (1:ℝ)/p else 0) (Nat.floor_mono
    (Real.rpow_le_rpow_of_exponent_le hX P.β_lt_one_sub_σ.le))

/-- In any fixed reduced class, the reciprocal mass to `y` is bounded below
by `log (log y) / φ(q) - O_q(1)`. -/
theorem mertensLower_AP {q a : ℕ} (hq : 0 < q) (ha : a.Coprime q) :
    ∃ C Y : ℝ, 1 < Y ∧ ∀ y, Y ≤ y →
      (1 / (q.totient : ℝ)) * Real.log (Real.log y) - C ≤ primeMassAP q a y := by
  let P := Params.explicit
  let ν := P.β / 4
  have hν : 0 < ν := by dsimp [ν]; positivity [P.β_pos]
  have hνβ : ν < P.β / 2 := by dsimp [ν]; linarith [P.β_pos]
  obtain ⟨C₁,X₁,hC₁,h₁⟩ := reciprocalBV_unweighted P ν 1 hν hνβ zero_lt_one
  obtain ⟨C₂,X₂,hC₂,h₂⟩ := Mertens.primeRecipWindow_rate P
  obtain ⟨X₃,h₃⟩ := fixedNat_le_rpow_eventually_threshold q hν
  let c : ℝ := 1 / (q.totient : ℝ)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  apply mertensLower_of_powerWindow (a := P.β) (b := 1-P.σ) (E := C₁ + c*C₂)
      (X₀ := max X₁ (max X₂ X₃)) P.β_pos P.β_lt_one_sub_σ hc
      (add_nonneg hC₁.le (mul_nonneg hc hC₂.le)) (mass_nonneg q a)
  intro X hX hx
  have hx₁ := (le_max_left _ _).trans hX
  have hx₂ : X₂ ≤ X := (le_max_left X₂ X₃).trans ((le_max_right _ _).trans hX)
  have hx₃ : X₃ ≤ X := (le_max_right X₂ X₃).trans ((le_max_right _ _).trans hX)
  have hqmem : q ∈ Icc 1 ⌊X^ν⌋₊ := mem_Icc.mpr ⟨hq, Nat.le_floor (h₃ X hx₃)⟩
  have hfirst := (reducedClassPrimeError_le_max_of_coprime (P := P) (X := X) hq ha).trans
    ((single_le_sum (fun j _ => reducedClassPrimeErrorMax_nonneg P X j) hqmem).trans (h₁ X hx₁))
  rw [Real.rpow_one, btRecip_mod_one_eq_primeRecipWindow] at hfirst
  have hsecond := h₂ X hx₂
  rw [← window_sub P q a hx.le]
  have hl := (abs_le.mp hfirst).1
  have hs := mul_le_mul_of_nonneg_left (abs_le.mp hsecond).1 hc
  change -(C₁ / Real.log X) ≤ btRecip P X q a - c * primeRecipWindow P X at hl
  rw [add_div]
  linarith only [hl, hs, show c*C₂ / Real.log X = c*(C₂ / Real.log X) by ring]

#print axioms mertensLower_AP

end EvenPowerWindows
