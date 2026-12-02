import CorollaryAlgebra
import Mathlib.NumberTheory.Primorial

/-!
# An unconditional logarithmic window for irreducible binomials

For a cutoff `H ≥ 2`, take `N = primorial H` and `a = N * (2 * N + 3)`.
Every positive degree works for this same coefficient. The elementary comparison
with `primorial_le_four_pow` gives a window of length `log a / 12`.
-/

namespace EvenPowerWindows

/-- The coefficient for which `a+1 = (N+1)(2N+1)`, with `N = primorial H`. -/
def primorialCoefficient (H : ℕ) : ℕ := primorial H * (2 * primorial H + 3)

/-- An explicit initial interval of composite values, including the arguments
zero and one, together with rational irreducibility for every positive degree. -/
theorem primorialCoefficientWindow {H : ℕ} (hH : 2 ≤ H) :
    H < primorialCoefficient H ∧
    ∀ d : ℕ, 0 < d →
      Irreducible (Polynomial.X ^ d + Polynomial.C (primorialCoefficient H : ℚ) : Polynomial ℚ) ∧
      ∀ m : ℕ, m ≤ H → 1 < m ^ d + primorialCoefficient H ∧
        ¬ (m ^ d + primorialCoefficient H).Prime := by
  let N := primorial H
  let a := primorialCoefficient H
  have hHN : H ≤ N := le_primorial_self
  have hNt : 2 ≤ N := hH.trans hHN
  have ha : a = N * (2 * N + 3) := rfl
  have hNa : N < a := by rw [ha]; nlinarith
  have htwo : 2 ∣ N := Nat.prime_two.dvd_primorial_iff.mpr hH
  have hfour : ¬ 4 ∣ N :=
    Nat.squarefree_iff_prime_squarefree.mp (squarefree_primorial H) 2 Nat.prime_two
  have hNmod : N ≡ 2 [MOD 4] := by change N % 4 = 2; omega
  have hamod : a ≡ 2 [MOD 4] := by
    rw [ha]
    exact (hNmod.mul (((Nat.ModEq.refl 2).mul hNmod).add_right 3)).trans (by decide)
  refine ⟨hHN.trans_lt hNa, ?_⟩
  intro d hd
  refine ⟨EvenPowerCover.irreducibleBinomialOfModFour hd hamod, ?_⟩
  intro m hm
  change 1 < m ^ d + a ∧ ¬ (m ^ d + a).Prime
  refine ⟨by omega, ?_⟩
  have hNdiv : N ∣ a := ha ▸ dvd_mul_right N _
  by_cases hm0 : m = 0
  · subst m
    simpa [Nat.zero_pow hd] using
      Nat.not_prime_of_dvd_of_lt (htwo.trans hNdiv) (by decide) (by omega)
  by_cases hm1 : m = 1
  · subst m
    have heq : 1 ^ d + a = (N + 1) * (2 * N + 1) := by rw [ha, one_pow]; ring
    rw [heq]
    exact Nat.not_prime_of_dvd_of_lt (dvd_mul_right (N+1) _) (by omega) (by nlinarith)
  · have hp := Nat.minFac_prime hm1
    have hpm : m.minFac ∣ m := Nat.minFac_dvd _
    have hple : m.minFac ≤ m := Nat.le_of_dvd (by omega) hpm
    have hpN : m.minFac ∣ N := hp.dvd_primorial_iff.mpr (hple.trans hm)
    have hpd : m.minFac ∣ m ^ d := hpm.trans (dvd_pow_self m hd.ne')
    exact Nat.not_prime_of_dvd_of_lt (dvd_add hpd (hpN.trans hNdiv)) hp.two_le (by omega)

/-- The explicit size bound for the coefficient used in the construction. -/
theorem log_primorialCoefficient_le {H : ℕ} (hH : 2 ≤ H) :
    Real.log (primorialCoefficient H) ≤ 12 * (H : ℝ) := by
  let N := primorial H
  have hN : 1 ≤ N := primorial_pos H
  have hpos : 0 < (N : ℝ) := by exact_mod_cast hN
  have ha : (primorialCoefficient H : ℝ) = N * (2 * (N : ℝ) + 3) := by
    simp [primorialCoefficient, N]
  have hapos : 0 < (primorialCoefficient H : ℝ) := by rw [ha]; positivity
  have hs : (primorialCoefficient H : ℝ) ≤ 5 * (N : ℝ)^2 := by
    rw [ha]
    have hN' : 1 ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith [mul_nonneg hpos.le (sub_nonneg.mpr hN')]
  have hp : Real.log (N : ℝ) ≤ (H : ℝ) * Real.log 4 := by
    rw [← Real.log_pow]
    exact Real.log_le_log hpos (by exact_mod_cast primorial_le_four_pow H)
  calc
    _ ≤ Real.log (5 * (N : ℝ)^2) := Real.log_le_log hapos hs
    _ = Real.log 5 + 2 * Real.log N := by rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; norm_num
    _ ≤ 12 * (H : ℝ) := by
      have h5 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)
      have h4 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
      have hH' : 2 ≤ (H : ℝ) := by exact_mod_cast hH
      nlinarith [mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ (H : ℝ))]

/-- Arbitrarily large positive coefficients give a logarithmic window, with
one coefficient working simultaneously for every positive degree. -/
theorem exists_logarithmicWindow (B : ℕ) :
    ∃ a : ℕ, B < a ∧ ∀ d : ℕ, 0 < d →
      Irreducible (Polynomial.X ^ d + Polynomial.C (a : ℚ) : Polynomial ℚ) ∧
      ∀ m : ℕ, (m : ℝ) ≤ Real.log a / 12 →
        1 < m ^ d + a ∧ ¬ (m ^ d + a).Prime := by
  let H := max B 2
  have hH : 2 ≤ H := le_max_right ..
  obtain ⟨hlarge, cov⟩ := primorialCoefficientWindow hH
  refine ⟨primorialCoefficient H, (le_max_left B 2).trans_lt hlarge, ?_⟩
  intro d hd
  obtain ⟨hirr, hcomp⟩ := cov d hd
  refine ⟨hirr, fun m hm => hcomp m ?_⟩
  have hlog := log_primorialCoefficient_le hH
  exact_mod_cast (show (m : ℝ) ≤ H by linarith)

end EvenPowerWindows
