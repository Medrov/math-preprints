import ReserveUpperSieve
import CorollaryRankin
import CorollarySquareProduct

/-!
# Logarithmic form of the interval upper sieve

Compare the finite Euler product at one with the product at
`1 + 1/log T`. The change of exponent costs at most `exp 4`, using the
factorial estimate for the sum of `log p / p` from `CorollarySieve`.
-/

namespace EvenPowerWindows.UpperSieve

open Finset
noncomputable section

private theorem localEulerShift {p L : ℝ} (hp : 2 ≤ p) (hL : 0 < L) :
    (1 - p⁻¹)⁻¹ ≤ (1 - p ^ (-(1+1/L)))⁻¹ * Real.exp ((2/L) * (Real.log p / p)) := by
  let u := Real.log p / L
  have hp0 : 0 < p := by linarith
  have hp1 : 1 < p := by linarith
  have hu : 0 ≤ u := div_nonneg (Real.log_nonneg hp1.le) hL.le
  have hpden : 0 < p - 1 := by linarith
  have hden : 0 < 1 - p⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hp1)
  have hpow : p ^ (-(1+1/L)) = p⁻¹ * Real.exp (-u) := by
    rw [Real.rpow_def_of_pos hp0]
    rw [show Real.log p * -(1+1/L) = -Real.log p + -u by dsimp [u]; ring,
      Real.exp_add, Real.exp_neg (Real.log p), Real.exp_log hp0]
  have hpositive : 0 < 1 - p ^ (-(1+1/L)) :=
    sub_pos.mpr <| Real.rpow_lt_one_of_one_lt_of_neg hp1 (by have := one_div_pos.mpr hL; linarith)
  have hr : (1 - p ^ (-(1+1/L))) / (1 - p⁻¹) ≤ Real.exp ((2/L)*(Real.log p/p)) := by
    calc
      _ = 1 + (1 - Real.exp (-u))/(p-1) := by
        rw [hpow]
        field_simp
        ring
      _ ≤ 1 + u/(p-1) := add_le_add_right
        (div_le_div_of_nonneg_right (by linarith [Real.add_one_le_exp (-u)]) hpden.le) _
      _ ≤ 1 + 2*u/p := by
        apply add_le_add_right
        rw [div_le_div_iff₀ hpden hp0]
        nlinarith [mul_nonneg (sub_nonneg.mpr hp) hu]
      _ ≤ Real.exp (2*u/p) := by linarith [Real.add_one_le_exp (2*u/p)]
      _ = _ := by congr 1; dsimp [u]; ring
  calc
    (1-p⁻¹)⁻¹ = (1-p ^ (-(1+1/L)))⁻¹ * ((1-p ^ (-(1+1/L)))/(1-p⁻¹)) := by
      rw [div_eq_mul_inv (1-p ^ (-(1+1/L))) (1-p⁻¹), ← mul_assoc, inv_mul_cancel₀ hpositive.ne', one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hr (inv_nonneg.mpr hpositive.le)

/-- The finite Euler product at one, bounded above with a uniform explicit constant. -/
theorem finiteEulerInverse_le {T : ℕ} (hT : 2 ≤ T) :
    (∏ p ∈ T.primesLE, (1 - (p : ℝ)⁻¹)⁻¹) ≤ Real.exp 4 * (1 + Real.log T) := by
  let L := Real.log T
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < T by omega))
  have hsum := EvenPowerSieve.primeLogSumLe T.primesLE (by omega : 1 ≤ T)
    (fun p hp => ⟨Nat.prime_of_mem_primesLE hp, Nat.le_of_mem_primesLE hp⟩)
  have ha : (∑ p ∈ T.primesLE, (2/L) * (Real.log p/p)) ≤ 4 := by
    rw [← mul_sum]
    calc
      _ ≤ (2/L)*(2*L) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 4 := by field_simp; norm_num
  have hb := EvenPowerCover.Rankin.eulerProductAboveOne_le T (one_div_pos.mpr hL)
  change (∏ p ∈ T.primesLE, (1 - (p : ℝ)^(-(1 + 1/L)))⁻¹) ≤ 1 + 1/(1/L) at hb
  have hx : ∀ p ∈ T.primesLE, 2 ≤ (p : ℝ) := fun p hp => by exact_mod_cast Nat.two_le_of_mem_primesLE hp
  calc
    _ ≤ ∏ p ∈ T.primesLE, (1-(p : ℝ)^(-(1+1/L)))⁻¹ * Real.exp ((2/L)*(Real.log p/p)) := by
      apply prod_le_prod
      · intro p hp
        exact inv_nonneg.mpr (sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith [hx p hp])))
      · intro p hp
        exact localEulerShift (hx p hp) hL
    _ = (∏ p ∈ T.primesLE, (1-(p : ℝ)^(-(1+1/L)))⁻¹) *
        Real.exp (∑ p ∈ T.primesLE, (2/L)*(Real.log p/p)) := by
      rw [prod_mul_distrib, Real.exp_sum]
    _ ≤ (1+L)*Real.exp 4 := by
      apply mul_le_mul (by simpa using hb) (Real.exp_le_exp.mpr ha) (Real.exp_pos _).le (by positivity)
    _ = _ := mul_comm _ _

/-- The main product for consecutive sieving primes between two cutoffs. -/
theorem twoRootEulerRatio {T z : ℕ} (hT : 4 ≤ T) (hTz : T ≤ z) :
    (∏ p ∈ z.primesLE with T < p, (1 - 2/(p : ℝ))) ≤
      (Real.exp 4 * (1+Real.log T) / Real.log (z+1 : ℕ))^2 := by
  let P := z.primesLE.filter (T < ·)
  let f := fun p : ℕ => 1 - (p : ℝ)⁻¹
  have hpos (p) (hp : p ∈ z.primesLE) : 0 < f p :=
    sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast Nat.one_lt_of_mem_primesLE hp))
  have hs : T.primesLE ⊆ z.primesLE :=
    fun p hp => Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primesLE hp).trans hTz, Nat.prime_of_mem_primesLE hp⟩
  have hlow : z.primesLE.filter (fun p => ¬ T < p) = T.primesLE := by
    ext p
    simp only [mem_filter, Nat.mem_primesLE, not_lt]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans hTz, h.2⟩, h.1⟩⟩
  have he := prod_filter_mul_prod_filter_not z.primesLE (T < ·) f
  rw [hlow] at he
  have hsmall : 0 < ∏ p ∈ T.primesLE, f p := prod_pos fun p hp => hpos p (hs hp)
  have ratio : (∏ p ∈ P, f p) = (∏ p ∈ z.primesLE, f p) * (∏ p ∈ T.primesLE, (f p)⁻¹) := by
    rw [prod_inv_distrib, ← div_eq_mul_inv]
    exact (eq_div_iff hsmall.ne').mpr he
  have prodBound : (∏ p ∈ P, f p) ≤ Real.exp 4 * (1+Real.log T) / Real.log (z+1 : ℕ) := by
    rw [ratio, div_eq_mul_inv, mul_comm (Real.exp 4 * _)]
    apply mul_le_mul (finiteEulerProduct_le_inv_log z (by omega)) (finiteEulerInverse_le (by omega : 2 ≤ T))
      (prod_nonneg (fun p hp => inv_nonneg.mpr (hpos p (hs hp)).le))
    exact inv_nonneg.mpr (Real.log_nonneg (by exact_mod_cast Nat.le_add_left 1 z))
  calc
    _ ≤ ∏ p ∈ P, (f p)^2 := by
      apply prod_le_prod
      · intro p hp
        have ht : T < p := (mem_filter.mp hp).2
        have hpr : (2 : ℝ) ≤ p := by exact_mod_cast (by omega : 2 ≤ p)
        exact sub_nonneg.mpr ((div_le_one (by linarith : 0 < (p : ℝ))).mpr hpr)
      · intro p hp
        dsimp [f]
        rw [div_eq_mul_inv]
        nlinarith [sq_nonneg (p : ℝ)⁻¹]
    _ = (∏ p ∈ P, f p)^2 := prod_pow ..
    _ ≤ _ := by
      have h0 : 0 ≤ ∏ p ∈ P, f p := prod_nonneg fun p hp => (hpos p (mem_filter.mp hp).1).le
      gcongr

/-- Upper sieve for two forbidden classes on `[0,Y)`, with the explicit
logarithmic main term and the polynomial error from incomplete periods. -/
theorem intervalUpperLog (Y T z : ℕ) (hT : 4 ≤ T) (hTz : T ≤ z)
    (bad : (p : ℕ) → Finset (ZMod p)) (two : ∀ p ∈ z.primesLE, T < p → (bad p).card = 2) :
    ((range Y).filter (fun n => ∀ p ∈ z.primesLE.filter (T < ·), (n : ZMod p) ∉ bad p)).card ≤
      2 * Y * (Real.exp 4 * (1+Real.log T) / Real.log (z+1 : ℕ))^2 + ((z : ℝ)^10+1)^4 := by
  apply (intervalUpperProduct Y z (by omega) (z.primesLE.filter (T < ·)) bad ?_).trans
  · exact add_le_add_left (mul_le_mul_of_nonneg_left (twoRootEulerRatio hT hTz) (by positivity)) _
  · intro p hp
    obtain ⟨hprime,ht⟩ := mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primesLE hprime, by omega, Nat.le_of_mem_primesLE hprime, two p hprime ht⟩

end
end EvenPowerWindows.UpperSieve
