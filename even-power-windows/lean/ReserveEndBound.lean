import CorollaryScale

/-!
# Comparing the two sieve stages with the reserve

For fixed positive degree, the excess denominator `(log (log x))^d`
absorbs both implicit constants in the two sieve estimates. The
rounding error of one is absorbed separately by `x / log x`.
-/

namespace EvenPowerWindows.Reserve

open Filter Real

/-- Eventual numerical comparison, uniform in the chosen integral window `U`
and the smoothness cutoff `y` once their two rounding bounds hold. -/
theorem endBound_eventually (d s : ℕ) (hd : 0 < d) (A C : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C) :
    ∀ᶠ x : ℕ in atTop, ∀ U y : ℕ,
      (U : ℝ)+1 ≤ 2 * windowScale (s+1) (d+s+4) x →
      Real.log x / (20 * Real.log (Real.log x)) ≤ Real.log y →
      1 + (A * ((U : ℝ)+1) * (Real.log (Real.log x))^4 / (Real.log x)^2) *
        (C / (Real.log y)^s) < (Real.log 2 / 16) * x / Real.log x := by
  let k := Real.log 2
  have hk : 0 < k := Real.log_pos (by norm_num)
  let K := 2*A*C*(20:ℝ)^s
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have tlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have tv := Real.tendsto_log_atTop.comp tlog
  have hlittle := Real.isLittleO_log_id_atTop.bound (show 0 < k/64 by positivity)
  filter_upwards [tlog.eventually_ge_atTop 1, tv.eventually_ge_atTop 1,
    tv.eventually_ge_atTop (32*K/k), tendsto_natCast_atTop_atTop.eventually hlittle]
    with x hL hV hbig hlow
  let L := Real.log x
  let V := Real.log L
  change 1 ≤ L at hL
  change 1 ≤ V at hV
  change 32*K/k ≤ V at hbig
  have hL0 : 0 < L := by linarith
  have hV0 : 0 < V := by linarith
  have hx : 0 ≤ (x : ℝ) := Nat.cast_nonneg _
  have hsmall : L ≤ (k/64)*(x:ℝ) := by
    change ‖L‖ ≤ (k/64)*‖(x:ℝ)‖ at hlow
    simpa only [Real.norm_eq_abs, abs_of_nonneg hx, abs_of_nonneg hL0.le] using hlow
  have hunit : 1 < (k/32)*(x:ℝ)/L := by
    apply (lt_div_iff₀ hL0).mpr
    linarith
  have hcoef : K/V^d ≤ k/32 := by
    apply (div_le_iff₀ (pow_pos hV0 d)).mpr
    have hpow : V ≤ V^d := by simpa using (pow_le_pow_right₀ hV (show 1 ≤ d by omega))
    have hbig' := (div_le_iff₀ hk).mp hbig
    nlinarith [mul_le_mul_of_nonneg_right hpow hk.le]
  intro U y hU hy
  change L/(20*V) ≤ Real.log y at hy
  have hfrac : 0 < L/(20*V) := by positivity
  have hn : 0 ≤ A * ((U:ℝ)+1) * V^4 / L^2 := by positivity
  have hcut : C/(Real.log y)^s ≤ C/(L/(20*V))^s :=
    div_le_div_of_nonneg_left hC (pow_pos hfrac s) (pow_le_pow_left₀ hfrac.le hy s)
  have hw : (A * ((U:ℝ)+1) * V^4 / L^2) * (C/(Real.log y)^s) ≤
      (k/32)*(x:ℝ)/L := by
    calc
      _ ≤ (A * (2 * windowScale (s+1) (d+s+4) x) * V^4 / L^2) * (C/(L/(20*V))^s) := by
        apply le_trans (mul_le_mul_of_nonneg_left hcut hn)
        gcongr
      _ = (K/V^d) * ((x:ℝ)/L) := by
        change (A * (2 * ((x:ℝ)*L^(s+1)/V^(d+s+4))) * V^4 / L^2) *
            (C/(L/(20*V))^s) = _
        dsimp only [K]
        rw [div_pow, mul_pow]
        simp only [pow_add]
        field_simp
      _ ≤ (k/32)*((x:ℝ)/L) := mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = _ := by ring
  change 1 + _ < (k/16)*(x:ℝ)/L
  linarith only [hunit, hw, show (k/16)*(x:ℝ)/L = 2*((k/32)*(x:ℝ)/L) by ring]

end EvenPowerWindows.Reserve
