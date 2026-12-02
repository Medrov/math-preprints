import CorollaryScale
import ReserveSupply
import Mathlib.Analysis.Complex.ExponentialBounds

open Finset Filter Real
namespace EvenPowerWindows.Reserve

noncomputable def cutoff (x : ℕ) : ℕ :=
  ⌊Real.exp (Real.log x / (10 * Real.log (Real.log x)))⌋₊

noncomputable def oddPrimorialLog (x : ℕ) : ℝ :=
  Real.log (4 * ((∏ p ∈ (Nat.primesLE x).erase 2, p : ℕ) : ℝ))

theorem oddPrimorialLog_eq {x : ℕ} (hx : 2 ≤ x) :
    oddPrimorialLog x = Real.log 2 + Chebyshev.theta x := by
  have key := Finset.add_sum_erase x.primesLE (fun p : ℕ => Real.log p)
    (Nat.mem_primesLE.mpr ⟨hx,Nat.prime_two⟩)
  have hp (p : ℕ) (h : p ∈ x.primesLE.erase 2) : (0:ℝ) < p := by
    exact_mod_cast (Nat.prime_of_mem_primesLE (mem_erase.mp h).2).pos
  unfold oddPrimorialLog
  push_cast
  rw [Real.log_mul (by norm_num) (Finset.prod_pos hp).ne', Real.log_prod (fun p h => (hp p h).ne'),
    Chebyshev.theta_eq_sum_primesLE_log]
  have h4 : Real.log 4 = Real.log 2 + Real.log 2 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  norm_num only [Nat.cast_ofNat] at key
  linarith

theorem oddPrimorialLog_comparable : ∀ᶠ x : ℕ in atTop,
    (x : ℝ)/2 ≤ oddPrimorialLog x ∧ oddPrimorialLog x ≤ 2*x := by
  filter_upwards [theta_eventually_three_quarters, eventually_ge_atTop 4] with x hθ hx
  rw [oddPrimorialLog_eq (by omega)]
  have hx' : (4:ℝ) ≤ x := by exact_mod_cast hx
  have hu := Chebyshev.theta_le_log4_mul_x (x := (x:ℝ)) (Nat.cast_nonneg _)
  rw [show Real.log 4 = Real.log 2 + Real.log 2 by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num] at hu
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr Real.log_two_gt_d9.le) (Nat.cast_nonneg (α := ℝ) x),
      Real.log_two_gt_d9]
  · nlinarith [mul_nonneg (sub_nonneg.mpr Real.log_two_lt_d9.le) (Nat.cast_nonneg (α := ℝ) x),
      Real.log_two_lt_d9]

private theorem eventually_logpow (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ t : ℝ in atTop, (Real.log t)^k ≤ c*t := by
  have h := (isLittleO_log_rpow_rpow_atTop (k:ℝ) (s := 1) zero_lt_one).bound hc
  filter_upwards [h,eventually_ge_atTop 1] with t ht ht1
  simpa only [Real.rpow_natCast, Real.rpow_one, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (Real.log_nonneg ht1) k),
    abs_of_nonneg (zero_le_one.trans ht1)] using ht

/-- The floor of the desired real window meets both size conditions of the covering lemma. -/
theorem window_eventually (s j : ℕ) : ∀ᶠ x : ℕ in atTop,
    let W := windowScale (s+1) j x
    let U := ⌊W⌋₊
    x ≤ U ∧ W/2 ≤ (U:ℝ) ∧ (U:ℝ) ≤ (x:ℝ)*(Real.log x)^(s+1) ∧
    (U:ℝ)+1 ≤ 2*W ∧ U ≤ (x/2)^2 := by
  have tlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [tlog.eventually (eventually_logpow j zero_lt_one),
    tendsto_natCast_atTop_atTop.eventually (eventually_logpow (s+1) (by norm_num : (0:ℝ)<1/16)),
    tlog.eventually_ge_atTop 4, (Real.tendsto_log_atTop.comp tlog).eventually_ge_atTop 1,
    eventually_ge_atTop 4] with x hj hi hL hV hx
  change (Real.log (Real.log x)) ^ j ≤ 1 * Real.log x at hj
  change (Real.log x)^(s+1) ≤ 1/16*(x:ℝ) at hi
  change 4 ≤ Real.log x at hL
  change 1 ≤ Real.log (Real.log x) at hV
  let W := windowScale (s+1) j x
  have hx' : (4:ℝ) ≤ x := by exact_mod_cast hx
  have hD : 0 < (Real.log (Real.log x)) ^ j := by positivity
  have hDom : (Real.log (Real.log x))^j ≤ (Real.log x)^(s+1) := by
    apply le_trans (by simpa using hj : (Real.log (Real.log x))^j ≤ Real.log x)
    simpa only [pow_one] using (pow_le_pow_right₀ (by linarith : 1 ≤ Real.log x)
      (by omega : 1 ≤ s+1))
  have hlow : (x:ℝ) ≤ W := by
    apply (le_div_iff₀ hD).mpr
    exact mul_le_mul_of_nonneg_left hDom (Nat.cast_nonneg _)
  have hupper : W ≤ (x:ℝ)*(Real.log x)^(s+1) :=
    div_le_self (by positivity) (one_le_pow₀ hV)
  have hfloor := Nat.floor_le (hlow.trans' (Nat.cast_nonneg _))
  have hsucc := Nat.lt_floor_add_one W
  have hn : x ≤ 2*(x/2)+1 := by omega
  have hhalf : (x:ℝ)/4 ≤ ↑(x/2 : ℕ) := by
    have hn' : (x:ℝ) ≤ 2*(↑(x/2:ℕ):ℝ)+1 := by exact_mod_cast hn
    linarith
  refine ⟨Nat.le_floor hlow, by linarith, hfloor.trans hupper, by linarith, ?_⟩
  have hsize := mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α := ℝ) x)
  have hh := pow_le_pow_left₀ (show (0:ℝ) ≤ (x:ℝ)/4 by positivity) hhalf 2
  have : (⌊W⌋₊ : ℝ) ≤ (↑(x/2 : ℕ) : ℝ)^2 := by
    nlinarith [hfloor.trans hupper]
  exact_mod_cast this

/-- The logarithm of the rounded smoothness cutoff retains at least half the ideal size. -/
theorem cutoff_eventually (B : ℕ) : ∀ᶠ x : ℕ in atTop,
    B ≤ cutoff x ∧ 2 ≤ cutoff x ∧ cutoff x ≤ x/2 ∧
    Real.log x / (20*Real.log (Real.log x)) ≤ Real.log (cutoff x) := by
  have tl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  let M := max (Real.log ((B:ℝ)+4)) 4
  have hM : 4 ≤ M := le_max_right ..
  have cpos : 0 < 1/(10*M) := by positivity
  filter_upwards [tl.eventually (eventually_logpow 1 cpos), tl.eventually_ge_atTop 4,
    (Real.tendsto_log_atTop.comp tl).eventually_ge_atTop 1, eventually_ge_atTop 4] with x h hL hV hx
  change (Real.log (Real.log x))^1 ≤ 1/(10*M)*Real.log x at h
  change 4 ≤ Real.log x at hL
  change 1 ≤ Real.log (Real.log x) at hV
  rw [pow_one] at h
  let t := Real.log x / (10*Real.log (Real.log x))
  have ht : M ≤ t := by
    apply (le_div_iff₀ (by positivity)).mpr
    have := (le_div_iff₀ (by positivity : 0 < 10*M)).mp
      (show Real.log (Real.log x) ≤ Real.log x / (10*M) by simpa only [one_div,div_eq_inv_mul,mul_one] using h)
    linarith
  have hcast : (0:ℝ) < x := by exact_mod_cast (by omega : 0<x)
  have he : (B:ℝ)+4 ≤ Real.exp t := by
    rw [← Real.log_le_iff_le_exp (by positivity)]
    exact (le_max_left ..).trans ht
  have hB : B ≤ cutoff x := Nat.le_floor (by linarith : (B:ℝ) ≤ Real.exp t)
  have h2 : 2 ≤ cutoff x := Nat.le_floor (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) B] : ((2:ℕ):ℝ) ≤ Real.exp t)
  have he' := Nat.lt_floor_add_one (Real.exp t)
  change Real.exp t < (cutoff x:ℝ)+1 at he'
  have hhl : Real.exp t / 2 ≤ (cutoff x:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) B]
  have hlo := Real.log_le_log (by positivity : 0 < Real.exp t/2) hhl
  rw [Real.log_div (Real.exp_pos t).ne' (by norm_num), Real.log_exp] at hlo
  have ht' : t ≤ Real.log x - Real.log 2 := by
    have hu : t ≤ Real.log x / 2 := by
      exact div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
    linarith [Real.log_two_lt_d9]
  have hexp := Real.exp_le_exp.mpr ht'
  rw [← Real.log_div hcast.ne' (by norm_num), Real.exp_log (by positivity)] at hexp
  have hup : (cutoff x:ℝ) ≤ (x:ℝ)/2 :=
    (Nat.floor_le (Real.exp_pos t).le).trans hexp
  refine ⟨hB,h2,(Nat.le_div_iff_mul_le (by decide)).mpr (by
    have : (cutoff x:ℝ)*2 ≤ x := by linarith
    exact_mod_cast this), ?_⟩
  have half : Real.log x / (20*Real.log (Real.log x)) = t/2 := by dsimp [t]; ring
  rw [half]
  linarith [Real.log_two_lt_d9]

end EvenPowerWindows.Reserve
