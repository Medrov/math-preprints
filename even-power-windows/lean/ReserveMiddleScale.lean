import ReserveMiddle
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The common cofactor and sieve cutoffs for the intermediate-prime argument. -/

namespace EvenPowerCover.Middle
open Filter
open scoped Topology

noncomputable def cofactorCutoff (x e : ℕ) : ℕ := ⌈4*(Real.log x)^e+4⌉₊
noncomputable def sieveCutoff (x : ℕ) : ℕ := ⌊(x:ℝ)^(1/100 : ℝ)⌋₊

/-- All logarithmic comparison and floor estimates needed by the two-root
sieve, with a single cutoff independent of the pair of cofactors. -/
structure WindowParameters (x e : ℕ) : Prop where
  large : 4000000 ≤ Real.log x
  right : sieveCutoff x ≤ x/2
  left : cofactorCutoff x e + 4 ≤ sieveCutoff x
  logLeft : 1+Real.log (cofactorCutoff x e + 4 : ℕ) ≤ ((e:ℝ)+14)*Real.log (Real.log x)
  logRight : Real.log x ≤ 100 * Real.log (sieveCutoff x+1 : ℕ)
  error : (cofactorCutoff x e : ℝ)^2*(Real.log x)^2*((sieveCutoff x : ℝ)^10+1)^4 ≤ x

theorem eventually_window_parameters (e : ℕ) : ∀ᶠ x : ℕ in atTop, WindowParameters x e := by
  have hnat : Tendsto (fun n : ℕ ↦ (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hpower := (isLittleO_log_rpow_rpow_atTop (↑(e+1 : ℕ)) (by norm_num : (0:ℝ)<1/100)).bound
    (by norm_num : (0:ℝ)<1/100)
  filter_upwards [(Real.tendsto_log_atTop.comp hnat).eventually_ge_atTop 4000000,
    hnat.eventually hpower, eventually_ge_atTop (2:ℕ)] with x hL hp hx
  let L := Real.log (x:ℝ)
  let V := Real.log L
  let Q := (x:ℝ)^(1/100:ℝ)
  let K := cofactorCutoff x e
  let Z := sieveCutoff x
  have hx1 : (1:ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
  have hx0 : (0:ℝ) < x := by linarith
  have hL' : (4000000:ℝ) ≤ L := hL
  have hL1 : 1 ≤ L := by linarith
  have hV1 : 1 ≤ V := (Real.le_log_iff_exp_le (by linarith : 0<L)).mpr
    (Real.exp_one_lt_three.le.trans (by linarith))
  have hLe : 1 ≤ L^e := one_le_pow₀ hL1
  have hQ : 1 ≤ Q := Real.one_le_rpow hx1 (by norm_num)
  have hqp : 100 * (L^e * L) ≤ Q := by
    have h := hp
    simp only [Real.rpow_natCast, Real.norm_eq_abs, abs_of_nonneg (by positivity :
      0 ≤ (Real.log (x:ℝ))^(e+1)), abs_of_nonneg (Real.rpow_nonneg hx0.le _)] at h
    dsimp [Q,L]
    rw [← pow_succ]
    linarith
  have hK1 : (K:ℝ) ≤ 9*L^e := by
    have hc : (K:ℝ) < 4*L^e + 4 + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hT : ((K+4 : ℕ):ℝ) ≤ 13*L^e := by push_cast; linarith
  have hTQ : ((K+4 : ℕ):ℝ) ≤ Q := hT.trans (by
    nlinarith [mul_nonneg (sub_nonneg.mpr hL1) (show 0≤L^e by positivity)])
  have hZQ : (Z:ℝ) ≤ Q := Nat.floor_le (by positivity : 0≤Q)
  have hbig : Q^100 = (x:ℝ) := by
    rw [show Q^100 = Q^(100:ℝ) by norm_cast, ← Real.rpow_mul hx0.le]
    norm_num
  have hQ2 : 2 ≤ Q := by
    nlinarith [one_le_mul_of_one_le_of_one_le hLe hL1]
  have hZ2 : 2*(Z:ℝ) ≤ x := by
    calc
      _ ≤ Q^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hQ2) (zero_le_one.trans hQ)]
      _ ≤ Q^100 := pow_le_pow_right₀ hQ (by norm_num)
      _ = _ := hbig
  refine ⟨hL, ?_, ?_, ?_, ?_, ?_⟩
  · apply (Nat.le_div_iff_mul_le (by decide)).mpr
    exact_mod_cast (by linarith : (Z:ℝ)*2 ≤ x)
  · exact Nat.le_floor hTQ
  · have hpos : (0:ℝ) < (K+4:ℕ) := by positivity
    have h := Real.log_le_log hpos hT
    rw [Real.log_mul (by norm_num) (pow_pos (by linarith : 0 < L) e).ne', Real.log_pow] at h
    have h13 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<13)
    change 1+Real.log (K+4:ℕ) ≤ ((e:ℝ)+14)*V
    change _ ≤ Real.log 13+ (e:ℝ)*V at h
    linarith
  · have hqz : Q < (Z:ℝ)+1 := Nat.lt_floor_add_one _
    have hlog := Real.log_le_log (by positivity : 0<Q) hqz.le
    rw [show Real.log Q = (1/100:ℝ)*L from Real.log_rpow hx0 _] at hlog
    change L ≤ 100 * Real.log (Z+1 : ℕ)
    push_cast
    linarith
  · change (K:ℝ)^2 * L^2 * ((Z:ℝ)^10+1)^4 ≤ (x:ℝ)
    have haux : 4*((K:ℝ)*L) ≤ Q := by
      calc
        _ ≤ 4*((9*L^e)*L) := by gcongr
        _ ≤ 100*(L^e*L) := by nlinarith [mul_nonneg (zero_le_one.trans hLe) (zero_le_one.trans hL1)]
        _ ≤ _ := hqp
    have h10 : (Z:ℝ)^10+1 ≤ 2*Q^10 := by
      have hh := pow_le_pow_left₀ (by positivity : 0≤(Z:ℝ)) hZQ 10
      linarith [one_le_pow₀ (n:=10) hQ]
    calc
      _ ≤ (K:ℝ)^2*L^2*(2*Q^10)^4 := by gcongr
      _ = (4*((K:ℝ)*L))^2*Q^40 := by ring
      _ ≤ Q^2*Q^40 := by gcongr
      _ = Q^42 := by ring
      _ ≤ Q^100 := pow_le_pow_right₀ hQ (by norm_num)
      _ = _ := hbig

/-- The integer cofactor cutoff contains all quotients coming from the actual
window, including the extra unit at the right endpoint. -/
theorem cofactorCutoff_covers {x U : ℕ} (e : ℕ) (hx : 2 ≤ x)
    (hmax : (U:ℝ) ≤ 2*x*(Real.log x)^e) :
    (U+1)/(x/2+1) ≤ cofactorCutoff x e := by
  let k := (U+1)/(x/2+1)
  have hkz : (k:ℝ)*(x/2+1 : ℕ) ≤ (U+1 : ℕ) := by exact_mod_cast Nat.div_mul_le_self _ _
  have hz : x ≤ 2*(x/2+1) := by omega
  have hz' : (x:ℝ) ≤ 2*((x/2+1 : ℕ):ℝ) := by exact_mod_cast hz
  have hx0 : (0:ℝ)<x := by exact_mod_cast (show 0<x by omega)
  have h : (k:ℝ) ≤ 4*(Real.log x)^e+4 := by
    apply (mul_le_mul_iff_left₀ hx0).mp
    have h1 := mul_le_mul_of_nonneg_left hz' (Nat.cast_nonneg k)
    push_cast at hkz h1
    have hx2 : (2:ℝ) ≤ x := by exact_mod_cast hx
    nlinarith
  exact_mod_cast h.trans (Nat.le_ceil _)

#print axioms eventually_window_parameters
#print axioms cofactorCutoff_covers
end EvenPowerCover.Middle
