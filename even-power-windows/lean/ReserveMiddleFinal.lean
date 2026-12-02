import ReserveMiddleScale
import ReserveUpperEuler

/-! An unconditional logarithmic bound for the middle-stage survivors.
The same sieve band works for every pair of large prime cofactors. -/

namespace EvenPowerCover.Middle
open Finset Filter

private noncomputable def sieveBand (x i : ℕ) : Finset ℕ :=
  (sieveCutoff x).primesLE.filter (cofactorCutoff x i + 4 < ·)

private noncomputable def logConstant (i : ℕ) : ℝ := 100 * Real.exp 4 * ((i:ℝ)+14)

private theorem pairBound {x U i : ℕ} (hw : WindowParameters x i) (hx : 2 ≤ x) (hu : x ≤ U)
    (hmax : (U:ℝ) ≤ 2*x*(Real.log x)^i) :
    PairSieveBound U ((U+1)/(x/2+1)) (fun _ _ ↦ sieveBand x i)
      ((4*(logConstant i)^2+1)*U*(Real.log (Real.log x))^2/(Real.log x)^2) := by
  classical
  let L := Real.log (x:ℝ)
  let V := Real.log L
  let K := cofactorCutoff x i
  let Z := sieveCutoff x
  let T := K+4
  let E := ((Z:ℝ)^10+1)^4
  let D := logConstant i
  have hL : 4000000 ≤ L := hw.large
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hV1 : 1 ≤ V := (Real.le_log_iff_exp_le hL0).mpr (Real.exp_one_lt_three.le.trans (by linarith))
  have hV0 : 0 ≤ V := zero_le_one.trans hV1
  have hD0 : 0 ≤ D := by dsimp [D,logConstant]; positivity
  have hZlog : 0 < Real.log (Z+1 : ℕ) := by
    have hh : L ≤ 100*Real.log (Z+1:ℕ) := hw.logRight
    linarith
  have hratio : Real.exp 4*(1+Real.log (T:ℝ))/Real.log (Z+1:ℕ) ≤ D*V/L := by
    apply (div_le_div_iff₀ hZlog hL0).mpr
    calc
      _ ≤ Real.exp 4*(((i:ℝ)+14)*V)*L := by
        apply mul_le_mul_of_nonneg_right _ hL0.le
        exact mul_le_mul_of_nonneg_left hw.logLeft (Real.exp_pos _).le
      _ ≤ Real.exp 4*(((i:ℝ)+14)*V)*(100*Real.log (Z+1:ℕ)) := by
        apply mul_le_mul_of_nonneg_left hw.logRight
        positivity
      _ = _ := by dsimp [D,logConstant]; ring
  have hTr : (1:ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by dsimp [T]; omega)
  have hratio0 : 0 ≤ Real.exp 4*(1+Real.log (T:ℝ))/Real.log (Z+1:ℕ) :=
    div_nonneg (mul_nonneg (Real.exp_pos _).le (add_nonneg zero_le_one (Real.log_nonneg hTr))) hZlog.le
  have hL2 : 1 ≤ L^2 := one_le_pow₀ hL1
  have hE : 1 ≤ E := one_le_pow₀ (by linarith [show 0≤(Z:ℝ)^10 by positivity] : 1 ≤ (Z:ℝ)^10+1)
  have hV2 : 1 ≤ V^2 := one_le_pow₀ hV1
  have hu' : (x:ℝ) ≤ U := by exact_mod_cast hu
  have hK := cofactorCutoff_covers i hx hmax
  intro t ht bad hbad
  obtain ⟨hpair,_⟩ := mem_filter.mp ht
  obtain ⟨hk,hl⟩ := mem_product.mp hpair
  obtain ⟨hk1,hkK⟩ := mem_Icc.mp hk
  obtain ⟨hl1,hlK⟩ := mem_Icc.mp hl
  let H := t.1.lcm t.2
  have hH : 0 < H := Nat.lcm_pos (by omega) (by omega)
  have hHr : (0:ℝ)<H := by exact_mod_cast hH
  have hHle : (H:ℝ) ≤ (K:ℝ)^2 := by
    exact_mod_cast (Nat.lcm_le_mul (show 0<t.1 by omega) (show 0<t.2 by omega)).trans
      ((Nat.mul_le_mul (hkK.trans hK) (hlK.trans hK)).trans_eq (sq K).symm)
  have herr : (H:ℝ)*L^2*E ≤ U := calc
    _ ≤ (K:ℝ)^2*L^2*E := by gcongr
    _ ≤ x := hw.error
    _ ≤ _ := hu'
  have hHU : (H:ℝ) ≤ U := calc
    _ = (H:ℝ)*1*1 := by ring
    _ ≤ (H:ℝ)*L^2*E := by gcongr
    _ ≤ _ := herr
  have hY : ((U/H+1:ℕ):ℝ) ≤ 2*(U:ℝ)/H := by
    apply (le_div_iff₀ hHr).mpr
    have hdiv : (↑(U/H):ℝ)*(H:ℝ) ≤ U := by exact_mod_cast Nat.div_mul_le_self U H
    push_cast
    nlinarith
  have he : E ≤ (U:ℝ)*V^2/L^2*(H:ℝ)⁻¹ := by
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ hHr).mpr
    apply (le_div_iff₀ (sq_pos_of_pos hL0)).mpr
    calc
      _ = (H:ℝ)*L^2*E := by ring
      _ ≤ U := herr
      _ ≤ _ := le_mul_of_one_le_right (Nat.cast_nonneg _) hV2
  have hs := EvenPowerWindows.UpperSieve.intervalUpperLog (U/H+1) T Z
    (by dsimp [T]; omega) hw.left bad (fun p hp htp ↦ hbad p (mem_filter.mpr ⟨hp,htp⟩))
  apply hs.trans
  change 2 * ((U/H+1:ℕ):ℝ) * _ + E ≤ (4*D^2+1)*U*V^2/L^2*(H:ℝ)⁻¹
  calc
    _ ≤ 2*(2*(U:ℝ)/H)*(D*V/L)^2 + ((U:ℝ)*V^2/L^2*(H:ℝ)⁻¹) := by
      apply add_le_add _ he
      exact mul_le_mul (mul_le_mul_of_nonneg_left hY (by norm_num))
        (pow_le_pow_left₀ hratio0 hratio 2) (sq_nonneg _) (by positivity)
    _ = _ := by ring

/-- For every fixed window exponent, the number of indices which survive the
middle sieve is uniformly bounded for all window lengths in the stated range. -/
theorem eventually_middle_bound (i : ℕ) : ∃ A : ℝ, 0 < A ∧
    ∀ᶠ x : ℕ in atTop, ∀ U : ℕ, x ≤ U → (U:ℝ) ≤ 2*x*(Real.log x)^i →
      ((survivors U ⌊Real.exp (Real.log x/(10*Real.log (Real.log x)))⌋₊ (x/2)).card : ℝ) ≤
        A*(U+1:ℕ)*(Real.log (Real.log x))^4/(Real.log x)^2 := by
  let C := 4*(logConstant i)^2+1
  let A := 4*(101:ℝ)^3+2*C*((↑(i+1:ℕ):ℝ)+4)^2
  have hc : 0 ≤ C := by dsimp [C]; positivity
  have ha : 0 < A := by dsimp [A]; positivity
  refine ⟨A,ha,?_⟩
  filter_upwards [eventually_window_parameters i, eventually_ge_atTop (2:ℕ)] with x hw hx
  intro U hu hmax
  have hx1 : (1:ℝ) < x := by exact_mod_cast (show 1<x by omega)
  have hL : 2 ≤ Real.log x := by linarith [hw.large]
  have hmax' : (U:ℝ) ≤ x*(Real.log x)^(i+1) := by
    rw [pow_succ]
    calc
      _ ≤ 2*x*(Real.log x)^i := hmax
      _ = (x:ℝ)*(Real.log x)^i*2 := by ring
      _ ≤ (x:ℝ)*(Real.log x)^i*(Real.log x) := by gcongr
      _ = _ := by ring
  have hK := cofactorCutoff_covers i hx hmax
  have hP : ∀ t ∈ pairs ((U+1)/(x/2+1)), ∀ p ∈ sieveBand x i,
      p.Prime ∧ 2 < p ∧ (U+1)/(x/2+1) < p ∧ p ≤ x/2 := by
    intro _ _ p hp
    obtain ⟨hprime,hpT⟩ := mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primesLE hprime,by omega,by omega,(Nat.le_of_mem_primesLE hprime).trans hw.right⟩
  have h := paper_middle_bound (A:=C) (i+1) (fun _ _ ↦ sieveBand x i) hx1
    (by exact_mod_cast (show x≤U+1 by omega)) hw.large
    (by exact_mod_cast (show x ≤ 2*(x/2+1) by omega)) hmax' hc hP (pairBound hw hx hu hmax)
  apply h.trans
  change A*(U:ℝ)*_/ _ ≤ A*(U+1:ℕ)*_/ _
  gcongr
  exact_mod_cast Nat.le_succ U

/-- Index 1 is the sole extra candidate when the middle prime interval is empty. -/
theorem missedMiddle_card_le {d U y z : ℕ} (hd : Even d) :
    (missedMiddle d U y z).card ≤ (survivors U y z).card+1 := by
  classical
  have hs : missedMiddle d U y z ⊆ insert 1 (survivors U y z) := by
    intro m hm
    obtain ⟨hI,hf⟩ := mem_filter.mp hm
    obtain ⟨hm1,hmU⟩ := mem_Icc.mp hI
    by_cases h : m=1
    · exact mem_insert.mpr (.inl h)
    · exact mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hmU⟩,
        fun p hp hy hz hdiv ↦ hf p hp hy hz (neighbor_divisor hd hm1 hp hdiv)⟩))
  exact (card_le_card hs).trans (card_insert_le _ _)

#print axioms eventually_middle_bound
#print axioms missedMiddle_card_le
end EvenPowerCover.Middle
