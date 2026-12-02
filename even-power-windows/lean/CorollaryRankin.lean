import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rankin's bound for the smooth neighbors in the even-power covering

Mathlib counts primes strictly below its smoothness threshold. Throughout this
file the argument `y + 1` therefore includes the prime `y`. The integer 1 is
counted when it belongs to the interval, and 0 is excluded. The Euler product
runs over finitely many primes even for exponents between 0 and 1.

Checked with Lean 4.33.1 and mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Run `lake env lean -DwarningAsError=true /path/to/CorollaryRankin.lean`.
-/

namespace EvenPowerCover.Rankin

private noncomputable def weight (σ : ℝ) : ℕ →* ℝ where
  toFun n := (n : ℝ) ^ (-σ)
  map_one' := by simp
  map_mul' m n := by
    simp only [Nat.cast_mul]
    exact Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)

/-- The exact sum over all positive integers with prime divisors at most `y`. -/
theorem smoothEulerSum (y : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    HasSum (fun n : (y + 1).smoothNumbers ↦ (n.val : ℝ) ^ (-σ))
      (∏ p ∈ (y + 1).primesBelow, (1 - (p : ℝ) ^ (-σ))⁻¹) := by
  apply (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := weight σ) ?_ (y + 1)).2
  intro p hp
  change ‖(p : ℝ) ^ (-σ)‖ < 1
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) _)]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (neg_neg_of_pos hσ)

/-- Rankin's finite upper bound. The cutoff `B` may be zero. -/
theorem smoothCount_le_product (B y : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    ((Nat.smoothNumbersUpTo B (y + 1)).card : ℝ) ≤
      (B : ℝ) ^ σ * ∏ p ∈ (y + 1).primesBelow, (1 - (p : ℝ) ^ (-σ))⁻¹ := by
  classical
  let S := Nat.smoothNumbersUpTo B (y + 1)
  let T := (y + 1).smoothNumbers
  let f : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-σ)
  have hsum : HasSum (T.indicator f)
      (∏ p ∈ (y + 1).primesBelow, (1 - (p : ℝ) ^ (-σ))⁻¹) :=
    hasSum_subtype_iff_indicator.mp (smoothEulerSum y hσ)
  have hpartial := sum_le_hasSum S (fun n _ ↦
    Set.indicator_nonneg (fun k _ ↦ Real.rpow_nonneg (Nat.cast_nonneg k) _) n) hsum
  calc
    (S.card : ℝ) = ∑ _n ∈ S, (1 : ℝ) := by simp
    _ ≤ ∑ n ∈ S, (B : ℝ) ^ σ * T.indicator f n := by
      refine Finset.sum_le_sum fun n hn ↦ ?_
      obtain ⟨hnB, hnT⟩ := Nat.mem_smoothNumbersUpTo.mp hn
      rw [Set.indicator_of_mem hnT]
      change 1 ≤ (B : ℝ) ^ σ * (n : ℝ) ^ (-σ)
      have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hnT.1
      rw [Real.rpow_neg hn.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hn σ)]
      exact Real.rpow_le_rpow hn.le (by exact_mod_cast hnB) hσ.le
    _ = (B : ℝ) ^ σ * ∑ n ∈ S, T.indicator f n := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hpartial (Real.rpow_nonneg (Nat.cast_nonneg B) σ)

/-- For the paper's choice of exponent, each local weight is at most e/p. -/
theorem primeWeight_le {p y : ℝ} (hp : 0 < p) (hy : 1 < y) (hpy : p ≤ y) :
    p ^ (-(1 - 1 / Real.log y)) ≤ Real.exp 1 / p := by
  rw [Real.rpow_def_of_pos hp]
  have h : Real.log p / Real.log y ≤ 1 :=
    (div_le_one (Real.log_pos hy)).2 (Real.log_le_log hp hpy)
  calc
    _ = Real.exp (Real.log p / Real.log y) / p := by
      rw [show Real.log p * -(1 - 1 / Real.log y) =
          Real.log p / Real.log y - Real.log p by ring,
          Real.exp_sub, Real.exp_log hp]
    _ ≤ _ := div_le_div_of_nonneg_right (Real.exp_le_exp.mpr h) hp.le

/-- The factor of ten in the cutoff gives exactly ten powers of the logarithm.
The inequality on log y also allows y to be rounded down to an integer. -/
theorem cutoffPower_le {B w y : ℝ} (hw : 1 < w) (hB : w ≤ B) (hy : 1 < y)
    (hc : (10 * Real.log (Real.log w)) * Real.log y ≤ Real.log w) :
    B ^ (1 - 1 / Real.log y) ≤ B / (Real.log w) ^ (10 : ℕ) := by
  have hBp : 0 < B := (zero_lt_one.trans hw).trans_le hB
  have hden := Real.log_pos hy
  have hlog : 10 * Real.log (Real.log w) ≤ Real.log B / Real.log y :=
    (le_div_iff₀ hden).2 (hc.trans (Real.log_le_log (zero_lt_one.trans hw) hB))
  rw [Real.rpow_def_of_pos hBp, show Real.log B * (1 - 1 / Real.log y) =
      Real.log B - Real.log B / Real.log y by ring, Real.exp_sub, Real.exp_log hBp]
  have hpow : Real.exp (10 * Real.log (Real.log w)) = (Real.log w) ^ (10 : ℕ) := by
    rw [show (10 : ℝ) = (↑(10 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul,
      Real.exp_log (Real.log_pos hw)]
  exact div_le_div_of_nonneg_left hBp.le (pow_pos (Real.log_pos hw) _)
    (hpow ▸ Real.exp_le_exp.mpr hlog)

/-- Comparison of a smooth Euler product above exponent one with the integral
test for the full real p-series. -/
theorem eulerProductAboveOne_le (y : ℕ) {t : ℝ} (ht : 0 < t) :
    (∏ p ∈ (y + 1).primesBelow, (1 - (p : ℝ) ^ (-(1 + t)))⁻¹) ≤ 1 + 1 / t := by
  let f : ℝ → ℝ := fun x ↦ x ^ (-(1+t))
  have hs : Summable (fun n : ℕ ↦ f n) := Real.summable_nat_rpow.mpr (by linarith)
  have hnonneg : ∀ n : ℕ, 0 ≤ f n := fun n ↦ Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hanti : AntitoneOn f (Set.Ici (1 : ℝ)) := fun a ha b _ hab ↦
    Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le ha) hab (by linarith)
  have hint := integrableOn_Ioi_rpow_of_lt (show -(1+t) < -1 by linarith) zero_lt_one
  have htail := AntitoneOn.tsum_comp_add_le_integral (f := f) 1 (by simpa using hanti)
    (by simpa [f] using hint) (fun x hx ↦ by
      have hx' : (1 : ℝ) < x := by simpa using hx
      exact Real.rpow_nonneg (zero_lt_one.trans hx').le _)
  have hv : (∫ x in Set.Ioi (1 : ℝ), f x) = 1 / t := by
    rw [show f = (fun x : ℝ ↦ x ^ (-(1+t))) by rfl,
      integral_Ioi_rpow_of_lt (by linarith : -(1+t) < -1) zero_lt_one]
    rw [show -(1+t)+1 = -t by ring]
    simp
  have hsmall : (∑ n ∈ Finset.range 2, f n) = 1 := by
    simp [f, Finset.sum_range_succ, Real.zero_rpow (by linarith : -t + -1 ≠ 0)]
  calc
    _ = ∑' n : (y + 1).smoothNumbers, f (n.val : ℝ) :=
      (smoothEulerSum y (show 0 < 1+t by linarith)).tsum_eq.symm
    _ ≤ ∑' n : ℕ, f n :=
      Summable.tsum_subtype_le _ _ hnonneg hs
    _ = (∑ n ∈ Finset.range 2, f n) + ∑' n : ℕ, f ((n + 2 : ℕ) : ℝ) :=
      (hs.sum_add_tsum_nat_add 2).symm
    _ ≤ 1 + 1 / t := by
      rw [hsmall, ← hv]
      simpa only [Nat.cast_one] using add_le_add_right htail (1 : ℝ)

private theorem smallEulerFactor {p H : ℝ} (hp : 2 ≤ p) (hH : 100 ≤ H)
    (hpy : Real.log p ≤ H) :
    (1 - p ^ (-(1 - 1/H)))⁻¹ ≤ ((1 - p ^ (-(1 + 1/(100*H))))⁻¹)^3 := by
  have hp0 : 0 < p := by linarith
  have hH0 : 0 < H := by linarith
  let r := p ^ (-(1 + 1/(100*H)))
  let a := (101/100 : ℝ) * (Real.log p/H)
  have hr : 0 < r := Real.rpow_pos_of_pos hp0 _
  have hrp : r ≤ 1/p := by
    calc
      r ≤ p ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by
        linarith [one_div_pos.mpr (show 0 < 100*H by positivity)])
      _ = 1/p := by rw [Real.rpow_neg_one, one_div]
  have hr2 : r ≤ 1/2 := hrp.trans (one_div_le_one_div_of_le (by norm_num) hp)
  have hz : p ^ (-(1 - 1/H)) = Real.exp a * r := by
    rw [Real.rpow_def_of_pos hp0, show r = Real.exp (Real.log p * (-(1+1/(100*H))))
      from Real.rpow_def_of_pos hp0 _, ← Real.exp_add]
    congr 1
    dsimp [a]
    ring
  have ht : a ≤ 101/100 := by
    dsimp [a]
    nlinarith [(div_le_one hH0).mpr hpy]
  have hmajor : Real.exp a ≤ 3 - 3*r + r^2 := by
    by_cases hlarge : 12 ≤ p
    · have hrs : r ≤ 1/12 := hrp.trans (one_div_le_one_div_of_le (by norm_num) hlarge)
      have hsmall := Real.exp_bound_div_one_sub_of_interval' (by norm_num : 0 < (1/100 : ℝ))
        (by norm_num)
      have he : Real.exp (101/100) ≤ (11/4 : ℝ) := by
        rw [show (101/100 : ℝ) = 1 + 1/100 by norm_num, Real.exp_add]
        apply (mul_le_mul Real.exp_one_lt_d9.le hsmall.le (Real.exp_pos _).le (by norm_num)).trans
        norm_num
      nlinarith [(Real.exp_le_exp.mpr ht).trans he, sq_nonneg r]
    · have hpL : Real.log p ≤ 12 := by
        linarith [Real.log_le_sub_one_of_pos hp0]
      have ha : a ≤ 1/4 := by
        dsimp [a]
        have hratio : Real.log p / H ≤ 12/100 := (div_le_iff₀ hH0).mpr (by nlinarith)
        nlinarith
      have he := (Real.exp_le_exp.mpr ha).trans
        (Real.exp_bound_div_one_sub_of_interval' (by norm_num : 0 < (1/4 : ℝ)) (by norm_num)).le
      nlinarith [sq_nonneg r]
  have hpow : (1-r)^3 ≤ 1 - p ^ (-(1 - 1/H)) := by
    rw [hz]
    nlinarith [mul_le_mul_of_nonneg_right hmajor hr.le]
  rw [inv_pow]
  exact inv_anti₀ (pow_pos (by linarith : 0 < 1-r) 3) hpow

/-- An explicit cubic logarithmic bound for the Euler product in Rankin's
inequality. The comparison uses the convergent exponent 1+1/(100 log y). -/
theorem rankinEulerProduct_le (y : ℕ) {H : ℝ} (hH : 100 ≤ H) (hy : Real.log y ≤ H) :
    (∏ p ∈ (y+1).primesBelow, (1 - (p : ℝ) ^ (-(1-1/H)))⁻¹) ≤ (1+100*H)^3 := by
  have hpos : 0 < 1/(100*H) := by positivity
  have hprod := eulerProductAboveOne_le y hpos
  calc
    _ ≤ ∏ p ∈ (y+1).primesBelow, ((1 - (p : ℝ) ^ (-(1+1/(100*H))))⁻¹)^3 := by
      apply Finset.prod_le_prod
      · intro p hp
        have h := (Nat.mem_primesBelow.mp hp).2
        apply inv_nonneg.mpr
        apply sub_nonneg.mpr
        apply (Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast h.one_lt) ?_).le
        have : 1/H < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        linarith
      · intro p hp
        obtain ⟨hpy, hp⟩ := Nat.mem_primesBelow.mp hp
        exact smallEulerFactor (by exact_mod_cast hp.two_le) hH
          ((Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast Nat.le_of_lt_succ hpy)).trans hy)
    _ = (∏ p ∈ (y+1).primesBelow, (1 - (p : ℝ) ^ (-(1+1/(100*H))))⁻¹)^3 :=
      Finset.prod_pow ..
    _ ≤ (1+100*H)^3 := by
      apply pow_le_pow_left₀ _ (by simpa using hprod)
      apply Finset.prod_nonneg
      intro p hp
      apply inv_nonneg.mpr
      apply sub_nonneg.mpr
      exact (Real.rpow_lt_one_of_one_lt_of_neg
        (by exact_mod_cast (Nat.mem_primesBelow.mp hp).2.one_lt) (by linarith)).le

/-- An explicit smooth-number estimate at the manuscript's Rankin cutoff.
Take H = log(w)/(10 log(log w)) and y at most exp H. The hypotheses
allow the prime cutoff to be rounded down. -/
theorem smoothCount_logSaving (B y : ℕ) {w H : ℝ} (hw : 1 < w)
    (hB : w ≤ B) (hH : 100 ≤ H) (hy : Real.log y ≤ H) (hHw : H ≤ Real.log w)
    (hcut : 10 * Real.log (Real.log w) * H ≤ Real.log w) :
    ((Nat.smoothNumbersUpTo B (y+1)).card : ℝ) ≤
      (101 : ℝ)^3 * B / (Real.log w)^7 := by
  have hH0 : 0 < H := by linarith
  have hσ : 0 < 1 - 1/H := sub_pos.mpr ((div_lt_one hH0).mpr (by linarith))
  have hpower : (B : ℝ) ^ (1 - 1/H) ≤ B / (Real.log w)^10 := by
    simpa only [Real.log_exp] using cutoffPower_le (y := Real.exp H) hw hB
      (Real.one_lt_exp_iff.mpr hH0) (by simpa only [Real.log_exp] using hcut)
  have hlog : 0 < Real.log w := Real.log_pos hw
  have hC : (1+100*H)^3 ≤ (101 * Real.log w)^3 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 3
  calc
    _ ≤ _ := smoothCount_le_product B y hσ
    _ ≤ (B / (Real.log w)^10) * (101 * Real.log w)^3 := by
      apply mul_le_mul_of_nonneg
      · exact hpower
      · exact (rankinEulerProduct_le y hH hy).trans hC
      · positivity
      · positivity
    _ = _ := by field_simp

/-- Arguments from 2 through U with at least one smooth neighbor. -/
def smoothNeighborArgs (U y : ℕ) : Finset ℕ :=
  (Finset.Icc 2 U).filter (fun m ↦ m-1 ∈ (y+1).smoothNumbers ∨ m+1 ∈ (y+1).smoothNumbers)

theorem smoothNeighbors_le_twice (U y : ℕ) :
    (smoothNeighborArgs U y).card ≤ 2 * (Nat.smoothNumbersUpTo (U+1) (y+1)).card := by
  let S := Nat.smoothNumbersUpTo (U+1) (y+1)
  have hsub : smoothNeighborArgs U y ⊆ (S.image (· + 1)) ∪ (S.image (· - 1)) := by
    intro m hm
    obtain ⟨hmI, h⟩ := Finset.mem_filter.mp hm
    obtain ⟨hmL, hmU⟩ := Finset.mem_Icc.mp hmI
    rcases h with hm | hm
    · apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨m-1, Nat.mem_smoothNumbersUpTo.mpr ⟨by omega, hm⟩, by omega⟩
    · apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨m+1, Nat.mem_smoothNumbersUpTo.mpr ⟨by omega, hm⟩, by omega⟩
  calc
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le ..
    _ ≤ S.card + S.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = _ := (two_mul _).symm

/-- The entire smooth-neighbor term in the intermediate-prime sieve. -/
theorem smoothNeighbors_logSaving (U y : ℕ) {w H : ℝ} (hw : 1 < w)
    (hB : w ≤ ↑(U+1 : ℕ)) (hH : 100 ≤ H) (hy : Real.log y ≤ H) (hHw : H ≤ Real.log w)
    (hcut : 10 * Real.log (Real.log w) * H ≤ Real.log w) :
    ((smoothNeighborArgs U y).card : ℝ) ≤ 2 * ((101 : ℝ)^3 * (U+1 : ℕ) / (Real.log w)^7) := by
  calc
    _ ≤ 2 * ((Nat.smoothNumbersUpTo (U+1) (y+1)).card : ℝ) := by
      exact_mod_cast smoothNeighbors_le_twice U y
    _ ≤ _ := mul_le_mul_of_nonneg_left (smoothCount_logSaving (U+1) y hw hB hH hy hHw hcut)
      (by norm_num)

/-- An explicit specialization with no auxiliary cutoff inequalities. This
threshold is chosen for a short estimate on log(log w), not for sharpness. -/
theorem smoothNeighbors_at_cutoff (U : ℕ) {w : ℝ} (hw : 1 < w) (hB : w ≤ ↑(U+1 : ℕ))
    (hL : 4000000 ≤ Real.log w) :
    ((smoothNeighborArgs U ⌊Real.exp (Real.log w / (10 * Real.log (Real.log w)))⌋₊).card : ℝ)
      ≤ 2 * ((101 : ℝ)^3 * (U+1 : ℕ) / (Real.log w)^7) := by
  let L := Real.log w
  let H := L / (10 * Real.log L)
  have hL0 : 0 < L := Real.log_pos hw
  have hlog : 1 ≤ Real.log L := (Real.le_log_iff_exp_le hL0).mpr
    (Real.exp_one_lt_three.le.trans (by dsimp [L]; linarith))
  have hden : 0 < 10 * Real.log L := by linarith
  have hs0 := Real.sqrt_pos.mpr hL0
  have hs2 := Real.sq_sqrt hL0.le
  have hs : 2000 ≤ Real.sqrt L := by
    have : 4000000 ≤ L := hL
    nlinarith
  have hlogScale : Real.log L ≤ 2 * Real.sqrt L := by
    have := Real.log_le_sub_one_of_pos hs0
    rw [Real.log_sqrt hL0.le] at this
    linarith
  have hH : 100 ≤ H := (le_div_iff₀ hden).mpr (by
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) hs0.le])
  have hpos : 0 < Real.exp H := Real.exp_pos _
  have hfloor : 1 ≤ ⌊Real.exp H⌋₊ := Nat.le_floor (by
    simpa using (Real.one_le_exp (show 0 ≤ H by linarith)))
  apply smoothNeighbors_logSaving U _ hw hB hH
  · calc
      Real.log (⌊Real.exp H⌋₊ : ℕ) ≤ Real.log (Real.exp H) :=
        Real.log_le_log (by exact_mod_cast Nat.zero_lt_of_lt hfloor) (Nat.floor_le hpos.le)
      _ = H := Real.log_exp H
  · change L / (10 * Real.log L) ≤ L
    apply (div_le_iff₀ hden).mpr
    nlinarith [mul_nonneg hL0.le (show 0 ≤ 10*Real.log L-1 by linarith)]
  · change (10 * Real.log L) * (L / (10 * Real.log L)) ≤ L
    rw [mul_div_cancel₀ L hden.ne']

#print axioms smoothEulerSum
#print axioms smoothCount_le_product
#print axioms primeWeight_le
#print axioms cutoffPower_le
#print axioms eulerProductAboveOne_le
#print axioms rankinEulerProduct_le
#print axioms smoothCount_logSaving
#print axioms smoothNeighbors_le_twice
#print axioms smoothNeighbors_logSaving
#print axioms smoothNeighbors_at_cutoff

end EvenPowerCover.Rankin
