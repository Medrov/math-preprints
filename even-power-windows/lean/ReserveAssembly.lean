import ReserveScale
import ReserveCombine
import CorollaryReduction

open Finset Filter Real EvenPowerCover.Middle
namespace EvenPowerWindows.Reserve

/-- Combine the middle and small estimates at a cofinal sequence of cutoffs with
enough primes in the upper dyadic interval. -/
theorem reserve_of_estimates {d : ℕ} (hd : 0 < d) (he : Even d)
    (A C : ℝ) (hA : 0 ≤ A)
    (hmid : ∀ᶠ x : ℕ in atTop, ∀ U : ℕ, x ≤ U →
      (U:ℝ) ≤ 2*x*(Real.log x)^(d.divisors.card+1) →
      ((survivors U (cutoff x) (x/2)).card:ℝ) ≤
      A*((U:ℝ)+1)*(Real.log (Real.log x))^4/(Real.log x)^2)
    (hsmall : ∀ᶠ y : ℕ in atTop,
      (∏ p ∈ y.primesLE.erase 2, ((p-1:ℕ):ℝ) /
        (((p-1:ℕ):ℝ) + Nat.gcd d (p-1))) ≤ C / (Real.log y)^d.divisors.card)
    (hend : ∀ᶠ x : ℕ in atTop, ∀ U y : ℕ,
      (U:ℝ)+1 ≤ 2*windowScale (d.divisors.card+1) (d+d.divisors.card+4) x →
      Real.log x / (20*Real.log (Real.log x)) ≤ Real.log y →
      1+(A*((U:ℝ)+1)*(Real.log (Real.log x))^4/(Real.log x)^2) *
        (C/(Real.log y)^d.divisors.card) < Real.log 2 / 16 * x / Real.log x) :
    ReserveOutnumbersSurvivors d := by
  classical
  let i := d.divisors.card+1
  let j := d+d.divisors.card+4
  let K := 2*(2:ℝ)^i*2^j
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨1/(2*K), by positivity, ?_⟩
  intro T
  obtain ⟨B,hB⟩ := eventually_atTop.mp hsmall
  have good := (hmid.and hend).and ((window_eventually d.divisors.card j).and
    ((cutoff_eventually B).and oddPrimorialLog_comparable))
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2*T)
  have hl := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 4
  obtain ⟨b,hb⟩ := eventually_atTop.mp ((good.and ht).and hl)
  obtain ⟨x,hx,h4,hpool⟩ := cofinal_reservoir b
  obtain ⟨⟨⟨⟨hm,hn⟩, hu, ⟨hyB,hy2,hyz,hyL⟩, hwlo,hwhi⟩,htx⟩,hL⟩ := hb x hx
  change 2*T ≤ (x:ℝ) at htx
  change 4 ≤ Real.log x at hL
  let U := ⌊windowScale i j x⌋₊
  let y := cutoff x
  obtain ⟨hxU,hfloor,hupper,hUplus,hsize⟩ := hu
  have hxn : 0 < (x:ℝ) := by exact_mod_cast (by omega : 0<x)
  have hL' : 0 < Real.log x := by linarith
  have hR := hm U hxU (hupper.trans (by
    have h0 := mul_nonneg hxn.le (pow_nonneg hL'.le i)
    change (x:ℝ) * (Real.log x)^i ≤ 2*x*(Real.log x)^i
    linarith))
  have hprod := hB y hyB
  obtain ⟨old,hold⟩ := chooseCombinedResidues (d:=d) (U:=U) hd he hy2 hyz
  have hh := hn U y hUplus hyL
  have hS0 : 0 ≤ ∏ p ∈ y.primesLE.erase 2, ((p-1:ℕ):ℝ) /
        (((p-1:ℕ):ℝ) + Nat.gcd d (p-1)) := Finset.prod_nonneg (fun p _ => by positivity)
  have hR0 : 0 ≤ A*((U:ℝ)+1)*(Real.log (Real.log x))^4/(Real.log x)^2 := by positivity
  have hmixed := mul_le_mul hR hprod hS0 hR0
  have hreservoir := (div_le_iff₀ hL').mpr hpool
  have strict := hold.trans_lt ((add_le_add_right hmixed 1).trans_lt (hh.trans_le hreservoir))
  have hscale := windowScale_le_of_comparable i j hxn hL hwlo hwhi
  refine ⟨x,U,old,show T ≤ oddPrimorialLog x by linarith,?_,hsize,by exact_mod_cast strict⟩
  change 1/(2*K)*windowScale i j (oddPrimorialLog x) ≤ (U:ℝ)
  change windowScale i j (oddPrimorialLog x) ≤ K*windowScale i j x at hscale
  calc
    _ ≤ 1/(2*K)*(K*windowScale i j x) := by gcongr
    _ = windowScale i j x / 2 := by field_simp
    _ ≤ _ := hfloor

end EvenPowerWindows.Reserve
