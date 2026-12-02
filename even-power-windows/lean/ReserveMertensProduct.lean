import ReserveMertensAP

/-!
# The small-prime survival product in every fixed degree

The divisor identity for the gcd converts the reciprocal-prime mass to one
Mertens estimate for each divisor of the degree. The squared error in the
local exponential bound has bounded sum.
-/

namespace EvenPowerWindows

open Finset Filter
open scoped BigOperators Classical

private theorem massAP_nat (e y : ℕ) :
    primeMassAP e 1 y =
      ∑ p ∈ y.primesLE, if e ∣ p - 1 then (1:ℝ)/p else 0 := by
  unfold primeMassAP
  rw [Nat.floor_natCast, ← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext p
  simp only [mem_filter, mem_Icc, Nat.zero_le, true_and, Nat.mem_primesLE]
  constructor
  · rintro ⟨hpy,hp,he⟩
    exact ⟨⟨hpy,hp⟩, (Nat.modEq_iff_dvd' hp.one_le).mp (show p ≡ 1 [MOD e] from he).symm⟩
  · rintro ⟨⟨hpy,hp⟩,he⟩
    exact ⟨hpy,hp,((Nat.modEq_iff_dvd' hp.one_le).mpr he).symm⟩

private theorem gcd_weight_split {d : ℕ} (hd : 0 < d) (y : ℕ) :
    (∑ p ∈ y.primesLE, (Nat.gcd d (p-1):ℝ) / p) =
      ∑ e ∈ d.divisors, (e.totient : ℝ) * primeMassAP e 1 y := by
  simp_rw [massAP_nat, Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  have hg : 0 < Nat.gcd d (p-1) := Nat.gcd_pos_of_pos_left _ hd
  have hset : d.divisors.filter (fun e => e ∣ p-1) = (d.gcd (p-1)).divisors := by
    ext e
    simp [Nat.mem_divisors, hd.ne', hg.ne', Nat.dvd_gcd_iff]
  have hgsum : (∑ e ∈ d.divisors with e ∣ p-1, (e.totient:ℝ)) = (d.gcd (p-1):ℝ) := by
    rw [hset]
    exact_mod_cast Nat.sum_totient (d.gcd (p-1))
  conv_lhs => rw [← hgsum, Finset.sum_div, sum_filter]
  apply sum_congr rfl
  intro e _
  by_cases he : e ∣ p-1 <;> simp [he, div_eq_mul_inv]

/-- Lower bound for the reciprocal prime mass weighted by `gcd(d,p-1)`,
with its exact leading coefficient, the number of divisors of `d`. -/
theorem mertensLower_gcd {d : ℕ} (hd : 0 < d) :
    ∃ K : ℝ, ∀ᶠ y : ℕ in atTop,
      (d.divisors.card : ℝ) * Real.log (Real.log y) - K ≤
        ∑ p ∈ y.primesLE, (Nat.gcd d (p-1):ℝ) / p := by
  have heach (e : ℕ) (he : e ∈ d.divisors) :
      ∃ K : ℝ, ∀ᶠ y : ℕ in atTop,
        Real.log (Real.log y) - K ≤ (e.totient:ℝ) * primeMassAP e 1 y := by
    have hepos := Nat.pos_of_mem_divisors he
    have hφ : 0 < (e.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hepos
    obtain ⟨C,Y,_,h⟩ := mertensLower_AP hepos (Nat.coprime_one_left e)
    refine ⟨(e.totient:ℝ)*C, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop ⌈Y⌉₊] with y hy
    have h' := mul_le_mul_of_nonneg_left (h (y:ℝ) ((Nat.le_ceil _).trans (by exact_mod_cast hy))) hφ.le
    rw [mul_sub, ← mul_assoc, mul_one_div_cancel hφ.ne', one_mul] at h'
    exact h'
  choose! C hC using heach
  refine ⟨∑ e ∈ d.divisors, C e, ?_⟩
  filter_upwards [(eventually_all_finset d.divisors).mpr hC] with y hy
  rw [gcd_weight_split hd, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
  exact sum_le_sum hy

private theorem survival_le_exp {p g d : ℝ} (hp : 0 < p) (hg : 1 ≤ g) (hgd : g ≤ d) :
    (p-1)/(p-1+g) ≤ Real.exp (d^2 / p^2 - g/p) := by
  have hden : p ≤ p-1+g := by linarith
  have hpos := hp.trans_le hden
  have hg0 : 0 ≤ g := by linarith
  have h1 : g/p ≤ d/p := div_le_div_of_nonneg_right hgd hp.le
  have h2 : (g-1)/(p-1+g) ≤ d/p :=
    div_le_div₀ (by linarith) (by linarith) hp hden
  have hm := mul_le_mul h1 h2 (div_nonneg (by linarith) hpos.le) (div_nonneg (hg0.trans hgd) hp.le)
  have hid : (p-1)/(p-1+g) = 1 - g/p + (g/p)*((g-1)/(p-1+g)) := by
    field_simp
    ring
  rw [hid]
  calc
    _ ≤ (d^2 / p^2 - g/p) + 1 := by
      rw [← div_pow]
      nlinarith only [hm]
    _ ≤ _ := Real.add_one_le_exp _

/-- Small-prime miss product on all odd primes through `y`, valid eventually for
every fixed positive degree. The product uses the full power image, including zero. -/
theorem oddPrimeSurvivalProduct {d : ℕ} (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y : ℕ in atTop,
      (∏ p ∈ y.primesLE.erase 2, ((p-1 : ℕ):ℝ) /
        (((p-1 : ℕ):ℝ) + Nat.gcd d (p-1))) ≤ C / (Real.log y)^d.divisors.card := by
  obtain ⟨K,hK⟩ := mertensLower_gcd hd
  let D : ℝ := d
  let factor := fun p : ℕ => ((p-1:ℕ):ℝ) / (((p-1:ℕ):ℝ) + Nat.gcd d (p-1))
  refine ⟨2 * Real.exp (2*D^2+K), by positivity, ?_⟩
  filter_upwards [hK, eventually_ge_atTop 2] with y hy hy2
  have hm : 2 ∈ y.primesLE := Nat.mem_primesLE.mpr ⟨hy2,Nat.prime_two⟩
  have hprod : (∏ p ∈ y.primesLE, factor p) ≤
      Real.exp (∑ p ∈ y.primesLE, (D^2 / (p:ℝ)^2 - Nat.gcd d (p-1)/(p:ℝ))) := by
    rw [Real.exp_sum]
    apply Finset.prod_le_prod
    · intro p _; dsimp [factor]; positivity
    · intro p h
      have hp := (Nat.mem_primesLE.mp h).2
      have hg : 1 ≤ d.gcd (p-1) := Nat.gcd_pos_of_pos_left _ hd
      have hgd : d.gcd (p-1) ≤ d := Nat.gcd_le_left _ hd
      dsimp [factor]
      rw [Nat.cast_sub hp.one_le, Nat.cast_one]
      exact survival_le_exp (by exact_mod_cast hp.pos) (by exact_mod_cast hg) (by dsimp [D]; exact_mod_cast hgd)
  have hs : (∑ p ∈ y.primesLE, (1:ℝ)/(p:ℝ)^2) ≤ 2 := by
    apply le_trans _ (ErdosStraus.PrimeEstimates.sum_reciprocal_sq_le_two y)
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp; exact mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.pos, (Nat.mem_primesLE.mp hp).1⟩
    · intro p _ _; positivity
  have hs' : (∑ p ∈ y.primesLE, D^2/(p:ℝ)^2) ≤ 2*D^2 := by
    simpa [div_eq_mul_inv, sum_mul, mul_comm (D^2)] using mul_le_mul_of_nonneg_left hs (sq_nonneg D)
  rw [sum_sub_distrib] at hprod
  have hfinal := hprod.trans (Real.exp_le_exp.mpr (show
    (∑ p ∈ y.primesLE, D^2/(p:ℝ)^2) - (∑ p ∈ y.primesLE, (Nat.gcd d (p-1):ℝ)/p)
      ≤ 2*D^2 + K - (d.divisors.card:ℝ)*Real.log (Real.log y) by linarith))
  have hlog : 0 < Real.log y := Real.log_pos (by exact_mod_cast (show 1 < y by omega))
  rw [Real.exp_sub, ← Real.log_pow, Real.exp_log (pow_pos hlog _)] at hfinal
  have htwo : factor 2 = 1/2 := by simp [factor]; norm_num
  have hrel := mul_prod_erase y.primesLE factor hm
  rw [htwo] at hrel
  change (∏ p ∈ y.primesLE.erase 2, factor p) ≤ _
  linarith only [hrel, hfinal, show 2 * Real.exp (2*D^2+K) / (Real.log y)^d.divisors.card =
    2*(Real.exp (2*D^2+K)/(Real.log y)^d.divisors.card) by ring]

#print axioms mertensLower_gcd
#print axioms oddPrimeSurvivalProduct

end EvenPowerWindows
