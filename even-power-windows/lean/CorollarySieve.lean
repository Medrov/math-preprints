import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic

/-!
# Finite estimates for the Selberg denominator

Supporting lemmas for Sections 3 and 5 of *Long simultaneous runs of composite
values for even powers*. All logarithms are real natural logarithms.
-/

open scoped BigOperators
open Finset

namespace EvenPowerSieve

/-- The untruncated sum of squarefree Selberg weights, indexed by the
subsets of the available primes. -/
theorem subsetWeightSum {α : Type*} (P : Finset α) (h : α → ℝ) :
    (∑ t ∈ P.powerset, ∏ i ∈ t, h i) = ∏ i ∈ P, (1 + h i) := by
  classical
  simpa [add_comm] using (Finset.prod_add h (fun _ => (1 : ℝ)) P).symm

/-- Under the product weight on subsets, the inclusion probability of coordinate
`i` is `h i / (1 + h i)`. This first-moment identity needs no independence
hypothesis from probability theory. -/
theorem subsetWeightMoment {α : Type*} (P : Finset α) (h f : α → ℝ)
    (hh : ∀ i ∈ P, 0 ≤ h i) :
    (∑ t ∈ P.powerset, (∏ i ∈ t, h i) * ∑ i ∈ t, f i) =
      (∏ i ∈ P, (1 + h i)) * ∑ i ∈ P, (h i / (1 + h i)) * f i := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert a P ha ih =>
    have ha' : 0 ≤ h a := hh a (mem_insert_self _ _)
    have hden : 1 + h a ≠ 0 := by linarith
    have ihn := ih fun i hi => hh i (mem_insert_of_mem hi)
    rw [Finset.sum_powerset_insert ha, prod_insert ha, sum_insert ha]
    have hins : ∀ t ∈ P.powerset,
        (∏ i ∈ insert a t, h i) * (∑ i ∈ insert a t, f i) =
        (h a * f a) * (∏ i ∈ t, h i) + h a * ((∏ i ∈ t, h i) * ∑ i ∈ t, f i) := by
      intro t ht
      have hat : a ∉ t := fun hm => ha (mem_powerset.mp ht hm)
      rw [prod_insert hat, sum_insert hat]
      ring
    rw [sum_congr rfl hins, sum_add_distrib, ← mul_sum, ← mul_sum,
        subsetWeightSum, ihn]
    field_simp
    ring

/-- Markov truncation of the Selberg weights. If the expected additive cost is
at most half the budget, at least half the full Euler product is retained. -/
theorem subsetWeightTruncation {α : Type*} (P : Finset α) (h f : α → ℝ)
    {B : ℝ} (hB : 0 < B) (hh : ∀ i ∈ P, 0 ≤ h i) (hf : ∀ i ∈ P, 0 ≤ f i)
    (hmean : (∑ i ∈ P, h i / (1 + h i) * f i) ≤ B / 2) :
    (∏ i ∈ P, (1 + h i)) / 2 ≤
      ∑ t ∈ P.powerset with (∑ i ∈ t, f i) ≤ B, ∏ i ∈ t, h i := by
  classical
  let W := fun t : Finset α => ∏ i ∈ t, h i
  let F := fun t : Finset α => ∑ i ∈ t, f i
  have Wpos (t : Finset α) (ht : t ∈ P.powerset) : 0 ≤ W t :=
    prod_nonneg fun i hi => hh i (mem_powerset.mp ht hi)
  have Fpos (t : Finset α) (ht : t ∈ P.powerset) : 0 ≤ F t :=
    sum_nonneg fun i hi => hf i (mem_powerset.mp ht hi)
  have tail : B * (∑ t ∈ P.powerset with ¬ F t ≤ B, W t) ≤
      ∑ t ∈ P.powerset, W t * F t := by
    rw [sum_filter, mul_sum]
    apply sum_le_sum
    intro t ht
    split_ifs with hbad
    · simpa using mul_nonneg (Wpos t ht) (Fpos t ht)
    · rw [mul_comm B]
      exact mul_le_mul_of_nonneg_left (le_of_not_ge hbad) (Wpos t ht)
  have prodpos : 0 ≤ ∏ i ∈ P, (1 + h i) :=
    prod_nonneg fun i hi => by linarith [hh i hi]
  have moment := subsetWeightMoment P h f hh
  change (∑ t ∈ P.powerset, W t * F t) = _ at moment
  rw [moment] at tail
  have hh' := tail.trans (mul_le_mul_of_nonneg_left hmean prodpos)
  have total := sum_filter_add_sum_filter_not P.powerset (fun t => F t ≤ B) W
  change _ = ∑ t ∈ P.powerset, ∏ i ∈ t, h i at total
  rw [subsetWeightSum] at total
  change _ ≤ ∑ t ∈ P.powerset with F t ≤ B, W t
  have half : (∑ t ∈ P.powerset with ¬ F t ≤ B, W t) ≤ (∏ i ∈ P, (1 + h i))/2 := by
    apply (mul_le_mul_iff_of_pos_left hB).mp
    linarith
  linarith

/-- A finite elementary substitute for Mertens' logarithmic first-moment
bound. Legendre's formula for `n!` counts each multiple of a prime ≤ `n`;
taking the logarithm of the factorial supplies the full budget. -/
theorem primeLogSumLe (P : Finset ℕ) {n : ℕ} (hn : 1 ≤ n)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ n) :
    (∑ p ∈ P, Real.log p / p) ≤ 2 * Real.log n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have psub : P ⊆ n.factorial.factorization.support := by
    intro p hp
    obtain ⟨hprime, hle⟩ := hP p hp
    exact Nat.mem_primeFactors.mpr ⟨hprime, Nat.dvd_factorial hprime.pos hle, n.factorial_ne_zero⟩
  have weighted : (n : ℝ) * (∑ p ∈ P, Real.log p / p) ≤
      2 * ∑ p ∈ n.factorial.factorization.support, (n.factorial.factorization p : ℝ) * Real.log p := by
    rw [mul_sum]
    calc
      _ ≤ ∑ p ∈ P, 2 * ((n.factorial.factorization p : ℝ) * Real.log p) := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hprime, hle⟩ := hP p hp
        have hp' : 0 < (p : ℝ) := by exact_mod_cast hprime.pos
        have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hprime.one_le)
        have hquot : 1 ≤ n / p := (Nat.one_le_div_iff hprime.pos).mpr hle
        have hprod : n ≤ 2 * (n / p) * p := by
          have hrem := Nat.mod_lt n hprime.pos
          have hdiv := Nat.mod_add_div n p
          have hpq := Nat.mul_le_mul_right p hquot
          nlinarith
        have hleg : n / p ≤ n.factorial.factorization p := by
          rw [Nat.factorization_factorial hprime (show Nat.log p n < Nat.log p n + 2 by omega)]
          simpa using (Finset.single_le_sum (f := fun i => n / p ^ i) (fun _ _ => Nat.zero_le _)
            (show 1 ∈ Finset.Ico 1 (Nat.log p n + 2) by simp))
        have hnle : (n : ℝ) / p ≤ 2 * (n.factorial.factorization p : ℝ) := by
          apply (div_le_iff₀ hp').mpr
          exact_mod_cast hprod.trans (Nat.mul_le_mul_right p (Nat.mul_le_mul_left 2 hleg))
        have := mul_le_mul_of_nonneg_right hnle hlog
        linarith only [show (n : ℝ) * (Real.log p / p) = (n / (p : ℝ)) * Real.log p by ring, this]
      _ ≤ ∑ p ∈ n.factorial.factorization.support,
          2 * ((n.factorial.factorization p : ℝ) * Real.log p) :=
        sum_le_sum_of_subset_of_nonneg psub (fun p hp _ => by
          have hlog := Real.log_nonneg (show 1 ≤ (p : ℝ) by
            exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)
          positivity)
      _ = _ := (mul_sum ..).symm
  have hfac : Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log n := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast n.factorial_pos) (by exact_mod_cast n.factorial_le_pow)
  rw [Real.log_nat_eq_sum_factorization] at hfac
  change (∑ p ∈ n.factorial.factorization.support, (n.factorial.factorization p : ℝ) * Real.log p) ≤ _ at hfac
  apply (mul_le_mul_iff_of_pos_left hn').mp
  linarith

/-- The actual two-root denominator in Section 3, with an integer cutoff.
Its squarefree products of size at most `n ^ 10` already carry half the full
Euler product, uniformly in any excluded set of primes. With `n = ⌊Z⌋` this
cutoff is at most `Z ^ 10 = √D` for the paper's choice of parameters. -/
theorem twoRootSelbergTruncation (P : Finset ℕ) {n : ℕ} (hn : 2 ≤ n)
    (hP : ∀ p ∈ P, p.Prime ∧ 2 < p ∧ p ≤ n) :
    (∏ p ∈ P, (p : ℝ) / (p - 2)) / 2 ≤
      ∑ t ∈ P.powerset with (∏ p ∈ t, p) ≤ n ^ 10,
        ∏ p ∈ t, (2 : ℝ) / (p - 2) := by
  let h := fun p : ℕ => (2 : ℝ) / (p - 2)
  have hpgt {p} (hp : p ∈ P) : (2 : ℝ) < p := by exact_mod_cast (hP p hp).2.1
  have hh : ∀ p ∈ P, 0 ≤ h p := fun p hp => div_nonneg (by norm_num) (by linarith [hpgt hp])
  have hpos : ∀ p ∈ P, 0 < (p : ℝ) := fun _ hp => by linarith [hpgt hp]
  have hcost : ∀ p ∈ P, 0 ≤ Real.log p := fun _ hp =>
    Real.log_nonneg (by linarith [hpgt hp])
  have localSum (p : ℕ) (hp : p ∈ P) : 1 + h p = (p : ℝ) / (p - 2) := by
    dsimp [h]
    field_simp [show (p : ℝ) - 2 ≠ 0 by linarith [hpgt hp]]
    ring
  have localProb (p : ℕ) (hp : p ∈ P) : h p / (1 + h p) = 2 / (p : ℝ) := by
    rw [localSum p hp]
    dsimp [h]
    field_simp [show (p : ℝ) - 2 ≠ 0 by linarith [hpgt hp]]
  have hbudget : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have mean : (∑ p ∈ P, h p / (1 + h p) * Real.log p) ≤ (10 * Real.log n) / 2 := by
    have hsum := primeLogSumLe P (by omega : 1 ≤ n) fun p hp => ⟨(hP p hp).1, (hP p hp).2.2⟩
    have heq : (∑ p ∈ P, h p / (1 + h p) * Real.log p) = 2 * ∑ p ∈ P, Real.log p / p := by
      rw [mul_sum]
      apply sum_congr rfl
      intro p hp
      rw [localProb p hp]
      ring
    linarith [heq]
  have res := subsetWeightTruncation P h (fun p : ℕ => Real.log p)
    (B := 10 * Real.log n) (by positivity) hh hcost mean
  rw [prod_congr rfl localSum] at res
  have hfilt : (P.powerset.filter fun t : Finset ℕ => (∑ p ∈ t, Real.log p) ≤ 10 * Real.log n) =
      (P.powerset.filter fun t => (∏ p ∈ t, p) ≤ n ^ 10) := by
    ext t
    simp only [mem_filter]
    refine and_congr_right fun ht => ?_
    have hp {p} (hp : p ∈ t) := hpos p (mem_powerset.mp ht hp)
    have hprod : 0 < ∏ p ∈ t, (p : ℝ) := prod_pos fun _ hi => hp hi
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    rw [← Real.log_prod (fun p (hi : p ∈ t) => (hp hi).ne')]
    rw [show 10 * Real.log n = Real.log ((n : ℝ) ^ 10) by rw [Real.log_pow]; norm_num]
    rw [Real.log_le_log_iff hprod (pow_pos hnpos _)]
    rw [← Nat.cast_prod, ← Nat.cast_pow, Nat.cast_le]
  rw [hfilt] at res
  exact res

/-- The exact finite reduction of the small-prime coefficient to residue classes.
It is valid for arbitrary real weights, before inserting the analytic estimates
for the individual progressions `p ≡ 1 (mod e)`. -/
theorem gcdWeightedSumByDivisors {d : ℕ} (hd : d ≠ 0) (P : Finset ℕ) (w : ℕ → ℝ) :
    (∑ p ∈ P, (d.gcd (p - 1) : ℝ) * w p) =
      ∑ e ∈ d.divisors, (e.totient : ℝ) * ∑ p ∈ P with e ∣ p - 1, w p := by
  have hg (p : ℕ) : (d.gcd (p - 1) : ℝ) =
      ∑ e ∈ d.divisors, if e ∣ p - 1 then (e.totient : ℝ) else 0 := by
    rw [← sum_filter]
    have heq : d.divisors.filter (fun e => e ∣ p - 1) = (d.gcd (p - 1)).divisors := by
      ext e
      simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      have hne : d.gcd (p - 1) ≠ 0 := Nat.gcd_ne_zero_left hd
      tauto
    rw [heq]
    exact_mod_cast (Nat.sum_totient (d.gcd (p - 1))).symm
  simp_rw [hg, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [sum_filter, mul_sum]
  apply sum_congr rfl
  intro p _
  split_ifs <;> simp

/-- A one-sided Mertens bound for each fixed progression gives the exact
coefficient `d.divisors.card` after averaging the local kernel sizes. The
errors may depend on the divisor, but their weighted sum is independent of
the upper bound on the primes whenever the individual errors are. -/
theorem gcdWeightedSumLowerBound {d : ℕ} (hd : d ≠ 0) (P : Finset ℕ)
    (w err : ℕ → ℝ) (L : ℝ)
    (hAP : ∀ e ∈ d.divisors, L / e.totient - err e ≤ ∑ p ∈ P with e ∣ p - 1, w p) :
    (d.divisors.card : ℝ) * L - ∑ e ∈ d.divisors, e.totient * err e ≤
      ∑ p ∈ P, (d.gcd (p - 1) : ℝ) * w p := by
  rw [gcdWeightedSumByDivisors hd]
  calc
    _ = ∑ e ∈ d.divisors, (L - e.totient * err e) := by
      simp [sum_sub_distrib]
    _ ≤ _ := by
      apply sum_le_sum
      intro e he
      have ht : 0 < (e.totient : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_mem_divisors he)
      calc
        _ = (e.totient : ℝ) * (L / e.totient - err e) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (hAP e he) ht.le

end EvenPowerSieve
