import Mathlib

/-!
# The finite algebraic step for the irreducible binomials

For the odd part of the covering modulus we assume a single residue and
a covering divisor for each positive argument up to the supplied cutoff.
Adjoining the residue 2 modulo 4 preserves the divisors and gives an
Eisenstein binomial over the rationals. The sieving construction that
produces the finite cover and estimates its size is in the paper.

The integer coefficient argument adapts the project's
`tasks/oeis-a393798/Algebraic.lean`. The library inputs from the
mathlib contributors are `Nat.chineseRemainder`,
`Polynomial.IsEisensteinAt.irreducible`, and
`Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast`.
-/

namespace EvenPowerCover
open Polynomial

/-- Eisenstein at 2 over the integers, followed by Gauss's lemma. -/
theorem irreducibleBinomialOfModFour {d a : ℕ} (hd : 0 < d)
    (ha : a ≡ 2 [MOD 4]) :
    Irreducible (X ^ d + C (a : ℚ) : ℚ[X]) := by
  let f : ℤ[X] := X ^ d + C (a : ℤ)
  let P := Ideal.span ({(2 : ℤ)} : Set ℤ)
  have hres : a % 4 = 2 := ha
  have htwo : (2 : ℤ) ∣ (a : ℤ) := by
    exact_mod_cast (show 2 ∣ a by omega)
  have hfour : ¬ (2 : ℤ) ^ 2 ∣ (a : ℤ) := by
    norm_num
    exact_mod_cast (show ¬ 4 ∣ a by omega)
  have hdeg : f.natDegree = d := by
    change (X ^ d + C (a : ℤ)).natDegree = d
    rw [natDegree_add_C, natDegree_X_pow]
  have hconst : f.coeff 0 = (a : ℤ) := by simp [f, Ne.symm hd.ne']
  have hmon : f.Monic := by
    show f.leadingCoeff = 1
    rw [Polynomial.leadingCoeff, hdeg]
    simp [f, hd.ne']
  have hprime : P.IsPrime :=
    (Ideal.span_singleton_prime (by norm_num : (2 : ℤ) ≠ 0)).2
      (Nat.prime_iff_prime_int.mp Nat.prime_two)
  have heis : f.IsEisensteinAt P := by
    constructor
    · rw [hmon.leadingCoeff, Ideal.mem_span_singleton]
      norm_num
    · intro i hi
      rw [hdeg] at hi
      rw [Ideal.mem_span_singleton]
      by_cases hzero : i = 0
      · simpa [hzero, hconst] using htwo
      · simp [f, hzero, Nat.ne_of_lt hi]
    · rw [hconst, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact hfour
  have hirr : Irreducible f :=
    heis.irreducible hprime hmon.isPrimitive (hdeg ▸ hd)
  have hrat := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    hmon.isPrimitive).mp hirr
  simpa [f] using hrat

/-- Given odd modulus N, append the Eisenstein condition and choose the representative
in [4N,8N). Compositeness includes the argument zero. -/
theorem binomialOfFiniteCover {N r d U : ℕ} (hN : Odd N) (hd : 0 < d)
    (hcover : ∀ m, 1 ≤ m → m ≤ U →
      ∃ p : ℕ, 2 ≤ p ∧ p ∣ N ∧ p ∣ m ^ d + r) :
    ∃ a : ℕ, 4 * N ≤ a ∧ a < 2 * (4 * N) ∧
      a ≡ r [MOD N] ∧ a ≡ 2 [MOD 4] ∧
      Irreducible (X ^ d + C (a : ℚ) : ℚ[X]) ∧
      ∀ m ≤ U, 1 < m ^ d + a ∧ ¬ (m ^ d + a).Prime := by
  have hpos : 0 < N := by obtain ⟨k, hk⟩ := hN; omega
  have hco : Nat.Coprime 4 N := hN.coprime_two_left.pow_left 2
  let s := Nat.chineseRemainder hco 2 r
  have hs : (s : ℕ) < 4 * N :=
    Nat.chineseRemainder_lt_mul hco 2 r (by decide) hpos.ne'
  let a := 4 * N + (s : ℕ)
  have haN : a ≡ r [MOD N] := by
    simpa [a, Nat.ModEq, Nat.add_mod] using s.property.2
  have ha4 : a ≡ 2 [MOD 4] := by
    simpa [a, Nat.ModEq, Nat.add_mod] using s.property.1
  have hal : 4 * N ≤ a := by simp [a]
  have hau : a < 2 * (4 * N) := by dsimp [a]; omega
  refine ⟨a, hal, hau, haN, ha4, irreducibleBinomialOfModFour hd ha4, ?_⟩
  intro m hm
  refine ⟨by omega, ?_⟩
  by_cases hz : m = 0
  · subst m
    have hares : a % 4 = 2 := ha4
    simpa [Nat.zero_pow hd] using
      Nat.not_prime_of_dvd_of_lt (show 2 ∣ a by omega) (by decide) (by omega)
  · obtain ⟨p, hp, hpN, hpr⟩ := hcover m (by omega) hm
    have hpa : p ∣ m ^ d + a :=
      ((haN.add_left (m ^ d)).dvd_iff hpN).2 hpr
    exact Nat.not_prime_of_dvd_of_lt hpa hp (by have := Nat.le_of_dvd hpos hpN; omega)

#print axioms irreducibleBinomialOfModFour
#print axioms binomialOfFiniteCover

end EvenPowerCover
