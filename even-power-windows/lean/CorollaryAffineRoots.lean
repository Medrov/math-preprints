import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Algebra.Field.ZMod
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.LinearCombination

/-!
# Exact residue counts for the two-form upper-bound sieve

For integer coefficients, count the residue classes x modulo r satisfying
(a*x+b)*(c*x+d) = 0. The Chinese remainder theorem multiplies the local
counts for squarefree r, including r=1. At primes not dividing a*c*(a*d-b*c)
the two linear factors vanish at distinct residues.

Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Run `lake env lean -DwarningAsError=true /path/to/CorollaryAffineRoots.lean`.
-/

namespace EvenPowerCover.AffineRoots

/-- The two roots at a good prime are the roots of the two separate factors. -/
theorem primeRoots {p : ℕ} [Fact p.Prime] (a b c d x : ZMod p) (ha : a ≠ 0) (hc : c ≠ 0) :
    (a*x+b)*(c*x+d) = 0 ↔ x = -b/a ∨ x = -d/c := by
  have lin (u v : ZMod p) (hu : u ≠ 0) : u*x+v = 0 ↔ x = -v/u := by
    rw [eq_div_iff hu]
    constructor <;> intro h <;> linear_combination h
  rw [mul_eq_zero, lin a b ha, lin c d hc]

theorem primeRootCount {p : ℕ} [Fact p.Prime] (a b c d : ZMod p)
    (ha : a ≠ 0) (hc : c ≠ 0) (hdet : a*d-b*c ≠ 0) :
    Nat.card {x : ZMod p // (a*x+b)*(c*x+d) = 0} = 2 := by
  classical
  have hne : -b/a ≠ -d/c := by
    intro h
    have e := (div_eq_div_iff ha hc).mp h
    apply hdet
    linear_combination e
  let S : Finset (ZMod p) := {-b/a, -d/c}
  have he (x : ZMod p) : (a*x+b)*(c*x+d) = 0 ↔ x ∈ S := by
    simpa [S] using primeRoots a b c d x ha hc
  calc
    _ = Nat.card ↥S := Nat.card_congr (Equiv.subtypeEquivRight he)
    _ = S.card := Nat.card_eq_fintype_card.trans (Fintype.card_coe S)
    _ = 2 := Finset.card_pair hne

/-- Membership of a reduced integer in the root set is precisely divisibility
of the original integer product, for all moduli. -/
theorem intProduct_dvd_iff_root (r : ℕ) (a b c d n : ℤ) :
    (r : ℤ) ∣ (a*n+b)*(c*n+d) ↔
      ((a : ZMod r) * n + b) * ((c : ZMod r) * n + d) = 0 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rfl

/-- Count residue classes themselves, rather than representatives in a chosen interval. -/
noncomputable def rootCount (r : ℕ) (a b c d : ℤ) : ℕ :=
  Nat.card {x : ZMod r // (a*x+b)*(c*x+d) = 0}

/-- CRT multiplicativity of the root count, without any good-prime assumption. -/
theorem squarefreeRootCount_eq_prod {r : ℕ} (hr : Squarefree r) (a b c d : ℤ) :
    rootCount r a b c d = ∏ p ∈ r.primeFactors, rootCount p a b c d := by
  classical
  let P := r.primeFactors
  have hprod : (∏ p : P, (p : ℕ)) = r := by
    exact (Finset.prod_coe_sort P id).trans (Nat.prod_primeFactors_of_squarefree hr)
  have hcop : Pairwise (fun i j : P ↦ Nat.Coprime (i : ℕ) (j : ℕ)) := by
    intro i j hij
    exact (Nat.coprime_primes (Nat.mem_primeFactors.mp i.property).1
      (Nat.mem_primeFactors.mp j.property).1).mpr (fun h ↦ hij (Subtype.ext h))
  let e : ZMod r ≃+* (∀ p : P, ZMod (p : ℕ)) :=
    (ZMod.ringEquivCongr hprod.symm).trans (ZMod.prodEquivPi (fun p : P ↦ (p : ℕ)) hcop)
  let Roots (n : ℕ) := {x : ZMod n // (a*x+b)*(c*x+d) = 0}
  have combine (x : ZMod r) :
      (a*x+b)*(c*x+d) = 0 ↔ ∀ p : P, (a*e x p+b)*(c*e x p+d) = 0 := by
    rw [← e.injective.eq_iff]
    simp only [map_zero, map_add, map_mul, map_intCast]
    exact funext_iff
  let rootEquiv : Roots r ≃ (∀ p : P, Roots p) :=
    (e.toEquiv.subtypeEquiv combine).trans Equiv.subtypePiEquivPi
  calc
    rootCount r a b c d = Nat.card (∀ p : P, Roots p) := Nat.card_congr rootEquiv
    _ = ∏ p : P, rootCount p a b c d := Nat.card_pi
    _ = _ := Finset.prod_coe_sort P (fun n ↦ rootCount n a b c d)

/-- Each prime divisor of the squarefree modulus is good if it does not divide
either leading coefficient or the determinant. The empty product gives one class. -/
theorem squarefreeRootCount {r : ℕ} (hr : Squarefree r) (a b c d : ℤ)
    (hgood : ∀ p ∈ r.primeFactors, ¬ (p : ℤ) ∣ a*c*(a*d-b*c)) :
    rootCount r a b c d = 2 ^ r.primeFactors.card := by
  classical
  rw [squarefreeRootCount_eq_prod hr]
  calc
    _ = ∏ _p ∈ r.primeFactors, (2 : ℕ) := by
      apply Finset.prod_congr rfl
      intro p hp
      let : Fact p.Prime := ⟨(Nat.mem_primeFactors.mp hp).1⟩
      have hn := mt (ZMod.intCast_zmod_eq_zero_iff_dvd (a*c*(a*d-b*c)) p).mp (hgood p hp)
      push_cast at hn
      apply primeRootCount <;> intro h <;> simp [h] at hn
    _ = _ := by simp

#print axioms primeRoots
#print axioms primeRootCount
#print axioms intProduct_dvd_iff_root
#print axioms squarefreeRootCount_eq_prod
#print axioms squarefreeRootCount

end EvenPowerCover.AffineRoots
