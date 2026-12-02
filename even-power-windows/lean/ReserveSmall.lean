import CorollaryAverage
import CorollaryPowerImage

/-! For the additive problem the coefficient can vanish modulo a small prime.
Allowing this additional phase gives the same hit probability for every argument,
including multiples of that prime. -/

open Finset
open EvenPowerCover.PowerImage EvenPowerCover.PhaseAverage

namespace EvenPowerWindows.Reserve

noncomputable def allPhases (p d : ℕ) [Fact p.Prime] : Finset (ZMod p) :=
  insert 0 (phases p d)

theorem additiveTarget (p d m : ℕ) [Fact p.Prime] (hd : 0 < d) :
    -(m : ZMod p) ^ d ∈ allPhases p d := by
  by_cases hm : p ∣ m
  · simp [allPhases, (ZMod.natCast_eq_zero_iff m p).2 hm, zero_pow hd.ne']
  · exact mem_insert_of_mem (bothTargets p d hm).1

theorem allPhaseWeight (p d : ℕ) [Fact p.Prime] :
    1 - 1 / (Fintype.card ↥(allPhases p d) : ℚ) =
      ((p - 1 : ℕ) : ℚ) / (((p - 1 : ℕ) : ℚ) + Nat.gcd d (p - 1)) := by
  have h0 : (0 : ZMod p) ∉ phases p d := by
    intro h
    obtain ⟨u, hu⟩ := (mem_phases p d 0).1 h
    simp [u.ne_zero] at hu
  have hp := (Fact.out : Nat.Prime p).one_lt
  have hpm : 0 < p - 1 := by omega
  have hg : 0 < Nat.gcd d (p - 1) := Nat.gcd_pos_of_pos_right d hpm
  have hm' : (0 : ℚ) < (p - 1 : ℕ) := by exact_mod_cast hpm
  have hg' : (0 : ℚ) < Nat.gcd d (p - 1) := by exact_mod_cast hg
  rw [Fintype.card_coe, allPhases, card_insert_of_notMem h0, card_phases, Nat.cast_add,
    Nat.cast_div_charZero (Nat.gcd_dvd_right ..), Nat.cast_one]
  field_simp
  ring

/-- A vector of natural residues realizing the bound on the true set of uncovered
arguments. Its upper bound is independent of the prime divisors of each argument. -/
theorem chooseSmallResidues (S R : Finset ℕ) {d : ℕ} (hd : 0 < d)
    (prime : ∀ p ∈ S, Nat.Prime p) :
    ∃ old : ℕ → ℕ,
      ((R.filter (fun m => ∀ p ∈ S, ¬ p ∣ m ^ d + old p)).card : ℚ) ≤
        (R.card : ℚ) * ∏ p ∈ S,
          ((p - 1 : ℕ) : ℚ) / (((p - 1 : ℕ) : ℚ) + Nat.gcd d (p - 1)) := by
  classical
  let (p : S) : Fact (Nat.Prime (p : ℕ)) := ⟨prime p p.property⟩
  let Ω (p : S) := ↥(allPhases (p : ℕ) d)
  let (p : S) : Nonempty (Ω p) := ⟨⟨0, mem_insert_self ..⟩⟩
  let root (m : R) (p : S) : Option (Ω p) :=
    some ⟨-(m.val : ZMod p.val) ^ d, additiveTarget p d m hd⟩
  obtain ⟨a, ha⟩ := existsFewMissedLabels root
  let old (p : ℕ) := if h : p ∈ S then (a ⟨p, h⟩).val.val else 0
  refine ⟨old, ?_⟩
  have key (m : R) (p : S) :
      root m p = some (a p) ↔ (p : ℕ) ∣ m.val ^ d + old p := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow]
    simp only [old, dif_pos p.property, ZMod.natCast_zmod_val, root,
      Option.some.injEq]
    constructor
    · intro h
      have he := congrArg (fun z : Ω p => z.val) h
      change -(m.val : ZMod p.val) ^ d = (a p).val at he
      rw [← he]; simp
    · intro h
      apply Subtype.ext
      change -(m.val : ZMod p.val) ^ d = (a p).val
      linear_combination -h
  have hcard : (R.filter (fun m => ∀ p ∈ S, ¬ p ∣ m ^ d + old p)).card =
      (missedLabels root a).card := by
    apply Finset.card_bij (fun n hn => (⟨n, (mem_filter.mp hn).1⟩ : R))
    · intro n hn
      apply (mem_missedLabels root a _).2
      exact fun p h => (mem_filter.mp hn).2 p.val p.property ((key _ p).1 h)
    · intro n hn k hk he
      exact congrArg Subtype.val he
    · intro m hm
      have h := (mem_missedLabels root a m).1 hm
      exact ⟨m.val, mem_filter.mpr ⟨m.property, fun p hp hdvd =>
        h ⟨p,hp⟩ ((key m ⟨p,hp⟩).2 hdvd)⟩, rfl⟩
  rw [hcard]
  refine ha.trans_eq ?_
  simp only [root, missFraction]
  simp_rw [show ∀ p : S, 1 - 1 / (Fintype.card (Ω p) : ℚ) =
    (((p.val - 1 : ℕ) : ℚ) / (((p.val - 1 : ℕ) : ℚ) + Nat.gcd d (p.val - 1))) from
    fun p => allPhaseWeight p d]
  rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, prod_coe_sort_eq_attach,
    prod_attach S (fun p => ((p - 1 : ℕ) : ℚ) / (((p - 1 : ℕ) : ℚ) + Nat.gcd d (p - 1)))]

end EvenPowerWindows.Reserve
