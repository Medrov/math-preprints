import ReserveSmall
import ReserveMiddle
import ReserveSupply

open Finset EvenPowerCover.Middle
namespace EvenPowerWindows.Reserve

/-- Use the randomized small-prime residues at p ≤ y and the fixed residue −1
on y < p ≤ x/2. The isolated 1 accounts for the left endpoint of the interval. -/
theorem chooseCombinedResidues {x y U d : ℕ} (hd : 0 < d) (he : Even d)
    (hy : 2 ≤ y) (hyx : y ≤ x/2) :
    let S := y.primesLE.erase 2
    let R := survivors U y (x/2)
    ∃ old : ℕ → ℕ,
      (((Icc 1 U).filter fun m => ∀ p ∈ x.primesLE.erase 2,
          p ∉ reservoir x → ¬ p ∣ m^d + old p).card : ℝ) ≤
        1 + (R.card : ℝ) * ∏ p ∈ S,
          (((p-1 : ℕ) : ℝ) / (((p-1 : ℕ) : ℝ) + Nat.gcd d (p-1))) := by
  classical
  let S := y.primesLE.erase 2
  let R := survivors U y (x/2)
  obtain ⟨a,ha⟩ := chooseSmallResidues S R hd
    (fun p hp => Nat.prime_of_mem_primesLE (mem_erase.mp hp).2)
  let old (p : ℕ) := if p ∈ S then a p else p-1
  refine ⟨old, ?_⟩
  let kept := R.filter fun m => ∀ p ∈ S, ¬ p ∣ m^d + a p
  let actual := (Icc 1 U).filter fun m => ∀ p ∈ x.primesLE.erase 2,
    p ∉ reservoir x → ¬ p ∣ m^d + old p
  have subs : actual ⊆ insert 1 kept := by
    intro m hm
    obtain ⟨hmI,hm'⟩ := mem_filter.mp hm
    obtain ⟨hm1,hmU⟩ := mem_Icc.mp hmI
    by_cases hone : m=1
    · simp [hone]
    apply mem_insert_of_mem
    apply mem_filter.mpr
    have avoid (p : ℕ) (hprime : p.Prime) (hne : p ≠ 2) (hz : p ≤ x/2) :
        ¬ p ∣ m^d + old p := by
      apply hm' p (mem_erase.mpr ⟨hne,Nat.mem_primesLE.mpr ⟨by omega,hprime⟩⟩)
      intro hp
      have := (mem_filter.mp hp).2
      omega
    constructor
    · apply mem_filter.mpr
      refine ⟨mem_Icc.mpr ⟨by omega,hmU⟩, ?_⟩
      intro p hp hpy hpz hroot
      have hnot : p ∉ S := fun h => (not_lt_of_ge (Nat.mem_primesLE.mp (mem_erase.mp h).2).1) hpy
      have hdiv := (neighbor_divisor he hm1 hp hroot).1
      exact avoid p hp (by omega) hpz (by simpa [old,hnot] using hdiv)
    · intro p hp
      have pp := Nat.mem_primesLE.mp (mem_erase.mp hp).2
      simpa [old,hp] using avoid p pp.2 (mem_erase.mp hp).1 (pp.1.trans hyx)
  have hc := (card_le_card subs).trans (card_insert_le ..)
  have hr : (kept.card : ℝ) ≤ (R.card : ℝ) * ∏ p ∈ S,
      (((p-1 : ℕ) : ℝ) / (((p-1 : ℕ) : ℝ) + Nat.gcd d (p-1))) := by
    have hc := (Rat.cast_le (K := ℝ)).mpr ha
    push_cast at hc
    exact hc
  change (actual.card : ℝ) ≤ _
  have hc' : (actual.card : ℝ) ≤ kept.card + 1 := by exact_mod_cast hc
  linarith

end EvenPowerWindows.Reserve
