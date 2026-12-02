import Mathlib

/-!+# The negative power residues at a prime

The phase set for the small-prime covering is a finite set of actual
residues in `ZMod p`. Mathlib's `IsCyclic.card_powMonoidHom_range` supplies
the power-image cardinality of a finite cyclic group. The two phase targets
are verified against the additive and multiplicative polynomials separately.
-/

namespace EvenPowerCover.PowerImage

variable (p d : ℕ) [Fact p.Prime]

private abbrev powerGroup := (powMonoidHom d : (ZMod p)ˣ →* (ZMod p)ˣ).range

private def negativeResidue : powerGroup p d ↪ ZMod p where
  toFun u := -((u : (ZMod p)ˣ) : ZMod p)
  inj' := by
    intro x y h
    exact Subtype.ext (Units.ext (neg_injective h))

/-- The allowed residues, with each distinct negative power counted once. -/
noncomputable def phases : Finset (ZMod p) := by
  classical
  exact Finset.univ.map (negativeResidue p d)

theorem mem_phases (q : ZMod p) :
    q ∈ phases p d ↔ ∃ u : (ZMod p)ˣ, q = -(u : ZMod p) ^ d := by
  classical
  rw [phases, Finset.mem_map]
  constructor
  · rintro ⟨v, _, hv⟩
    obtain ⟨u, hu⟩ := v.property
    refine ⟨u, hv.symm.trans ?_⟩
    change -((v : (ZMod p)ˣ) : ZMod p) = _
    rw [← hu]
    simp
  · rintro ⟨u, rfl⟩
    refine ⟨⟨u ^ d, u, rfl⟩, Finset.mem_univ _, ?_⟩
    change -((u ^ d : (ZMod p)ˣ) : ZMod p) = -((u : ZMod p) ^ d)
    simp

theorem card_phases : (phases p d).card = (p - 1) / Nat.gcd d (p - 1) := by
  classical
  rw [phases, Finset.card_map, Finset.card_univ, ← Nat.card_eq_fintype_card]
  change Nat.card (powMonoidHom d : (ZMod p)ˣ →* (ZMod p)ˣ).range = _
  rw [IsCyclic.card_powMonoidHom_range, Nat.card_eq_fintype_card, ZMod.card_units,
    Nat.gcd_comm]

/-- This subtype supplies a nonempty coordinate for the finite-product average. -/
instance : Nonempty ↥(phases p d) :=
  ⟨⟨-1, (mem_phases p d _).2 ⟨1, by simp⟩⟩⟩

theorem phaseTypeHitWeight : 1 / (Fintype.card ↥(phases p d) : ℚ) =
    (Nat.gcd d (p - 1) : ℚ) / ((p - 1 : ℕ) : ℚ) := by
  rw [Fintype.card_coe, card_phases, Nat.cast_div_charZero (Nat.gcd_dvd_right ..)]
  simp

/-- Both targets belong to the phase set whenever the argument is a unit. -/
theorem bothTargets {m : ℕ} (hm : ¬ p ∣ m) :
    -(m : ZMod p) ^ d ∈ phases p d ∧ -((m : ZMod p)⁻¹) ^ d ∈ phases p d := by
  let u := ZMod.unitOfCoprime m (((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hm).symm)
  have hu : (u : ZMod p) = m := ZMod.coe_unitOfCoprime _ _
  constructor
  · exact (mem_phases p d _).2 ⟨u, by rw [hu]⟩
  · exact (mem_phases p d _).2 ⟨u⁻¹, by simp [hu]⟩

/-- Uniform weight of one specified allowed residue. -/
theorem oneTargetFraction {q : ZMod p} (hq : q ∈ phases p d) :
    (((phases p d).filter (· = q)).card : ℚ) / (phases p d).card =
      (Nat.gcd d (p - 1) : ℚ) / ((p - 1 : ℕ) : ℚ) := by
  have heq : (phases p d).filter (· = q) = {q} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨And.right, fun h => ⟨h ▸ hq, h⟩⟩
  simpa [heq] using phaseTypeHitWeight p d

/-- The two local divisibility events each have probability gcd(d,p-1)/(p-1).
They need not be independent or distinct. -/
theorem bothHitFractions {m : ℕ} (hm : ¬ p ∣ m) :
    (((phases p d).filter (fun q => q + (m : ZMod p) ^ d = 0)).card : ℚ) /
        (phases p d).card = (Nat.gcd d (p - 1) : ℚ) / ((p - 1 : ℕ) : ℚ) ∧
    (((phases p d).filter (fun q => q * (m : ZMod p) ^ d + 1 = 0)).card : ℚ) /
        (phases p d).card = (Nat.gcd d (p - 1) : ℚ) / ((p - 1 : ℕ) : ℚ) := by
  obtain ⟨ha, hb⟩ := bothTargets p d hm
  have hunit : (m : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff m p).mp hm
  have hmul (q : ZMod p) : q * (m : ZMod p) ^ d + 1 = 0 ↔ q = -((m : ZMod p)⁻¹) ^ d := by
    rw [add_eq_zero_iff_eq_neg, ← eq_div_iff (pow_ne_zero d hunit)]
    simp [div_eq_mul_inv]
  constructor
  · simpa only [add_eq_zero_iff_eq_neg] using oneTargetFraction p d ha
  · simpa only [hmul] using oneTargetFraction p d hb

/-- At a prime divisor of m and positive exponent, no allowed phase hits either form. -/
theorem noHitAtDivisor {m : ℕ} (hm : p ∣ m) (hd : 0 < d)
    {q : ZMod p} (hq : q ∈ phases p d) :
    q + (m : ZMod p) ^ d ≠ 0 ∧ q * (m : ZMod p) ^ d + 1 ≠ 0 := by
  obtain ⟨u, rfl⟩ := (mem_phases p d q).mp hq
  simp [(ZMod.natCast_eq_zero_iff m p).2 hm, zero_pow hd.ne', u.ne_zero]

#print axioms card_phases
#print axioms bothTargets
#print axioms bothHitFractions
#print axioms noHitAtDivisor

end EvenPowerCover.PowerImage
