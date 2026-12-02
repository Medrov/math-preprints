import Mathlib

/-!
# Averaging the small-prime phases over a finite product

A coordinate is an allowed residue at one prime. A label has either one
target in that coordinate or no target. In the application the latter case
means that the prime divides the argument. Different labels may have the
same targets. The averaging counts all assignments in the finite Cartesian
product and uses no independence assumption between labels.

Library inputs from mathlib include the cardinality of a dependent finite
product, interchange of finite sums, and the finite pigeonhole principle.
-/

namespace EvenPowerCover
namespace PhaseAverage

/-- The local failure fraction. An absent target imposes no restriction. -/
def missFraction {α : Type*} [Fintype α] : Option α → ℚ
  | none => 1
  | some _ => 1 - 1 / (Fintype.card α : ℚ)

private noncomputable def missingValues {α : Type*} [Fintype α]
    (root : Option α) : Finset α := by
  classical
  exact match root with
    | none => Finset.univ
    | some x => Finset.univ.erase x

private theorem missingValues_fraction {α : Type*} [Fintype α] [Nonempty α]
    (root : Option α) :
    ((missingValues root).card : ℚ) / Fintype.card α = missFraction root := by
  classical
  have hpos : 0 < Fintype.card α := Fintype.card_pos
  have hn : (Fintype.card α : ℚ) ≠ 0 := by positivity
  cases root with
  | none => simp [missingValues, missFraction, hn]
  | some x =>
    simp [missingValues, missFraction, Nat.cast_sub hpos, sub_div, hn]

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
  [∀ i, Fintype (Ω i)]

/-- All phase assignments which miss a specified label. -/
noncomputable def missedPhases (root : (i : ι) → Option (Ω i)) :
    Finset ((i : ι) → Ω i) :=
  Fintype.piFinset (fun i => missingValues (root i))

theorem mem_missedPhases (root : (i : ι) → Option (Ω i)) (a : (i : ι) → Ω i) :
    a ∈ missedPhases root ↔ ∀ i, root i ≠ some (a i) := by
  classical
  rw [missedPhases, Fintype.mem_piFinset]
  apply forall_congr'
  intro i
  cases h : root i with
  | none => simp [missingValues]
  | some x => simp [missingValues, ne_comm]

/-- The exact proportion of assignments which miss one label. -/
theorem oneLabelFraction [∀ i, Nonempty (Ω i)] (root : (i : ι) → Option (Ω i)) :
    ((missedPhases root).card : ℚ) / Fintype.card ((i : ι) → Ω i) =
      ∏ i, missFraction (root i) := by
  classical
  rw [missedPhases, Fintype.card_piFinset, Fintype.card_pi, Nat.cast_prod,
    Nat.cast_prod, ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl (fun i _ => missingValues_fraction (root i))

variable [Fintype L]

/-- The labels that a single simultaneous choice leaves uncovered. -/
noncomputable def missedLabels (roots : L → (i : ι) → Option (Ω i))
    (a : (i : ι) → Ω i) : Finset L := by
  classical
  exact Finset.univ.filter fun m => a ∈ missedPhases (roots m)

theorem mem_missedLabels (roots : L → (i : ι) → Option (Ω i))
    (a : (i : ι) → Ω i) (m : L) :
    m ∈ missedLabels roots a ↔ ∀ i, roots m i ≠ some (a i) := by
  classical
  simp [missedLabels, mem_missedPhases]

/-- Double counting the missed pairs (assignment, label) gives the exact mean. -/
theorem meanMissedLabels [∀ i, Nonempty (Ω i)] (roots : L → (i : ι) → Option (Ω i)) :
    (∑ a, ((missedLabels roots a).card : ℚ)) / Fintype.card ((i : ι) → Ω i) =
      ∑ m, ∏ i, missFraction (roots m i) := by
  classical
  have hdouble : (∑ a, ((missedLabels roots a).card : ℚ)) =
      ∑ m, ((missedPhases (roots m)).card : ℚ) := by
    calc
      _ = ∑ a, ∑ m, if a ∈ missedPhases (roots m) then (1 : ℚ) else 0 := by
        simp [missedLabels]
      _ = ∑ m, ∑ a, if a ∈ missedPhases (roots m) then (1 : ℚ) else 0 :=
        Finset.sum_comm
      _ = _ := by simp
  rw [hdouble, Finset.sum_div]
  exact Finset.sum_congr rfl (fun m _ => oneLabelFraction (roots m))

/-- One choice leaves at most the sum of the individual miss probabilities. -/
theorem existsFewMissedLabels [∀ i, Nonempty (Ω i)]
    (roots : L → (i : ι) → Option (Ω i)) :
    ∃ a : (i : ι) → Ω i, ((missedLabels roots a).card : ℚ) ≤
      ∑ m, ∏ i, missFraction (roots m i) := by
  classical
  let K : ℚ := ∑ m, ∏ i, missFraction (roots m i)
  have hn : (Fintype.card ((i : ι) → Ω i) : ℚ) ≠ 0 := by positivity
  have heq := (div_eq_iff hn).mp (meanMissedLabels roots)
  have hle : (∑ a, ((missedLabels roots a).card : ℚ)) ≤ ∑ _a : (i : ι) → Ω i, K := by
    simpa [K, mul_comm] using heq.le
  obtain ⟨a, _, ha⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hle
  exact ⟨a, ha⟩

/-- When the coordinate prime divides the argument there is no local root.
At every other coordinate the caller supplies the root in the allowed phase type. -/
def rootsAwayFromDivisors (primeAt : ι → ℕ) (argument : L → ℕ)
    (target : (m : L) → (i : ι) → ¬ primeAt i ∣ argument m → Ω i)
    (m : L) (i : ι) : Option (Ω i) :=
  if h : primeAt i ∣ argument m then none else some (target m i h)

omit [DecidableEq ι] [Fintype L] in
theorem divisorMissProduct (primeAt : ι → ℕ) (argument : L → ℕ)
    (target : (m : L) → (i : ι) → ¬ primeAt i ∣ argument m → Ω i) (m : L) :
    (∏ i, missFraction (rootsAwayFromDivisors primeAt argument target m i)) =
      ∏ i ∈ Finset.univ.filter (fun i => ¬ primeAt i ∣ argument m),
        (1 - 1 / (Fintype.card (Ω i) : ℚ)) := by
  classical
  rw [Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : primeAt i ∣ argument m <;> simp [rootsAwayFromDivisors, h, missFraction]

/-- The covering bound with the exact product over the primes not dividing the argument. -/
theorem existsFewMissedAwayFromDivisors [∀ i, Nonempty (Ω i)]
    (primeAt : ι → ℕ) (argument : L → ℕ)
    (target : (m : L) → (i : ι) → ¬ primeAt i ∣ argument m → Ω i) :
    ∃ a : (i : ι) → Ω i,
      ((missedLabels (rootsAwayFromDivisors primeAt argument target) a).card : ℚ) ≤
        ∑ m, ∏ i ∈ Finset.univ.filter (fun i => ¬ primeAt i ∣ argument m),
          (1 - 1 / (Fintype.card (Ω i) : ℚ)) := by
  simpa only [divisorMissProduct] using
    (existsFewMissedLabels (rootsAwayFromDivisors primeAt argument target))

#print axioms oneLabelFraction
#print axioms meanMissedLabels
#print axioms existsFewMissedLabels
#print axioms existsFewMissedAwayFromDivisors

end PhaseAverage
end EvenPowerCover
