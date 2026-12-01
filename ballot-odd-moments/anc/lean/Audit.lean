import BallotOddMoments

/-! Print the statements and their transitive axiom dependencies. -/
#check BallotOdd.paper_theorem
#check BallotOdd.at_three
#print axioms BallotOdd.paper_theorem
#print axioms BallotOdd.at_three
#print axioms BallotOdd.single_step
#print axioms BallotOdd.tower
#print axioms BallotOdd.normalized_rat

-- The exponent at p = 3 is attained by this smallest cubic example.
example : BallotOdd.normalized 3 3 - BallotOdd.normalized 3 1 = 18 := by decide +kernel
example : ¬ (3:ℤ)^3 ∣ BallotOdd.normalized 3 3 - BallotOdd.normalized 3 1 := by decide +kernel
