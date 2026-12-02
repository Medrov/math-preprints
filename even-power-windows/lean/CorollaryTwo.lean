import ReserveAssembly
import ReserveMiddleFinal
import ReserveEndBound
import ReserveMertensProduct

/-! The strict reserve inequality and the full iterated-logarithm assertion of
Corollary 2, for every fixed even degree at least two. -/

namespace EvenPowerWindows
open Filter Reserve

theorem reserveOutnumbersSurvivors {d : ℕ} (hd : 2 ≤ d) (he : Even d) :
    ReserveOutnumbersSurvivors d := by
  have hpos : 0 < d := by omega
  obtain ⟨A,hA,hm⟩ := EvenPowerCover.Middle.eventually_middle_bound (d.divisors.card+1)
  obtain ⟨C,hC,hsmall⟩ := oddPrimeSurvivalProduct hpos
  apply reserve_of_estimates hpos he A C hA.le _ hsmall
    (endBound_eventually d d.divisors.card hpos A C hA.le hC.le)
  filter_upwards [hm] with x hx
  intro U hU hmax
  simpa only [cutoff, Nat.cast_add, Nat.cast_one] using hx U hU hmax

theorem corollaryTwo {d : ℕ} (hd : 2 ≤ d) (he : Even d) : CorollaryTwoAt d :=
  corollaryTwo_of_reserve (by omega) (reserveOutnumbersSurvivors hd he)

#print axioms reserveOutnumbersSurvivors
#print axioms corollaryTwo
end EvenPowerWindows
