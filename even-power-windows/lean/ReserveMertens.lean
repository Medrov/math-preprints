import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Summing fixed-progression Mertens estimates over power windows

On the coordinate `t = log (log x)`, a fixed power window is an interval
of fixed length. A one-sided error bounded by a multiple of `exp (-t)`
has bounded total cost, independent of the upper endpoint.
-/

namespace EvenPowerWindows

/-- A step inequality with exponentially decaying error gives a global linear lower bound.
The proof works for real endpoints and requires only a lower bound for `F`. -/
theorem linearLower_of_step {F : ℝ → ℝ} {h c E T : ℝ} (hh : 0 < h)
    (hc : 0 ≤ c) (hE : 0 ≤ E) (hF : ∀ t, 0 ≤ F t)
    (hstep : ∀ t, T ≤ t → F t + c*h - E * Real.exp (-t) ≤ F (t+h)) :
    ∃ C : ℝ, ∀ t, T ≤ t → c*t - C ≤ F t := by
  let K := E / (1 - Real.exp (-h))
  have hden : 0 < 1 - Real.exp (-h) := by
    have := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hh)
    linarith
  have hK : 0 ≤ K := div_nonneg hE hden.le
  have hcancel : K * (1 - Real.exp (-h)) = E := by
    dsimp [K]
    exact div_mul_cancel₀ E hden.ne'
  let G := fun t => F t - c*t - K * Real.exp (-t)
  have hG : ∀ t, T ≤ t → G t ≤ G (t+h) := by
    intro t ht
    have hs := hstep t ht
    dsimp [G]
    rw [neg_add, Real.exp_add]
    linarith only [hs, show (K * (1 - Real.exp (-h))) * Real.exp (-t) =
      E * Real.exp (-t) by rw [hcancel]]
  have hiter (u : ℝ) (hu : T ≤ u) (n : ℕ) : G u ≤ G (u + n*h) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact ih.trans (hG _ (hu.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hh.le))))
  refine ⟨c*(T+h) + K*Real.exp (-T), ?_⟩
  intro t ht
  let n := ⌊(t-T)/h⌋₊
  have hlo : (n:ℝ) * h ≤ t-T :=
    (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr ht) hh.le))
  have hhi : t-T < ((n:ℝ)+1)*h :=
    (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one ((t-T)/h))
  let u := t - n*h
  have hu : T ≤ u := by dsimp [u]; linarith
  have hv : u ≤ T+h := by dsimp [u]; linarith
  have hi := hiter u hu n
  have heq : u + n*h = t := by dsimp [u]; ring
  rw [heq] at hi
  dsimp [G] at hi
  have huExp : Real.exp (-u) ≤ Real.exp (-T) := Real.exp_le_exp.mpr (by linarith)
  linarith only [hi, hF u, mul_le_mul_of_nonneg_left hv hc,
    mul_le_mul_of_nonneg_left huExp hK, mul_nonneg hK (Real.exp_pos (-t)).le]

/-- Transfer a uniform estimate on `(x^a,x^b]` to all initial intervals. -/
theorem mertensLower_of_powerWindow {F : ℝ → ℝ} {a b c E X₀ : ℝ}
    (ha : 0 < a) (hab : a < b) (hc : 0 ≤ c) (hE : 0 ≤ E)
    (hF : ∀ x, 0 ≤ F x)
    (hwindow : ∀ x, X₀ ≤ x → 1 < x →
      c * Real.log (b/a) - E / Real.log x ≤ F (x^b) - F (x^a)) :
    ∃ C Y : ℝ, 1 < Y ∧ ∀ y, Y ≤ y → c * Real.log (Real.log y) - C ≤ F y := by
  let h := Real.log (b/a)
  have hh : 0 < h := Real.log_pos ((one_lt_div ha).mpr hab)
  let T := Real.log (a * Real.log (max X₀ 2))
  have hmax : 1 < max X₀ 2 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hlog : 0 < a * Real.log (max X₀ 2) := mul_pos ha (Real.log_pos hmax)
  let G := fun t => F (Real.exp (Real.exp t))
  have hstep (t : ℝ) (ht : T ≤ t) :
      G t + c*h - (E*a)*Real.exp (-t) ≤ G (t+h) := by
    let x := Real.exp (Real.exp t / a)
    have hxlog : Real.log x = Real.exp t/a := Real.log_exp _
    have hx1 : 1 < x := Real.one_lt_exp_iff.mpr (div_pos (Real.exp_pos _) ha)
    have hbound : a * Real.log (max X₀ 2) ≤ Real.exp t :=
      (Real.log_le_iff_le_exp hlog).mp ht
    have hbound' : Real.log (max X₀ 2) ≤ Real.exp t/a :=
      (le_div_iff₀ ha).mpr (by linarith)
    have hx : X₀ ≤ x := (le_max_left _ _).trans ((Real.log_le_iff_le_exp (by linarith : 0 < max X₀ 2)).mp hbound')
    have hxa : x^a = Real.exp (Real.exp t) := by
      rw [Real.rpow_def_of_pos (zero_lt_one.trans hx1), hxlog, div_mul_cancel₀ _ ha.ne']
    have hxb : x^b = Real.exp (Real.exp (t+h)) := by
      rw [Real.rpow_def_of_pos (zero_lt_one.trans hx1), hxlog, Real.exp_add,
        Real.exp_log (div_pos (ha.trans hab) ha)]
      congr 1
      ring
    have hw := hwindow x hx hx1
    rw [hxa, hxb, hxlog] at hw
    dsimp [G,h]
    rw [Real.exp_neg]
    convert (show F (Real.exp (Real.exp t)) + c * Real.log (b / a) -
              E / (Real.exp t / a) ≤ F (Real.exp (Real.exp (t + h))) by linarith only [hw]) using 1
    simp [div_eq_mul_inv]
    ring
  obtain ⟨C,hC⟩ := linearLower_of_step hh hc (mul_nonneg hE ha.le) (fun t => hF _) hstep
  refine ⟨C, Real.exp (Real.exp T), Real.one_lt_exp_iff.mpr (Real.exp_pos _), ?_⟩
  intro y hy
  have hy1 : 1 < y := (Real.one_lt_exp_iff.mpr (Real.exp_pos _)).trans_le hy
  have hyT : T ≤ Real.log (Real.log y) :=
    (Real.le_log_iff_exp_le (Real.log_pos hy1)).mpr ((Real.le_log_iff_exp_le (zero_lt_one.trans hy1)).mpr hy)
  simpa [G, Real.exp_log (Real.log_pos hy1), Real.exp_log (zero_lt_one.trans hy1)] using hC _ hyT

#print axioms mertensLower_of_powerWindow

end EvenPowerWindows
