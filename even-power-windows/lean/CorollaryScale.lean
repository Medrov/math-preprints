import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! The change of variables from a covering-prime cutoff to a polynomial coefficient
in Corollary 2 of *Long simultaneous runs of composite values for even powers*. -/

namespace EvenPowerWindows

/-- In Corollary 2, the indices are \(i=\tau(d)+1\) and \(j=d+\tau(d)+4\). -/
noncomputable def windowScale (i j : ℕ) (w : ℝ) : ℝ :=
  w * (Real.log w) ^ i / (Real.log (Real.log w)) ^ j

/-- Explicit loss in replacing the cutoff \(w\) by any number between \(w/2\) and \(2w\). -/
theorem windowScale_le_of_comparable (i j : ℕ) {w v : ℝ}
    (hw : 0 < w) (hL : 4 ≤ Real.log w) (hlo : w / 2 ≤ v) (hhi : v ≤ 2 * w) :
    windowScale i j v ≤ (2 * (2 : ℝ) ^ i * 2 ^ j) * windowScale i j w := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2' : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hLpos : 0 < Real.log w := by linarith
  have hv : 0 < v := lt_of_lt_of_le (by positivity : 0 < w / 2) hlo
  have hV : Real.log 2 + Real.log 2 ≤ Real.log (Real.log w) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    exact Real.log_le_log (by norm_num) (by norm_num; exact hL)
  have hlow : Real.log w / 2 ≤ Real.log v := by
    have h := Real.log_le_log (by positivity : 0 < w / 2) hlo
    rw [Real.log_div hw.ne' (by norm_num)] at h
    linarith
  have hhigh : Real.log v ≤ 2 * Real.log w := by
    have h := Real.log_le_log hv hhi
    rw [Real.log_mul (by norm_num) hw.ne'] at h
    linarith
  have hden : Real.log (Real.log w) / 2 ≤ Real.log (Real.log v) := by
    have h := Real.log_le_log (by positivity : 0 < Real.log w / 2) hlow
    rw [Real.log_div hLpos.ne' (by norm_num)] at h
    linarith
  have hVpos : 0 < Real.log (Real.log w) := by linarith
  have hvL : 0 ≤ Real.log v := by linarith
  calc
    windowScale i j v ≤ (2 * w) * (2 * Real.log w) ^ i / (Real.log (Real.log w) / 2) ^ j := by
      refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
      · exact mul_le_mul hhi (pow_le_pow_left₀ hvL hhigh i) (pow_nonneg hvL i) (by positivity)
      · exact pow_le_pow_left₀ (by positivity) hden j
    _ = (2 * (2 : ℝ) ^ i * 2 ^ j) * windowScale i j w := by
      unfold windowScale
      rw [mul_pow, div_pow, div_div_eq_mul_div]
      ring

#print axioms windowScale_le_of_comparable

end EvenPowerWindows
