import RowMoments
import Multiple
import UnitShell

/-! Reassemble complete blocks of length p at a precision which includes
the valuation of the central binomial coefficient. -/
namespace BallotOdd
open Finset Polynomial BallotFive

private theorem polynomial_moments (D : ℤ) (N : ℕ) (f x : ℕ → ℤ)
    (hf : ∀ h : ℕ, D ∣ ∑ k ∈ range N, f k*(x k)^h) (P : ℤ[X]) :
    D ∣ ∑ k ∈ range N, f k*P.eval (x k) := by
  induction P using Polynomial.induction_on' with
  | add A B hA hB => simp only [eval_add, mul_add, sum_add_distrib]; exact dvd_add hA hB
  | monomial h c =>
    simp only [eval_monomial]
    have he : (∑ k ∈ range N, f k*(c*x k^h)) = c * ∑ k ∈ range N, f k*x k^h := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      ring
    rw [he]
    exact dvd_mul_of_dvd_right (hf h) c

private theorem odd_two_coprime (p : ℕ) (hp : p.Prime) (h3 : 3 ≤ p) :
    IsCoprime (p : ℤ) (2:ℤ) := by
  have hh : ¬ p ∣ 2 := by
    intro h
    have := Nat.le_of_dvd (by decide : 0<2) h
    omega
  exact_mod_cast Nat.isCoprime_iff_coprime.mpr (hp.coprime_iff_not_dvd.mpr hh)

private theorem multiple_poly (a b p H M : ℕ) (hp : p.Prime) (h3 : 3≤p) (hM : 0<M)
    (hD : (p:ℤ)^H ∣ (p:ℤ)^(lambda p) * ((M:ℤ)^3*center M)) (P : ℤ[X]) :
    (p:ℤ)^H ∣ ∑ k ∈ range M, ((p:ℤ)^(lambda p)*kernel a b M k)*P.eval (((M:ℤ)-k)^2) := by
  apply polynomial_moments
  intro h
  have hbase := multiple_moment a b M h hM
  have ha := dvd_trans hD (mul_dvd_mul_left ((p:ℤ)^(lambda p)) hbase)
  have hc := ((odd_two_coprime p hp h3).pow_left (m:=H)).pow_right (n:=2*h)
  apply hc.dvd_of_dvd_mul_left
  convert ha using 1
  simp only [mul_assoc, ← mul_sum]
  ring

private theorem units_poly (a b p H M : ℕ) (hM : 0<M)
    (hD : (p:ℤ)^H ∣ (p:ℤ)^3 * ((M:ℤ)^3*center M)) (Q : ℤ[X]) :
    (p:ℤ)^H ∣ ∑ k ∈ range M,
      ((p:ℤ)^3*(M:ℤ)^2*upper M k^(degree a b)*(2*(M:ℤ)-1-2*k))*
        Q.eval ((2*(M:ℤ)-1-2*k)^2) := by
  apply polynomial_moments
  intro h
  have hd : degree a b-1+1=degree a b := by unfold degree; omega
  obtain ⟨u,hu⟩ := unit_moment M (degree a b-1) h hM
  rw [hd] at hu
  apply dvd_trans hD
  refine ⟨u,?_⟩
  calc
    _ = (p:ℤ)^3*(M:ℤ)^2 * (∑ k ∈ range M, upper M k^(degree a b)*
          (2*(M:ℤ)-1-2*k)*((2*(M:ℤ)-1-2*k)^2)^h) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      ring
    _ = _ := by rw [hu]; ring

private theorem group_blocks (f : ℕ → ℤ) (p M : ℕ) :
    (∑ v ∈ range (p*M), f v) = ∑ k ∈ range M, ∑ i ∈ range p, f (p*k+i) := by
  induction M with
  | zero => simp
  | succ M ih => rw [Nat.mul_succ, sum_range_add, sum_range_succ, ih]

theorem term_step (a b p H M : ℕ) (hp : p.Prime) (h3 : 3≤p) (hH : 0<H) (hM : 0<M)
    (hD : (p:ℤ)^H ∣ (p:ℤ)^(lambda p) * ((M:ℤ)^3*center M))
    (J W : ℤ[X]) (hr : RatioBound p H M J W) :
    (p:ℤ)^H ∣ (∑ k ∈ range (p*M), term a b (p*M) k) - ∑ k ∈ range M, term a b M k := by
  have hl : lambda p ≤ 3 := by unfold lambda; split <;> decide
  have hD3 : (p:ℤ)^H ∣ (p:ℤ)^3 * ((M:ℤ)^3*center M) :=
    dvd_trans hD (mul_dvd_mul_right (pow_dvd_pow (p:ℤ) hl) _)
  obtain ⟨V,hV⟩ := ratio_power (degree a b) p H M J W hr
  obtain ⟨P,hP⟩ := multiple_shell a b hp h3 J V hr.1 hV
  obtain ⟨Q,hQ⟩ := unit_shell a b p H M hp h3 hH hM J hr.1
  let A (k:ℕ) : ℤ := (p:ℤ)^(lambda p)*kernel a b M k*P.eval (((M:ℤ)-k)^2)
  let B (k:ℕ) : ℤ := (p:ℤ)^3*(M:ℤ)^2*upper M k^(degree a b)*(2*(M:ℤ)-1-2*k)*
      Q.eval ((2*(M:ℤ)-1-2*k)^2)
  have hA : (p:ℤ)^H ∣ ∑ k ∈ range M, A k := multiple_poly a b p H M hp h3 hM hD P
  have hB : (p:ℤ)^H ∣ ∑ k ∈ range M, B k := units_poly a b p H M hM hD3 Q
  have bu (k : ℕ) (hk : k ∈ range M) : (p:ℤ)^H ∣
      ((∑ i ∈ range p, term a b (p*M) (p*k+i))-term a b M k) - (A k + B k) := by
    have hm := hP k (mem_range.mp hk)
    have hu := hQ k (mem_range.mp hk)
    have hb : (∑ i ∈ Ico 1 p, term a b (p*M) (p*k+i)) =
        (∑ i ∈ range p, term a b (p*M) (p*k+i)) - term a b (p*M) (p*k) := by
      rw [sum_Ico_eq_sub _ (by omega : 1≤p)]
      simp
    rw [hb] at hu
    have hq := Int.modEq_iff_dvd.mp (hm.add hu).symm
    convert hq using 1
    unfold A B kernel
    ring
  have allk := Finset.dvd_sum bu
  have hab := dvd_add allk (dvd_add hA hB)

  rw [group_blocks]
  simpa only [sum_sub_distrib, sum_add_distrib, sub_add_cancel] using hab

end BallotOdd
