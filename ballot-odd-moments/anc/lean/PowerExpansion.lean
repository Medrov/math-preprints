import RowMoments

/-! Binomial expansion of an odd moment into a telescoping central power and
the even-sum/odd-difference monomials treated by the block congruence. -/

namespace BallotOdd

open Finset BallotFive

private def expansionTerm (d j M k : ℕ) : ℤ :=
  (d.choose j : ℤ)*addend M k^(d-j)*(delta M k^j-(-delta M k)^j)

private theorem point_expansion (d M k : ℕ) (hd : Odd d) :
    (2:ℤ)^d*(upper M k^d-lower M k^d) =
      (∑ j ∈ range d, expansionTerm d j M k) + 2*delta M k^d := by
  let x := delta M k
  let y := addend M k
  have hxy : x+y=2*upper M k := by dsimp [x,y,delta,addend]; ring
  have hyx : -x+y=2*lower M k := by dsimp [x,y,delta,addend]; ring
  have e : (2:ℤ)^d*(upper M k^d-lower M k^d)=∑ j ∈ range (d+1), expansionTerm d j M k := by
    calc
      _ = (x+y)^d-(-x+y)^d := by rw [hxy,hyx,mul_pow,mul_pow]; ring
      _ = _ := by
        rw [add_pow,add_pow,← sum_sub_distrib]
        exact sum_congr rfl (fun j _ => by dsimp only [x,y,expansionTerm]; ring)
  rw [e,sum_range_succ]
  simp only [expansionTerm,Nat.choose_self,Nat.cast_one,one_mul,Nat.sub_self,pow_zero,hd.neg_pow]
  ring

private theorem moment_expansion (d M : ℕ) (hd : Odd d) (hM : 0<M) :
    (2:ℤ)^d*center M^d =
      (∑ j ∈ range d, ∑ k ∈ range M, expansionTerm d j M k) + 2*moment d M := by
  have hdpos : 0<d := by obtain ⟨u,hu⟩ := hd; omega
  have tel := BallotFive.telescopes (upper M) d hdpos (M-1)
  rw [show M-1+1=M by omega] at tel
  change (∑ k ∈ range M, (upper M k^d-lower M k^d))=center M^d at tel
  rw [← tel,mul_sum]
  simp only [point_expansion d M _ hd,sum_add_distrib,← mul_sum,moment]
  congr 1
  exact sum_comm

/-- Transfer congruences for the correction monomials and the central binomial
coefficient to the odd moment itself. -/
theorem moment_step_of_terms (d p H M : ℕ) (hd : Odd d) (hM : 0<M)
    (hp : p.Prime) (h3 : 3≤p)
    (hc : (p:ℤ)^H ∣ center (p*M)-center M)
    (ht : ∀ a b : ℕ, (p:ℤ)^H ∣ (∑ k ∈ range (p*M), term a b (p*M) k) -
        ∑ k ∈ range M, term a b M k) :
    (p:ℤ)^H ∣ moment d (p*M)-moment d M := by
  let N := p*M
  have hN : 0<N := Nat.mul_pos hp.pos hM
  have piece (j : ℕ) (hj : j ∈ range d) : (p:ℤ)^H ∣
      (∑ k ∈ range N, expansionTerm d j N k) -
       ∑ k ∈ range M, expansionTerm d j M k := by
    rcases Nat.even_or_odd j with he|ho
    · simp only [expansionTerm,he.neg_pow,sub_self,mul_zero,sum_const_zero,dvd_zero]
    · obtain ⟨a,ha⟩ := ho
      obtain ⟨c,hdc⟩ := hd
      let b := c-a-1
      have hjd := mem_range.mp hj
      have be : d-j=2*b+2 := by dsimp [b]; omega
      have eq (n k : ℕ) : expansionTerm d j n k =
          (2*(d.choose j:ℤ))*term a b n k := by
        rw [expansionTerm,term,be,(show Odd j from ⟨a,ha⟩).neg_pow,ha]
        ring
      simp only [eq,← mul_sum,← mul_sub]
      exact dvd_mul_of_dvd_right (ht a b) _
  have terms := dvd_sum piece
  have hcPow : (p:ℤ)^H ∣ (2:ℤ)^d*(center N^d-center M^d) :=
    dvd_mul_of_dvd_right (dvd_trans hc (sub_dvd_pow_sub_pow _ _ d)) _
  have he : 2*(moment d N-moment d M) =
      (2:ℤ)^d*(center N^d-center M^d) -
      ∑ j ∈ range d, ((∑ k ∈ range N, expansionTerm d j N k) -
        ∑ k ∈ range M, expansionTerm d j M k) := by
    rw [sum_sub_distrib]
    linear_combination -(moment_expansion d N hd hN) + moment_expansion d M hd hM
  have co : IsCoprime (p:ℤ) (2:ℤ) := by
    exact_mod_cast Nat.isCoprime_iff_coprime.mpr (hp.odd_of_ne_two (by omega)).coprime_two_left.symm
  apply (co.pow_left (m:=H)).dvd_of_dvd_mul_left
  change (p:ℤ)^H ∣ 2*(moment d N-moment d M)
  rw [he]
  exact dvd_sub hcPow terms

end BallotOdd
