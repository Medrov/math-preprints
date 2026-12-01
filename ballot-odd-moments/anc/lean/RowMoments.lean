import BallotBase

/-! Divisibility of the two binomial sums that arise from each correction monomial. -/

namespace BallotOdd
open Finset Polynomial BallotFive
open BallotFiveMoments (leftCoeff rightCoeff displacement)

private def pair (x y : ℤ) (i j : ℕ) : ℤ := x^i*y^j-x^j*y^i

/-- Stability of the antisymmetric monomial divisibility under multiplication by
the row sum and by the square of the row difference. -/
private theorem paired_row (n m h : ℕ) (hm : m ≤ n) (v a i j : ℕ) :
    (n.choose m : ℤ) ∣ ∑ k ∈ range (m+1), displacement n k ^ (2*h) *
      pair (leftCoeff n k) (rightCoeff n k) i j *
      (leftCoeff n k + rightCoeff n k)^v * ((leftCoeff n k-rightCoeff n k)^2)^a := by
  let S (v a i j : ℕ) : ℤ := ∑ k ∈ range (m+1), displacement n k ^ (2*h) *
    pair (leftCoeff n k) (rightCoeff n k) i j *
    (leftCoeff n k + rightCoeff n k)^v * ((leftCoeff n k-rightCoeff n k)^2)^a
  change (n.choose m : ℤ) ∣ S v a i j
  induction a generalizing v i j with
  | zero =>
    induction v generalizing i j with
    | zero =>
      simpa only [S, pair, pow_zero, mul_one, displacement, leftCoeff, rightCoeff] using
        BallotFiveWeighted.choose_dvd_weighted n m h i j hm
    | succ v ih =>
      have e : S (v+1) 0 i j = S v 0 (i+1) j + S v 0 i (j+1) := by
        simp only [S, ← sum_add_distrib]
        apply sum_congr rfl
        intro k _
        simp only [pair, pow_succ]
        ring
      rw [e]
      exact dvd_add (ih _ _) (ih _ _)
  | succ a ih =>
    have e : S v (a+1) i j = S v a (i+2) j - 2 * S v a (i+1) (j+1) + S v a i (j+2) := by
      simp only [S, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro k _
      simp only [pair, pow_succ]
      ring
    rw [e]
    exact dvd_add (dvd_sub (ih _ _ _) (dvd_mul_of_dvd_right (ih _ _ _) _)) (ih _ _ _)

def moment (d M : ℕ) : ℤ := ∑ k ∈ range M, delta M k ^ d

/-- The integer quotient occurring in the article. -/
def normalized (d M : ℕ) : ℤ := moment d M / center M

theorem integral (a M : ℕ) (hM : 0<M) : center M ∣ moment (2*a+1) M := by
  have e := paired_row (2*M-1) (M-1) 0 (by omega) 0 a 1 0
  change ((2*M-1).choose (M-1) : ℤ) ∣ _
  rw [show M-1+1=M by omega] at e
  simp only [Nat.mul_zero, pow_zero, pow_one, mul_one, one_mul, pair] at e
  unfold moment
  convert e using 1
  apply sum_congr rfl
  intro k _
  change (delta M k)^(2*a+1) = (delta M k)*((delta M k)^2)^a
  rw [pow_succ,pow_mul,mul_comm]

def kernel (a b M k : ℕ) : ℤ := (M:ℤ)*k*(2*(M:ℤ)-k)*term a b M k

private theorem kernel_identity (a b M k : ℕ) (hM : 0<M) :
    kernel a b M k = 4*(M:ℤ)^3 * pair (upper M k) (lower M k) 2 1 *
      (addend M k)^(2*b) * ((delta M k)^2)^a := by
  let n := 2*M-1
  have hn : (n:ℤ)+1=2*(M:ℤ) := by dsimp [n]; omega
  have hh := BallotFiveMoments.drift n k
  rw [BallotFiveMoments.pascal, hn] at hh
  change ((n:ℤ)+1-2*k) * addend M k = 2*(M:ℤ)*delta M k at hh
  rw [hn] at hh
  have hd : ((M:ℤ)-k)*addend M k = M*delta M k := by linarith only [hh]
  have hp : (k:ℤ)*(2*(M:ℤ)-k)*(addend M k)^2 =
      4*(M:ℤ)^2 * upper M k * lower M k := by
    have sq := congrArg (fun z : ℤ => z^2) hd
    unfold addend delta at *
    linear_combination -sq
  unfold kernel term
  rw [pow_add (addend M k),pow_succ (delta M k),pow_mul (delta M k)]
  unfold pair delta
  linear_combination (M:ℤ)*(addend M k)^(2*b)*(((upper M k-lower M k)^2)^a)*
    (upper M k-lower M k)*hp

theorem multiple_moment (a b M h : ℕ) (hM : 0<M) :
    (M:ℤ)^3*center M ∣ (2:ℤ)^(2*h) *
      ∑ k ∈ range M, kernel a b M k * (((M:ℤ)-k)^2)^h := by
  let n := 2*M-1
  have hn : (n:ℤ)+1=2*(M:ℤ) := by dsimp [n]; omega
  obtain ⟨z,hz⟩ := paired_row n (M-1) h (by dsimp [n]; omega) (2*b) a 2 1
  refine ⟨4*z,?_⟩
  have he : (2:ℤ)^(2*h) * (∑ k ∈ range M, kernel a b M k * (((M:ℤ)-k)^2)^h) =
      4*(M:ℤ)^3 * ∑ k ∈ range ((M-1)+1), displacement n k ^ (2*h) *
       pair (leftCoeff n k) (rightCoeff n k) 2 1 * (leftCoeff n k+rightCoeff n k)^(2*b) *
       ((leftCoeff n k-rightCoeff n k)^2)^a := by
    rw [show M-1+1=M by omega, mul_sum, mul_sum]
    apply sum_congr rfl
    intro k _
    have hx : displacement n k = 2*((M:ℤ)-k) := by unfold displacement; rw [hn]; ring
    rw [kernel_identity a b M k hM,hx,mul_pow,← pow_mul ((M:ℤ)-k) 2 h]
    change _ = _ * (_ * pair (upper M k) (lower M k) 2 1 *
      (addend M k)^(2*b) * ((delta M k)^2)^a)
    ring
  rw [he,hz]
  change 4*(M:ℤ)^3*(center M*z) = _
  ring

theorem unit_moment (M d h : ℕ) (hM : 0<M) :
    (M:ℤ)*center M ∣ ∑ k ∈ range M,
      (upper M k)^(d+1)*(2*(M:ℤ)-1-2*k)*((2*(M:ℤ)-1-2*k)^2)^h := by
  let n := 2*M-2
  have hn : n+1=2*M-1 := by dsimp [n]; omega
  have hnz : (n:ℤ)+1=2*(M:ℤ)-1 := by dsimp [n]; omega
  have hc : (2*(M:ℤ)-1) * (n.choose (M-1):ℤ) = (M:ℤ)*center M := by
    have e := Nat.choose_mul_succ_eq n (M-1)
    rw [show n+1-(M-1)=M by dsimp [n]; omega] at e
    have q := congrArg (fun x:ℕ => (x:ℤ)) e
    push_cast at q
    rw [hn,hnz] at q
    unfold center upper
    linear_combination q
  obtain ⟨z,hz⟩ := paired_row n (M-1) h (by dsimp [n]; omega) d 0 1 0
  refine ⟨z,?_⟩
  rw [← hc,mul_assoc,← hz,show M-1+1=M by omega,mul_sum]
  apply sum_congr rfl
  intro k _
  have disp : displacement n k = 2*(M:ℤ)-1-2*k := by unfold displacement; rw [hnz]
  have drift := BallotFiveMoments.drift n k
  rw [hnz, hn, disp] at drift
  have pas := BallotFiveMoments.pascal n k
  rw [hn] at pas
  change upper M k = _ at pas
  change _ * upper M k = _ at drift
  simp only [pair,pow_one,pow_zero,mul_one,one_mul,disp,←pas,←pow_mul,pow_succ (upper M k)]
  linear_combination (upper M k)^d*(2*(M:ℤ)-1-2*k)^(2*h)*drift

end BallotOdd
