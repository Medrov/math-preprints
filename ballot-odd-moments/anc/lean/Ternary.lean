import BallotBase

/-! Ternary unit-factorial interpolation for the normalized ballot moments.
The s-th elementary symmetric sum in i(i+1) has Newton degree at most 3s.
After extraction of two factors of 3 per layer, every layer from s=2 on
has a polynomial representative divisible coefficientwise by 9. -/

namespace BallotOdd

open Finset Polynomial A361889Discrete

private def ternaryLayer : ℕ → ℕ → ℤ
  | 0, _ => 1
  | s+1, n => ∑ i ∈ range n, ((i : ℤ)^2+i)*ternaryLayer s i

private theorem ternaryRaise {D E : ℕ} {f : ℕ → ℤ} (h : Newton D f) (hDE : D ≤ E) :
    Newton E f := by
  induction h with
  | basis k hk => exact Newton.basis k (hk.trans hDE)
  | add _ _ ha hb => exact Newton.add ha hb
  | scale z _ hf => exact Newton.scale z hf

private theorem ternaryNewton (s : ℕ) : Newton (3*s) (ternaryLayer s) := by
  induction s with
  | zero =>
    simpa only [ternaryLayer, Nat.choose_zero_right, Nat.cast_one, Nat.mul_zero]
      using Newton.basis 0 (show 0 ≤ 0 by decide)
  | succ s ih =>
    have h1 := times_one ih
    have h2 := times_power ih 2
    have h := prefix_sum (Newton.add h2 (ternaryRaise h1 (by omega : 3*s+1 ≤ 3*s+2)))
    convert h using 1
    · omega
    · funext n
      simp only [ternaryLayer,add_mul]

private theorem ternaryPolynomial (H : ℕ) (t : ℤ) (s : ℕ) (hs : 2 ≤ s) :
    ∃ Q : ℤ[X], ∀ n : ℕ,
      ((9*(t : ZMod (3^H)))^s)*(ternaryLayer s n : ℤ) =
        9*((Q.eval (n : ℤ) : ℤ) : ZMod (3^H)) := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let D := (3*s).factorial
  let v := D.factorization 3
  let u := D / 3^v
  have hD : D ≠ 0 := Nat.factorial_ne_zero _
  have hu : 3^v*u = D := Nat.ordProj_mul_ordCompl_eq_self D 3
  have hc : u.Coprime (3^H) := (Nat.coprime_ordCompl (p:=3) (by decide) hD).symm.pow_right H
  have hv : v+2 ≤ 2*s := by
    have h := sub_one_mul_padicValNat_factorial_lt_of_ne_zero 3 (n:=3*s) (by omega)
    norm_num at h
    dsimp [v,D]
    rw [Nat.factorization_def _ (show Nat.Prime 3 by decide)]
    omega
  let a := 2*s-(v+2)
  have he : 2*s = 2+a+v := by dsimp [a]; omega
  obtain ⟨P, _, ev⟩ := interpolation (ternaryNewton s)
  obtain ⟨y,hy⟩ := ZMod.intCast_surjective ((u : ZMod (3^H))⁻¹)
  refine ⟨C ((3 : ℤ)^a*t^s*y)*P, ?_⟩
  intro n
  have heval : ((P.eval (n:ℤ) : ℤ) : ZMod (3^H)) =
      (3:ZMod (3^H))^v*u*(ternaryLayer s n : ℤ) := by
    rw [ev n]
    change (((D:ℤ)*ternaryLayer s n:ℤ) : ZMod (3^H)) = _
    rw [← hu]
    push_cast
    rfl
  have hi := ZMod.mul_inv_of_unit (u : ZMod (3^H)) ((ZMod.isUnit_iff_coprime _ _).2 hc)
  simp only [mul_pow, eval_mul, eval_C, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, hy, heval]
  rw [show (9 : ZMod (3^H))^s=(3:ZMod (3^H))^(2*s) by rw [pow_mul]; norm_num, he, pow_add, pow_add]
  linear_combination -((9:ZMod (3^H))*(3:ZMod (3^H))^a*(3:ZMod (3^H))^v*
    (t:ZMod (3^H))^s*(ternaryLayer s n:ℤ))*hi

private theorem ternaryFirst (n : ℕ) : 3*ternaryLayer 1 n = (n:ℤ)^3-n := by
  induction n with
  | zero => simp [ternaryLayer]
  | succ n ih =>
    change 3*(∑ i ∈ range (n+1), ((i:ℤ)^2+i)*1) = _
    rw [sum_range_succ, Nat.cast_succ]
    change 3*(∑ i ∈ range n, ((i:ℤ)^2+i)*1)=_ at ih
    linear_combination ih

private theorem ternaryPositive (H : ℕ) (t : ℤ)
    (ht : (2:ZMod (3^H))*(t:ℤ)=1) :
    ∃ Q : ℤ[X], ∀ n : ℕ,
      ((1+6*((n:ℤ)^3-n)+9*Q.eval (n:ℤ) : ℤ) : ZMod (3^H)) =
        ∏ i ∈ range n, (1+9*(t : ZMod (3^H))*((i:ZMod (3^H))^2+i)) := by
  classical
  let c : ZMod (3^H) := 9*(t : ZMod (3^H))
  let L (s n : ℕ) : ZMod (3^H) := c^s*(ternaryLayer s n:ℤ)
  let total (n : ℕ) := ∑ s ∈ range (H+2), L s n
  have h0 (n : ℕ) : L 0 n = 1 := by simp [L,ternaryLayer]
  have dec (n : ℕ) : total n = 1+∑ s ∈ range (H+1), L (s+1) n := by
    dsimp only [total]
    rw [sum_range_succ',h0,add_comm]
  have top (n : ℕ) : L (H+1) n=0 := by
    have hpow : (3:ZMod (3^H))^H=0 := by exact_mod_cast ZMod.natCast_self (3^H)
    have hz : c^H=0 := by
      have hc : c=(3:ZMod (3^H))*(3*(t:ZMod (3^H))) := by dsimp [c]; ring
      rw [hc,mul_pow,hpow,zero_mul]
    simp only [L,pow_succ,hz,zero_mul]
  have low (n : ℕ) : total n = ∑ s ∈ range (H+1), L s n := by
    dsimp only [total]
    rw [sum_range_succ,top,add_zero]
  have step (s n : ℕ) : L (s+1) (n+1) = L (s+1) n + c*((n:ZMod (3^H))^2+n)*L s n := by
    dsimp only [L,ternaryLayer]
    rw [sum_range_succ,Int.cast_add,Int.cast_mul,Int.cast_add,Int.cast_pow,Int.cast_natCast,pow_succ]
    ring
  have prod (n : ℕ) : total n =
      ∏ i ∈ range n, (1+c*((i:ZMod (3^H))^2+i)) := by
    induction n with
    | zero =>
      rw [dec]
      simp [L,ternaryLayer]
    | succ n ih =>
      rw [prod_range_succ, ← ih]
      calc
        total (n+1) = 1+∑ s ∈ range (H+1), (L (s+1) n+c*((n:ZMod (3^H))^2+n)*L s n) := by
          rw [dec]
          exact congrArg (1+·) (sum_congr rfl fun s _ => step s n)
        _ = total n + c*((n:ZMod (3^H))^2+n)*total n := by
          rw [sum_add_distrib,← mul_sum,← add_assoc,← dec,← low]
        _ = _ := by ring
  have repr (j : ℕ) := ternaryPolynomial H t (j+2) (by omega)
  choose Q hQ using repr
  let T : ℤ[X] := C (-t)*(X^3-X)
  refine ⟨T+∑ j ∈ range H, Q j, ?_⟩
  intro n
  change _ = ∏ i ∈ range n, (1+c*((i:ZMod (3^H))^2+i))
  rw [← prod,dec,sum_range_succ']
  have aux := congrArg (Int.castRingHom (ZMod (3^H))) (ternaryFirst n)
  simp only [map_mul,map_sub,map_pow,Int.coe_castRingHom,Int.cast_ofNat,Int.cast_natCast] at aux
  have one : L 1 n = 6*((n:ZMod (3^H))^3-n)+9*((T.eval (n:ℤ):ℤ):ZMod (3^H)) := by
    simp only [L,c,T,pow_one,eval_mul,eval_C,eval_sub,eval_pow,eval_X,Int.cast_mul,
      Int.cast_neg,Int.cast_sub,Int.cast_pow,Int.cast_natCast]
    linear_combination 3*(t:ZMod (3^H))*aux+6*((n:ZMod (3^H))^3-n)*ht
  have tail (j : ℕ) : L (j+1+1) n = 9*((Q j |>.eval (n:ℤ) : ℤ):ZMod (3^H)) := hQ j n
  simp only [zero_add,one,tail,eval_add,eval_finsetSum,Int.cast_add,Int.cast_one,
    Int.cast_mul,Int.cast_ofNat,Int.cast_sub,Int.cast_pow,Int.cast_natCast,Int.cast_sum]
  rw [← mul_sum]
  ring

/-- Polynomial representative for the ternary unit factorial and its reflected inverse. -/
theorem ternary_approx (H : ℕ) (_hH : 0<H) :
    ∃ Q : ℤ[X], ∀ a : ℕ, let f (x : ℤ) := 1+6*(x^3-x)+9*Q.eval x
      ((f a:ℤ):ZMod (3^H)) = BallotGamma.unitFactorial 3 H a ∧
      ((f (-(a:ℤ)):ℤ):ZMod (3^H))*BallotGamma.unitFactorial 3 H a=1 := by
  let : NeZero (3^H : ℕ) := ⟨pow_ne_zero _ (by decide)⟩
  have unit2 : IsUnit (2:ZMod (3^H)) :=
    (ZMod.isUnit_iff_coprime 2 (3^H)).2 ((by decide : Nat.Coprime 2 3).pow_right H)
  obtain ⟨t,ht⟩ := ZMod.intCast_surjective ((2:ZMod (3^H))⁻¹)
  have h2 : (2:ZMod (3^H))*(t:ℤ)=1 := by rw [ht]; exact ZMod.mul_inv_of_unit _ unit2
  let B (x : ZMod (3^H)) := 1+9*(t : ZMod (3^H))*(x^2+x)
  have inv1 : (1:ZMod (3^H))⁻¹=1 := by
    simpa only [one_mul] using ZMod.mul_inv_of_unit (1:ZMod (3^H)) isUnit_one
  have eU (a : ℕ) : (∏ i ∈ range a, B (i:ZMod (3^H))) = BallotGamma.unitFactorial 3 H a := by
    unfold BallotGamma.unitFactorial
    apply prod_congr rfl
    intro i _
    rw [show Ico 1 3 = {1,2} by decide]
    simp only [prod_insert (by decide : (1:ℕ) ∉ ({2}:Finset ℕ)),prod_singleton,Nat.cast_one,
      Nat.cast_ofNat,inv1,mul_one,← ht,B]
    linear_combination 3*(i:ZMod (3^H))*h2
  have href (x : ZMod (3^H)) : B (-1-x)=B x := by dsimp [B]; ring
  obtain ⟨Q,hQ⟩ := ternaryPositive H t h2
  let A (z : ZMod (3^H)) := 1+6*(z^3-z)+9*(Q.map (Int.castRingHom _)).eval z
  let f (x : ℤ) := 1+6*(x^3-x)+9*Q.eval x
  have ev (z : ℤ) : ((f z:ℤ):ZMod (3^H))=A (z:ZMod (3^H)) := by
    dsimp only [f,A]
    rw [show (z:ZMod (3^H)) = (Int.castRingHom _) z by rfl,eval_map_apply]
    push_cast
    rfl
  have pos (a : ℕ) : A (a:ZMod (3^H))=∏ i ∈ range a, B i := by
    have h := ev (a:ℤ)
    rw [Int.cast_natCast] at h
    exact h.symm.trans (hQ a)
  have step (z : ZMod (3^H)) : A (z+1)=A z*B z := by
    obtain ⟨n,rfl⟩ := ZMod.natCast_zmod_surjective z
    rw [← Nat.cast_succ,pos,pos,prod_range_succ]
  have neg (a : ℕ) : A (-(a:ZMod (3^H)))*(∏ i ∈ range a, B i)=1 := by
    induction a with
    | zero =>
      have h := pos 0
      rw [Nat.cast_zero, neg_zero, prod_range_zero, mul_one]
      rw [Nat.cast_zero, prod_range_zero] at h
      exact h
    | succ a ih =>
      have eqA := step (-1-(a:ZMod (3^H)))
      rw [href,show -1-(a:ZMod (3^H))+1 = -a by ring] at eqA
      rw [Nat.cast_succ,show -((a:ZMod (3^H))+1) = -1-a by ring,prod_range_succ]
      calc
        _ = (A (-1-(a:ZMod (3^H)))*B a)*∏ i ∈ range a, B i := by ring
        _ = 1 := by rw [← eqA]; exact ih
  refine ⟨Q,fun a => ⟨?_,?_⟩⟩
  · change ((f (a:ℤ):ℤ):ZMod (3^H))=_
    rw [ev,Int.cast_natCast,pos,eU]
  · change ((f (-(a:ℤ)):ℤ):ZMod (3^H))*_=1
    rw [ev,Int.cast_neg,Int.cast_natCast,← eU]
    exact neg a

end BallotOdd
