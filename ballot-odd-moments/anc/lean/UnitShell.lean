import BallotBase

/-!
# The nonmultiples in a block of an odd prime

Adapted from the unit-block argument of Islam Mederov for OEIS A361889,
https://github.com/lefttosolve2/open-math-agents/blob/ec453d6c49ad116efb557223222ebc7b6e6bae2e/proofs/oeis-a361889.lean.
Each monomial here has two explicit factors of the sum of adjacent binomials
and an odd power of their difference.
-/

namespace BallotOdd
open Finset Polynomial BallotFive
noncomputable section

private theorem odd_degree (a b : ℕ) : Odd (degree a b) :=
  ⟨a+b+1, by unfold degree; omega⟩

private def shellPiece (a b p H M i : ℕ) : ℤ[X] :=
  let z := invPoly p H i
  let t := C (2*(p:ℤ)*M)*z
  4*z^2*t^(2*b)*(t-2)^(2*a+1)*(pathPoly p H M (i-1))^(degree a b)

private def shellPieces (a b p H M : ℕ) : ℤ[X] :=
  ∑ i ∈ Ico 1 p, shellPiece a b p H M i

private theorem shellPiece_spec (a b p H M k i : ℕ) (hp : p.Prime) (hM : 0<M)
    (hi : i ∈ Ico 1 p) :
    (term a b (p*M) (p*k+i) : ZMod (p^H)) =
      (p:ZMod (p^H))^2*M^2*(upper (p*M) (p*k) : ZMod (p^H))^(degree a b) *
        unitEval p H k (shellPiece a b p H M i) := by
  obtain ⟨h1,h2⟩ := mem_Ico.mp hi
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
  let u₁ : ZMod (p^H) := upper (p*M) (p*k+(j+1))
  let u₀ : ZMod (p^H) := upper (p*M) (p*k+j)
  let u : ZMod (p^H) := upper (p*M) (p*k)
  let z := unitEval p H k (invPoly p H (j+1))
  let v := unitEval p H k (pathPoly p H M j)
  let t := 2*(p:ZMod (p^H))*M*z
  have hpv : u₀=v*u := path_spec p H M k j hp hM (by omega)
  have hab : u₁+u₀=t*u₀ := adjacent p H M k j hp hM h2
  have hd : u₁-u₀=(t-2)*u₀ := by linear_combination hab
  have hor : lower (p*M) (p*k+(j+1)) = upper (p*M) (p*k+j) := by
    simp [lower,upper,show p*k+(j+1)-1=p*k+j by omega]
  unfold term addend delta
  rw [hor]
  simp only [Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_pow]
  unfold shellPiece
  simp only [Nat.succ_sub_one,map_mul,map_pow,map_sub,map_ofNat,unitEval_C,Int.cast_natCast]
  change (u₁+u₀)^(2*b+2)*(u₁-u₀)^(2*a+1) =
    (p:ZMod (p^H))^2*M^2*u^(degree a b)*(4*z^2*t^(2*b)*(t-2)^(2*a+1)*v^(degree a b))
  rw [hab,hd,hpv]
  simp only [degree, mul_pow, pow_add, pow_one]
  dsimp only [t]
  ring

private theorem shellPiece_reduce (a b p H M i : ℕ) :
    reducePoly p (shellPiece a b p H M i) =
      (4*0^(2*b)*(-2)^(2*a+1) : (ZMod p)[X]) *
      ((C (i:ZMod p))^((p^H).totient-1))^2 * ((-1)^(i-1))^(degree a b) := by
  simp only [shellPiece,map_mul,map_pow,map_sub,map_ofNat,reducePoly_C,reduce_inv,reduce_path]
  simp
  ring

private theorem shellPieces_dvd (a b p H M : ℕ) (hp : p.Prime) (h3 : 3≤p) :
    C (p:ℤ) ∣ shellPieces a b p H M := by
  let : Fact p.Prime := ⟨hp⟩
  let f (i : ℕ) := reducePoly p (shellPiece a b p H M i)
  have pair (i : ℕ) (hi : i ∈ Ico 1 p) : f (p-i) = -f i := by
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hi
    dsimp only [f]
    rw [shellPiece_reduce,shellPiece_reduce,sign_pair p i (hp.odd_of_ne_two (by omega)) h₁ h₂,
      Nat.cast_sub h₂.le, ZMod.natCast_self,zero_sub,map_neg]
    have hh (z : (ZMod p)[X]) (e : ℕ) : ((-z)^e)^2=(z^e)^2 := by
      rw [← pow_mul,← pow_mul,Nat.mul_comm e 2,pow_mul,pow_mul,neg_sq]
    rw [hh (C (i:ZMod p)), (odd_degree a b).neg_pow]
    ring
  have href : ∑ i ∈ Ico 1 p, f (p-i) = ∑ i ∈ Ico 1 p, f i := by
    simpa using Finset.sum_Ico_reflect f 1 (Nat.le_succ p)
  rw [sum_congr rfl pair, sum_neg_distrib] at href
  have h20 : (2:ZMod p) ≠ 0 := by
    have hh := Nat.not_dvd_of_pos_of_lt (by decide : 0<2) (by omega : 2<p)
    simpa using (mt (ZMod.natCast_eq_zero_iff 2 p).1 hh)
  have h2poly : (2:(ZMod p)[X]) ≠ 0 := by
    intro he
    apply h20
    have hh := congrArg (fun q:(ZMod p)[X] => q.eval 0) he
    simpa using hh
  have hz : reducePoly p (shellPieces a b p H M) = 0 := by
    rw [shellPieces,map_sum]
    change ∑ i ∈ Ico 1 p, f i = 0
    exact (mul_eq_zero.mp (show (2:(ZMod p)[X])*(∑ i ∈ Ico 1 p, f i)=0 by
      linear_combination -href)).resolve_left h2poly
  apply (C_dvd_iff_dvd_coeff _ _).2
  intro i
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1
  have e := congrArg (fun q : (ZMod p)[X] => q.coeff i) hz
  simpa [reducePoly] using e

private def termBlock (a b p M k : ℕ) : ℤ := ∑ i ∈ Ico 1 p, term a b (p*M) (p*k+i)

private theorem reflect_term (a b N t : ℕ) (ht : 0<t) (ht' : t<2*N) :
    term a b N (2*N-t) = - term a b N t := by
  have eu : upper N (2*N-t) = lower N t := by
    unfold upper lower
    rw [if_neg (by omega : t≠0), Nat.choose_symm_of_eq_add
      (show 2*N-1=2*N-t+(t-1) by omega)]
  have el : lower N (2*N-t) = upper N t := by
    unfold upper lower
    rw [if_neg (by omega : 2*N-t≠0),Nat.choose_symm_of_eq_add
      (show 2*N-1=(2*N-t-1)+t by omega)]
  unfold term addend delta
  rw [eu,el,add_comm (lower N t) (upper N t),
    show lower N t - upper N t = -(upper N t - lower N t) by ring,
    (show Odd (2*a+1) from ⟨a,rfl⟩).neg_pow]
  ring

private theorem reflect_block (a b p M k : ℕ) (hk : k<2*M) :
    termBlock a b p M (2*M-1-k) = - termBlock a b p M k := by
  unfold termBlock
  have reflect : (∑ i ∈ Ico 1 p, term a b (p*M) (p*(2*M-1-k)+(p-i))) =
      ∑ i ∈ Ico 1 p, term a b (p*M) (p*(2*M-1-k)+i) := by
    simpa using sum_Ico_reflect (fun i => term a b (p*M) (p*(2*M-1-k)+i)) 1 (Nat.le_succ p)
  rw [← reflect, ← sum_neg_distrib]
  apply sum_congr rfl
  intro i hi
  obtain ⟨h1,h2⟩ := mem_Ico.mp hi
  have h := congrArg (fun t : ℕ => p*t) (show (2*M-1-k)+k+1=2*M by omega)
  change p*((2*M-1-k)+k+1)=p*(2*M) at h
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one,show p*(2*M)=2*(p*M) by ring] at h
  have hsum : p*(2*M-1-k)+(p-i)=2*(p*M)-(p*k+i) := by omega
  simpa only [Nat.add_sub_cancel,hsum] using reflect_term a b (p*M) (p*k+i) (by omega) (by omega)

private theorem general_block (a b p H M : ℕ) (hp : p.Prime) (h3 : 3≤p) (hM : 0<M)
    (J : ℤ[X]) (hJ : ∀ k<2*M, (upper (p*M) (p*k):ZMod (p^H)) =
      ((J.eval (k:ℤ):ℤ):ZMod (p^H))*(upper M k:ZMod (p^H))) :
    ∃ V : ℤ[X], ∀ k<2*M, (termBlock a b p M k:ZMod (p^H)) =
      (p:ZMod (p^H))^3*M^2*(upper M k:ZMod (p^H))^(degree a b)*unitEval p H k V := by
  obtain ⟨v,hv⟩ := shellPieces_dvd a b p H M hp h3
  refine ⟨J^(degree a b)*v,fun k hk => ?_⟩
  have h : (termBlock a b p M k : ZMod (p^H)) = (p:ZMod (p^H))^2*M^2*
      (upper (p*M) (p*k):ZMod (p^H))^(degree a b)*unitEval p H k (shellPieces a b p H M) := by
    unfold termBlock shellPieces
    rw [Int.cast_sum,map_sum,mul_sum]
    exact sum_congr rfl (fun i hi => shellPiece_spec a b p H M k i hp hM hi)
  rw [h,hv,map_mul,unitEval_C,hJ k hk,map_mul,map_pow]
  rw [show unitEval p H k J = ((J.eval (k:ℤ):ℤ):ZMod (p^H)) from rfl, Int.cast_natCast, mul_pow]
  ring

private theorem intEval_cast {R : Type*} [CommRing R] (q : ℤ[X]) (a : ℤ) :
    ((q.eval a : ℤ) : R) = BallotGamma.atZ q (a:R) := by
  simpa only [BallotGamma.atZ_int, Int.coe_castRingHom] using
    BallotGamma.hom_atZ (Int.castRingHom R) q a

/-- The unit-index block is represented by an odd polynomial in 2M-1-2k,
with the full factor p³M² present before the central binomial weight. -/
theorem unit_shell (a b p H M : ℕ) (hp : p.Prime) (h3 : 3≤p) (_hH : 0<H) (hM : 0<M)
    (J : ℤ[X]) (hS : ∀ k<2*M, BallotFive.scales p H M J k) :
    ∃ Q : ℤ[X], ∀ k<M, let x : ℤ := 2*(M:ℤ)-1-2*k
      (∑ i ∈ Ico 1 p, term a b (p*M) (p*k+i)) ≡
        (p:ℤ)^3*(M:ℤ)^2*upper M k^(degree a b)*x*Q.eval (x^2) [ZMOD (p:ℤ)^H] := by
  obtain ⟨V,hV⟩ := general_block a b p H M hp h3 hM J (fun k hk => (hS k hk).1)
  obtain ⟨w,hw⟩ := (hp.odd_of_ne_two (by omega)).pow (n:=H)
  let A : ℤ := (w:ℤ)+1
  have hhalf : (2:ZMod (p^H))*(A:ZMod (p^H))=1 := by
    have q := congrArg (fun b:ℕ => (b:ZMod (p^H))) (show 2*(w+1)=p^H+1 by omega)
    rw [Nat.cast_add, ZMod.natCast_self,zero_add,Nat.cast_one] at q
    simpa [A] using q
  let c : ℤ := 2*(M:ℤ)-1
  let V' := V.comp (C A * (C c-X))
  obtain ⟨_,Q,hQ⟩ := BallotGamma.parity_parts V'
  refine ⟨Q,fun k hk => ?_⟩
  let x : ℤ := 2*(M:ℤ)-1-2*k
  let k' := 2*M-1-k
  have hk' : k'<2*M := by dsimp [k']; omega
  have hkc : (k':ℤ) = c-k := by
    dsimp [k',c]
    rw [Nat.cast_sub (by omega : k≤2*M-1), Nat.cast_sub (by omega : 1≤2*M)]
    push_cast
    ring
  have hu : upper M k' = upper M k := by
    unfold upper k'
    rw [Nat.choose_symm (by omega : k≤2*M-1)]
  let T : ZMod (p^H) := (p:ZMod (p^H))^3 * M^2 * (upper M k:ZMod (p^H))^(degree a b)
  have left : (termBlock a b p M k:ZMod (p^H)) = T*BallotGamma.atZ V (k:ZMod (p^H)) := by
    have h := hV k (by omega)
    change (termBlock a b p M k:ZMod (p^H)) = T*((V.eval (k:ℤ):ℤ):ZMod (p^H)) at h
    simpa only [intEval_cast,Int.cast_natCast] using h
  have right : -(termBlock a b p M k:ZMod (p^H)) = T*BallotGamma.atZ V (k':ZMod (p^H)) := by
    have h := hV k' hk'
    rw [hu, show termBlock a b p M k' = -termBlock a b p M k from reflect_block a b p M k (by omega),
      Int.cast_neg] at h
    change -(termBlock a b p M k:ZMod (p^H)) = T*((V.eval (k':ℤ):ℤ):ZMod (p^H)) at h
    simpa only [intEval_cast,Int.cast_natCast] using h
  have harg1 : ((A*(c-x):ℤ):ZMod (p^H)) = (k:ZMod (p^H)) := by
    rw [show c-x=2*k by dsimp [c,x]; ring]
    push_cast
    linear_combination (k:ZMod (p^H))*hhalf
  have harg2 : ((A*(c- -x):ℤ):ZMod (p^H)) = (k':ZMod (p^H)) := by
    rw [show c- -x=2*(k':ℤ) by rw [hkc]; dsimp [c,x]; ring]
    push_cast
    linear_combination (k':ZMod (p^H))*hhalf
  have hodd : BallotGamma.atZ V (k:ZMod (p^H)) - BallotGamma.atZ V (k':ZMod (p^H)) =
      2*(x:ZMod (p^H))*((Q.eval (x^2):ℤ):ZMod (p^H)) := by
    have h := congrArg (fun b:ℤ => (b:ZMod (p^H))) (hQ x).2
    simp only [V',eval_comp,eval_mul,eval_C,eval_sub,eval_X] at h
    rw [Int.cast_sub,intEval_cast,intEval_cast,harg1,harg2] at h
    simpa only [Int.cast_mul,Int.cast_ofNat] using h
  have he : 2*(termBlock a b p M k:ZMod (p^H)) = 2*(T*(x:ZMod (p^H))*((Q.eval (x^2):ℤ):ZMod (p^H))) := by
    linear_combination left-right+T*hodd
  have un : (termBlock a b p M k:ZMod (p^H)) = T*(x:ZMod (p^H))*((Q.eval (x^2):ℤ):ZMod (p^H)) := by
    calc
      _ = (A:ZMod (p^H))*(2*(termBlock a b p M k:ZMod (p^H))) := by linear_combination -(termBlock a b p M k:ZMod (p^H))*hhalf
      _ = _ := by rw [he]; linear_combination (T*(x:ZMod (p^H))*((Q.eval (x^2):ℤ):ZMod (p^H)))*hhalf
  change termBlock a b p M k ≡ (p:ℤ)^3*(M:ℤ)^2*upper M k^(degree a b)*x*Q.eval (x^2) [ZMOD (p:ℤ)^H]
  rw [← Nat.cast_pow (α:=ℤ), ← ZMod.intCast_eq_intCast_iff]
  simpa only [Int.cast_mul,Int.cast_pow,Int.cast_natCast,T] using un

end
end BallotOdd
