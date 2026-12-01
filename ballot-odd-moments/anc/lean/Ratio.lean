import Ternary

/-!
Polynomial control of binomial rescaling at every odd prime.
The three-root and reflection argument here extends the argument in Islam
Mederov's A361889 proof (PR 50874). In residue characteristic three the
cubic interpolation term contributes an additional factor of three to
the difference of the two reflected products.
-/

namespace BallotOdd
open Finset Polynomial BallotGamma

private noncomputable def cubicLift (q : ℤ[X]) : ℤ[X] :=
  2 * (X^3 - X) + 3*q

private theorem cubicLift_eval {R : Type*} [CommRing R] (q : ℤ[X]) (x : R) :
    atZ (cubicLift q) x = 2*(x^3-x)+3*atZ q x := by
  simp [atZ, cubicLift]

/-- Separate the linear terms from the terms containing a pair or a triple.
The odd cubic contributes 12 a b (a-b) to their alternating sum. -/
private theorem ternary_dvd_defect {R : Type*} [CommRing R] (q : ℤ[X]) (a b : R) :
    (3:R) ∣ defect 3 (cubicLift q) a b := by
  let t (x : R) := atZ (cubicLift q) x
  let higher (x y z : R) := x*y+x*z+y*z+3*x*y*z
  let tdiff := higher (t a) (t (-b)) (t (b-a)) -
      higher (t (-a)) (t b) (t (a-b))
  let qdiff := atZ q a + atZ q (-b) + atZ q (b-a) -
      (atZ q (-a) + atZ q b + atZ q (a-b))
  have self (x y z : R) : triple 3 x y z = x+y+z+3*higher x y z := by
    dsimp [triple,higher]; ring
  have ht (x : R) : t x = 2*(x^3-x)+3*atZ q x := cubicLift_eval q x
  refine ⟨4*a*b*(a-b)+qdiff+tdiff,?_⟩
  simp only [defect,Int.cast_ofNat]
  change triple 3 (t a) (t (-b)) (t (b-a)) - triple 3 (t (-a)) (t b) (t (a-b)) = _
  rw [self,self]
  dsimp only [tdiff,qdiff]
  linear_combination (ht a) + (ht (-b)) + (ht (b-a)) - (ht (-a)) - (ht b) - (ht (a-b))

/-- The integer polynomial remaining after the extra ternary division vanishes
on all three diagonals, so their product still divides in the polynomial ring. -/
private theorem ternary_factor (q : ℤ[X]) (a : ℤ) :
    ∃ W : ℤ[X], ∀ b : ℤ, defect 3 (cubicLift q) a b = 3*(a*b*(a-b)*W.eval b) := by
  let g : (ℤ[X])[X] := defect 3 (cubicLift q) (C (X : ℤ[X])) X
  obtain ⟨u,hu⟩ : (3:(ℤ[X])[X]) ∣ g := ternary_dvd_defect q _ _
  have evalG (b : ℤ[X]) : g.eval b = defect 3 (cubicLift q) (X : ℤ[X]) b := by
    change (evalRingHom b) (defect 3 (cubicLift q) _ _) = _
    simp
  have eg0 : g.eval 0 = 0 := by rw [evalG]; simp [defect, triple]; ring
  have egX : g.eval (X:ℤ[X]) = 0 := by rw [evalG]; simp [defect, triple]; ring
  have egA : g.map (evalRingHom (0:ℤ)) = 0 := by
    change (mapRingHom (evalRingHom (0:ℤ))) (defect 3 (cubicLift q) _ _) = 0
    rw [hom_defect]
    simp [defect, triple]
    ring
  rw [hu, eval_mul] at eg0 egX
  rw [hu, Polynomial.map_mul] at egA
  have u0 : u.eval 0 = 0 := (mul_eq_zero.mp eg0).resolve_left (by simp)
  have ux : u.eval X = 0 := (mul_eq_zero.mp egX).resolve_left (by simp)
  have ua : u.map (evalRingHom (0:ℤ)) = 0 :=
    (mul_eq_zero.mp egA).resolve_left (by simp)
  obtain ⟨w,hw⟩ := BallotGamma.three_roots u u0 ux ua
  refine ⟨w.map (evalRingHom a), fun b => ?_⟩
  let f := (evalRingHom b).comp (mapRingHom (evalRingHom a))
  have hh := congrArg f (hu.trans (congrArg (fun v => 3*v) hw))
  change f (defect 3 (cubicLift q) _ _) = f _ at hh
  rw [hom_defect] at hh
  simpa [f,mul_assoc] using hh

/-- The factor d controls the constant residue of the interpolant. Its
reflected defect gains the full p^lambda, including the ternary exception. -/
private theorem ratio_of_interpolation (p H M : ℕ) (hp : p.Prime) (h3 : 3 ≤ p) (hH : 0<H)
    (d : ℤ) (q : ℤ[X]) (hd : (p:ℤ) ∣ d)
    (hq : ∀ u : ℕ,
      ((1+d*q.eval (u:ℤ) : ℤ) : ZMod (p^H)) = unitFactorial p H u ∧
      ((1+d*q.eval (-(u:ℤ)) : ℤ) : ZMod (p^H)) * unitFactorial p H u = 1)
    (hfactor : ∀ a : ℤ, ∃ W : ℤ[X], ∀ b : ℤ,
      d*defect d q a b = (p:ℤ)^(lambda p)*(a*b*(a-b)*W.eval b)) :
    ∃ J W : ℤ[X], (∀ k < 2*M, BallotFive.scales p H M J k) ∧
      ∀ k ≤ 2*M, let z : ZMod (p^H) := (J.eval (k:ℤ) : ℤ)
      (z-1 = (p:ZMod (p^H))^(lambda p) * (2*M:ℕ) * k * (2*M-k:ℕ) *
        ((W.eval (k:ℤ):ℤ):ZMod (p^H))) ∧ (z = ((J.eval ((2*M-k:ℕ):ℤ):ℤ):ZMod (p^H))) := by
  let a : ℤ := 2*M
  let T : ℤ[X] := deviation d q (C a) (-X) (X-C a)
  let S : ℤ[X] := deviation d q (-C a) X (C a-X)
  let J : ℤ[X] := 1+C d*T
  let I : ℤ[X] := 1+C d*S
  obtain ⟨W,hW⟩ := hfactor a
  have hu2 : IsUnit (2 : ZMod (p^H)) := by
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow (a:=2) hp hH).2
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  obtain ⟨v₂,h₂⟩ := hu2
  obtain ⟨s,hs⟩ := ZMod.intCast_surjective (↑(v₂⁻¹) : ZMod (p^H))
  have hhalf : (2 : ZMod (p^H))*(s:ℤ)=1 := by
    rw [hs, ← h₂, ← Units.val_mul, mul_inv_cancel]; rfl
  let V := J * halfInverse H s J
  let f (u : ℤ) : ℤ := 1+d*q.eval u
  have hJ (u : ℤ) : J.eval u = f a * f (-u) * f (u-a) := by
    simp only [J,T,eval_add,eval_one,eval_mul,eval_C,eval_deviation,eval_neg,eval_X,eval_sub]
    exact (triple_eq ..).symm
  have hI (u : ℤ) : I.eval u = f (-a) * f u * f (a-u) := by
    simp only [I,S,eval_add,eval_one,eval_mul,eval_C,eval_neg,eval_deviation,eval_X,eval_sub]
    exact (triple_eq ..).symm
  let h (u : ℕ) : ZMod (p^H) := unitFactorial p H u
  have hu (u : ℕ) : ((f (u:ℤ):ℤ):ZMod (p^H)) = h u := (hq u).1
  have hi (u : ℕ) : ((f (-(u:ℤ)):ℤ):ZMod (p^H)) * h u = 1 := (hq u).2
  have hab : a = ((2*M:ℕ):ℤ) := by simp [a]
  have Jval (k : ℕ) (hk : k≤2*M) : ((J.eval (k:ℤ):ℤ):ZMod (p^H)) =
      h (2*M) * ((f (-(k:ℤ)):ℤ):ZMod (p^H)) *
      ((f (-((2*M-k:ℕ):ℤ)):ℤ):ZMod (p^H)) := by
    have hneg : (k:ℤ)-a= -((2*M-k:ℕ):ℤ) := by dsimp [a]; omega
    rw [hJ,hneg,hab,Int.cast_mul,Int.cast_mul,hu]
  refine ⟨J,W*V,?_,?_⟩
  · intro k hk
    have sc := BallotScale.upper_lower_scale (H:=H) hp hk
      ((f (-(k:ℤ)):ℤ):ZMod (p^H)) ((f (-((2*M-k:ℕ):ℤ)):ℤ):ZMod (p^H))
      (hi k) (hi (2*M-k))
    unfold BallotFive.scales
    rw [Jval k hk.le]
    exact sc
  intro k hk
  let b : ℤ := k
  let c : ℕ := 2*M-k
  have hcz : (c:ℤ)=a-b := by dsimp [a,b,c]; omega
  let j : ZMod (p^H) := (J.eval b : ℤ)
  let j' : ZMod (p^H) := (I.eval b : ℤ)
  have hj : j = h (2*M) * ((f (-(k:ℤ)):ℤ):ZMod (p^H)) * ((f (-(c:ℤ)):ℤ):ZMod (p^H)) :=
    Jval k hk
  have hji : j' = ((f (-((2*M:ℕ):ℤ)):ℤ):ZMod (p^H)) * h k * h c := by
    dsimp only [j']; rw [hI,←hcz,hab,Int.cast_mul,Int.cast_mul,hu,hu]
  have hbase : j * h k * h c = h (2*M) := by
    rw [hj]
    calc
      _ = h (2*M) * (((f (-(k:ℤ)):ℤ):ZMod (p^H)) * h k) * (((f (-(c:ℤ)):ℤ):ZMod (p^H)) * h c) := by ring
      _ = _ := by rw [hi,hi,mul_one,mul_one]
  have hinv : j' * j=1 := by
    rw [hji]
    calc
      _ = ((f (-((2*M:ℕ):ℤ)):ℤ):ZMod (p^H)) * (j * h k * h c) := by ring
      _ = 1 := by rw [hbase,hi]
  have hsub : j - j' = (p:ZMod (p^H))^(lambda p) * (a:ZMod (p^H)) * (b:ZMod (p^H)) *
      ((a-b:ℤ):ZMod (p^H)) * ((W.eval b:ℤ):ZMod (p^H)) := by
    have hz : J.eval b - I.eval b = (p:ℤ)^(lambda p) * (a*b*(a-b)*W.eval b) := by
      rw [← hW b]
      simp only [J,I,T,S,eval_add,eval_one,eval_mul,eval_C,eval_deviation,
        eval_neg,eval_X,eval_sub,defect,atZ_int,Int.cast_id]
      ring
    have hcast := congrArg (Int.castRingHom (ZMod (p^H))) hz
    simp only [map_sub,map_mul,map_pow,Int.coe_castRingHom] at hcast
    dsimp only [j,j']; push_cast; push_cast at hcast; linear_combination hcast
  have hn : (j-1)^H=0 := by
    obtain ⟨e,he⟩ := hd
    have hdev : j-1 = (p:ZMod (p^H))*((e:ZMod (p^H))*(T.eval b:ℤ)) := by
      simp only [j,J,eval_add,eval_one,eval_mul,eval_C,Int.cast_add,Int.cast_one,
        Int.cast_mul,he,Int.cast_natCast]; ring
    rw [hdev,mul_pow]
    have hp0 : (p:ZMod (p^H))^H=0 := by exact_mod_cast ZMod.natCast_self (p^H)
    rw [hp0,zero_mul]
  let v : ZMod (p^H) := ((halfInverse H s J).eval b : ℤ)
  have hv : (j+1)*v=1 := half_inv s hhalf J b hn
  have hj1 : j-1 = (j-j')*j*v := by
    have hprod : (j-j')*j=(j-1)*(j+1) := by linear_combination -hinv
    rw [hprod,mul_assoc (j-1),hv,mul_one]
  constructor
  · change j-1 = _
    rw [hj1,hsub]
    simp only [eval_mul,Int.cast_mul]
    change _ = (p:ZMod (p^H))^(lambda p) * ((2*M:ℕ):ZMod (p^H)) *
      (k:ZMod (p^H)) * (c:ZMod (p^H)) * (((W.eval b:ℤ):ZMod (p^H))*((V.eval b:ℤ):ZMod (p^H)))
    rw [← Int.cast_natCast (R:=ZMod (p^H)) (2*M),←hab,← Int.cast_natCast (R:=ZMod (p^H)) c,hcz]
    have hV : ((V.eval b:ℤ):ZMod (p^H)) = j*v := by
      simp only [V,eval_mul,Int.cast_mul]; rfl
    rw [hV]; dsimp only [b]; push_cast; ring
  · change ((J.eval b:ℤ):ZMod (p^H)) = ((J.eval (c:ℤ):ℤ):ZMod (p^H))
    rw [hJ,hJ,hcz,show -(a-b)=b-a by ring,show a-b-a= -b by ring]
    push_cast; ring

/-- The large-prime case uses the integral unit-factorial interpolant of A361889. -/
theorem ratio_large (p H M : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hH : 0<H) :
    ∃ J W : ℤ[X], (∀ k < 2*M, BallotFive.scales p H M J k) ∧
      ∀ k ≤ 2*M, let z : ZMod (p^H) := (J.eval (k:ℤ) : ℤ)
      (z-1 = (p:ZMod (p^H))^(lambda p) * (2*M:ℕ) * k * (2*M-k:ℕ) *
        ((W.eval (k:ℤ):ℤ):ZMod (p^H))) ∧ (z = ((J.eval ((2*M-k:ℕ):ℤ):ℤ):ZMod (p^H))) := by
  have h3 : 3 ≤ p := by omega
  have hp3 : p ≠ 3 := by omega
  obtain ⟨q,hq⟩ := BallotGamma.approximation hp h5 hH
  apply ratio_of_interpolation p H M hp h3 hH ((p:ℤ)^3) q (dvd_pow_self _ (by decide)) hq
  intro a
  obtain ⟨W,hW⟩ := integer_defect ((p:ℤ)^3) q a
  exact ⟨W, fun b => by rw [hW]; simp [lambda,hp3]⟩

theorem ratio_from_ternary (p H M : ℕ) (hp : p.Prime) (h3 : 3 ≤ p) (hH : 0<H)
    (hternary : ∃ Q : ℤ[X], ∀ a : ℕ, let f (x : ℤ) := 1+6*(x^3-x)+9*Q.eval x
      ((f a:ℤ):ZMod (3^H)) = unitFactorial 3 H a ∧
      ((f (-(a:ℤ)):ℤ):ZMod (3^H))*unitFactorial 3 H a=1) :
    ∃ J W : ℤ[X], (∀ k < 2*M, BallotFive.scales p H M J k) ∧
      ∀ k ≤ 2*M, let z : ZMod (p^H) := (J.eval (k:ℤ) : ℤ)
      (z-1 = (p:ZMod (p^H))^(lambda p) * (2*M:ℕ) * k * (2*M-k:ℕ) *
        ((W.eval (k:ℤ):ℤ):ZMod (p^H))) ∧ (z = ((J.eval ((2*M-k:ℕ):ℤ):ℤ):ZMod (p^H))) := by
  by_cases hp3 : p=3
  · subst p
    obtain ⟨q,hq⟩ := hternary
    apply ratio_of_interpolation 3 H M hp h3 hH 3 (cubicLift q) (by norm_num)
    · intro u
      have form (x : ℤ) : 1+3*(cubicLift q).eval x = 1+6*(x^3-x)+9*q.eval x := by
        simp [cubicLift]; ring
      simpa only [form] using hq u
    · intro a
      obtain ⟨W,hW⟩ := ternary_factor q a
      exact ⟨W, fun b => by rw [hW]; norm_num [lambda]; ring⟩
  · have h5 : 5 ≤ p := by
      by_contra! h
      have : p=4 := by omega
      subst p
      norm_num at hp
    exact ratio_large p H M hp h5 hH

/-- Polynomial form of the relative binomial congruence for every odd prime. -/
theorem ratio (p H M : ℕ) (hp : p.Prime) (h3 : 3 ≤ p) (hH : 0<H) :
    ∃ J W : ℤ[X], (∀ k < 2*M, BallotFive.scales p H M J k) ∧
      ∀ k ≤ 2*M, let z : ZMod (p^H) := (J.eval (k:ℤ) : ℤ)
      (z-1 = (p:ZMod (p^H))^(lambda p) * (2*M:ℕ) * k * (2*M-k:ℕ) *
        ((W.eval (k:ℤ):ℤ):ZMod (p^H))) ∧ (z = ((J.eval ((2*M-k:ℕ):ℤ):ℤ):ZMod (p^H))) :=
  ratio_from_ternary p H M hp h3 hH (ternary_approx H hH)

private theorem upper_center (N : ℕ) (hN : 0<N) :
    BallotFive.upper N N = BallotFive.center N := by
  unfold BallotFive.center BallotFive.upper
  have h := (Nat.choose_symm (show N≤2*N-1 by omega)).symm
  rw [show 2*N-1-N = N-1 by omega] at h
  exact_mod_cast h

/-- Relative change of the central binomial factor, retaining its own valuation. -/
theorem central_step (p H M : ℕ) (hp : p.Prime) (h3 : 3≤p) (hH : 0<H) (hM : 0<M)
    (hD : (p:ℤ)^H ∣ (p:ℤ)^(lambda p)*((M:ℤ)^3*BallotFive.center M)) :
    (p:ℤ)^H ∣ BallotFive.center (p*M)-BallotFive.center M := by
  obtain ⟨J,W,sc,hratio⟩ := ratio p H M hp h3 hH
  have hsc := (sc M (by omega)).1
  rw [upper_center M hM, upper_center (p*M) (Nat.mul_pos hp.pos hM)] at hsc
  have hw := (hratio M (by omega)).1
  rw [show 2*M-M=M by omega] at hw
  have hzero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2
    (show ((p^H:ℕ):ℤ) ∣ (p:ℤ)^(lambda p)*((M:ℤ)^3*BallotFive.center M) by
      simpa using hD)
  rw [← Nat.cast_pow (α:=ℤ)]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
  push_cast at hzero hw ⊢
  rw [hsc]
  let C₀ : ZMod (p^H) := BallotFive.center M
  let j : ZMod (p^H) := (J.eval (M:ℤ):ℤ)
  let w : ZMod (p^H) := (W.eval (M:ℤ):ℤ)
  change j*C₀-C₀=0
  calc
    _ = (j-1)*C₀ := by ring
    _ = ((p:ZMod (p^H))^(lambda p)*((M:ZMod (p^H))^3*C₀))*(2*w) := by
      change (((J.eval (M:ℤ):ℤ):ZMod (p^H))-1)*C₀=_
      rw [hw]; dsimp [w]; ring
    _ = 0 := by rw [show (p:ZMod (p^H))^(lambda p)*((M:ZMod (p^H))^3*C₀)=0 from hzero,zero_mul]

#print axioms ratio
#print axioms central_step

end BallotOdd
