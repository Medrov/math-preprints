import BallotBase

/-! Scaling at indices divisible by the prime. The quotient polynomial is
made even about the midpoint. The argument follows the multiple-index part
of the pinned A361889 proof, with the degree and the prime exponent free. -/
namespace BallotOdd
open Finset Polynomial BallotFive

/-- The information about the factorial ratio used by both index ranges. -/
def RatioBound (p H M : ℕ) (J W : ℤ[X]) : Prop :=
  (∀ k < 2*M, scales p H M J k) ∧ ∀ k ≤ 2*M,
    let z : ZMod (p^H) := (J.eval (k:ℤ) : ℤ)
    (z-1 = (p:ZMod (p^H))^(lambda p) * (2*M:ℕ) * k * (2*M-k:ℕ) *
      ((W.eval (k:ℤ):ℤ):ZMod (p^H))) ∧ (z = ((J.eval ((2*M-k:ℕ):ℤ):ℤ):ZMod (p^H)))

theorem ratio_power (d p H M : ℕ) (J W : ℤ[X]) (hr : RatioBound p H M J W) :
    ∃ V : ℤ[X], ∀ k ≤ 2*M, let z : ZMod (p^H) := (J.eval (k:ℤ) : ℤ)
      (z^d-1 = (p:ZMod (p^H))^(lambda p) * (2*M:ℕ) * k * (2*M-k:ℕ) *
        ((V.eval (k:ℤ):ℤ):ZMod (p^H))) ∧
      (z = ((J.eval ((2*M-k:ℕ):ℤ):ℤ):ZMod (p^H))) := by
  refine ⟨W * ∑ i ∈ range d, J^i, fun k hk => ⟨?_, (hr.2 k hk).2⟩⟩
  rw [← mul_geom_sum, (hr.2 k hk).1]
  simp only [eval_mul,eval_finsetSum,eval_pow,Int.cast_mul,Int.cast_sum,Int.cast_pow]
  ring

private theorem scale_value (a b : ℕ) {p H M k : ℕ} {J : ℤ[X]} (h : scales p H M J k) :
    (term a b (p*M) (p*k) : ZMod (p^H)) =
      ((J.eval (k:ℤ) : ℤ) : ZMod (p^H))^(degree a b) * (term a b M k : ℤ) := by
  unfold term addend delta degree
  push_cast
  rw [h.1,h.2,←mul_add,←mul_sub,mul_pow,mul_pow,pow_add]
  ring

theorem multiple_shell (a b : ℕ) {p H M : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (J W : ℤ[X])
    (hS : ∀ k < 2*M, scales p H M J k)
    (hW : ∀ k ≤ 2*M, let z : ZMod (p^H) := (J.eval (k:ℤ) : ℤ)
      (z^(degree a b)-1 = (p:ZMod (p^H))^(lambda p) * (2*M:ℕ) * k * (2*M-k:ℕ) *
        ((W.eval (k:ℤ):ℤ):ZMod (p^H))) ∧
      (z = ((J.eval ((2*M-k:ℕ):ℤ):ℤ):ZMod (p^H)))):
    ∃ P : ℤ[X], ∀ k < M,
      term a b (p*M) (p*k) - term a b M k ≡
        (p:ℤ)^(lambda p) * M * k * (2*(M:ℤ)-k) * P.eval (((M:ℤ)-k)^2) * term a b M k
        [ZMOD (p:ℤ)^H] := by
  obtain ⟨A, _, hA⟩ := BallotGamma.parity_parts (W.comp (C (M:ℤ)-X))
  refine ⟨C (2:ℤ)*A, ?_⟩
  intro k hk
  let d := 2*M-k
  let z : ZMod (p^H) := (J.eval (k:ℤ) : ℤ)
  let K : ZMod (p^H) := (p:ZMod (p^H))^(lambda p) * M * k * d
  have hkle : k ≤ 2*M := by omega
  have hdle : d ≤ 2*M := Nat.sub_le _ _
  have hd : 2*M-d=k := by dsimp [d]; omega
  have hdz : (d:ℤ)=2*(M:ℤ)-k := by dsimp [d]; push_cast [Nat.cast_sub hkle]; ring
  have ha := (hW k hkle).1
  have ha' : z^(degree a b)-1 = 2*K*((W.eval (k:ℤ):ℤ):ZMod (p^H)) := by
    change z^(degree a b)-1 = (p:ZMod (p^H))^(lambda p) * (2*M:ℕ) * k * d * _ at ha
    push_cast at ha
    dsimp only [K]
    linear_combination ha
  have hb := (hW d hdle).1
  have hz := (hW k hkle).2
  change z = ((J.eval (d:ℤ):ℤ):ZMod (p^H)) at hz
  have hb' : z^(degree a b)-1 = 2*K*((W.eval (d:ℤ):ℤ):ZMod (p^H)) := by
    change ((J.eval (d:ℤ):ℤ):ZMod (p^H))^(degree a b)-1 =
      (p:ZMod (p^H))^(lambda p)*(2*M:ℕ)*d*(2*M-d:ℕ)*_ at hb
    rw [hd, ← hz] at hb
    push_cast at hb
    dsimp only [K]
    linear_combination hb
  have h2 : IsUnit (2 : ZMod (p^H)) := by
    exact (ZMod.isUnit_iff_coprime 2 (p^H)).2
      ((hp.odd_of_ne_two (by omega)).coprime_two_left.pow_right H)
  have hs : z^(degree a b)-1 = K*(((W.eval (k:ℤ):ℤ):ZMod (p^H)) + ((W.eval (d:ℤ):ℤ):ZMod (p^H))) := by
    apply h2.mul_left_cancel
    linear_combination ha'+hb'
  have ep : W.eval (k:ℤ) + W.eval (d:ℤ) =
      (C (2:ℤ)*A).eval (((M:ℤ)-k)^2) := by
    have e := (hA ((M:ℤ)-k)).1
    simp only [eval_comp,eval_sub,eval_C,eval_X] at e
    rw [show (M:ℤ)-(M-k)=k by ring, show (M:ℤ)- -(M-k)=(d:ℤ) by rw [hdz]; ring] at e
    simpa only [eval_mul,eval_C] using e
  have epr := congrArg (Int.castRingHom (ZMod (p^H))) ep
  change ((W.eval (k:ℤ) + W.eval (d:ℤ) : ℤ) : ZMod (p^H)) = _ at epr
  rw [Int.cast_add] at epr
  rw [epr] at hs
  have he := scale_value a b (hS k (by omega))
  change (term a b (p*M) (p*k) : ZMod (p^H)) = z^(degree a b)*(term a b M k : ℤ) at he
  rw [show (p:ℤ)^H=((p^H:ℕ):ℤ) by norm_cast, ← ZMod.intCast_eq_intCast_iff]
  push_cast
  dsimp only [K] at hs
  have hdR : (d : ZMod (p^H)) = 2*(M : ZMod (p^H))-k := by
    dsimp only [d]
    rw [Nat.cast_sub hkle, Nat.cast_mul, Nat.cast_ofNat]
  rw [hdR] at hs
  linear_combination he + (term a b M k : ZMod (p^H))*hs

end BallotOdd
