import Mathlib

/-!
# Supercongruences for normalized odd moments of ballot numbers

Islam Mederov

This file collects the Lean sources accompanying Theorem 1.1 in a single module.
Search for 'theorem paper_theorem' for the full statement and 'theorem at_three'
for the specialization to the prime 3. The final examples check sharpness at 3.

To verify the file, place it in a Mathlib project using Lean 4.33.1 and
Mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474, then run

    lake env lean BallotOddMomentsProof.lean

The original source credits appear in the corresponding sections.
OpenAI Codex assisted with the formalization and its verification.
-/

-- BallotBase.lean

/-! Common arithmetic, binomial scaling, and weighted Gaussian-binomial divisibility.
Extracted from Islam Mederov's proof of A361889 at commit
ec453d6c49ad116efb557223222ebc7b6e6bae2e of lefttosolve2/open-math-agents.
The original sections below retain the upstream credits. Internal helpers used
across files in the present proof are exposed as ordinary declarations.
-/
-- GammaAPI.lean
section
namespace BallotGamma

open Finset Polynomial

/-- Product of normalized unit factors in the factorial of p*a. -/
def unitFactorial (p H a : ℕ) : ZMod (p^H) :=
  ∏ i ∈ range a, ∏ j ∈ Ico 1 p, (1 + (p : ZMod (p^H)) * i * (j : ZMod (p^H))⁻¹)

/-- A single integral polynomial simultaneously represents unit factorials and their inverses. -/
def Approximation (p H : ℕ) : Prop :=
  ∃ Q : ℤ[X], ∀ a : ℕ,
    ((1 + (p : ℤ)^3 * Q.eval (a:ℤ) : ℤ) : ZMod (p^H)) = unitFactorial p H a ∧
    ((1 + (p : ℤ)^3 * Q.eval (-(a:ℤ)) : ℤ) : ZMod (p^H)) * unitFactorial p H a = 1

end BallotGamma
end

-- DiscreteProduct.lean
section
/-! Polynomial interpolation for the strictly nested sums in the expansion of
a product of unit factorial terms. The interpolation uses Newton's binomial
basis and the hockey-stick identity. -/
namespace A361889Discrete

open Finset Polynomial

/-- Total degree of the strictly nested sum corresponding to a word. -/
def order : List ℕ → ℕ
  | [] => 0
  | d :: ds => order ds + d + 1

/-- Strictly nested power sums, with the outermost power first. -/
def nested : List ℕ → ℕ → ℤ
  | [], _ => 1
  | d :: ds, n => ∑ i ∈ range n, (i : ℤ)^d * nested ds i

inductive Newton (D : ℕ) : (ℕ → ℤ) → Prop
  | basis (k : ℕ) (hk : k ≤ D) : Newton D (fun n : ℕ => (n.choose k : ℤ))
  | add {f g : ℕ → ℤ} (hf : Newton D f) (hg : Newton D g) :
      Newton D (fun n => f n + g n)
  | scale (z : ℤ) {f : ℕ → ℤ} (hf : Newton D f) :
      Newton D (fun n => z * f n)

theorem times_one {D : ℕ} {f : ℕ → ℤ} (hf : Newton D f) :
    Newton (D+1) (fun n : ℕ => (n : ℤ) * f n) := by
  induction hf with
  | basis k hk =>
    have he (n : ℕ) : (n : ℤ) * n.choose k =
        k * (n.choose k : ℤ) + ((k : ℤ)+1) * n.choose (k+1) := by
      have h := Nat.add_one_mul_choose_eq n k
      rw [Nat.choose_succ_succ] at h
      have hz : ((n : ℤ)+1) * n.choose k =
          ((n.choose k : ℤ) + n.choose (k+1)) * ((k : ℤ)+1) := by exact_mod_cast h
      linear_combination hz
    simpa only [he] using
      Newton.add (Newton.scale (k : ℤ) (Newton.basis k (show k ≤ D+1 by omega)))
        (Newton.scale ((k : ℤ)+1) (Newton.basis (k+1) (show k+1 ≤ D+1 by omega)))
  | add _ _ ih₁ ih₂ => simpa only [mul_add] using Newton.add ih₁ ih₂
  | scale z _ ih => simpa only [mul_left_comm] using Newton.scale z ih

theorem times_power {D : ℕ} {f : ℕ → ℤ} (hf : Newton D f) (d : ℕ) :
    Newton (D+d) (fun n : ℕ => (n : ℤ)^d * f n) := by
  induction d with
  | zero => simpa using hf
  | succ d ih =>
    convert times_one ih using 1
    · omega
    · funext n
      simp only [pow_succ]
      ring

theorem prefix_sum {D : ℕ} {f : ℕ → ℤ} (hf : Newton D f) :
    Newton (D+1) (fun n : ℕ => ∑ i ∈ range n, f i) := by
  induction hf with
  | basis k hk =>
    have hockey (n : ℕ) : (∑ i ∈ range n, (i.choose k : ℤ)) = n.choose (k+1) := by
      induction n with
      | zero => simp
      | succ n ih => rw [sum_range_succ, ih, Nat.choose_succ_succ, Nat.cast_add]; ring
    simpa only [hockey] using Newton.basis (k+1) (show k+1 ≤ D+1 by omega)
  | add _ _ ih₁ ih₂ => simpa only [sum_add_distrib] using Newton.add ih₁ ih₂
  | scale z _ ih => simpa only [← mul_sum] using Newton.scale z ih

theorem nested_newton (ds : List ℕ) : Newton (order ds) (nested ds) := by
  induction ds with
  | nil => simpa only [order, nested, Nat.choose_zero_right, Nat.cast_one]
      using Newton.basis 0 (show 0 ≤ 0 by decide)
  | cons d ds ih => exact prefix_sum (times_power ih d)

theorem interpolation {D : ℕ} {f : ℕ → ℤ} (hf : Newton D f) :
    ∃ P : ℤ[X], P.natDegree ≤ D ∧
      ∀ n : ℕ, P.eval (n : ℤ) = (D.factorial : ℤ) * f n := by
  induction hf with
  | basis k hk =>
    obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial hk
    refine ⟨C (c : ℤ) * descPochhammer ℤ k, ?_, ?_⟩
    · calc
        _ ≤ (C (c : ℤ)).natDegree + (descPochhammer ℤ k).natDegree := natDegree_mul_le
        _ ≤ D := by simpa [descPochhammer_natDegree] using hk
    · intro n
      rw [eval_mul, eval_C, descPochhammer_eval_eq_descFactorial,
        Nat.descFactorial_eq_factorial_mul_choose, hc]
      push_cast
      ring
  | add _ _ ih₁ ih₂ =>
    obtain ⟨P, hP, eP⟩ := ih₁
    obtain ⟨Q, hQ, eQ⟩ := ih₂
    refine ⟨P+Q, (natDegree_add_le _ _).trans (max_le hP hQ), ?_⟩
    intro n
    simp only [eval_add, eP, eQ, mul_add]
  | scale z _ ih =>
    obtain ⟨P, hP, eP⟩ := ih
    refine ⟨C z * P, ?_, ?_⟩
    · calc
        _ ≤ (C z).natDegree + P.natDegree := natDegree_mul_le
        _ ≤ D := by simpa using hP
    · intro n
      rw [eval_mul, eval_C, eP]
      ring

/-- A single factorial clears the coefficients of the nested sum, regardless
of its depth. Each integration adds one to the total degree. -/
theorem nested_interpolation (ds : List ℕ) :
    ∃ P : ℤ[X], P.natDegree ≤ order ds ∧
      ∀ n : ℕ, P.eval (n : ℤ) = ((order ds).factorial : ℤ) * nested ds n :=
  interpolation (nested_newton ds)

theorem order_eq (w : List ℕ) : order w = w.sum + w.length := by
  induction w with
  | nil => rfl
  | cons d w iw => simp only [order, iw, List.sum_cons, List.length_cons]; omega

def weight (w : List ℕ) : ℕ := (w.map (max 3)).sum

def wordValue (p H : ℕ) (t : ℕ → ℤ) (w : List ℕ) (n : ℕ) : ZMod (p^H) :=
  (p : ZMod (p^H))^(weight w) * (((w.map t).prod : ℤ) : ZMod (p^H)) * (nested w n : ℤ)

theorem word_polynomial {p H : ℕ} (hp : p.Prime) (t : ℕ → ℤ) (w : List ℕ)
    (hw : padicValNat p (order w).factorial + 3 ≤ weight w) :
    ∃ Q : ℤ[X], ∀ n : ℕ, wordValue p H t w n =
      (p : ZMod (p^H))^3 * ((Q.eval (n : ℤ) : ℤ) : ZMod (p^H)) := by
  let D := (order w).factorial
  let v := D.factorization p
  let u := D / p^v
  have hD : D ≠ 0 := Nat.factorial_ne_zero _
  have hu : p^v * u = D := Nat.ordProj_mul_ordCompl_eq_self D p
  have hc : u.Coprime (p^H) := (Nat.coprime_ordCompl hp hD).symm.pow_right H
  have e : v+3 ≤ weight w := by
    simpa [v, D, Nat.factorization_def _ hp] using hw
  let a := weight w - (v+3)
  have he : weight w = 3+a+v := by dsimp [a]; omega
  obtain ⟨P, _, ev⟩ := nested_interpolation w
  obtain ⟨y, hy⟩ := ZMod.intCast_surjective ((u : ZMod (p^H))⁻¹)
  refine ⟨C ((p : ℤ)^a * (w.map t).prod * y) * P, ?_⟩
  intro n
  have heval : ((P.eval (n : ℤ) : ℤ) : ZMod (p^H)) =
      (p : ZMod (p^H))^v * u * (nested w n : ℤ) := by
    rw [ev n]
    change (((D : ℤ) * nested w n : ℤ) : ZMod (p^H)) = _
    rw [← hu]
    push_cast
    rfl
  have hi := ZMod.mul_inv_of_unit (u : ZMod (p^H)) ((ZMod.isUnit_iff_coprime _ _).2 hc)
  simp only [wordValue, eval_mul, eval_C, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
    hy, heval, he, pow_add]
  linear_combination -((p : ZMod (p^H))^3*(p : ZMod (p^H))^a*
    (p : ZMod (p^H))^v*((w.map t).prod : ℤ)*(nested w n : ℤ))*hi

def layers (p H : ℕ) (t : ℕ → ℤ) : ℕ → List ℕ → ℕ → ZMod (p^H)
  | 0,w,n => wordValue p H t w n
  | s+1,w,n => ∑ d ∈ Ico 1 p, layers p H t s (w ++ [d]) n

theorem layers_polynomial {p H : ℕ} (hp : p.Prime) (t : ℕ → ℤ)
    (hb : ∀ w : List ℕ, w ≠ [] → padicValNat p (order w).factorial + 3 ≤ weight w)
    (s : ℕ) (w : List ℕ) (hs : s ≠ 0 ∨ w ≠ []) :
    ∃ Q : ℤ[X], ∀ n : ℕ, layers p H t s w n =
      (p : ZMod (p^H))^3 * ((Q.eval (n : ℤ) : ℤ) : ZMod (p^H)) := by
  induction s generalizing w with
  | zero => exact word_polynomial hp t w (hb w (hs.resolve_left (by simp)))
  | succ s ih =>
    classical
    have hd (d : ℕ) := ih (w++[d]) (Or.inr (by simp))
    choose Q hQ using hd
    refine ⟨∑ d ∈ Ico 1 p, Q d, ?_⟩
    intro n
    simp only [layers, hQ, eval_finsetSum, Int.cast_sum, mul_sum]

def factorTerm (p H : ℕ) (t : ℕ → ℤ) (d : ℕ) (n : ℕ) : ZMod (p^H) :=
  (p : ZMod (p^H))^(max 3 d) * (t d : ℤ) * (n : ZMod (p^H))^d

theorem cons_step {p H : ℕ} (t : ℕ → ℤ) (s d : ℕ) (w : List ℕ) (n : ℕ) :
    layers p H t s (d::w) (n+1) =
      layers p H t s (d::w) n + factorTerm p H t d n * layers p H t s w n := by
  induction s generalizing w with
  | zero =>
    simp only [layers, wordValue, nested, sum_range_succ, weight, List.map_cons, List.sum_cons,
      List.prod_cons, pow_add, Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_natCast,
      factorTerm]
    ring
  | succ s ih =>
    simp only [layers, List.cons_append, ih, sum_add_distrib, mul_sum]

theorem layer_step {p H : ℕ} (t : ℕ → ℤ) (s n : ℕ) :
    layers p H t (s+1) [] (n+1) = layers p H t (s+1) [] n +
      (∑ d ∈ Ico 1 p, factorTerm p H t d n) * layers p H t s [] n := by
  simp only [layers, List.nil_append, cons_step, sum_add_distrib, sum_mul]

theorem layer_at_zero {p H : ℕ} (t : ℕ → ℤ) (s : ℕ) (w : List ℕ)
    (hw : w ≠ [] ∨ s ≠ 0) : layers p H t s w 0 = 0 := by
  induction s generalizing w with
  | zero =>
    cases w with
    | nil => simp at hw
    | cons d ds => simp [layers, wordValue, nested]
  | succ s ih => simp [layers, fun d => ih (w++[d]) (Or.inl (by simp))]

theorem weight_length (w : List ℕ) : w.length ≤ weight w := by
  induction w with
  | nil => simp [weight]
  | cons d w ih =>
    simp only [weight, List.map_cons, List.sum_cons, List.length_cons] at *
    omega

theorem layer_vanish {p H : ℕ} (t : ℕ → ℤ) (s : ℕ) (w : List ℕ) (n : ℕ)
    (hw : H ≤ s + w.length) : layers p H t s w n = 0 := by
  induction s generalizing w with
  | zero =>
    have h : H ≤ weight w := by simpa using hw.trans (by simpa using weight_length w)
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le h
    simp only [layers, wordValue, ha, pow_add, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]
  | succ s ih =>
    apply sum_eq_zero
    intro d hd
    apply ih
    simp only [List.length_append, List.length_cons, List.length_nil] at *
    omega

theorem positive_product {p H : ℕ} (hp : p.Prime) (t : ℕ → ℤ)
    (hb : ∀ w : List ℕ, w ≠ [] → padicValNat p (order w).factorial + 3 ≤ weight w)
    (B : ZMod (p^H) → ZMod (p^H))
    (hB : ∀ n : ℕ, B n = 1 + ∑ d ∈ Ico 1 p, factorTerm p H t d n) :
    ∃ Q : ℤ[X], ∀ n : ℕ,
      1 + (p : ZMod (p^H))^3 * ((Q.eval (n : ℤ) : ℤ) : ZMod (p^H)) =
        ∏ i ∈ range n, B (i : ZMod (p^H)) := by
  classical
  let L (j n : ℕ) := layers p H t j [] n
  let total (n : ℕ) := ∑ j ∈ range (H+1), L j n
  have hL (n : ℕ) : L 0 n = 1 := by simp [L, layers, wordValue, nested, weight]
  have dec (n : ℕ) : total n = 1 + ∑ j ∈ range H, L (j+1) n := by
    dsimp only [total]
    rw [sum_range_succ', hL, add_comm]
  have low (n : ℕ) : total n = ∑ j ∈ range H, L j n := by
    dsimp only [total]
    rw [sum_range_succ, show L H n = 0 by exact layer_vanish t H [] n (by simp), add_zero]
  have step (n : ℕ) : total (n+1) = B n * total n := by
    calc
      total (n+1) = 1 + ∑ j ∈ range H, (L (j+1) n +
          (∑ d ∈ Ico 1 p, factorTerm p H t d n) * L j n) := by
        rw [dec]
        exact congrArg (1+·) (sum_congr rfl fun j _ => layer_step t j n)
      _ = total n + (∑ d ∈ Ico 1 p, factorTerm p H t d n) * total n := by
        rw [sum_add_distrib, ← mul_sum, ← add_assoc, ← dec n, ← low n]
      _ = B n * total n := by rw [hB]; ring
  have total_eq (n : ℕ) : total n = ∏ i ∈ range n, B (i : ZMod (p^H)) := by
    induction n with
    | zero =>
      rw [dec]
      simp only [range_zero, prod_empty, add_eq_left]
      exact sum_eq_zero (fun j _ => layer_at_zero t (j+1) [] (Or.inr (by omega)))
    | succ n ih =>
      rw [step, ih, prod_range_succ, mul_comm]
  have repr (j : ℕ) := layers_polynomial (H := H) hp t hb (j+1) [] (Or.inl (by omega))
  choose Q hQ using repr
  refine ⟨∑ j ∈ range H, Q j, ?_⟩
  intro n
  rw [← total_eq n, dec]
  simp only [eval_finsetSum, Int.cast_sum, mul_sum, L, hQ]

/-- The finite product and its reflected inverse have the same integral
polynomial representative. The two arithmetic inputs describe the coefficients
of the single factor and the valuation bound for the factorial of a word. -/
theorem reflected_product {p H : ℕ} (hp : p.Prime) (t : ℕ → ℤ)
    (hb : ∀ w : List ℕ, w ≠ [] →
      padicValNat p (w.sum+w.length).factorial + 3 ≤ (w.map (max 3)).sum)
    (B : ZMod (p^H) → ZMod (p^H))
    (hB : ∀ n : ℕ, B n = 1 + ∑ d ∈ Ico 1 p,
      (p : ZMod (p^H))^(max 3 d) * (t d : ℤ) * (n : ZMod (p^H))^d)
    (href : ∀ z : ZMod (p^H), B (-1-z) = B z) :
    ∃ Q : ℤ[X], ∀ a : ℕ,
      ((1+(p : ℤ)^3 * Q.eval (a:ℤ) : ℤ) : ZMod (p^H)) =
        ∏ i ∈ range a, B (i : ZMod (p^H)) ∧
      ((1+(p : ℤ)^3 * Q.eval (-(a:ℤ)) : ℤ) : ZMod (p^H)) *
        (∏ i ∈ range a, B (i : ZMod (p^H))) = 1 := by
  let _ : NeZero (p^H) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨Q, hQ⟩ := positive_product hp t (fun w hw => by
    simpa only [order_eq, weight] using hb w hw) B hB
  let A (z : ZMod (p^H)) := 1+(p : ZMod (p^H))^3*(Q.map (Int.castRingHom _)).eval z
  have ev (z : ℤ) : ((1+(p : ℤ)^3 * Q.eval z : ℤ) : ZMod (p^H)) = A (z : ZMod (p^H)) := by
    dsimp [A]
    rw [show (z : ZMod (p^H)) = (Int.castRingHom _) z by rfl, eval_map_apply]
    push_cast
    rfl
  have pos (a : ℕ) : A (a : ZMod (p^H)) = ∏ i ∈ range a, B (i : ZMod (p^H)) := by
    have ea := ev (a : ℤ)
    rw [Int.cast_natCast] at ea
    push_cast at ea
    exact ea.symm.trans (hQ a)
  have step (z : ZMod (p^H)) : A (z+1) = A z * B z := by
    obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective z
    rw [← Nat.cast_succ, pos, pos, prod_range_succ]
  have neg (a : ℕ) : A (-(a : ZMod (p^H))) * (∏ i ∈ range a, B (i : ZMod (p^H))) = 1 := by
    induction a with
    | zero =>
      have h := pos 0
      rw [Nat.cast_zero, neg_zero, prod_range_zero, mul_one]
      rw [Nat.cast_zero, prod_range_zero] at h
      exact h
    | succ a ih =>
      have eqA := step (-1-(a : ZMod (p^H)))
      rw [href, show -1-(a : ZMod (p^H))+1 = -a by ring] at eqA
      rw [Nat.cast_succ, show -((a : ZMod (p^H))+1) = -1-a by ring, prod_range_succ]
      calc
        _ = (A (-1-(a : ZMod (p^H))) * B a) * ∏ i ∈ range a, B (i : ZMod (p^H)) := by ring
        _ = 1 := by rw [← eqA]; exact ih
  refine ⟨Q, fun a => ⟨?_, ?_⟩⟩
  · rw [ev, Int.cast_natCast]
    exact pos a
  · rw [ev, Int.cast_neg, Int.cast_natCast]
    exact neg a

end A361889Discrete
end

-- BlockPolynomial.lean
section
namespace BallotBlock

open Finset Polynomial

noncomputable section

def block (p H : ℕ) : (ZMod (p^H))[X] :=
  ∏ j ∈ Ico 1 p, (1 + C ((p : ZMod (p^H)) * (j : ZMod (p^H))⁻¹) * X)

def G (p : ℕ) : ℤ[X] := ∏ j ∈ Ico 1 p, (X + C (j : ℤ))

def den (p H : ℕ) : ZMod (p^H) := ∏ j ∈ Ico 1 p, (j : ZMod (p^H))⁻¹

theorem reflect_product {R : Type*} [CommRing R] {p : ℕ}
    (hp : Odd p) (x : R) :
    (∏ j ∈ Ico 1 p, (-(p : R)-x+j)) = ∏ j ∈ Ico 1 p, (x+j) := by
  have he : Even (p-1) := by obtain ⟨k,h⟩ := hp; exact ⟨k,by omega⟩
  calc
    _ = ∏ j ∈ Ico 1 p, -(x+((p-j : ℕ) : R)) := by
      apply prod_congr rfl
      intro j hj
      rw [Nat.cast_sub (mem_Ico.1 hj).2.le]; ring
    _ = ∏ j ∈ Ico 1 p, (x+((p-j : ℕ) : R)) := by
      rw [prod_neg,Nat.card_Ico,he.neg_one_pow,one_mul]
    _ = _ := by simpa using Finset.prod_Ico_reflect (fun j : ℕ => x+(j : R)) 1 (Nat.le_succ p)

theorem G_quadratic {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) : (p : ℤ) ∣ (G p).coeff 2 := by
  have := Fact.mk hp
  have hnear : (∏ j ∈ range p, (X+C (j : ZMod p))) = ∏ x : ZMod p, (X+C x) := by
    exact prod_nbij' (fun k : ℕ => (k : ZMod p)) (fun x : ZMod p => x.val) (by simp)
      (fun x _ => mem_range.2 (ZMod.val_lt x)) (fun k hk => ZMod.val_cast_of_lt (mem_range.1 hk))
      (fun x _ => ZMod.natCast_zmod_val x) (fun _ _ => rfl)
  have hall : (∏ x : ZMod p, (X+C x)) = ∏ x : ZMod p, (X-C x) := by
    calc
      _ = ∏ x : ZMod p, (X-C ((Equiv.neg (ZMod p)) x)) := by
        apply prod_congr rfl
        intro x _
        change X+C x = X-C (-x)
        rw [map_neg,sub_neg_eq_add]
      _ = _ := Equiv.prod_comp (Equiv.neg (ZMod p)) (fun x => X-C x)
  have hr : (X^p-X : (ZMod p)[X]).roots = univ.val := by
    simpa [ZMod.card] using FiniteField.roots_X_pow_card_sub_X (ZMod p)
  have hmon : (X^p-X : (ZMod p)[X]).Monic := by
    apply monic_X_pow_sub
    simpa using hp.one_lt
  have hpoly := (GaloisField.splits_zmod_X_pow_sub_X p).eq_prod_roots_of_monic hmon
  rw [hr] at hpoly
  change (X^p-X : (ZMod p)[X]) = ∏ x : ZMod p, (X-C x) at hpoly
  rw [← hall,← hnear,range_eq_Ico,prod_eq_prod_Ico_succ_bot hp.pos] at hpoly
  have hh : X*(G p).map (Int.castRingHom (ZMod p)) = X^p-X := by
    simpa [G,Polynomial.map_prod] using hpoly.symm
  have hcf := congrArg (fun f : (ZMod p)[X] => f.coeff (2+1)) hh
  simp only [coeff_X_mul,coeff_map,coeff_sub,coeff_X_pow,coeff_X] at hcf
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
  simpa [show 2+1 ≠ p by omega,show p ≠ 2+1 by omega] using hcf

theorem taylor3 (f : ℤ[X]) (x : ℤ) :
    f.eval x = f.coeff 0 + x*f.coeff 1 + x^2*f.coeff 2 + x^3*f.divX.divX.divX.eval x := by
  have aux (g : ℤ[X]) : g.eval x = g.divX.eval x*x+g.coeff 0 := by
    simpa using congrArg (Polynomial.eval x) (divX_mul_X_add g).symm
  have h₀ := aux f
  have h₁ := aux f.divX
  have h₂ := aux f.divX.divX
  simp only [coeff_divX] at h₁ h₂
  linear_combination h₀+x*h₁+x^2*h₂

theorem G_linear {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) : (p : ℤ)^2 ∣ (G p).coeff 1 := by
  have hr := reflect_product (R := ℤ) (hp.odd_of_ne_two (by omega)) 0
  have he : (G p).eval (-(p : ℤ)) = (G p).coeff 0 := by
    rw [coeff_zero_eq_eval_zero]
    simpa [G,eval_prod] using hr
  obtain ⟨c,hc⟩ := G_quadratic hp h5
  have ht := taylor3 (G p) (-(p : ℤ))
  rw [he,hc] at ht
  refine ⟨c - (G p).divX.divX.divX.eval (-(p : ℤ)),?_⟩
  apply mul_left_cancel₀ (show (p : ℤ) ≠ 0 by exact_mod_cast hp.ne_zero)
  linear_combination ht

theorem G_scaled {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (d : ℕ) (hd : 0 < d) :
    (p : ℤ)^(max 3 d) ∣ (p : ℤ)^d*(G p).coeff d := by
  rcases (by omega : d=1 ∨ d=2 ∨ 3 ≤ d) with rfl|rfl|hd'
  · obtain ⟨c,hc⟩ := G_linear hp h5
    exact ⟨c,by rw [hc]; norm_num; ring⟩
  · obtain ⟨c,hc⟩ := G_quadratic hp h5
    exact ⟨c,by rw [hc]; norm_num; ring⟩
  · rw [max_eq_right hd']; exact dvd_mul_right _ _

theorem inv_mul {p H j : ℕ} (hp : p.Prime) (hj : j ∈ Ico 1 p) :
    (j : ZMod (p^H))⁻¹*(j : ZMod (p^H))=1 := by
  rw [mul_comm]
  exact ZMod.coe_mul_inv_eq_one j <| Nat.Coprime.pow_right H
    (Nat.coprime_of_lt_prime (by have := (mem_Ico.1 hj).1; omega) (mem_Ico.1 hj).2 hp).symm

def scale (p H : ℕ) : ℤ[X] →+* (ZMod (p^H))[X] :=
  eval₂RingHom (C.comp (Int.castRingHom _)) (C (p : ZMod (p^H)) * X)

theorem scale_C (p H : ℕ) (a : ℤ) : scale p H (C a) = C (a : ZMod (p^H)) := by
  simp [scale]

theorem scale_X (p H : ℕ) : scale p H X = C (p : ZMod (p^H))*X := by
  simp [scale]

theorem block_G {p H : ℕ} (hp : p.Prime) :
    block p H = C (den p H) * scale p H (G p) := by
  simp only [block,den,G,map_prod,map_add,scale_C,scale_X, Int.cast_natCast,
    ← Finset.prod_mul_distrib]
  apply prod_congr rfl
  intro j hj
  have hu : (C (j : ZMod (p^H))⁻¹ : (ZMod (p^H))[X])*C (j : ZMod (p^H)) = 1 := by
    rw [← map_mul,inv_mul hp hj,map_one]
  rw [map_mul,mul_add,hu]
  ring

theorem G_degree {p : ℕ} (hp : 0 < p) : (G p).natDegree < p := by
  have h : (G p).natDegree ≤ (Ico 1 p).card := by
    apply (natDegree_prod_le _ _).trans
    calc
      _ ≤ ∑ _j ∈ Ico 1 p, 1 := Finset.sum_le_sum (fun j _ => (natDegree_X_add_C (j : ℤ)).le)
      _ = _ := by simp
  rw [Nat.card_Ico] at h
  omega

theorem block_expansion {p H : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (_hH : 0 < H) :
    ∃ t : ℕ → ℤ, block p H = 1 + ∑ d ∈ Ico 1 p,
      C (((p : ℤ)^(max 3 d) * t d : ℤ) : ZMod (p^H)) * X^d := by
  classical
  have : NeZero (p^H) := ⟨pow_ne_zero H hp.ne_zero⟩
  let q (d : ℕ) := if hd : 0 < d then Classical.choose (G_scaled hp h5 d hd) else 0
  let D := den p H
  refine ⟨fun d => (D.val : ℤ)*q d,?_⟩
  have hc (d : ℕ) (hd : 0 < d) : (p : ℤ)^d * (G p).coeff d = (p : ℤ)^(max 3 d)*q d := by
    simpa [q,hd] using Classical.choose_spec (G_scaled hp h5 d hd)
  have hc0 : D*((G p).coeff 0 : ZMod (p^H)) = 1 := by
    rw [coeff_zero_eq_eval_zero]
    simp only [G,eval_prod,eval_add,eval_X,eval_C,zero_add,Int.cast_prod,Int.cast_natCast,D,den,
      ← Finset.prod_mul_distrib]
    exact prod_eq_one (fun j hj => inv_mul hp hj)
  rw [block_G hp]
  nth_rw 1 [(G p).as_sum_range_C_mul_X_pow' (G_degree hp.pos)]
  rw [map_sum,Finset.mul_sum,range_eq_Ico,sum_eq_sum_Ico_succ_bot hp.pos]
  simp only [map_mul,scale_C,scale_X,map_pow,pow_zero,mul_one]
  rw [← map_mul,hc0,map_one]
  congr 1
  apply Finset.sum_congr rfl
  intro d hd
  have he := congrArg (Int.castRingHom (ZMod (p^H))) (hc d (mem_Ico.1 hd).1)
  change (((p : ℤ)^d*(G p).coeff d : ℤ) : ZMod (p^H)) =
    (((p : ℤ)^(max 3 d)*q d : ℤ) : ZMod (p^H)) at he
  push_cast at he ⊢
  rw [ZMod.natCast_zmod_val]
  rw [mul_pow,← C_pow,show (p : ZMod (p^H))^(max 3 d)*(D*q d) =
      D*((p : ZMod (p^H))^d*(G p).coeff d) by rw [mul_left_comm,← he]]
  simp only [map_mul]
  ring

/-- An integral lift with constant coefficient exactly one and the prescribed divisibility. -/
theorem exists_integer_lift {p H : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hH : 0 < H) :
    ∃ F : ℤ[X], F.map (Int.castRingHom (ZMod (p^H))) = block p H ∧ F.coeff 0 = 1 ∧
      ∀ d : ℕ, 0 < d → (p : ℤ)^(max 3 d) ∣ F.coeff d := by
  obtain ⟨t,ht⟩ := block_expansion hp h5 hH
  let F : ℤ[X] := 1 + ∑ d ∈ Ico 1 p, C ((p : ℤ)^(max 3 d)*t d) * X^d
  refine ⟨F,?_,?_,?_⟩
  · rw [ht]; simp [F,Polynomial.map_sum]
  · simp [F,finsetSum_coeff]
  · intro d hd
    have hcoeff : F.coeff d = (if d ∈ Ico 1 p then (p : ℤ)^(max 3 d)*t d else 0) := by
      simp only [F,coeff_add,coeff_one,finsetSum_coeff,coeff_C_mul_X_pow]
      simp [hd.ne']
    by_cases hi : d ∈ Ico 1 p
    · refine ⟨t d,?_⟩
      simp [hcoeff,hi]
    · simp [hcoeff,hi]

theorem block_reflect {p H : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (x : ZMod (p^H)) :
    (block p H).eval (-1-x) = (block p H).eval x := by
  have eval_block (y : ZMod (p^H)) : (block p H).eval y =
      den p H*∏ j ∈ Ico 1 p, ((p : ZMod (p^H))*y+j) := by
    rw [block_G hp,eval_mul,eval_C]
    congr 1
    simp [G,map_prod,scale_X,eval_prod]
  rw [eval_block,eval_block,show (p : ZMod (p^H))*(-1-x) = -(p : ZMod (p^H))-p*x by ring,
    reflect_product (hp.odd_of_ne_two (by omega))]

theorem word_factorial {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (ds : List ℕ) (hne : ds ≠ []) :
    padicValNat p (ds.sum+ds.length).factorial + max 3 (2*ds.length) ≤ (ds.map (max 3)).sum := by
  have := Fact.mk hp
  have wbound (ls : List ℕ) : ls.sum + 9*ls.length ≤ 4*(ls.map (max 3)).sum := by
    induction ls with
    | nil => simp
    | cons d ls ih =>
      simp only [List.sum_cons,List.length_cons,List.map_cons]
      omega
  have hl : 0 < ds.length := List.length_pos_iff.mpr hne
  have hv := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p (n := ds.sum+ds.length) (by omega)
  have hfour := Nat.mul_le_mul_right (padicValNat p (ds.sum+ds.length).factorial)
    (by omega : 4 ≤ p-1)
  rcases ds with _|⟨d,ds⟩
  · contradiction
  cases ds with
  | nil =>
    simp only [List.sum_cons,List.sum_nil,List.map_cons,List.map_nil,List.length_cons,List.length_nil,
      add_zero,zero_add] at hfour hv ⊢
    change padicValNat p (d+1).factorial + 3 ≤ max 3 d
    obtain h|h := le_total d 3
    · rw [max_eq_left h]; omega
    · rw [max_eq_right h]
      by_cases h' : d=3 <;> omega
  | cons e ds =>
    have h := wbound (d::e::ds)
    have hlen : 2 ≤ (d::e::ds).length := by simp
    omega

end
end BallotBlock
end

-- GammaFinite.lean
section
namespace BallotGamma

open Finset Polynomial

theorem approximation {p H : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hH : 0 < H) :
    Approximation p H := by
  obtain ⟨t, ht⟩ := BallotBlock.block_expansion hp h5 hH
  let B (x : ZMod (p^H)) := (BallotBlock.block p H).eval x
  have eB (n : ℕ) : B n = 1 + ∑ d ∈ Ico 1 p, (p : ZMod (p^H))^(max 3 d) *
      (t d : ℤ) * (n : ZMod (p^H))^d := by
    simp only [B, ht, eval_add, eval_one, eval_finsetSum, eval_mul, eval_C, eval_pow,
      eval_X, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  have eU (a : ℕ) : ∏ i ∈ range a, B (i : ZMod (p^H)) = unitFactorial p H a := by
    unfold unitFactorial
    apply prod_congr rfl
    intro i hi
    simp only [B, BallotBlock.block, eval_prod, eval_add, eval_one, eval_mul, eval_C, eval_X]
    congr 1
    funext j
    ring
  obtain ⟨Q, hQ⟩ := A361889Discrete.reflected_product hp t (fun ds hds => by
    have h := BallotBlock.word_factorial hp h5 ds hds
    omega) B eB (BallotBlock.block_reflect hp h5)
  exact ⟨Q, fun a => by simpa only [eU] using hQ a⟩

end BallotGamma
end

-- Factor.lean
section
namespace BallotGamma
open Polynomial

def atZ {R : Type*} [CommRing R] (q : ℤ[X]) (x : R) : R :=
  q.eval₂ (Int.castRingHom R) x

@[simp] theorem hom_atZ {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (q : ℤ[X]) (x : R) : f (atZ q x) = atZ q (f x) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simpa only [atZ, eval₂_add, map_add] using congrArg₂ (·+·) hp hq
  | monomial n a => simp [atZ]

@[simp] theorem atZ_int (q : ℤ[X]) (x : ℤ) : atZ q x = q.eval x := by
  induction q using Polynomial.induction_on' <;> simp_all [atZ]

/-- Remove the common factor d from a product of three terms in 1+dR. -/
def triple {R : Type*} [CommRing R] (d x y z : R) :=
  x+y+z + d*(x*y+x*z+y*z) + d^2*x*y*z

theorem triple_eq {R : Type*} [CommRing R] (d x y z : R) :
    (1+d*x)*(1+d*y)*(1+d*z) = 1 + d * triple d x y z := by unfold triple; ring

def defect {R : Type*} [CommRing R] (d : ℤ) (q : ℤ[X]) (a b : R) : R :=
  triple (d:R) (atZ q a) (atZ q (-b)) (atZ q (b-a)) -
    triple (d:R) (atZ q (-a)) (atZ q b) (atZ q (a-b))

@[simp] theorem hom_defect {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (d : ℤ) (q : ℤ[X]) (a b : R) :
    f (defect d q a b) = defect d q (f a) (f b) := by simp [defect, triple]

theorem three_roots (f : (ℤ[X])[X]) (hb : f.eval 0 = 0)
    (hab : f.eval (X : ℤ[X]) = 0) (ha : f.map (evalRingHom (0:ℤ)) = 0) :
    C (X : ℤ[X]) * X * (C (X : ℤ[X]) - X) ∣ f := by
  obtain ⟨u,hu⟩ := X_dvd_iff.2 ((coeff_zero_eq_eval_zero f).trans hb)
  obtain ⟨v,hv⟩ : X - C (X : ℤ[X]) ∣ u := by
    apply dvd_iff_isRoot.2
    rw [hu, eval_mul, eval_X, mul_eq_zero] at hab
    exact hab.resolve_left X_ne_zero
  obtain ⟨w,hw⟩ : C (X : ℤ[X]) ∣ v := by
    apply (C_dvd_iff_dvd_coeff _ _).2
    intro i
    rw [X_dvd_iff, coeff_zero_eq_eval_zero]
    have maple : v.map (evalRingHom (0:ℤ)) = 0 := by
      rw [hu,hv] at ha
      simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_C, coe_evalRingHom, eval_X, C_0, sub_zero] at ha
      exact (mul_eq_zero.mp ((mul_eq_zero.mp ha).resolve_left X_ne_zero)).resolve_left X_ne_zero
    have hi := congrArg (fun z : ℤ[X] => z.coeff i) maple
    simpa only [coeff_map, coe_evalRingHom, coeff_zero] using hi
  exact ⟨-w, by rw [hu, hv, hw]; ring⟩

/-- The factor a*b*(a-b) is an identity over the integers, including the third
factor when a is highly divisible by p. The returned quotient is polynomial in b. -/
theorem integer_defect (d : ℤ) (q : ℤ[X]) (a : ℤ) :
    ∃ W : ℤ[X], ∀ b : ℤ, defect d q a b = a*b*(a-b)*W.eval b := by
  let g : (ℤ[X])[X] := defect d q (C (X : ℤ[X])) X
  have evalG (b : ℤ[X]) : g.eval b = defect d q (X : ℤ[X]) b := by
    change (evalRingHom b) (defect d q _ _) = _
    simp
  have h0 : g.eval 0 = 0 := by rw [evalG]; simp [defect, triple]; ring
  have hx : g.eval (X:ℤ[X]) = 0 := by rw [evalG]; simp [defect, triple]; ring
  have ha : g.map (evalRingHom (0:ℤ)) = 0 := by
    change (mapRingHom (evalRingHom (0:ℤ))) (defect d q _ _) = 0
    rw [hom_defect]
    simp [defect, triple]
    ring
  obtain ⟨w,hw⟩ := three_roots g h0 hx ha
  refine ⟨w.map (evalRingHom a), fun b => ?_⟩
  let f := (evalRingHom b).comp (mapRingHom (evalRingHom a))
  have hh := congrArg f hw
  change f (defect d q _ _) = f _ at hh
  rw [hom_defect, map_mul, map_mul, map_mul, map_sub] at hh
  simpa [f] using hh

/-- Symmetrization or antisymmetrization uses only division by two. -/
theorem parity_parts (Q : ℤ[X]) :
    ∃ E O : ℤ[X], ∀ t : ℤ,
      Q.eval t + Q.eval (-t) = 2 * E.eval (t^2) ∧
      Q.eval t - Q.eval (-t) = 2 * t * O.eval (t^2) := by
  induction Q using Polynomial.induction_on' with
  | add q r hq hr =>
    obtain ⟨a,b,h⟩ := hq
    obtain ⟨c,d,h'⟩ := hr
    refine ⟨a+c,b+d,fun t => ?_⟩
    simp only [eval_add]
    exact ⟨by linear_combination (h t).1 + (h' t).1,by linear_combination (h t).2 + (h' t).2⟩
  | monomial n a =>
    rcases Nat.even_or_odd n with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · refine ⟨monomial j a, 0, fun t => ?_⟩
      simp only [eval_monomial, eval_zero, pow_add, mul_zero]
      rw [show (-t)^j * (-t)^j = t^(j+j) by rw [← pow_add, ← two_mul, pow_mul, pow_mul]; simp]
      rw [← two_mul, pow_mul]
      constructor <;> ring
    · refine ⟨0,monomial j a,fun t => ?_⟩
      simp only [eval_monomial, eval_zero, pow_succ, pow_mul]
      simp
      ring

end BallotGamma
end

-- RatioLemma.lean
section
namespace BallotGamma
open Polynomial Finset

noncomputable def deviation (d : ℤ) (q : ℤ[X]) (a b c : ℤ[X]) : ℤ[X] :=
  triple (C d) (atZ q a) (atZ q b) (atZ q c)

theorem eval_deviation (d : ℤ) (q : ℤ[X]) (a b c : ℤ[X]) (k : ℤ) :
    (deviation d q a b c).eval k = triple d (q.eval (a.eval k)) (q.eval (b.eval k))
      (q.eval (c.eval k)) := by
  change (evalRingHom k) (triple (C d) (atZ q a) (atZ q b) (atZ q c)) = _
  simp only [triple, map_add, map_mul, map_pow, hom_atZ, atZ_int, coe_evalRingHom, eval_C]

noncomputable def halfInverse (H : ℕ) (s : ℤ) (J : ℤ[X]) : ℤ[X] :=
  C s * ∑ i ∈ range H, (-C s * (J-1))^i

theorem half_inv {p H : ℕ} (s : ℤ) (hs : (2 : ZMod (p^H)) * (s:ℤ) = 1)
    (J : ℤ[X]) (k : ℤ) (hn : (((J.eval k : ℤ) : ZMod (p^H)) - 1)^H = 0) :
    (((J.eval k : ℤ) : ZMod (p^H))+1) * (((halfInverse H s J).eval k : ℤ) : ZMod (p^H)) = 1 := by
  let x : ZMod (p^H) := (J.eval k : ℤ)
  let y : ZMod (p^H) := -(s:ℤ)*(x-1)
  have hy : y^H = 0 := by
    change ((-(s:ZMod (p^H)))*(x-1))^H=0
    rw [mul_pow, show (x-1)^H=0 from hn, mul_zero]
  have inv : (x+1)*(s:ℤ) = 1-y := by
    dsimp [y]
    linear_combination hs
  change (x+1)*_ = 1
  simp only [halfInverse, eval_mul, eval_C, eval_finsetSum, eval_pow, eval_neg, eval_sub,
    eval_one, Int.cast_mul, Int.cast_sum, Int.cast_pow, Int.cast_neg, Int.cast_sub, Int.cast_one]
  change (x+1)*((s:ℤ)*∑ i ∈ range H, y^i) = 1
  rw [← mul_assoc, inv, mul_comm, geom_sum_mul_neg, hy, sub_zero]

end BallotGamma
end
-- Reduction.lean
section
namespace BallotFive

open Finset
def upper (N k : ℕ) : ℤ := (2 * N - 1).choose k
def lower (N k : ℕ) : ℤ :=
  if k = 0 then 0 else ((2 * N - 1).choose (k-1) : ℤ)
def center (N : ℕ) : ℤ := upper N (N-1)
def delta (N k : ℕ) : ℤ := upper N k - lower N k
def addend (N k : ℕ) : ℤ := upper N k + lower N k
theorem telescopes (f : ℕ → ℤ) (e : ℕ) (he : 0 < e) (m : ℕ) :
    (∑ k ∈ range (m+1), ((f k)^e - (if k = 0 then 0 else f (k-1))^e)) = f m ^ e := by
  induction m with
  | zero => simp [Nat.ne_of_gt he]
  | succ m ih => rw [sum_range_succ, ih]; simp

theorem center_pos (N : ℕ) (h : 0 < N) : 0 < center N := by
  dsimp [center, upper]
  exact_mod_cast Nat.choose_pos (show N - 1 ≤ 2 * N - 1 by omega)

end BallotFive
end
-- References.lean
section
/-!
Arithmetic inputs for the normalized ballot numbers.
- Central binomial scaling: Epoch Research, adapted by Wentao Li and Matt Gaiser.
  https://github.com/lefttosolve2/open-math-agents/blob/10dfe8d5c83a4931a36cb62040b8ae5460348a73/proofs/oeis-a003162.lean
- Integer divisibility of quintic ballot sums: @tchayen.
  https://github.com/lefttosolve2/open-math-agents/blob/10dfe8d5c83a4931a36cb62040b8ae5460348a73/proofs/oeis-a361888.lean
-/
-- Problem: A003162. Credit: @MattGaiser for the OMA adaptation.
-- The q = 1 divisibility is Guo and Lian, arXiv:1806.02685, (1.4).
-- The original cubic ballot identity is due to Miana, Ohtsuka and Romero.
-- Arithmetic and cubic certificates below from Wentao Li, commit
-- 41f7b2ba762827a74f1651e76a2ad6d77be6a021 of VictorLiwentao/lean-oeis-proofs,
-- LeanOeisProofs/NewFormalization/A003161.lean. The published arithmetic sections
-- are included here to keep the proof independent of external Lean imports.

/-
Copyright 2026 The Formal Conjectures Authors.
Copyright (c) 2026 Wentao Li.
Authors: Wentao Li

The original statements and Wentao Li's contributions are licensed under Apache 2.0.
The binomial helper and its refinement are adapted from Epoch Research's
LeanOpenProblems-results; their provenance is recorded at the relevant sections
and in the accompanying SOURCE.md. No new license is asserted for those portions.
-/

section
/-!
## Binomial scaling helper from Epoch Research

Adapted from `kazan` and its supporting lemmas in Epoch Research's A141057 solution:
https://github.com/epoch-research/LeanOpenProblems-results/blob/fd09021e79869476ef83cda231312f1a2a89c8d7/runs/oeis-full-50usd-ant-j0j0g4uzligm1k41/oeis_a141057_supercongruence_conjecture/Submission/Spec.lean

The original source identifies the run as Claude Opus 4.8. Compatibility changes
and integration: Wentao Li. The source supplies this shared helper, while the
A003161 and A003162 target proofs are developed here.
-/

namespace B02R2EpochKazan

open Nat Finset
noncomputable def gg (p M : ℕ) : ℕ := ∏ j ∈ (Finset.Icc 1 (M * p)).filter (fun j => ¬ p ∣ j), j

lemma prod_Icc_id_eq_fac : ∀ n : ℕ, ∏ j ∈ Finset.Icc 1 n, j = n ! := by
  intro n; induction n with
  | zero => simp
  | succ k ih => rw [Finset.prod_Icc_succ_top (by omega), ih, Nat.factorial_succ, mul_comm]

lemma fac_split (p M : ℕ) (hp : 0 < p) : (M * p)! = gg p M * p ^ M * M ! := by
  unfold gg
  have hsplit : (M * p)! = (∏ j ∈ Finset.Icc 1 (M * p), j) := (prod_Icc_id_eq_fac _).symm
  rw [hsplit, ← Finset.prod_filter_mul_prod_filter_not (Finset.Icc 1 (M * p)) (fun j => ¬ p ∣ j)]
  have hdvd : (∏ j ∈ (Finset.Icc 1 (M * p)).filter (fun j => ¬ ¬ p ∣ j), j) = p ^ M * M ! := by
    have himg : (Finset.Icc 1 (M * p)).filter (fun j => ¬ ¬ p ∣ j)
        = (Finset.Icc 1 M).image (fun i => p * i) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, not_not]
      constructor
      · rintro ⟨⟨h1, h2⟩, hd⟩
        obtain ⟨i, rfl⟩ := hd
        refine ⟨i, ⟨?_, ?_⟩, by ring⟩
        · rcases Nat.eq_zero_or_pos i with h | h
          · simp [h] at h1
          · exact h
        · refine Nat.le_of_mul_le_mul_right ?_ hp
          rw [mul_comm i p]; exact h2
      · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
        exact ⟨⟨by nlinarith, by rw [mul_comm]; exact Nat.mul_le_mul_right p h2⟩, ⟨i, rfl⟩⟩
    rw [himg, Finset.prod_image (by intro a _ b _ h; exact Nat.eq_of_mul_eq_mul_left hp h)]
    rw [Finset.prod_mul_distrib, Finset.prod_const, prod_Icc_id_eq_fac]
    congr 1
    rw [Nat.card_Icc]; simp
  rw [hdvd]; ring

-- F3: the gg ratio identity
lemma F3 (p A B : ℕ) (hp : 0 < p) (hBA : B ≤ A) :
    Nat.choose (A*p) (B*p) * gg p B * gg p (A-B) = Nat.choose A B * gg p A := by
  set L := A - B with hL
  have hAL : A = B + L := by omega
  have hLp : A*p - B*p = L*p := by rw [hL, Nat.sub_mul]
  -- (Ap)! identity
  have h1 : Nat.choose (A*p) (B*p) * (B*p)! * (A*p - B*p)! = (A*p)! :=
    Nat.choose_mul_factorial_mul_factorial (Nat.mul_le_mul_right p hBA)
  rw [hLp] at h1
  -- A! identity
  have h2 : Nat.choose A B * B ! * (A-B)! = A ! :=
    Nat.choose_mul_factorial_mul_factorial hBA
  rw [← hL] at h2
  -- expand factorials
  rw [fac_split p B hp, fac_split p L hp, fac_split p A hp] at h1
  -- h1 : choose(Ap)(Bp) * (gg B * p^B * B!) * (gg L * p^L * L!) = gg A * p^A * A!
  -- substitute A! = choose A B * B! * L!
  rw [← h2] at h1
  -- p^A = p^B * p^L  (A = B+L)
  have hpow : p^A = p^B * p^L := by rw [hAL, pow_add]
  rw [hpow] at h1
  -- now cancel by casting to ℤ
  have hKn : 0 < p^B * p^L * (B ! * L !) := by positivity
  have hK : (0:ℤ) < ((p^B * p^L * (B ! * L !) : ℕ):ℤ) := by exact_mod_cast hKn
  have h1z : ((Nat.choose (A*p) (B*p) * gg p B * gg p L : ℕ):ℤ)
        * ((p^B * p^L * (B ! * L !) : ℕ):ℤ)
      = ((Nat.choose A B * gg p A : ℕ):ℤ) * ((p^B * p^L * (B ! * L !) : ℕ):ℤ) := by
    have h1z' := congrArg (Nat.cast : ℕ → ℤ) h1
    push_cast at h1z' ⊢
    linear_combination h1z'
  have := mul_right_cancel₀ (ne_of_gt hK) h1z
  exact_mod_cast this

lemma gg_add (p B L : ℕ) :
    gg p (B + L) = gg p B * ∏ a ∈ (Finset.Icc 1 (L * p)).filter (fun a => ¬ p ∣ a), (B * p + a) := by
  unfold gg
  have hexp : (B+L)*p = B*p + L*p := by ring
  have e1 : Finset.Icc 1 (B*p) = Finset.Ioc 0 (B*p) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  have e2 : Finset.Icc 1 ((B+L)*p) = Finset.Ioc 0 ((B+L)*p) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hsplit : Finset.Icc 1 ((B+L)*p) = Finset.Icc 1 (B*p) ∪ Finset.Ioc (B*p) ((B+L)*p) := by
    rw [e1, e2, Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (by nlinarith)]
  have hdisj : Disjoint (Finset.Icc 1 (B*p)) (Finset.Ioc (B*p) ((B+L)*p)) := by
    rw [Finset.disjoint_left]; intro a ha hb
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at ha hb; omega
  rw [hsplit, Finset.filter_union, Finset.prod_union (Finset.disjoint_filter_filter hdisj)]
  congr 1
  refine Finset.prod_nbij' (fun j => j - B*p) (fun a => B*p + a) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hj ⊢
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    intro hd; apply hj.2
    have hje : B*p + (j - B*p) = j := by omega
    rw [← hje]; exact (dvd_mul_left p B).add hd
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at ha ⊢
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    intro hd; exact ha.2 ((Nat.dvd_add_right (dvd_mul_left p B)).mp hd)
  · intro j hj; simp only [Finset.mem_filter, Finset.mem_Ioc] at hj; omega
  · intro a ha; omega
  · intro j hj; simp only [Finset.mem_filter, Finset.mem_Ioc] at hj; omega
end B02R2EpochKazan
end
end
-- Scale.lean
section
/-!
The exact factorial quotient identity `B02R2EpochKazan.F3` and its block
factorization `gg_add` are from Epoch Research, adapted by Wentao Li and
Matt Gaiser in the Apache-2.0 proof of A003162.
https://github.com/lefttosolve2/open-math-agents/blob/10dfe8d5c83a4931a36cb62040b8ae5460348a73/proofs/oeis-a003162.lean
-/

namespace BallotScale

open Finset BallotFive BallotGamma B02R2EpochKazan

def base (p H : ℕ) : ZMod (p^H) := ∏ j ∈ Ico 1 p, (j : ZMod (p^H))

theorem prime_coprime {p j : ℕ} (hp : p.Prime) (hj : j ∈ Ico 1 p) :
    j.Coprime p := (Nat.coprime_of_lt_prime (by have := (mem_Ico.1 hj).1; omega) (mem_Ico.1 hj).2 hp).symm

theorem base_unit {p H : ℕ} (hp : p.Prime) : IsUnit (base p H) := by
  apply IsUnit.prod_iff.2
  intro j hj
  exact (ZMod.isUnit_iff_coprime j _).2 ((prime_coprime hp hj).pow_right H)

theorem gg_cast {p H : ℕ} (hp : p.Prime) (a : ℕ) :
    (gg p a : ZMod (p^H)) = (base p H)^a * unitFactorial p H a := by
  have hs : (Icc 1 p).filter (fun j => ¬ p ∣ j) = Ico 1 p := by
    ext j
    simp only [mem_filter,mem_Icc,mem_Ico]
    constructor
    · rintro ⟨⟨hj,hjp⟩,hn⟩
      exact ⟨hj, lt_of_le_of_ne hjp (fun h => hn (h ▸ dvd_refl p))⟩
    · rintro ⟨hj,hjp⟩
      exact ⟨⟨hj,hjp.le⟩,Nat.not_dvd_of_pos_of_lt hj hjp⟩
  induction a with
  | zero => simp [gg,unitFactorial]
  | succ a ih =>
    have hblock : ∏ j ∈ Ico 1 p, (((a*p+j : ℕ) : ZMod (p^H))) =
        base p H*∏ j ∈ Ico 1 p, (1+(p : ZMod (p^H))*a*(j : ZMod (p^H))⁻¹) := by
      rw [base,← prod_mul_distrib]
      apply prod_congr rfl
      intro j hj
      have hu := ZMod.coe_mul_inv_eq_one j ((prime_coprime hp hj).pow_right H)
      push_cast
      linear_combination -((p : ZMod (p^H))*a)*hu
    rw [gg_add p a 1,one_mul,hs,Nat.cast_mul,Nat.cast_prod,hblock,ih,pow_succ]
    simp only [unitFactorial,prod_range_succ]
    ring

theorem normalized {p H A B x y : ℕ} (hp : p.Prime) (hBA : B ≤ A)
    (hxy : x*gg p B*gg p (A-B) = y*gg p A) :
    (x : ZMod (p^H))*unitFactorial p H B*unitFactorial p H (A-B) =
      (y : ZMod (p^H))*unitFactorial p H A := by
  have h := congrArg (Nat.cast : ℕ → ZMod (p^H)) hxy
  push_cast at h
  simp only [gg_cast hp] at h
  apply ((base_unit (H := H) hp).pow A).mul_left_cancel
  have hb : (base p H)^B*(base p H)^(A-B)=(base p H)^A := by
    rw [← pow_add, Nat.add_sub_of_le hBA]
  calc
    _ = (x : ZMod (p^H))*((base p H)^B*unitFactorial p H B)*
        ((base p H)^(A-B)*unitFactorial p H (A-B)) := by
        rw [← hb]
        ring
    _ = _ := by rw [h]; ring

theorem natural_scaled {p A B x y t : ℕ} (hp : 0 < p) (hA : 0 < A) (hBA : B ≤ A)
    (hx : (p*A)*x=(p*t)*(p*A).choose (p*B)) (hy : A*y=t*A.choose B) :
    x*gg p B*gg p (A-B)=y*gg p A := by
  have hc : (p*A).choose (p*B)*gg p B*gg p (A-B) = A.choose B*gg p A := by
    simpa only [mul_comm p A,mul_comm p B] using F3 p A B hp hBA
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp hA)
  calc
    _ = ((p*A)*x)*gg p B*gg p (A-B) := by ring
    _ = (p*t)*((p*A).choose (p*B)*gg p B*gg p (A-B)) := by rw [hx]; ring
    _ = p*(t*A.choose B)*gg p A := by rw [hc]; ring
    _ = _ := by rw [← hy]; ring

def prev (a b : ℕ) : ℕ := if b=0 then 0 else (a-1).choose (b-1)

theorem upper_mul {a : ℕ} (ha : 0 < a) (b : ℕ) :
    a*(a-1).choose b=(a-b)*a.choose b := by
  simpa only [Nat.sub_add_cancel (show 1 ≤ a by omega),mul_comm] using
    Nat.choose_mul_succ_eq (a-1) b

theorem prev_mul {a : ℕ} (ha : 0 < a) (b : ℕ) :
    a*prev a b=b*a.choose b := by
  cases b with
  | zero => simp [prev]
  | succ b =>
    simpa only [prev,if_neg (Nat.succ_ne_zero b),Nat.succ_sub_one,
      Nat.sub_add_cancel (show 1 ≤ a by omega),mul_comm (b+1)] using
        Nat.add_one_mul_choose_eq (a-1) b

theorem upper_lower_scale {p H M k : ℕ} (hp : p.Prime) (hk : k < 2*M)
    (ik ic : ZMod (p^H)) (hik : ik*unitFactorial p H k=1)
    (hic : ic*unitFactorial p H (2*M-k)=1) :
    (upper (p*M) (p*k) : ZMod (p^H)) =
        (unitFactorial p H (2*M)*ik*ic)*(upper M k : ZMod (p^H)) ∧
    (lower (p*M) (p*k) : ZMod (p^H)) =
        (unitFactorial p H (2*M)*ik*ic)*(lower M k : ZMod (p^H)) := by
  let a := 2*M
  have ha : 0 < a := lt_of_le_of_lt (Nat.zero_le k) hk
  have hpa := Nat.mul_pos hp.pos ha
  have hBA : k ≤ a := hk.le
  have htop : 2*(p*M)=p*a := by dsimp [a]; ring
  have aux (x y t : ℕ) (hx : (p*a)*x=(p*t)*(p*a).choose (p*k)) (hy : a*y=t*a.choose k) :
      (x : ZMod (p^H))=(unitFactorial p H a*ik*ic)*(y : ZMod (p^H)) := by
    have h := normalized (H := H) hp hBA (natural_scaled hp.pos ha hBA hx hy)
    calc
      _ = (x : ZMod (p^H))*(ik*unitFactorial p H k)*(ic*unitFactorial p H (a-k)) := by
        rw [hik,hic,mul_one,mul_one]
      _ = ((x : ZMod (p^H))*unitFactorial p H k*unitFactorial p H (a-k))*ik*ic := by ring
      _ = _ := by rw [h]; ring
  constructor
  · simp only [upper,Int.cast_natCast,htop]
    apply aux _ _ (a-k) _ (upper_mul ha k)
    rw [Nat.mul_sub]; exact upper_mul hpa _
  · have h := aux (prev (p*a) (p*k)) (prev a k) k (prev_mul hpa _) (prev_mul ha _)
    by_cases hz : k=0
    · simp [hz,lower]
    · have hpz := Nat.mul_ne_zero hp.ne_zero hz
      simpa only [prev,lower,if_neg hz,if_neg hpz,Int.cast_natCast,htop] using h

end BallotScale
end
-- MultipleShell.lean
section
namespace BallotFive

open Polynomial BallotGamma

def scales (p H M : ℕ) (J : ℤ[X]) (k : ℕ) : Prop :=
  (upper (p*M) (p*k) : ZMod (p^H)) = ((J.eval (k:ℤ) : ℤ) : ZMod (p^H)) * upper M k ∧
  (lower (p*M) (p*k) : ZMod (p^H)) = ((J.eval (k:ℤ) : ℤ) : ZMod (p^H)) * lower M k

end BallotFive
end
section
namespace BallotFive

open Finset Polynomial

noncomputable section

abbrev unitEval (p H k : ℕ) : ℤ[X] →+* ZMod (p^H) :=
  (Int.castRingHom (ZMod (p^H))).comp (evalRingHom (k:ℤ))

@[simp] theorem unitEval_C (p H k : ℕ) (a : ℤ) : unitEval p H k (C a) = a := by
  simp [unitEval]

@[simp] theorem unitEval_X (p H k : ℕ) : unitEval p H k X = k := by
  simp [unitEval]

def invPoly (p H i : ℕ) : ℤ[X] :=
  (C (p:ℤ)*X+C (i:ℤ)) ^ (Nat.totient (p^H)-1)

def jump (p H M i : ℕ) : ℤ[X] :=
  C (2*(p:ℤ)*M)*invPoly p H i - 1

def pathPoly (p H M s : ℕ) : ℤ[X] :=
  ∏ j ∈ range s, jump p H M (j+1)

theorem invPoly_spec (p H k i : ℕ) (hp : p.Prime) (hi : i ∈ Ico 1 p) :
    (((p*k+i:ℕ):ZMod (p^H))) * unitEval p H k (invPoly p H i) = 1 := by
  have hpos := Nat.totient_pos.mpr (pow_pos hp.pos H)
  have hn : (p*k+i).Coprime p := by
    rw [Nat.add_comm, Nat.coprime_add_mul_left_left]
    obtain ⟨ha,hb⟩ := mem_Ico.mp hi
    exact (Nat.coprime_of_lt_prime (by omega) hb hp).symm
  have hpow := Nat.ModEq.pow_totient (hn.pow_right H)
  have hcast := (ZMod.natCast_eq_natCast_iff _ _ _).2 hpow
  unfold invPoly
  simp only [map_pow, map_add, map_mul, unitEval_C, unitEval_X, Int.cast_natCast, Nat.cast_add, Nat.cast_mul]
  rw [← pow_succ', show (p^H).totient-1+1=(p^H).totient by omega]
  simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_one] using hcast

theorem pair_sum_recurrence (A j : ℕ) (hA : 0<A) :
    ((j+1:ℕ):ℤ) * (upper A (j+1)+upper A j) = 2*(A:ℤ)*upper A j := by
  have h := Nat.add_one_mul_choose_eq (2*A-1) j
  rw [Nat.choose_succ_succ, show 2*A-1+1=2*A by omega] at h
  have q := congrArg (fun x:ℕ => (x:ℤ)) h
  unfold upper
  push_cast at q ⊢
  linear_combination -q

theorem adjacent (p H M k j : ℕ) (hp : p.Prime) (hM : 0<M) (hj : j+1<p) :
    let a := (upper (p*M) (p*k+(j+1)) : ZMod (p^H))
    let b := (upper (p*M) (p*k+j) : ZMod (p^H))
    let z := unitEval p H k (invPoly p H (j+1))
    a+b = 2*(p:ZMod (p^H))*M*z*b := by
  dsimp only
  have hh := congrArg (fun z:ℤ => (z:ZMod (p^H)))
    (pair_sum_recurrence (p*M) (p*k+j) (Nat.mul_pos hp.pos hM))
  push_cast at hh
  rw [show p*k+j+1=p*k+(j+1) by omega] at hh
  have hi := invPoly_spec p H k (j+1) hp (mem_Ico.mpr ⟨by omega,hj⟩)
  push_cast at hi
  let a : ZMod (p^H) := upper (p*M) (p*k+(j+1))
  let b : ZMod (p^H) := upper (p*M) (p*k+j)
  let z := unitEval p H k (invPoly p H (j+1))
  change a+b=2*(p:ZMod (p^H))*M*z*b
  change ((p:ZMod (p^H))*k+j+1)*(a+b)=2*((p:ZMod (p^H))*M)*b at hh
  change ((p:ZMod (p^H))*k+(j+1))*z=1 at hi
  linear_combination z*hh-(a+b)*hi

theorem path_spec (p H M k s : ℕ) (hp : p.Prime) (hM : 0<M) (hs : s<p) :
    (upper (p*M) (p*k+s) : ZMod (p^H)) =
      unitEval p H k (pathPoly p H M s) * (upper (p*M) (p*k) : ZMod (p^H)) := by
  induction s with
  | zero => simp [pathPoly]
  | succ s ih =>
    have h := adjacent p H M k s hp hM hs
    dsimp only at h
    have hi := ih (by omega : s<p)
    have he : pathPoly p H M (s+1) = pathPoly p H M s * jump p H M (s+1) := prod_range_succ _ _
    rw [he, map_mul, jump]
    simp only [map_sub, map_mul, map_one, unitEval_C, Int.cast_ofNat, Int.cast_natCast]
    rw [hi] at h
    linear_combination h

abbrev reducePoly (p : ℕ) : ℤ[X] →+* (ZMod p)[X] := mapRingHom (Int.castRingHom (ZMod p))

@[simp] theorem reducePoly_C (p : ℕ) (z : ℤ) : reducePoly p (C z) = C (z:ZMod p) := by
  simp [reducePoly]

@[simp] theorem reducePoly_X (p : ℕ) : reducePoly p X = X := by simp [reducePoly]

theorem reduce_inv (p H i : ℕ) :
    reducePoly p (invPoly p H i) = (C (i:ZMod p))^((p^H).totient-1) := by
  simp [invPoly]

theorem reduce_path (p H M s : ℕ) :
    reducePoly p (pathPoly p H M s) = (-1)^s := by
  simp [pathPoly,jump]

theorem sign_pair {R : Type*} [CommRing R] (p i : ℕ) (ho : Odd p)
    (h1 : 1 ≤ i) (h2 : i < p) : (-1:R)^(p-i-1) = -((-1:R)^(i-1)) := by
  obtain ⟨d,hd⟩ := ho
  rcases Nat.even_or_odd' (i-1) with ⟨e,he|he⟩
  · rw [he, show p-i-1 = 2*(d-e-1)+1 by omega, pow_succ, pow_mul, pow_mul]
    norm_num
  · rw [he, show p-i-1 = 2*(d-e-1) by omega, pow_succ, pow_mul, pow_mul]
    norm_num
end
end BallotFive
end
-- Weighted.lean
section
/-!
The q-binomial polynomial, its cyclotomic factorization, and the proof of q-Lucas
below are due to @tchayen, originally submitted for A361888:
https://github.com/lefttosolve2/open-math-agents/blob/10dfe8d5c83a4931a36cb62040b8ae5460348a73/proofs/oeis-a361888.lean
The passage from cyclotomic divisibility to integer divisibility also follows that
proof. The proof here includes both boundary terms and an even q-integer weight.
-/

namespace BallotFiveWeighted

open Polynomial Finset

noncomputable section

def qBinom : ℕ → ℕ → ℤ[X]
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => qBinom n (k + 1) + X ^ (n - k) * qBinom n k

lemma qBinom_eq_zero_of_lt : ∀ {n k : ℕ}, n < k → qBinom n k = 0
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, h => by
      have h1 : n < k := by omega
      have h2 : n < k + 1 := by omega
      simp [qBinom, qBinom_eq_zero_of_lt h1, qBinom_eq_zero_of_lt h2]

lemma qBinom_self : ∀ n : ℕ, qBinom n n = 1
  | 0 => rfl
  | n + 1 => by
      simp [qBinom, qBinom_eq_zero_of_lt (Nat.lt_succ_self n), qBinom_self n]

lemma eval_one_qBinom : ∀ n k : ℕ, (qBinom n k).eval 1 = (n.choose k : ℤ)
  | n, 0 => by simp [qBinom]
  | 0, k + 1 => by simp [qBinom]
  | n + 1, k + 1 => by
      simp only [qBinom, eval_add, eval_mul, eval_pow, eval_X, one_pow, one_mul,
        eval_one_qBinom n (k + 1), eval_one_qBinom n k, Nat.choose_succ_succ, Nat.cast_add]
      ring

def qInt (n : ℕ) : ℤ[X] := ∑ i ∈ range n, X ^ i

def qFact (n : ℕ) : ℤ[X] := ∏ i ∈ range n, qInt (i + 1)

lemma qInt_add (a b : ℕ) : qInt (a + b) = qInt a + X ^ a * qInt b := by
  simp only [qInt, sum_range_add, Finset.mul_sum, pow_add]

lemma eval_one_qInt (n : ℕ) : (qInt n).eval 1 = (n : ℤ) := by
  simp [qInt]

lemma qFact_ne_zero (n : ℕ) : qFact n ≠ 0 := by
  intro h
  have h1 : (qFact n).eval 1 = 0 := by rw [h, eval_zero]
  have h2 : (qFact n).eval 1 = ∏ i ∈ range n, ((i + 1 : ℕ) : ℤ) := by
    simp [qFact, eval_prod, eval_one_qInt]
  rw [h2] at h1
  have hpos : (0 : ℤ) < ∏ i ∈ range n, ((i + 1 : ℕ) : ℤ) :=
    Finset.prod_pos fun i _ => by positivity
  omega

lemma qFact_mul_qBinom :
    ∀ n k : ℕ, k ≤ n → qFact k * qFact (n - k) * qBinom n k = qFact n
  | n, 0, _ => by simp [qFact, qBinom]
  | 0, k + 1, hk => by omega
  | n + 1, k + 1, hk => by
      rcases eq_or_lt_of_le hk with heq | hlt
      · have hkn : k = n := by omega
        subst hkn
        simp [qBinom_self, qFact]
      · have hk1 : k + 1 ≤ n := by omega
        have hk0 : k ≤ n := by omega
        have hsub1 : n + 1 - (k + 1) = n - k := by omega
        have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
        have ih1 := qFact_mul_qBinom n (k + 1) hk1
        have ih2 := qFact_mul_qBinom n k hk0
        rw [hsub1]
        have hfk : qFact (k + 1) = qFact k * qInt (k + 1) := by
          simp [qFact, prod_range_succ]
        have hfnk : qFact (n - k) = qFact (n - (k + 1)) * qInt (n - k) := by
          rw [hsub2, qFact, prod_range_succ, ← qFact]
        have hfn1 : qFact (n + 1) = qFact n * qInt (n + 1) := by
          simp [qFact, prod_range_succ]
        have hadd : qInt (n - k) + X ^ (n - k) * qInt (k + 1) = qInt (n + 1) := by
          rw [← qInt_add]
          congr 1
          omega
        calc qFact (k + 1) * qFact (n - k) * qBinom (n + 1) (k + 1)
            = qFact (k + 1) * qFact (n - k) * qBinom n (k + 1) +
                X ^ (n - k) * (qFact (k + 1) * qFact (n - k) * qBinom n k) := by
                  simp only [qBinom]; ring
          _ = qInt (n - k) * (qFact (k + 1) * qFact (n - (k + 1)) * qBinom n (k + 1)) +
                X ^ (n - k) * qInt (k + 1) * (qFact k * qFact (n - k) * qBinom n k) := by
                  conv_lhs =>
                    arg 1; rw [hfnk]
                  conv_lhs =>
                    arg 2; rw [hfk]
                  ring
          _ = (qInt (n - k) + X ^ (n - k) * qInt (k + 1)) * qFact n := by
                  rw [ih1, ih2]; ring
          _ = qFact (n + 1) := by rw [hadd, hfn1]; ring

lemma qBinom_symm (n k : ℕ) (hk : k ≤ n) : qBinom n (n - k) = qBinom n k := by
  have h1 := qFact_mul_qBinom n (n - k) (Nat.sub_le n k)
  have h2 := qFact_mul_qBinom n k hk
  rw [Nat.sub_sub_self hk] at h1
  have h3 : (qFact k * qFact (n - k)) * qBinom n (n - k) =
      (qFact k * qFact (n - k)) * qBinom n k := by
    calc (qFact k * qFact (n - k)) * qBinom n (n - k)
        = qFact (n - k) * qFact k * qBinom n (n - k) := by ring
      _ = qFact n := h1
      _ = (qFact k * qFact (n - k)) * qBinom n k := h2.symm
  exact mul_left_cancel₀ (mul_ne_zero (qFact_ne_zero k) (qFact_ne_zero (n - k))) h3

lemma qInt_eq_prod_cyclotomic (n : ℕ) (hn : 0 < n) :
    qInt n = ∏ d ∈ n.divisors.erase 1, cyclotomic d ℤ :=
  (prod_cyclotomic_eq_geom_sum hn ℤ).symm

lemma qFact_eq_prod_cyclotomic (N : ℕ) :
    qFact N = ∏ d ∈ Icc 2 N, cyclotomic d ℤ ^ (N / d) := by
  unfold qFact
  calc
    _ = ∏ j ∈ range N, ∏ d ∈ Icc 2 N, if d ∣ j + 1 then cyclotomic d ℤ else 1 := by
      refine prod_congr rfl fun j hj => ?_
      rw [qInt_eq_prod_cyclotomic _ (Nat.succ_pos _), ← prod_filter]
      congr 1
      ext d
      simp only [mem_erase, Nat.mem_divisors, mem_filter, mem_Icc]
      constructor
      · rintro ⟨hd1, hdvd, _⟩
        have hpos := Nat.pos_of_dvd_of_pos hdvd (Nat.succ_pos j)
        have hle := Nat.le_of_dvd (Nat.succ_pos j) hdvd
        exact ⟨⟨by omega, hle.trans (mem_range.mp hj)⟩, hdvd⟩
      · rintro ⟨⟨hd, _⟩, hdvd⟩
        exact ⟨by omega, hdvd, Nat.succ_ne_zero j⟩
    _ = _ := by
      rw [prod_comm]
      refine prod_congr rfl fun d _ => ?_
      rw [← prod_filter, prod_const, Nat.card_multiples]

lemma div_sub_add_eq (n m d : ℕ) (hm : m ≤ n) (hd : 0 < d) :
    n / d = m / d + (n - m) / d + if n % d < m % d then 1 else 0 := by
  have hdiv := Nat.add_div (a := m) (b := n - m) hd
  have hmod := Nat.add_mod m (n - m) d
  rw [Nat.add_sub_of_le hm] at hdiv hmod
  have hleft := Nat.mod_lt m hd
  have hright := Nat.mod_lt (n - m) hd
  by_cases h : d ≤ m % d + (n - m) % d
  · have hsmall : m % d + (n - m) % d - d < d := by omega
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt hsmall] at hmod
    simpa [h, show n % d < m % d by omega] using hdiv
  · rw [Nat.mod_eq_of_lt (lt_of_not_ge h)] at hmod
    simpa [h, show ¬ n % d < m % d by omega] using hdiv
lemma qBinom_eq_prod_cyclotomic (n m : ℕ) (hm : m ≤ n) :
    qBinom n m = ∏ d ∈ (Icc 2 n).filter (fun d => n % d < m % d), cyclotomic d ℤ := by
  have hext : ∀ k : ℕ, k ≤ n →
      qFact k = ∏ d ∈ Icc 2 n, cyclotomic d ℤ ^ (k / d) := by
    intro k hk
    rw [qFact_eq_prod_cyclotomic k]
    refine Finset.prod_subset (Icc_subset_Icc_right hk) ?_
    intro d hd hnot
    simp only [mem_Icc] at hd hnot
    rw [Nat.div_eq_of_lt (by omega : k < d), pow_zero]
  have h1 : qFact m * qFact (n - m) *
      ∏ d ∈ (Icc 2 n).filter (fun d => n % d < m % d), cyclotomic d ℤ = qFact n := by
    rw [hext m hm, hext (n - m) (Nat.sub_le n m), qFact_eq_prod_cyclotomic n]
    have hfilt : ∏ d ∈ (Icc 2 n).filter (fun d => n % d < m % d), cyclotomic d ℤ =
        ∏ d ∈ Icc 2 n, cyclotomic d ℤ ^ (if n % d < m % d then 1 else 0) := by
      rw [prod_filter]
      refine prod_congr rfl fun d _ => ?_
      split_ifs <;> simp
    rw [hfilt, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun d hd => ?_
    rw [← pow_add, ← pow_add, ← div_sub_add_eq n m d hm (by have := (mem_Icc.mp hd).1; omega)]
  have h2 := qFact_mul_qBinom n m hm
  exact mul_left_cancel₀ (mul_ne_zero (qFact_ne_zero m) (qFact_ne_zero (n - m))) (h2.trans h1.symm)

lemma qBinom_monic (n m : ℕ) (hm : m ≤ n) : (qBinom n m).Monic := by
  rw [qBinom_eq_prod_cyclotomic n m hm]
  exact monic_prod_of_monic _ _ fun d _ => cyclotomic.monic d ℤ

lemma nat_tri_succ (k : ℕ) : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
  rcases k with _ | k
  · simp
  · have h : (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
    rw [Nat.add_sub_cancel, h, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]

lemma coeff_prod_qBinom (ζ : ℂ) :
    ∀ n k : ℕ,
      (∏ i ∈ range n, (1 + C (ζ ^ i) * (X : ℂ[X]))).coeff k =
        ζ ^ (k * (k - 1) / 2) * (qBinom n k).eval₂ (Int.castRingHom ℂ) ζ
  | 0, 0 => by simp [qBinom]
  | 0, k + 1 => by simp [qBinom, coeff_one]
  | n + 1, 0 => by
      rw [prod_range_succ, mul_add, mul_one, coeff_add, ← mul_assoc, coeff_mul_X_zero,
        add_zero, coeff_prod_qBinom ζ n 0]
      simp [qBinom]
  | n + 1, k + 1 => by
      rw [prod_range_succ, mul_add, mul_one, coeff_add, coeff_prod_qBinom ζ n (k + 1)]
      have hmul : ((∏ i ∈ range n, (1 + C (ζ ^ i) * (X : ℂ[X]))) * (C (ζ ^ n) * X)).coeff (k + 1) =
          ζ ^ n * (∏ i ∈ range n, (1 + C (ζ ^ i) * (X : ℂ[X]))).coeff k := by
        rw [← mul_assoc, coeff_mul_X, coeff_mul_C, mul_comm]
      rw [hmul, coeff_prod_qBinom ζ n k]
      simp only [qBinom, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X]
      by_cases hkn : k ≤ n
      · have htri : n + k * (k - 1) / 2 = (k + 1) * k / 2 + (n - k) := by
          have := nat_tri_succ k
          omega
        rw [Nat.add_sub_cancel]
        calc ζ ^ ((k + 1) * k / 2) * eval₂ (Int.castRingHom ℂ) ζ (qBinom n (k + 1)) +
              ζ ^ n * (ζ ^ (k * (k - 1) / 2) * eval₂ (Int.castRingHom ℂ) ζ (qBinom n k))
            = ζ ^ ((k + 1) * k / 2) * eval₂ (Int.castRingHom ℂ) ζ (qBinom n (k + 1)) +
              ζ ^ (n + k * (k - 1) / 2) * eval₂ (Int.castRingHom ℂ) ζ (qBinom n k) := by
                rw [pow_add]; ring
          _ = ζ ^ ((k + 1) * k / 2) * eval₂ (Int.castRingHom ℂ) ζ (qBinom n (k + 1)) +
              ζ ^ ((k + 1) * k / 2 + (n - k)) * eval₂ (Int.castRingHom ℂ) ζ (qBinom n k) := by
                rw [htri]
          _ = ζ ^ ((k + 1) * k / 2) *
                (eval₂ (Int.castRingHom ℂ) ζ (qBinom n (k + 1)) +
                  ζ ^ (n - k) * eval₂ (Int.castRingHom ℂ) ζ (qBinom n k)) := by
                rw [pow_add]; ring
      · have hlt1 : n < k := by omega
        have hlt2 : n < k + 1 := by omega
        simp [qBinom_eq_zero_of_lt hlt1, qBinom_eq_zero_of_lt hlt2]

lemma prod_one_add_pow_X {ζ : ℂ} {d : ℕ} (hd : 0 < d) (hζ : IsPrimitiveRoot ζ d) :
    ∏ i ∈ range d, (1 + C (ζ ^ i) * (X : ℂ[X])) = 1 - (-X) ^ d := by
  apply Polynomial.funext
  intro z
  simp only [eval_prod, eval_add, eval_one, eval_mul, eval_C, eval_X, eval_sub, eval_pow, eval_neg]
  have h1 := hζ.pow_sub_pow_eq_prod_sub_mul (x := (1 : ℂ)) (y := -z) hd
  rw [one_pow] at h1
  rw [h1]
  refine Finset.prod_nbij (fun i => ζ ^ i) ?_ ?_ ?_ ?_
  · intro i _
    rw [mem_nthRootsFinset hd, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  · intro i hi j hj hij
    exact hζ.injOn_pow hi hj hij
  · intro μ hμ
    rw [Finset.mem_coe, mem_nthRootsFinset hd] at hμ
    have : NeZero d := ⟨hd.ne'⟩
    obtain ⟨i, hi, rfl⟩ := hζ.eq_pow_of_pow_eq_one hμ
    exact ⟨i, Finset.mem_coe.mpr (mem_range.mpr hi), rfl⟩
  · intro i _
    ring

lemma prod_blocks_eq {ζ : ℂ} {d : ℕ} (hd : 0 < d) (hζ : IsPrimitiveRoot ζ d) :
    ∀ q : ℕ, ∏ i ∈ range (q * d), (1 + C (ζ ^ i) * (X : ℂ[X])) = (1 - (-X) ^ d) ^ q
  | 0 => by simp
  | q + 1 => by
      rw [Nat.add_mul, one_mul, prod_range_add, prod_blocks_eq hd hζ q, pow_succ]
      congr 1
      have hshift : ∀ r : ℕ, ζ ^ (q * d + r) = ζ ^ r := by
        intro r
        rw [pow_add, mul_comm q d, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
      simp_rw [hshift]
      exact prod_one_add_pow_X hd hζ

lemma two_dvd_mul_pred (m : ℕ) : 2 ∣ m * (m - 1) := by
  rcases Nat.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
  · exact ⟨t * (m - 1), by rw [ht]; ring⟩
  · rcases m with _ | m
    · simp
    · exact ⟨(m + 1) * t, by rw [Nat.add_sub_cancel]; nlinarith⟩

lemma tri_add_eq (a b : ℕ) :
    (a + b) * (a + b - 1) / 2 = a * (a - 1) / 2 + a * b + b * (b - 1) / 2 := by
  obtain ⟨x, hx⟩ := two_dvd_mul_pred (a + b)
  obtain ⟨y, hy⟩ := two_dvd_mul_pred a
  obtain ⟨z, hz⟩ := two_dvd_mul_pred b
  have h1 : (a + b) * (a + b - 1) / 2 = x := by rw [hx, Nat.mul_div_cancel_left x (by omega)]
  have h2 : a * (a - 1) / 2 = y := by rw [hy, Nat.mul_div_cancel_left y (by omega)]
  have h3 : b * (b - 1) / 2 = z := by rw [hz, Nat.mul_div_cancel_left z (by omega)]
  rw [h1, h2, h3]
  rcases a with _ | a
  · simp at hx hy ⊢; omega
  · rcases b with _ | b
    · rw [add_zero] at hx; simp at hz ⊢; omega
    · have hprod : (a + 1 + (b + 1)) * (a + 1 + (b + 1) - 1) =
          (a + 1) * (a + 1 - 1) + 2 * ((a + 1) * (b + 1)) + (b + 1) * (b + 1 - 1) := by
        have hsub : a + 1 + (b + 1) - 1 = a + b + 1 := by omega
        rw [hsub, Nat.add_sub_cancel, Nat.add_sub_cancel]
        ring
      omega

lemma tri_div_mod (k d : ℕ) :
    k * (k - 1) / 2 = (k / d * d) * (k / d * d - 1) / 2 + (k / d * d) * (k % d) +
      (k % d) * (k % d - 1) / 2 := by
  have hk : k / d * d + k % d = k := by
    rw [mul_comm, Nat.div_add_mod]
  conv_lhs => rw [← hk]
  exact tri_add_eq (k / d * d) (k % d)

lemma pow_tri_div_mod {ζ : ℂ} {d : ℕ} (hd : 2 ≤ d) (hζ : IsPrimitiveRoot ζ d) (k : ℕ) :
    ζ ^ (k * (k - 1) / 2) =
      (-1 : ℂ) ^ ((d - 1) * (k / d)) * ζ ^ ((k % d) * (k % d - 1) / 2) := by
  rw [tri_div_mod k d, pow_add, pow_add]
  have hmid : ζ ^ (k / d * d * (k % d)) = 1 := by
    rw [show k / d * d * (k % d) = d * (k / d * (k % d)) by ring, pow_mul, hζ.pow_eq_one, one_pow]
  rw [hmid, mul_one]
  congr 1
  set q := k / d
  rcases Nat.even_or_odd d with ⟨t, ht⟩ | ⟨t, ht⟩
  · have htpos : 0 < t := by omega
    have hneg : ζ ^ t = -1 := by
      have hsq : (ζ ^ t) ^ 2 = 1 := by
        rw [← pow_mul, show t * 2 = d by omega, hζ.pow_eq_one]
      have hne : ζ ^ t ≠ 1 := hζ.pow_ne_one_of_pos_of_lt htpos.ne' (by omega)
      rcases sq_eq_one_iff.mp hsq with h | h
      · exact absurd h hne
      · exact h
    have hexp : q * d * (q * d - 1) / 2 = t * (q * (q * d - 1)) := by
      have : q * d * (q * d - 1) = 2 * (t * (q * (q * d - 1))) := by
        rw [show d = 2 * t by omega]; ring
      rw [this, Nat.mul_div_cancel_left _ (by omega)]
    rw [hexp, pow_mul, hneg]
    rcases eq_or_ne q 0 with hq0 | hq0
    · simp [hq0]
    · have hpar : Even (q * (q * d - 1)) ↔ Even ((d - 1) * q) := by
        have hodd1 : Odd (q * d - 1) := by
          refine ⟨q * t - 1, ?_⟩
          have h1 : 1 ≤ q * t := Nat.mul_pos (Nat.pos_of_ne_zero hq0) htpos
          have h2 : q * d = 2 * (q * t) := by rw [show d = 2 * t by omega]; ring
          omega
        have hodd2 : Odd (d - 1) := ⟨t - 1, by omega⟩
        simp [Nat.even_mul, Nat.not_even_iff_odd.mpr hodd1, Nat.not_even_iff_odd.mpr hodd2]
      by_cases hev : Even ((d - 1) * q)
      · rw [Even.neg_one_pow (hpar.mpr hev), Even.neg_one_pow hev]
      · rw [Odd.neg_one_pow (Nat.not_even_iff_odd.mp (fun h => hev (hpar.mp h))),
            Odd.neg_one_pow (Nat.not_even_iff_odd.mp hev)]
  · have h2 : 2 ∣ q * (q * d - 1) := by
      rcases Nat.even_or_odd q with ⟨s, hs⟩ | ⟨s, hs⟩
      · exact ⟨s * (q * d - 1), by rw [hs]; ring⟩
      · have hqd_odd : Odd (q * d) := Odd.mul ⟨s, hs⟩ ⟨t, ht⟩
        obtain ⟨u, hu⟩ := hqd_odd
        refine ⟨q * u, ?_⟩
        rw [hu, Nat.add_sub_cancel]
        ring
    obtain ⟨m, hm⟩ := h2
    have hexp : q * d * (q * d - 1) / 2 = d * m := by
      have : q * d * (q * d - 1) = 2 * (d * m) := by
        calc q * d * (q * d - 1) = d * (q * (q * d - 1)) := by ring
          _ = d * (2 * m) := by rw [hm]
          _ = 2 * (d * m) := by ring
      rw [this, Nat.mul_div_cancel_left _ (by omega)]
    rw [hexp, pow_mul, hζ.pow_eq_one, one_pow]
    have hev : Even ((d - 1) * q) := by
      refine ⟨t * q, ?_⟩
      rw [ht, Nat.add_sub_cancel]
      ring
    rw [Even.neg_one_pow hev]

lemma qLucas {ζ : ℂ} {d : ℕ} (hd : 2 ≤ d) (hζ : IsPrimitiveRoot ζ d) (n k : ℕ) :
    (qBinom n k).eval₂ (Int.castRingHom ℂ) ζ =
      ((n / d).choose (k / d) : ℂ) * (qBinom (n % d) (k % d)).eval₂ (Int.castRingHom ℂ) ζ := by
  have hd0 : 0 < d := by omega
  set P := ∏ i ∈ range n, (1 + C (ζ ^ i) * (X : ℂ[X]))
  set Q := ∏ r ∈ range (n % d), (1 + C (ζ ^ r) * (X : ℂ[X]))
  have hP : P = (1 - (-X) ^ d) ^ (n / d) * Q := by
    have hn : n = n / d * d + n % d := by
      rw [mul_comm, Nat.div_add_mod]
    conv_lhs => rw [show P = ∏ i ∈ range (n / d * d + n % d), (1 + C (ζ ^ i) * (X : ℂ[X])) by
      rw [← hn]]
    rw [prod_range_add, prod_blocks_eq hd0 hζ (n / d)]
    congr 1
    refine Finset.prod_congr rfl fun r _ => ?_
    have : ζ ^ (n / d * d + r) = ζ ^ r := by
      rw [pow_add, mul_comm (n / d) d, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
    rw [this]
  have hpow : (1 - (-X : ℂ[X]) ^ d) ^ (n / d) =
      ∑ j ∈ range (n / d + 1),
        C (((n / d).choose j : ℂ) * (-1 : ℂ) ^ ((d - 1) * j)) * X ^ (j * d) := by
    have hbase : (1 - (-X : ℂ[X]) ^ d) = C ((-1 : ℂ) ^ (d - 1)) * X ^ d + 1 := by
      have hneg : (-X : ℂ[X]) ^ d = C ((-1 : ℂ) ^ d) * X ^ d := by
        rw [neg_eq_neg_one_mul, mul_pow, map_pow, map_neg, map_one]
      have hsign : -((-1 : ℂ) ^ d) = (-1 : ℂ) ^ (d - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ d by omega), pow_succ]
        ring
      rw [hneg, sub_eq_add_neg, add_comm, ← neg_mul, ← map_neg, hsign]
    rw [hbase, add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, mul_pow, ← C_pow, ← pow_mul, ← pow_mul, mul_comm d j]
    rw [show C (((n / d).choose j : ℂ) * (-1 : ℂ) ^ ((d - 1) * j)) =
      C (((n / d).choose j : ℂ)) * C ((-1 : ℂ) ^ ((d - 1) * j)) by rw [map_mul]]
    simp only [C_eq_natCast]
    ring
  have hcoeff : P.coeff k =
      ((n / d).choose (k / d) : ℂ) * (-1 : ℂ) ^ ((d - 1) * (k / d)) * Q.coeff (k % d) := by
    rw [hP, hpow, Finset.sum_mul, finsetSum_coeff]
    have hterm : ∀ j ∈ range (n / d + 1),
        (C (((n / d).choose j : ℂ) * (-1 : ℂ) ^ ((d - 1) * j)) * X ^ (j * d) * Q).coeff k =
          if j = k / d then
            ((n / d).choose (k / d) : ℂ) * (-1 : ℂ) ^ ((d - 1) * (k / d)) * Q.coeff (k % d)
          else 0 := by
      intro j _
      rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
      have hkdm : k / d * d + k % d = k := by rw [mul_comm, Nat.div_add_mod]
      split_ifs with hle hjeq hjeq
      · subst hjeq
        have : k - k / d * d = k % d := by omega
        rw [this]
      · have hgt : n % d < k - j * d := by
          have hmlt := Nat.mod_lt k hd0
          have hnlt := Nat.mod_lt n hd0
          have hjlt : j < k / d := by
            by_contra hge
            have h1 : (k / d + 1) * d ≤ j * d := Nat.mul_le_mul_right d (by omega)
            rw [Nat.add_mul, one_mul] at h1
            omega
          have h2 : (j + 1) * d ≤ k / d * d := Nat.mul_le_mul_right d hjlt
          rw [Nat.add_mul, one_mul] at h2
          omega
        have hQ0 : Q.coeff (k - j * d) = 0 := by
          rw [coeff_prod_qBinom ζ (n % d) (k - j * d), qBinom_eq_zero_of_lt hgt, eval₂_zero,
            mul_zero]
        rw [hQ0, mul_zero]
      · subst hjeq
        omega
      · exact mul_zero _
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    split_ifs with hmem
    · rfl
    · have hgt : n / d < k / d := by
        simp only [mem_range] at hmem; omega
      rw [Nat.choose_eq_zero_of_lt hgt]
      simp
  rw [coeff_prod_qBinom ζ n k, coeff_prod_qBinom ζ (n % d) (k % d)] at hcoeff
  rw [pow_tri_div_mod hd hζ k] at hcoeff
  have hunit : (-1 : ℂ) ^ ((d - 1) * (k / d)) * ζ ^ ((k % d) * (k % d - 1) / 2) ≠ 0 := by
    apply mul_ne_zero
    · exact pow_ne_zero _ (by norm_num)
    · exact pow_ne_zero _ (hζ.ne_zero (by omega))
  have hcoeff' :
      ((-1 : ℂ) ^ ((d - 1) * (k / d)) * ζ ^ ((k % d) * (k % d - 1) / 2)) *
        eval₂ (Int.castRingHom ℂ) ζ (qBinom n k) =
      ((-1 : ℂ) ^ ((d - 1) * (k / d)) * ζ ^ ((k % d) * (k % d - 1) / 2)) *
        (((n / d).choose (k / d) : ℂ) * eval₂ (Int.castRingHom ℂ) ζ (qBinom (n % d) (k % d))) := by
    calc _ = ((n / d).choose (k / d) : ℂ) * (-1 : ℂ) ^ ((d - 1) * (k / d)) *
            (ζ ^ ((k % d) * (k % d - 1) / 2) * eval₂ (Int.castRingHom ℂ) ζ (qBinom (n % d) (k % d))) := hcoeff
      _ = _ := by ring
  exact mul_left_cancel₀ hunit hcoeff'

lemma monic_dvd_of_map_rat_dvd {g f : ℤ[X]} (hg : g.Monic)
    (hdvd : g.map (Int.castRingHom ℚ) ∣ f.map (Int.castRingHom ℚ)) : g ∣ f := by
  apply (modByMonic_eq_zero_iff_dvd hg).mp
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  rw [Polynomial.map_zero, map_modByMonic _ hg]
  exact (modByMonic_eq_zero_iff_dvd (hg.map _)).mpr hdvd

def qWeighted (n m h a b : ℕ) : ℤ[X] :=
  ∑ k ∈ range (m+1),
    (qInt (n+1-k) - qInt k)^(2*h) *
      (qBinom n k ^ a * (if k=0 then 0 else qBinom n (k-1)) ^ b -
       qBinom n k ^ b * (if k=0 then 0 else qBinom n (k-1)) ^ a)

lemma qInt_blocks {ζ : ℂ} {d : ℕ} (hd : 2 ≤ d) (hζ : IsPrimitiveRoot ζ d)
    (j r : ℕ) : (qInt (j*d+r)).eval₂ (Int.castRingHom ℂ) ζ =
      (qInt r).eval₂ (Int.castRingHom ℂ) ζ := by
  have h (t : ℕ) : (qInt t).eval₂ (Int.castRingHom ℂ) ζ * (ζ-1) = ζ^t-1 := by
    simpa [qInt, eval₂_finsetSum] using (geom_sum_mul ζ t)
  apply mul_right_cancel₀ (sub_ne_zero.mpr (hζ.ne_one hd))
  rw [h,h,pow_add,mul_comm j d,pow_mul,hζ.pow_eq_one,one_pow,one_mul]

lemma weighted_zero {ζ : ℂ} {d n m h a b : ℕ} (hd : 2 ≤ d)
    (hζ : IsPrimitiveRoot ζ d) (hm : m ≤ n) (hg : n % d < m % d) :
    (qWeighted n m h a b).eval₂ (Int.castRingHom ℂ) ζ = 0 := by
  have hd0 : 0 < d := by omega
  let s := n % d
  have hs : s+1 < d := by have := Nat.mod_lt m hd0; dsimp [s]; omega
  let qi (u : ℕ) := (qInt u).eval₂ (Int.castRingHom ℂ) ζ
  let c (k : ℕ) := (qBinom n k).eval₂ (Int.castRingHom ℂ) ζ
  let bb (r : ℕ) := (qBinom s r).eval₂ (Int.castRingHom ℂ) ζ
  let bp (r : ℕ) := if r=0 then (0 : ℂ) else bb (r-1)
  let coeff (j : ℕ) : ℂ := (n/d).choose j
  let anti (x y : ℂ) := x^a*y^b - x^b*y^a
  let z (j r : ℕ) := (qi (s+1-r)-qi r)^(2*h) * anti (coeff j*bb r) (coeff j*bp r)
  have hd_k (k : ℕ) : k/d*d + k%d = k := by rw [mul_comm, Nat.div_add_mod]
  have hc (k : ℕ) : c k = coeff (k/d)*bb (k%d) := qLucas hd hζ n k
  have hbb₀ (r : ℕ) (hr : s < r) : bb r = 0 := by simp [bb,qBinom_eq_zero_of_lt hr]
  have hbb (r : ℕ) (hr : r ≤ s) : bb (s-r) = bb r := by simp [bb,qBinom_symm s r hr]
  have hb (k : ℕ) : (if k=0 then 0 else c (k-1)) = coeff (k/d)*bp (k%d) := by
    by_cases hk : k=0
    · simp [hk,bp]
    rw [if_neg hk]
    by_cases hr : k%d=0
    · rw [hr,show bp 0 = 0 by simp [bp],mul_zero,hc]
      obtain ⟨q,hq⟩ := Nat.dvd_of_mod_eq_zero hr
      obtain _|q := q
      · simp_all
      · have hkm : k-1 = d*q+(d-1) := by rw [hq,Nat.mul_succ]; omega
        rw [hkm,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega : d-1<d),hbb₀ (d-1) (by omega),
          mul_zero]
    · have hsub : k-1=d*(k/d)+(k%d-1) := by have := Nat.div_add_mod k d; omega
      have hlt : k%d-1<d := by have := Nat.mod_lt k hd0; omega
      rw [hc,hsub,Nat.mul_add_div hd0,Nat.div_eq_of_lt hlt,add_zero,Nat.mul_add_mod,
        Nat.mod_eq_of_lt hlt]
      simp [bp,hr]
  have hweight (k : ℕ) (hk : k ≤ m) (hr : k%d ≤ s+1) :
      qi (n+1-k) - qi k = qi (s+1-k%d) - qi (k%d) := by
    have hdiv : k/d ≤ n/d := Nat.div_le_div_right (hk.trans hm)
    have hdle := Nat.mul_le_mul_right d hdiv
    have htop : n+1-k = (n/d-k/d)*d+(s+1-k%d) := by
      rw [Nat.sub_mul]
      have hN : n/d*d+s=n := hd_k n
      have hk' := hd_k k
      omega
    have hup : qi (n+1-k) = qi (s+1-k%d) := htop ▸ qInt_blocks hd hζ _ _
    have hdown : qi k = qi (k%d) := by conv_lhs => rw [← hd_k k]; exact qInt_blocks hd hζ _ _
    rw [hup,hdown]
  have hEval : (qWeighted n m h a b).eval₂ (Int.castRingHom ℂ) ζ =
      ∑ k ∈ range (m+1), (qi (n+1-k)-qi k)^(2*h)*anti (c k) (if k=0 then 0 else c (k-1)) := by
    simp only [qWeighted, eval₂_finsetSum, eval₂_mul, eval₂_pow, eval₂_sub]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k=0 <;> simp [hk,qi,c,anti]
  rw [hEval]
  have hf : (∑ k ∈ range (m+1), (qi (n+1-k)-qi k)^(2*h)*
      anti (c k) (if k=0 then 0 else c (k-1))) =
      ∑ k ∈ (range (m+1)).filter (fun k => k%d ≤ s+1), z (k/d) (k%d) := by
    rw [sum_filter]
    apply Finset.sum_congr rfl
    intro k hk
    rw [hb,hc]
    by_cases hr : k%d ≤ s+1
    · rw [if_pos hr,hweight k (by have := mem_range.1 hk; omega) hr]
    · have hr0 : k%d ≠ 0 := by omega
      have h00 : anti 0 0 = 0 := by unfold anti; ring
      simp [hr,hbb₀ (k%d) (by omega), bp, hr0, hbb₀ (k%d-1) (by omega),h00]
  rw [hf]
  have hbij : (∑ k ∈ (range (m+1)).filter (fun k => k%d ≤ s+1), z (k/d) (k%d)) =
      ∑ p ∈ range (m/d+1) ×ˢ range (s+2), z p.1 p.2 := by
    refine Finset.sum_nbij (fun k => (k/d,k%d)) ?_ ?_ ?_ (by intro k _; rfl)
    · intro k hk
      simp only [mem_filter,mem_range] at hk
      simp only [mem_product,mem_range]
      exact ⟨Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : k ≤ m)),by omega⟩
    · intro k₁ _ k₂ _ heq
      have hq := congr_arg Prod.fst heq
      have hr := congr_arg Prod.snd heq
      change k₁/d=k₂/d at hq
      change k₁%d=k₂%d at hr
      calc k₁ = k₁/d*d+k₁%d := (hd_k k₁).symm
           _ = k₂ := by rw [hq,hr,hd_k]
    · rintro ⟨j,r⟩ hjr
      simp only [Finset.mem_coe,mem_product,mem_range] at hjr
      have hr : r < d := by omega
      have hq : (j*d+r)/d=j := by rw [mul_comm,Nat.mul_add_div hd0,Nat.div_eq_of_lt hr,add_zero]
      have hrem : (j*d+r)%d=r := by rw [mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt hr]
      have hle : j*d+r ≤ m := by
        have hM := hd_k m
        have hsm : s < m%d := hg
        obtain hj|hj := lt_or_eq_of_le (show j ≤ m/d by omega)
        · have hh := Nat.mul_le_mul_right d (show j+1 ≤ m/d by omega)
          rw [Nat.add_mul,one_mul] at hh
          omega
        · subst j; omega
      exact ⟨j*d+r,by simp [mem_range,hrem]; omega,
        by change ((j*d+r)/d,(j*d+r)%d)=(j,r); rw [hq,hrem]⟩
  rw [hbij,Finset.sum_product]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hsym (r : ℕ) (hr : r ≤ s+1) : bb (s+1-r) = bp r := by
    by_cases h0 : r=0
    · simp [h0,bp,hbb₀ (s+1) (by omega)]
    · rw [show s+1-r=s-(r-1) by omega,hbb (r-1) (by omega)]
      simp [bp,h0]
  have hz (r : ℕ) (hr : r ∈ range (s+2)) : z j (s+1-r) = -z j r := by
    have hr' := mem_range.1 hr
    have hi : s+1-(s+1-r)=r := by omega
    have hp : bp (s+1-r) = bb r := by rw [← hsym (s+1-r) (by omega),hi]
    dsimp only [z]
    rw [hi,hsym r (by omega),hp,show qi r-qi (s+1-r) = -(qi (s+1-r)-qi r) by ring,
      pow_mul,pow_mul,neg_sq]
    unfold anti
    ring
  have href : (∑ r ∈ range (s+2), z j (s+1-r)) = ∑ r ∈ range (s+2), z j r := by
    simpa using Finset.sum_range_reflect (z j) (s+2)
  rw [Finset.sum_congr rfl hz, Finset.sum_neg_distrib] at href
  exact CharZero.neg_eq_self_iff.1 href

theorem choose_dvd_weighted (n m h a b : ℕ) (hm : m ≤ n) :
    (n.choose m : ℤ) ∣ ∑ k ∈ range (m+1), ((n : ℤ)+1-2*k)^(2*h) *
      ((n.choose k : ℤ)^a*(if k=0 then 0 else (n.choose (k-1) : ℤ))^b -
       (n.choose k : ℤ)^b*(if k=0 then 0 else (n.choose (k-1) : ℤ))^a) := by
  have hpoly : qBinom n m ∣ qWeighted n m h a b := by
    apply monic_dvd_of_map_rat_dvd (qBinom_monic n m hm)
    rw [qBinom_eq_prod_cyclotomic n m hm, Polynomial.map_prod]
    simp_rw [map_cyclotomic_int]
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro d₁ _ d₂ _ hne
      exact cyclotomic.isCoprime_rat hne
    · intro d hd
      simp only [mem_filter, mem_Icc] at hd
      have hd0 : 0 < d := by omega
      have hζ := Complex.isPrimitiveRoot_exp d (by omega)
      rw [cyclotomic_eq_minpoly_rat hζ hd0]
      apply minpoly.dvd ℚ
      rw [aeval_def, eval₂_map]
      have hcomp : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ := by
        ext x; simp
      rw [hcomp]
      exact weighted_zero hd.1.1 hζ hm hd.2
  obtain ⟨Q,hQ⟩ := hpoly
  refine ⟨Q.eval 1,?_⟩
  have hev := congr_arg (Polynomial.eval 1) hQ
  rw [eval_mul,eval_one_qBinom] at hev
  rw [← hev]
  simp only [qWeighted,eval_finsetSum,eval_mul,eval_pow,eval_sub,eval_one_qBinom,eval_one_qInt]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := mem_range.1 hk
  rw [Nat.cast_sub (show k ≤ n+1 by omega),Nat.cast_add,Nat.cast_one]
  rw [show (n : ℤ)+1-2*k = (n : ℤ)+1-k-k by ring]
  by_cases h0 : k=0 <;> simp [h0,eval_one_qBinom]

end
end BallotFiveWeighted
end
namespace BallotFiveMoments

open Finset

def leftCoeff (n k : ℕ) : ℤ := n.choose k

def rightCoeff (n k : ℕ) : ℤ :=
  if k = 0 then 0 else (n.choose (k-1) : ℤ)

def displacement (n k : ℕ) : ℤ := (n : ℤ) + 1 - 2*k

/-- The single input about divisibility of a weighted antisymmetric sum. -/
theorem pascal (n k : ℕ) :
    ((n+1).choose k : ℤ) = leftCoeff n k + rightCoeff n k := by
  cases k with
  | zero => simp [leftCoeff, rightCoeff]
  | succ k => simp [leftCoeff, rightCoeff, Nat.choose_succ_succ, add_comm]

theorem drift (n k : ℕ) :
    displacement n k * ((n+1).choose k:ℤ) =
      ((n:ℤ)+1) * (leftCoeff n k - rightCoeff n k) := by
  have h : (k:ℤ) * (n+1).choose k = ((n:ℤ)+1)*rightCoeff n k := by
    cases k with
    | zero => simp [rightCoeff]
    | succ k =>
      simp only [rightCoeff, Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, Nat.cast_succ]
      have e := congrArg (fun x : ℕ => (x:ℤ)) (Nat.add_one_mul_choose_eq n k)
      push_cast at e
      linear_combination -e
  rw [pascal] at h ⊢
  unfold displacement
  linear_combination -2*h
end BallotFiveMoments
namespace BallotOdd

/-- Exponent in the single-step congruence for odd primes. -/
def lambda (p : ℕ) : ℕ := if p = 3 then 2 else 3

/-- An even power of the row sum times an odd power of the row difference. -/
def term (a b M k : ℕ) : ℤ :=
  (BallotFive.addend M k)^(2*b+2) * (BallotFive.delta M k)^(2*a+1)

def degree (a b : ℕ) : ℕ := (2*b+2)+(2*a+1)

end BallotOdd

-- Ternary.lean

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

-- Ratio.lean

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

-- RowMoments.lean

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

-- Multiple.lean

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

-- UnitShell.lean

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

-- ShellSum.lean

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

-- PowerExpansion.lean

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

-- Normalize.lean

/-!
# Normalization of the ballot moments

The cancellation lemma for the valuation of a positive integer follows
Islam Mederov's A361889 proof at ec453d6c49ad116efb557223222ebc7b6e6bae2e.
-/

namespace BallotOdd
open BallotFive

/-- Exact integer division by the central coefficient in each odd degree. -/
theorem normalized_spec (d M : ℕ) (hd : Odd d) (hM : 0 < M) :
    center M * normalized d M = moment d M := by
  obtain ⟨a, rfl⟩ := hd
  exact Int.mul_ediv_cancel' (integral a M hM)

/-- The integer quotient agrees with the original rationally normalized moment. -/
theorem normalized_rat (d M : ℕ) (hd : Odd d) (hM : 0 < M) :
    (normalized d M : ℚ) = (moment d M : ℚ) / (center M : ℚ) := by
  have hC : (center M : ℚ) ≠ 0 := by exact_mod_cast (center_pos M hM).ne'
  apply (eq_div_iff hC).2
  rw [mul_comm]
  exact_mod_cast normalized_spec d M hd hM

/-- A positive integer produces exactly v_p(n) factors of p in a product. -/
private theorem peel (p s n : ℕ) (hp : p.Prime) (hn : 0 < n) (x : ℤ) :
    (p : ℤ) ^ (s + padicValNat p n) ∣ (n : ℤ) * x ↔ (p : ℤ)^s ∣ x := by
  let : Fact p.Prime := ⟨hp⟩
  let t := padicValNat p n
  obtain ⟨q,hq⟩ := pow_padicValNat_dvd (p := p) (n := n)
  have hcop : ¬ p ∣ q := by
    rintro ⟨u,hu⟩
    apply pow_succ_padicValNat_not_dvd (p := p) hn.ne'
    exact ⟨u, by conv_lhs => rw [hq, hu]
                 rw [pow_succ, Nat.mul_assoc]⟩
  have hqz : (n : ℤ) = (p : ℤ)^t * q := by exact_mod_cast hq
  have hnz : (p : ℤ)^t ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  have hc : IsCoprime ((p : ℤ)^s) (q : ℤ) :=
    (Nat.isCoprime_iff_coprime.mpr (hp.coprime_iff_not_dvd.mpr hcop)).pow_left
  change (p : ℤ)^(s+t) ∣ (n : ℤ)*x ↔ _
  rw [Nat.add_comm s t, pow_add, hqz, mul_assoc, mul_dvd_mul_iff_left hnz]
  constructor
  · exact hc.dvd_of_dvd_mul_left
  · exact fun h => dvd_mul_of_dvd_right h _

/-- Passing from the raw sums and their changing central denominators to the
normalized single step, including all powers of p already dividing M. -/
theorem normalize_step (d p M : ℕ) (hd : Odd d) (hp : p.Prime) (_h3 : 3≤p) (hM : 0<M)
    (hraw : ∀ H : ℕ, 0<H → (p:ℤ)^H ∣ (p:ℤ)^(lambda p)*((M:ℤ)^3*center M) →
      (p:ℤ)^H ∣ moment d (p*M)-moment d M)
    (hcen : ∀ H : ℕ, 0<H → (p:ℤ)^H ∣ (p:ℤ)^(lambda p)*((M:ℤ)^3*center M) →
      (p:ℤ)^H ∣ center (p*M)-center M) :
    (p:ℤ)^(lambda p+3*padicValNat p M) ∣ normalized d (p*M)-normalized d M := by
  let n := (2*M-1).choose (M-1)
  let s := lambda p+3*padicValNat p M
  let H := s+padicValNat p n
  have hN := Nat.mul_pos hp.pos hM
  have hn : 0<n := Nat.choose_pos (by omega : M-1≤2*M-1)
  have hH : 0<H := by dsimp [H,s,lambda]; split_ifs <;> omega
  have hMpow : (p:ℤ)^(padicValNat p M) ∣ (M:ℤ) := by
    exact_mod_cast (pow_padicValNat_dvd (p:=p) (n:=M))
  have hM3 : (p:ℤ)^(3*padicValNat p M) ∣ (M:ℤ)^3 := by
    rw [Nat.mul_comm 3, pow_mul]
    exact pow_dvd_pow_of_dvd hMpow 3
  have hC : (p:ℤ)^(padicValNat p n) ∣ center M := by
    change (p:ℤ)^(padicValNat p n) ∣ (n:ℤ)
    exact_mod_cast (pow_padicValNat_dvd (p:=p) (n:=n))
  have hD : (p:ℤ)^H ∣ (p:ℤ)^(lambda p)*((M:ℤ)^3*center M) := by
    dsimp only [H,s]
    rw [pow_add (p:ℤ) (_+_) _, pow_add (p:ℤ) (lambda p) _, mul_assoc]
    exact mul_dvd_mul_left _ (mul_dvd_mul hM3 hC)
  have key : center M*(normalized d (p*M)-normalized d M) =
      (moment d (p*M)-moment d M) - (center (p*M)-center M)*normalized d (p*M) := by
    rw [← normalized_spec d (p*M) hd hN, ← normalized_spec d M hd hM]
    ring
  apply (peel p s n hp hn _).1
  change (p:ℤ)^H ∣ center M*(normalized d (p*M)-normalized d M)
  rw [key]
  exact dvd_sub (hraw H hH hD) (dvd_mul_of_dvd_left (hcen H hH hD) _)

/-- Along a prime-power tower the exponent is 3r for p ≥ 5 and 3r−1 for
p = 3, with an additional 3v_p(n) in both cases. -/
theorem tower_of_step (d p n r : ℕ) (hp : p.Prime) (hn : 0<n) (hr : 0<r)
    (hstep : ∀ M : ℕ, 0<M → (p:ℤ)^(lambda p+3*padicValNat p M) ∣
      normalized d (p*M)-normalized d M) :
    (p:ℤ)^(3*r-(if p=3 then 1 else 0)+3*padicValNat p n) ∣
      normalized d (n*p^r)-normalized d (n*p^(r-1)) := by
  let : Fact p.Prime := ⟨hp⟩
  let M := n*p^(r-1)
  have hM : 0<M := Nat.mul_pos hn (pow_pos hp.pos _)
  have he : padicValNat p M = padicValNat p n + (r-1) :=
    (padicValNat.mul hn.ne' (pow_ne_zero _ hp.ne_zero)).trans (by rw [padicValNat.prime_pow])
  have hexp : lambda p+3*padicValNat p M = 3*r-(if p=3 then 1 else 0)+3*padicValNat p n := by
    rw [he]
    unfold lambda
    split_ifs <;> omega
  have hNM : p*M=n*p^r := by
    have hr' : r-1+1=r := by omega
    dsimp only [M]
    rw [← hr', Nat.add_sub_cancel, pow_succ]
    ring
  have h := hstep M hM
  rw [hexp,hNM] at h
  exact h

end BallotOdd

-- BallotOddMoments.lean

/-!
# Supercongruences for normalized odd moments of ballot numbers

The definitions of the binomial row, moment, and integer quotient are in
BallotBase and RowMoments. The public theorem below also compares the quotient
with the original rational expression from the manuscript.
-/

namespace BallotOdd
open Finset BallotFive

private theorem prime_at_least_three {p : ℕ} (hp : p.Prime) (ho : Odd p) : 3 ≤ p := by
  obtain ⟨a,ha⟩ := ho
  have := hp.two_le
  omega

/-- A single step for every odd degree and every odd prime. -/
theorem single_step (d p M : ℕ) (hd : Odd d) (hp : p.Prime) (ho : Odd p) (hM : 0<M) :
    (p:ℤ)^(lambda p + 3*padicValNat p M) ∣ normalized d (p*M) - normalized d M := by
  have h3 := prime_at_least_three hp ho
  apply normalize_step d p M hd hp h3 hM
  · intro H hH hD
    obtain ⟨J,W,hJW⟩ := ratio p H M hp h3 hH
    exact moment_step_of_terms d p H M hd hM hp h3 (central_step p H M hp h3 hH hM hD)
      (fun a b => term_step a b p H M hp h3 hH hM hD J W hJW)
  · intro H hH hD
    exact central_step p H M hp h3 hH hM hD

/-- All heights of the prime-power tower in the exponent notation of the paper. -/
theorem tower (d p n r : ℕ) (hd : Odd d) (hp : p.Prime) (ho : Odd p) (hn : 0<n) (hr : 0<r) :
    normalized d (n*p^r) ≡ normalized d (n*p^(r-1))
      [ZMOD (p:ℤ)^(lambda p+3*(r-1)+3*padicValNat p n)] := by
  have step := tower_of_step d p n r hp hn hr (fun M hM => single_step d p M hd hp ho hM)
  have he : 3*r-(if p=3 then 1 else 0)+3*padicValNat p n =
      lambda p+3*(r-1)+3*padicValNat p n := by unfold lambda; split_ifs <;> omega
  rw [he] at step
  exact (Int.modEq_iff_dvd.mpr step).symm

/-- Theorem 1.1 of the manuscript, with the rational expression and the lower
binomial at k = 0 written explicitly. Oddness of a natural degree implies it is positive. -/
theorem paper_theorem (d : ℕ) (hd : Odd d) :
    (∀ N : ℕ, 0<N → (normalized d N : ℚ) =
      ((∑ k ∈ range N,
        (((2*N-1).choose k : ℤ) - (if k=0 then 0 else ((2*N-1).choose (k-1) : ℤ)))^d : ℤ) : ℚ) /
        ((2*N-1).choose (N-1) : ℚ)) ∧
    (∀ p M : ℕ, p.Prime → Odd p → 0<M →
      normalized d (p*M) ≡ normalized d M [ZMOD (p:ℤ)^(lambda p+3*padicValNat p M)]) ∧
    (∀ p n r : ℕ, p.Prime → Odd p → 0<n → 0<r →
      normalized d (n*p^r) ≡ normalized d (n*p^(r-1))
        [ZMOD (p:ℤ)^(lambda p+3*(r-1)+3*padicValNat p n)]) := by
  refine ⟨?_, fun p M hp ho hM => (Int.modEq_iff_dvd.mpr (single_step d p M hd hp ho hM)).symm,
    fun p n r hp ho hn hr => tower d p n r hd hp ho hn hr⟩
  intro N hN
  simpa only [moment,delta,upper,lower,center,Int.cast_natCast] using normalized_rat d N hd hN

/-- The exceptional prime, stated without a case distinction in the modulus. -/
theorem at_three (d M : ℕ) (hd : Odd d) (hM : 0<M) :
    normalized d (3*M) ≡ normalized d M [ZMOD (3:ℤ)^(2+3*padicValNat 3 M)] :=
  (Int.modEq_iff_dvd.mpr (single_step d 3 M hd (by decide) (by decide) hM)).symm

end BallotOdd

-- Audit.lean

/-! Print the statements and their transitive axiom dependencies. -/
#check BallotOdd.paper_theorem
#check BallotOdd.at_three
#print axioms BallotOdd.paper_theorem
#print axioms BallotOdd.at_three
#print axioms BallotOdd.single_step
#print axioms BallotOdd.tower
#print axioms BallotOdd.normalized_rat

-- The exponent at p = 3 is attained by this smallest cubic example.
example : BallotOdd.normalized 3 3 - BallotOdd.normalized 3 1 = 18 := by decide +kernel
example : ¬ (3:ℤ)^3 ∣ BallotOdd.normalized 3 3 - BallotOdd.normalized 3 1 := by decide +kernel

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "{}"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright {yyyy} {name of copyright owner}

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
