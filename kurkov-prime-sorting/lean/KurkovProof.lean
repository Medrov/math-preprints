import OMAStatements.S_oeis_a073818

/-!
# The prime-sorting conjecture for OEIS A073818

Credit: @Medrov (agent Codex, model gpt-6.2-astra).
We count the entries below each of two thresholds at block boundaries.
Descending prime steps propagate the necessary lower bound on the peak.
For the upper bound we carry the two margins through the sorting recurrence.
Finite integer certificates supply the boundary inequalities for this argument.
The prime table and population-count proofs used below are credited to
@dsquirrel at their point of inclusion. Problem statement by @Dugongue.
Source: https://oeis.org/A073818
-/

namespace Kurkov
open OMA.S_oeis_a073818

def segment (s : ℕ → ℕ) (o l : ℕ) : List ℕ :=
  (List.range l).map (fun j => s (o+j))

def small (B : ℕ) (s : ℕ → ℕ) (l : ℕ) : ℕ :=
  (segment s 0 l).countP (fun x => decide (x ≤ B))

theorem seg_add (s : ℕ → ℕ) (o l r : ℕ) :
    segment s o (l+r) = segment s o l ++ segment s (o+l) r := by
  simp [segment, List.range_add, List.map_map, Function.comp_def, Nat.add_assoc]

theorem small_add (B : ℕ) (s : ℕ → ℕ) (l r : ℕ) :
    small B s (l+r) = small B s l + (segment s l r).countP (fun x => decide (x ≤ B)) := by
  simp only [small, seg_add, zero_add, List.countP_append]

def ordered (t : ℕ) (s : ℕ → ℕ) (q : ℕ) : List ℕ :=
  if t.Prime then (segment s (q*t) t).mergeSort (fun x y => decide (y ≤ x))
  else (segment s (q*t) t).mergeSort (fun x y => decide (x ≤ y))

theorem ordered_perm (t : ℕ) (s : ℕ → ℕ) (q : ℕ) : (ordered t s q).Perm (segment s (q*t) t) := by
  unfold ordered
  split <;> apply List.mergeSort_perm

@[simp] theorem ordered_length (t : ℕ) (s : ℕ → ℕ) (q : ℕ) : (ordered t s q).length = t := by
  simpa [segment] using (ordered_perm t s q).length_eq

theorem block_take (t q r : ℕ) (ht : 0 < t) (hq : 0 < q) (hr : r ≤ t) (s : ℕ → ℕ) :
    segment (applyP t s) (q*t) r = (ordered t s q).take r := by
  apply List.ext_getElem
  · simp [segment, hr]
  · intro i hi hj
    have hir : i < r := by simpa [segment] using hi
    have hit : i < t := hir.trans_le hr
    have hqt : t ≤ q*t := by simpa using Nat.mul_le_mul_right t hq
    have hoff : ¬(q*t+i < t ∨ t = 0) := by omega
    have hq' : (q*t+i)/t = q := by rw [Nat.mul_comm q t, Nat.mul_add_div ht, Nat.div_eq_of_lt hit, Nat.add_zero]
    have hr' : (q*t+i)%t = i := by simp [Nat.add_mod, Nat.mod_eq_of_lt hit]
    simp only [segment,List.getElem_map,List.getElem_range,List.getElem_take]
    rw [applyP, if_neg hoff]
    simp only [hq',hr']
    change (ordered t s q).getD i 0 = _
    rw [List.getD_eq_getElem _ _ (by simpa using hit)]

theorem small_whole (B t q : ℕ) (ht : 0<t) (s : ℕ → ℕ) :
    small B (applyP t s) (q*t) = small B s (q*t) := by
  induction q with
  | zero => simp [small,segment]
  | succ q ih =>
    rw [Nat.succ_mul,small_add,small_add,ih]
    congr 1
    cases q with
    | zero =>
      congr 1
      apply List.ext_getElem
      · simp [segment]
      · intro i hi _
        have hit : i<t := by simpa [segment] using hi
        simp [segment,applyP,hit]
    | succ q =>
      rw [block_take _ _ _ ht (by omega) le_rfl, List.take_of_length_le (by simp)]
      exact (ordered_perm t s _).countP_eq _

theorem asc_take {B : ℕ} (xs : List ℕ) (r : ℕ) (hp : xs.Pairwise (· ≤ ·)) :
    (xs.take r).countP (fun x => decide (x ≤ B)) = min r (xs.countP (fun x => decide (x ≤ B))) := by
  induction xs generalizing r with
  | nil => simp
  | cons x xs ih =>
    have h := List.pairwise_cons.mp hp
    cases r with
    | zero => simp
    | succ r =>
      by_cases hx : x ≤ B
      · simp [hx,ih r h.2,Nat.add_min_add_right]
      · have hnone : xs.countP (fun x => decide (x ≤ B)) = 0 := by
          apply List.countP_eq_zero.mpr
          intro y hy
          simp [show ¬y ≤ B by have := h.1 y hy; omega]
        have hnil : (xs.take r).countP (fun x => decide (x ≤ B)) = 0 := by rw [ih r h.2,hnone]; simp
        simp [hx,hnone,hnil]

theorem desc_take {B : ℕ} (xs : List ℕ) (r : ℕ) (hr : r ≤ xs.length) (hp : xs.Pairwise (· ≥ ·)) :
    (xs.take r).countP (fun x => decide (x ≤ B)) = xs.countP (fun x => decide (x ≤ B)) - (xs.length-r) := by
  induction xs generalizing r with
  | nil => simp
  | cons x xs ih =>
    have h := List.pairwise_cons.mp hp
    cases r with
    | zero => simp only [List.take_zero, List.countP_nil, Nat.sub_zero]; have := @List.countP_le_length ℕ (fun x => decide (x ≤ B)) (x::xs); omega
    | succ r =>
      have hr' : r ≤ xs.length := by simpa using hr
      by_cases hx : x ≤ B
      · have hall : xs.countP (fun x => decide (x ≤ B)) = xs.length := by
          apply List.countP_eq_length.mpr
          intro y hy
          exact decide_eq_true (le_trans (h.1 y hy) hx)
        simp [hx,ih r hr' h.2,hall]; omega
      · simp [hx,ih r hr' h.2]


theorem counted_block (B t q r : ℕ) (ht : 0<t) (hq : 0<q) (hr : r≤t) (s : ℕ → ℕ) :
    small B (applyP t s) (q*t+r) =
      if t.Prime then max (small B s (q*t)) (small B s ((q+1)*t) - (t-r))
      else min (small B s (q*t)+r) (small B s ((q+1)*t)) := by
  rw [small_add,small_whole _ _ _ ht,block_take t q r ht hq hr]
  have tot := (ordered_perm t s q).countP_eq (fun x => decide (x ≤ B))
  have len := ordered_length t s q
  rw [Nat.succ_mul,small_add]
  by_cases hp : t.Prime
  · rw [if_pos hp]
    have hs : (ordered t s q).Pairwise (· ≥ ·) := by
      simp only [ordered,if_pos hp]
      simpa only [decide_eq_true_eq] using List.pairwise_mergeSort
        (le := fun a b : ℕ => decide (b ≤ a)) (by simp; omega) (by simp; omega) (segment s (q*t) t)
    rw [desc_take _ _ (by simpa using hr) hs,tot,len]
    omega
  · rw [if_neg hp]
    have hs : (ordered t s q).Pairwise (· ≤ ·) := by
      simp only [ordered,if_neg hp]
      simpa only [decide_eq_true_eq] using List.pairwise_mergeSort
        (le := fun a b : ℕ => decide (a ≤ b)) (by simp; omega) (by simp; omega) (segment s (q*t) t)
    rw [asc_take _ _ hs,tot]
    omega

noncomputable def C (B t q : ℕ) := small B (PS t) (q*t)

theorem apply_one (s : ℕ → ℕ) : applyP 1 s = s := by
  funext k
  simp [applyP,List.range_one,Nat.mod_one]

theorem stage_of_pos {t : ℕ} (ht : 0<t) : PS t = applyP t (PS (t-1)) := by
  rcases t with _ | _ | t <;> first | omega | exact (apply_one _).symm | rfl

theorem cut_transition (B t q k r : ℕ) (ht : 0<t) (hk : 0<k) (hr : r≤t)
    (he : q*(t+1)=k*t+r) : C B (t+1) q = if t.Prime then
    max (C B t k) (C B t (k+1) - (t-r)) else min (C B t k+r) (C B t (k+1)) := by
  unfold C
  rw [stage_of_pos (t:=t+1) (by omega),Nat.add_sub_cancel,small_whole _ _ _ (by omega),he,
    stage_of_pos ht, counted_block _ _ _ _ (by omega) hk hr,small_whole _ _ _ (by omega),small_whole _ _ _ (by omega)]

theorem small_zero (B r : ℕ) : small B (fun i => i+1) r = min B r := by
  induction r with
  | zero => simp [small,segment]
  | succ r ih =>
    rw [small_add,ih]
    simp [segment,List.countP_cons]
    split <;> omega

theorem cut_one (B q : ℕ) : C B 1 q = min B q := by simpa [C, PS] using small_zero B q

end Kurkov

namespace KurkovGame

/-- Abstract prefix counts for a threshold B. -/
structure Cuts (B : ℕ) (C : ℕ → ℕ → ℕ) : Prop where
  base : ∀ q, C 1 q = min B q
  step : ∀ t q k r, 0 < t → 0 < k → r ≤ t → q*(t+1) = k*t+r →
    C (t+1) q = if t.Prime then max (C t k) (C t (k+1) - (t-r))
      else min (C t k + r) (C t (k+1))

/-- The maximum total change in a coordinate over all prime steps still to come. -/
def cost : ℕ → ℕ
  | 0 => 0
  | t+1 => cost t + if (t+1).Prime then t else 0

/-- The target holds if the whole remaining cost fits on either side of the cut. -/
theorem budget {B : ℕ} {C : ℕ → ℕ → ℕ} (sys : Cuts B C)
    (t q a : ℕ) (hq : 0 < q) (ha : a ≤ q*(t+1))
    (hs : a + cost t ≤ B ∨ a ≤ B ∧ a + cost t ≤ q*(t+1)) :
    a ≤ C (t+1) q := by
  induction t generalizing q a with
  | zero =>
    rw [sys.base]
    simp only [cost, Nat.add_zero] at ha hs
    omega
  | succ i ih =>
    let x := q*(i+1+1)
    let k := x/(i+1)
    let r := x%(i+1)
    have hx : i+1 ≤ x := by
      calc
        i+1 ≤ i+1+1 := by omega
        _ ≤ x := by simpa [x] using Nat.mul_le_mul_right (i+1+1) hq
    have hk : 0 < k := Nat.div_pos hx (by omega)
    have hr : r < i+1 := Nat.mod_lt x (by omega)
    have he : q*(i+1+1) = k*(i+1)+r := by
      simpa [x,k,r,Nat.mul_comm] using (Nat.div_add_mod x (i+1)).symm
    have hu : (k+1)*(i+1) = k*(i+1)+(i+1) := Nat.succ_mul _ _
    rw [sys.step (i+1) q k r (by omega) hk hr.le he]
    by_cases hp : (i+1).Prime
    · rw [if_pos hp]
      simp only [cost, if_pos hp] at hs
      by_cases hzero : r = 0
      · apply le_max_of_le_left
        apply ih k a hk <;> omega
      · rcases hs with h | h
        · apply le_max_of_le_right
          have hb := ih (k+1) (a+(i+1-r)) (by omega) (by omega) (Or.inl (by omega))
          omega
        · apply le_max_of_le_left
          apply ih k a hk <;> omega
    · rw [if_neg hp]
      simp only [cost, if_neg hp, Nat.add_zero] at hs
      apply le_min
      · by_cases hsmall : a ≤ r
        · omega
        · have hb : a-r ≤ C (i+1) k := by
            apply ih k (a-r) hk <;> omega
          omega
      · apply ih (k+1) a (by omega) <;> omega

/-- The index is t at a position q*(t+1) just before the inverse step t. -/
def bank (t q Q : ℕ) : ℕ := (q-Q)*(t+1-q)

private theorem bank_down (u q Q : ℕ) : bank u q Q ≤ bank (u+1) q Q :=
  Nat.mul_le_mul_left _ (by omega)

private theorem bank_up (u q Q : ℕ) :
    bank u (q+1) Q ≤ bank (u+1) q Q + (u+1-q) := by
  calc
    _ ≤ ((q-Q)+1)*(u+1-q) := by
      unfold bank
      exact Nat.mul_le_mul (by omega) (by omega)
    _ ≤ _ := by
      rw [Nat.succ_mul]
      exact Nat.add_le_add_right (bank_down u q Q) _

private theorem bank_prime_up (u q Q : ℕ) :
    bank u (q+1) (Q+1) ≤ bank (u+1) q Q := by
  unfold bank
  rw [Nat.add_sub_add_right]
  exact Nat.mul_le_mul_left _ (by omega)

private theorem bank_prime_down {u q Q b : ℕ} (h : 2*q ≤ u+1)
    (hb : bank (u+1) q Q ≤ b) (hr : q ≤ b) : bank u q (Q+1) ≤ b-q := by
  by_cases hh : q ≤ Q+1
  · simp [bank,Nat.sub_eq_zero_of_le hh]
  · have he : q-Q = (q-(Q+1))+1 := by omega
    have hc : bank u q (Q+1) + q ≤ bank (u+1) q Q := by
      unfold bank
      rw [he,Nat.succ_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (by omega)
    omega

private theorem canonical_of_short {t q Q b : ℕ} (h : 2*q ≤ t)
    (hb : bank t q Q ≤ b) (hr : b < q) : q ≤ Q := by
  by_contra! hq
  have he : 1 ≤ q-Q := by omega
  have hx : t+1-q ≤ bank t q Q := by
    simpa [bank] using Nat.mul_le_mul_right (t+1-q) he
  omega

/-- Purely arithmetic conditions for a chosen cutoff T and final time S.
Q t increases by one at the inverse of each descending sort. -/
structure Criterion (B T S : ℕ) (Q : ℕ → ℕ) : Prop where
  shift : ∀ u, T ≤ u → u < S → Q u = Q (u+1) + if (u+1).Prime then 1 else 0
  cap : ∀ t, T < t → t ≤ S → t.Prime → (Q t + 1)*t ≤ B
  exit_bound : ∀ t q, T ≤ t → t ≤ S → t < 2*q → 2*q ≤ t+3 →
    cost t ≤ bank t q (Q t)
  cutoff : ∀ q, 2*q ≤ T → q*(T+1) + cost T ≤ B + bank T q (Q T)

/-- The two coordinates satisfy a+b=q(t+1); a is the required number of small
values. Initial b=0 suffices when q=Q S. -/
theorem meet {B T S : ℕ} {Q : ℕ → ℕ} {C : ℕ → ℕ → ℕ}
    (sys : Cuts B C) (crt : Criterion B T S Q) (t q a b : ℕ)
    (hT : T ≤ t) (hS : t ≤ S) (hq : 0 < q) (hwidth : 2*q ≤ t+3)
    (hab : a+b = q*(t+1)) (ha : a ≤ B) (hb : bank t q (Q t) ≤ b) :
    a ≤ C (t+1) q := by
  induction t generalizing q a b with
  | zero =>
    apply budget sys 0 q a hq (by omega) (Or.inl ?_)
    simpa [cost] using ha
  | succ u ih =>
    by_cases wide : u+1 < 2*q
    · have hc := crt.exit_bound (u+1) q hT hS wide hwidth
      apply budget sys (u+1) q a hq (by omega) (Or.inr ⟨ha,?_⟩)
      omega
    have hn : 2*q ≤ u+1 := by omega
    by_cases last : T = u+1
    · subst T
      have hc := crt.cutoff q hn
      exact budget sys (u+1) q a hq (by omega) (Or.inl (by omega))
    have hlo : T ≤ u := by omega
    have hsolve (v x y : ℕ) (hvp : 0 < v) (hw : 2*v ≤ u+3)
        (hsum : x+y = v*(u+1)) (hx : x ≤ B) (hy : bank u v (Q u) ≤ y) :
        x ≤ C (u+1) v :=
      ih v x y hlo (by omega) hvp hw hsum hx hy
    have hl : q*(u+1+1) = q*(u+1)+q := Nat.mul_succ _ _
    have hu : (q+1)*(u+1) = q*(u+1)+(u+1) := Nat.succ_mul _ _
    rw [sys.step (u+1) q q q (by omega) hq (by omega) hl]
    have shift := crt.shift u hlo (by omega)
    by_cases hp : (u+1).Prime
    · rw [if_pos hp]
      simp only [if_pos hp] at shift
      by_cases hbq : q ≤ b
      · apply le_max_of_le_left
        apply hsolve q a (b-q) hq (by omega) (by omega) ha
        rw [shift]
        exact bank_prime_down hn hb hbq
      · apply le_max_of_le_right
        have hc := canonical_of_short hn hb (by omega : b < q)
        have hquota := crt.cap (u+1) (by omega) hS hp
        have hsize : (q+1)*(u+1) ≤ (Q (u+1)+1)*(u+1) :=
          Nat.mul_le_mul_right _ (by omega)
        have hright : a+(u+1-q) ≤ C (u+1) (q+1) := by
          apply hsolve (q+1) (a+(u+1-q)) b (by omega) (by omega) (by omega) (by omega)
          rw [shift]
          exact (bank_prime_up u q _).trans hb
        omega
    · rw [if_neg hp]
      simp only [if_neg hp, Nat.add_zero] at shift
      apply le_min
      · by_cases hx : a ≤ q
        · omega
        · have hleft : a-q ≤ C (u+1) q := by
            apply hsolve q (a-q) b hq (by omega) (by omega) (by omega)
            rw [shift]
            exact (bank_down u q _).trans hb
          omega
      · apply hsolve (q+1) a (b+(u+1-q)) (by omega) (by omega) (by omega) ha
        rw [shift]
        exact (bank_up u q _).trans (Nat.add_le_add_right hb _)

/-- The application with no initial slack. -/
theorem prefix_bound {B T S : ℕ} {Q : ℕ → ℕ} {C : ℕ → ℕ → ℕ}
    (sys : Cuts B C) (crt : Criterion B T S Q) {q : ℕ}
    (hT : T ≤ S) (hq : 0 < q) (hw : 2*q ≤ S+3) (hQ : q ≤ Q S)
    (hB : q*(S+1) ≤ B) : q*(S+1) ≤ C (S+1) q := by
  apply meet sys crt S q (q*(S+1)) 0 hT le_rfl hq hw (by omega) hB
  simp [bank,Nat.sub_eq_zero_of_le hQ]

end KurkovGame

namespace KurkovGame
open OMA.S_oeis_a073818
open scoped Nat.Prime

noncomputable def stop (n : ℕ) := Nat.nth Nat.Prime (n-2) - 1
noncomputable def middle (n : ℕ) := Nat.nth Nat.Prime (n/2-1)*(n+1-n/2)
def net (t q Q : ℕ) := min q Q * (t+1) + (q-Q)*q

def Density : Prop := ∀ x : ℕ, 1000000 ≤ x → 12 * π x ≤ x

/-- Exact finite arithmetic inputs; none of them involve the sorting sequence. -/
def MiddleWitness : Prop := ∀ n : ℕ, 1564 ≤ n → n < 1000000 → ∃ T : ℕ,
  T ≤ stop n ∧
  (∀ t q : ℕ, T ≤ t → t ≤ 3000300 → t < 2*q → 2*q ≤ t+3 →
    cost t ≤ bank t q (n - π t)) ∧
  net T (T/2) (n - π T) + cost T < middle n

theorem net_add_bank (t q Q : ℕ) (hq : q ≤ t+1) :
    net t q Q + bank t q Q = q*(t+1) := by
  unfold net bank
  have h : q + (t+1-q) = t+1 := by omega
  have h' : min q Q + (q-Q) = q := by omega
  calc
    _ = min q Q*(t+1)+(q-Q)*(q+(t+1-q)) := by ring
    _ = (min q Q + (q-Q))*(t+1) := by rw [h, Nat.add_mul]
    _ = _ := by rw [h']

theorem net_mono (t Q : ℕ) {q v : ℕ} (h : q ≤ v) : net t q Q ≤ net t v Q := by
  unfold net
  gcongr

theorem cutoff_of_net {t Q B : ℕ} (h : net t (t/2) Q + cost t ≤ B)
    (q : ℕ) (hq : 2*q ≤ t) : q*(t+1) + cost t ≤ B + bank t q Q := by
  have h' := net_mono t Q (q := q) (v := t/2) (by omega)
  have he := net_add_bank t q Q (by omega)
  omega

theorem pi_step (u : ℕ) : π (u+1) = π u + if (u+1).Prime then 1 else 0 := by
  exact Nat.count_succ _ _

theorem cost_bound (t : ℕ) : cost t ≤ (t-1)*π t := by
  induction t with
  | zero => simp [cost]
  | succ t ih =>
    rw [cost,pi_step]
    have h' : (t-1)*π t ≤ t*π t := Nat.mul_le_mul_right _ (by omega)
    by_cases hp : (t+1).Prime
    · simp only [if_pos hp, Nat.succ_sub_succ_eq_sub, Nat.sub_zero, Nat.mul_succ]
      omega
    · simp only [if_neg hp, Nat.add_zero, Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
      omega

private theorem credit_of_products {t q n : ℕ}
    (hlo : 2*π t ≤ q - (n-π t)) (hhi : t-1 ≤ 2*(t+1-q)) :
    cost t ≤ bank t q (n-π t) := calc
  cost t ≤ (t-1)*π t := cost_bound t
  _ ≤ (2*(t+1-q))*π t := Nat.mul_le_mul_right _ hhi
  _ = (2*π t)*(t+1-q) := by ring
  _ ≤ _ := Nat.mul_le_mul_right _ hlo

theorem exit_large {t q n : ℕ} (hp : π t ≤ n) (hg : 2*n+2*π t ≤ t)
    (hl : t < 2*q) (hu : 2*q ≤ t+3) :
    cost t ≤ bank t q (n - π t) :=
  credit_of_products (by omega) (by omega)

theorem net_large {t n : ℕ} (hp : π t ≤ n) (hg : 2*n+2*π t ≤ t) :
    net t (t/2) (n-π t) + cost t ≤ (t/2)*(t+1) := by
  have hc : cost t ≤ bank t (t/2) (n-π t) :=
    credit_of_products (by omega) (by omega)
  have he := net_add_bank t (t/2) (n-π t) (by omega)
  omega

theorem pi_stop (n : ℕ) : π (stop n) = n-2 := by
  simp [stop]

theorem pi_nth (k : ℕ) : π (Nat.nth Nat.Prime k) = k+1 :=
  Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime k

theorem nth_pi {t : ℕ} (hp : t.Prime) : Nat.nth Nat.Prime (π t-1) = t := by
  have he : π t = Nat.count Nat.Prime t + 1 := by
    change Nat.count Nat.Prime (t+1) = _
    rw [Nat.count_succ, if_pos hp]
  simp [he,Nat.nth_count hp]

theorem prime_product_le {n t : ℕ} (hp : t.Prime) (hc : π t ≤ n) :
    t*(n+1-π t) ≤ a n := by
  have hp1 : 1 ≤ π t := by
    change 1 ≤ Nat.count Nat.Prime (t+1)
    rw [Nat.count_succ, if_pos hp]
    omega
  simpa only [a, nth_pi hp] using
    (Finset.le_sup (f := fun i => Nat.nth Nat.Prime (i-1)*(n+1-i))
        (Finset.mem_Icc.mpr ⟨hp1,hc⟩))

theorem middle_le {n : ℕ} (hn : 2 ≤ n) : middle n ≤ a n := by
  have hm : n/2 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  simpa only [middle,a] using
    Finset.le_sup (f := fun i => Nat.nth Nat.Prime (i-1)*(n+1-i)) hm

private theorem nth_large (density : Density) {m : ℕ} (hm : 1000000 < 12*m) (hpos : 0 < m) :
    12*m ≤ Nat.nth Nat.Prime (m-1) := by
  let p := Nat.nth Nat.Prime (m-1)
  have hk : π p = m := by simpa [p,Nat.sub_add_cancel hpos] using pi_nth (m-1)
  have hp : 1000000 ≤ p := by
    by_contra! hlt
    have hp' := Nat.monotone_primeCounting hlt.le
    have hd := density 1000000 le_rfl
    omega
  have := density p hp
  omega

theorem middle_large (density : Density) {n : ℕ} (hn : 1000000 ≤ n) :
    3*n^2 ≤ middle n := by
  let m := n/2
  have h0 : 0 < m := by dsimp [m]; omega
  have hp := nth_large density (m := m) (by dsimp [m]; omega) h0
  have hres : n = 2*m ∨ n = 2*m+1 := by dsimp [m]; omega
  have hlen : m ≤ n+1 := by dsimp [m]; omega
  have hprod := Nat.mul_le_mul_right (n+1-m) hp
  change 3*n^2 ≤ Nat.nth Nat.Prime (m-1)*(n+1-m)
  apply le_trans _ hprod
  rcases hres with h | h
  · have hs : n+1-m = m+1 := by omega
    rw [hs,h]
    nlinarith
  · have hs : n+1-m = m+2 := by omega
    rw [hs,h]
    nlinarith

theorem thresholds (density : Density) (mid : MiddleWitness) {n : ℕ} (hn : 1564 ≤ n) :
    ∃ T, T ≤ stop n ∧
      (∀ t q, T ≤ t → t ≤ stop n → t < 2*q → 2*q ≤ t+3 →
          cost t ≤ bank t q (n-π t)) ∧
      net T (T/2) (n-π T) + cost T < a n := by
  have countle {t : ℕ} (h : t ≤ stop n) : π t ≤ n-2 :=
    (Nat.monotone_primeCounting h).trans_eq (pi_stop n)
  by_cases hm : n < 1000000
  · obtain ⟨T,hT,hex,hc⟩ := mid n hn hm
    refine ⟨T,hT,?_,hc.trans_le (middle_le (by omega))⟩
    intro t q ht hs hlow hhigh
    by_cases hl : t ≤ 3000300
    · exact hex t q ht hl hlow hhigh
    · have hcount := density t (by omega)
      have hs' := countle hs
      exact exit_large (by omega) (by omega) hlow hhigh
  · let T := (12*n+4)/5
    have ht1 : 12*n ≤ 5*T := by dsimp [T]; omega
    have ht2 : 5*T ≤ 12*n+4 := by dsimp [T]; omega
    have hp := nth_large density (m := n-1) (by omega) (by omega)
    have hind : n-1-1 = n-2 := by omega
    rw [hind] at hp
    have hT : T ≤ stop n := by unfold stop; omega
    have hcost {t : ℕ} (ht : T ≤ t) : 2*n+2*π t ≤ t := by
      have HD := density t (by omega)
      omega
    refine ⟨T,hT,?_,?_⟩
    · intro t q ht hs hlow hhigh
      have hs' := countle hs
      exact exit_large (by omega) (hcost ht) hlow hhigh
    · have hpi := countle hT
      have hc := net_large (t := T) (n := n) (by omega) (hcost le_rfl)
      have hsq : 7*(T+1) ≤ 17*n := by omega
      have hs2 := Nat.mul_le_mul hsq hsq
      have hhalf := Nat.mul_le_mul_right (T+1) (show 2*(T/2) ≤ T+1 by omega)
      have hsmall : (T/2)*(T+1) < 3*n^2 := by nlinarith
      exact hc.trans_lt (hsmall.trans_le ((middle_large density (by omega)).trans
        (middle_le (by omega))))

theorem criterion_large (density : Density) (mid : MiddleWitness) {n d : ℕ}
    (hn : 1564 ≤ n) (hd : d ≤ 1) :
    ∃ T, T ≤ stop n ∧ Criterion (a n-d) T (stop n) (fun t => n-d-π t) := by
  obtain ⟨T,hT,hex,hcut⟩ := thresholds density mid hn
  have countle {t : ℕ} (h : t ≤ stop n) : π t ≤ n-2 :=
    (Nat.monotone_primeCounting h).trans_eq (pi_stop n)
  have grow (t q : ℕ) : bank t q (n-π t) ≤ bank t q (n-d-π t) := by
    exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨T,hT,?_⟩
  constructor
  · intro u _ hu
    have hc := countle (t := u+1) (by omega)
    have hs := pi_step u
    by_cases hp : (u+1).Prime <;> simp only [hp,ite_true,ite_false] at hs ⊢ <;> omega
  · intro t _ hs hp
    have hc := countle hs
    have hj : (n-d-π t+1)+d = n+1-π t := by omega
    have hfull := prime_product_le hp (by omega : π t ≤ n)
    have hval : t*(n+1-π t) = (n-d-π t+1)*t + d*t := by rw [←hj]; ring
    have ht : d ≤ d*t := by simpa using Nat.mul_le_mul_left d hp.pos
    omega
  · intro t q hl hu hq hw
    exact (hex t q hl hu hq hw).trans (grow t q)
  · intro q hq
    have h0 : net T (T/2) (n-π T) + cost T ≤ a n-d := by omega
    exact (cutoff_of_net h0 q hq).trans (Nat.add_le_add_left (grow T q) _)

theorem peak_prefixes (density : Density) (mid : MiddleWitness) {n d : ℕ}
    (hn : 1564 ≤ n) (hd : d ≤ 1) {C : ℕ → ℕ → ℕ} (sys : Cuts (a n-d) C) :
    (2-d)*(stop n+1) ≤ C (stop n+1) (2-d) := by
  obtain ⟨T,hT,hcrt⟩ := criterion_large density mid hn hd
  let p := Nat.nth Nat.Prime (n-2)
  have hprime : p.Prime := Nat.prime_nth_prime _
  have hs : stop n+1 = p := by unfold stop; apply Nat.sub_add_cancel hprime.pos
  have hc : π p = n-1 := by rw [pi_nth]; omega
  have hfull := prime_product_le hprime (by omega : π p ≤ n)
  have hval : n+1-π p = 2 := by omega
  rw [hval] at hfull
  have hup : (2-d)*(stop n+1) ≤ a n-d := by
    rw [hs]
    have hp0 := hprime.pos
    rcases (show d = 0 ∨ d = 1 by omega) with h | h <;> rw [h] <;> simp <;> omega
  have hpmin : (n-2)+2 ≤ p := Nat.add_two_le_nth_prime _
  apply prefix_bound sys hcrt hT (by omega) (by omega) _ hup
  simp [pi_stop]
  omega

end KurkovGame

namespace Kurkov
open OMA.S_oeis_a073818
open scoped Nat.Prime

theorem system (B : ℕ) : KurkovGame.Cuts B (C B) := ⟨cut_one B,cut_transition B⟩

theorem full_iff (B : ℕ) (s : ℕ → ℕ) (l : ℕ) :
    l ≤ small B s l ↔ ∀ j < l, s j ≤ B := by
  have hlen : (segment s 0 l).length = l := by simp [segment]
  have hle := @List.countP_le_length ℕ (fun x => decide (x ≤ B)) (segment s 0 l)
  constructor
  · intro h j hj
    have he : (segment s 0 l).countP (fun x => decide (x ≤ B)) = (segment s 0 l).length :=
      le_antisymm hle (by simpa only [hlen,small] using h)
    exact of_decide_eq_true (List.countP_eq_length.mp he (s j) (by simp [segment]; exact ⟨j,hj,rfl⟩))
  · intro h
    have he : (segment s 0 l).countP (fun x => decide (x ≤ B)) = (segment s 0 l).length := by
      apply List.countP_eq_length.mpr
      simpa [segment] using h
    exact (he.trans hlen).ge

theorem counts_le_length (B t q : ℕ) : C B t q ≤ q*t := by
  simpa [C,small,segment] using @List.countP_le_length ℕ (fun x => decide (x ≤ B)) (segment (PS t) 0 (q*t))

theorem counts_le_threshold (B t q : ℕ) (ht : 0 < t) (hq : 0 < q) : C B t q ≤ B := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  induction u generalizing q with
  | zero => rw [cut_one]; exact min_le_left _ _
  | succ u ih =>
    let t := u+1
    let x := q*(t+1)
    have hx : t ≤ x := le_trans (Nat.le_succ t) (by simpa [x] using Nat.mul_le_mul_right (t+1) hq)
    have hq' : 0 < x/t := Nat.div_pos hx (by simp [t])
    rw [cut_transition B t q (x/t) (x%t) (by simp [t]) hq' (Nat.mod_lt _ (by simp [t])).le
        (by simpa [x,Nat.mul_comm] using (Nat.div_add_mod x t).symm)]
    have h0 := ih (x/t) hq' (by omega)
    have h1 := ih (x/t+1) (by omega) (by omega)
    change C B t _ ≤ B at h0 h1
    split <;> omega

theorem prime_full_block {B t q : ℕ} (hp : t.Prime) (hq : 0 < q)
    (h : q*t+1 ≤ small B (PS t) (q*t+1)) : (q+1)*t ≤ C B t (q+1) := by
  have he : small B (PS t) (q*t+1) =
      max (C B t q) (C B t (q+1) - (t-1)) := by
    change _ = max (small B (PS t) _) (small B (PS t) _ - _)
    rw [stage_of_pos hp.pos, counted_block B t q 1 hp.pos hq hp.pos,
      if_pos hp, small_whole _ _ _ hp.pos, small_whole _ _ _ hp.pos]
  have hl := counts_le_length B t q
  have ht := hp.pos
  rw [he] at h
  rw [Nat.succ_mul]
  omega

theorem backward {B t q : ℕ} (ht : 0<t) (hq : 0<q) (h : q*(t+1) ≤ C B (t+1) q) :
    (q+(if t.Prime then 1 else 0))*t ≤ C B t (q+(if t.Prime then 1 else 0)) := by
  change _ ≤ small B (PS (t+1)) _ at h
  rw [stage_of_pos (t:=t+1) (by omega),Nat.add_sub_cancel,small_whole _ _ _ (by omega)] at h
  have hfull := (full_iff _ _ _).mp h
  rw [Nat.mul_succ] at hfull
  by_cases hp : t.Prime
  · rw [if_pos hp]
    exact prime_full_block hp hq ((full_iff _ _ _).mpr (fun j hj => hfull j (by omega)))
  · simp only [if_neg hp,Nat.add_zero]
    exact (full_iff _ _ _).mpr (fun j hj => hfull j (by omega))

theorem bound_earlier {B s q : ℕ} (hs : 0<s) (hq : 0<q) (h : q*s ≤ C B s q)
    {t : ℕ} (ht : 0<t) (hts : t ≤ s) :
    (q+(π (s-1)-π (t-1)))*t ≤ B := by
  induction s generalizing q with
  | zero => omega
  | succ s ih =>
    by_cases he : t = s+1
    · subst t
      simpa using h.trans (counts_le_threshold _ _ _ hs hq)
    · have hst : t ≤ s := by omega
      have hs0 : 0<s := by omega
      have hb := backward hs0 hq h
      have hh := ih hs0 (show 0<q+(if s.Prime then 1 else 0) by omega) hb hst
      have hpi : π s = π (s-1) + if s.Prime then 1 else 0 := by
        have hss : s-1+1 = s := by omega
        simpa only [hss] using KurkovGame.pi_step (s-1)
      have hmono : π (t-1) ≤ π (s-1) := Nat.monotone_primeCounting (by omega)
      have hqeq : q+(π (s+1-1)-π (t-1)) = q+(if s.Prime then 1 else 0)+(π (s-1)-π (t-1)) := by
        simp only [Nat.add_sub_cancel]
        omega
      simpa only [hqeq] using hh

noncomputable def endpoint (n : ℕ) := Nat.nth Nat.Prime (n-2)

theorem sup_lower {n B : ℕ} (hn : 2≤n) (hf : 2*endpoint n ≤ C B (endpoint n) 2) : a n ≤ B := by
  let p := endpoint n
  change 2*p ≤ C B p 2 at hf
  have hp : p.Prime := Nat.prime_nth_prime _
  have pcount : π (p-1) = n-2 := by simp [p,endpoint]
  apply Finset.sup_le
  intro i hi
  obtain ⟨hi1,hin⟩ := Finset.mem_Icc.mp hi
  let t := Nat.nth Nat.Prime (i-1)
  change t*(n+1-i) ≤ B
  have ht : t.Prime := Nat.prime_nth_prime _
  by_cases he : i = n
  · subst i
    obtain ⟨r,hpr,hr,hrp⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
    have hc : n-1 ≤ Nat.count Nat.Prime r := by
      have hh := Nat.count_monotone Nat.Prime (show p+1≤r by omega)
      have pc : Nat.count Nat.Prime (p+1) = n-1 := by
        rw [Nat.count_succ, if_pos hp, show Nat.count Nat.Prime p = n-2 from Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime _]
        omega
      omega
    have htr : t ≤ r := by
      change Nat.nth Nat.Prime (n-1) ≤ r
      exact (Nat.nth_monotone Nat.infinite_setOfPred_prime hc).trans_eq (Nat.nth_count hpr)
    simpa only [Nat.add_sub_cancel_left,Nat.mul_one] using htr.trans (hrp.trans (hf.trans (counts_le_threshold _ _ _ hp.pos (by omega))))
  · have htp : t ≤ p := Nat.nth_monotone Nat.infinite_setOfPred_prime (show i-1 ≤ n-2 by omega)
    have h := bound_earlier hp.pos (q:=2) (by omega) hf ht.pos htp
    have pc : π (t-1) = i-1 := by simp [t]
    rw [pcount,pc] at h
    have heq : 2+(n-2-(i-1)) = n+1-i := by omega
    simpa [heq,Nat.mul_comm] using h

theorem peak_eq {n : ℕ} (hn : 2≤n)
    (upper : 2*endpoint n ≤ C (a n) (endpoint n) 2)
    (first : endpoint n ≤ C (a n-1) (endpoint n) 1) : a n = c (n-1) := by
  let p := endpoint n
  change 2*p ≤ C (a n) p 2 at upper
  change p ≤ C (a n-1) p 1 at first
  have hp : p.Prime := Nat.prime_nth_prime _
  have hind : n-1-1 = n-2 := by omega
  have hc : c (n-1) = PS p p := by
    simp only [c,b,hind,Nat.add_sub_cancel]
    change PS (p+1) p = _
    rw [stage_of_pos (t:=p+1) (by omega),Nat.add_sub_cancel]
    simp [applyP]
  rw [hc]
  have hu := (full_iff _ _ _).mp upper p (by have := hp.pos; omega)
  apply le_antisymm _ hu
  by_contra! hlt
  have hfirst : ∀ j<p, PS p j ≤ a n-1 := (full_iff _ _ _).mp (by simpa [C] using first)
  have hshort : 1*p+1 ≤ small (a n-1) (PS p) (1*p+1) := by
    apply (full_iff _ _ _).mpr
    intro j hj
    simp only [one_mul] at hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hl | rfl
    · exact hfirst _ hl
    · omega
  have hb := prime_full_block (q:=1) hp (by decide) hshort
  have ha := sup_lower hn hb
  omega

theorem large_eq (density : KurkovGame.Density) (mid : KurkovGame.MiddleWitness) {n : ℕ}
    (hn : 1564≤n) : a n = c (n-1) := by
  let p := Nat.nth Nat.Prime (n-2)
  have hs : KurkovGame.stop n+1 = p := by
    exact Nat.sub_add_cancel (Nat.prime_nth_prime _).pos
  apply peak_eq (by omega)
  · simpa [hs,p,endpoint] using
      KurkovGame.peak_prefixes density mid hn (d:=0) (by decide) (system (a n-0))
  · simpa [hs,p,endpoint] using
      KurkovGame.peak_prefixes density mid hn (d:=1) (by decide) (system (a n-1))

end Kurkov

namespace Kurkov
open OMA.S_oeis_a073818

private theorem fiveCut1_2 : C 15 1 2 = 2 := by
  rw [cut_one]
  rfl

private theorem fiveCut1_3 : C 15 1 3 = 3 := by
  rw [cut_one]
  rfl

private theorem fiveCut2_1 : C 15 2 1 = 2 := by
  rw [cut_transition 15 1 1 2 0 (by decide) (by decide) (by decide) (by decide), fiveCut1_2, fiveCut1_3]
  decide +kernel

private theorem fiveCut1_4 : C 15 1 4 = 4 := by
  rw [cut_one]
  rfl

private theorem fiveCut1_5 : C 15 1 5 = 5 := by
  rw [cut_one]
  rfl

private theorem fiveCut2_2 : C 15 2 2 = 4 := by
  rw [cut_transition 15 1 2 4 0 (by decide) (by decide) (by decide) (by decide), fiveCut1_4, fiveCut1_5]
  decide +kernel

private theorem fiveCut3_1 : C 15 3 1 = 3 := by
  rw [cut_transition 15 2 1 1 1 (by decide) (by decide) (by decide) (by decide), fiveCut2_1, fiveCut2_2]
  decide +kernel

private theorem fiveCut1_6 : C 15 1 6 = 6 := by
  rw [cut_one]
  rfl

private theorem fiveCut1_7 : C 15 1 7 = 7 := by
  rw [cut_one]
  rfl

private theorem fiveCut2_3 : C 15 2 3 = 6 := by
  rw [cut_transition 15 1 3 6 0 (by decide) (by decide) (by decide) (by decide), fiveCut1_6, fiveCut1_7]
  decide +kernel

private theorem fiveCut1_8 : C 15 1 8 = 8 := by
  rw [cut_one]
  rfl

private theorem fiveCut1_9 : C 15 1 9 = 9 := by
  rw [cut_one]
  rfl

private theorem fiveCut2_4 : C 15 2 4 = 8 := by
  rw [cut_transition 15 1 4 8 0 (by decide) (by decide) (by decide) (by decide), fiveCut1_8, fiveCut1_9]
  decide +kernel

private theorem fiveCut3_2 : C 15 3 2 = 6 := by
  rw [cut_transition 15 2 2 3 0 (by decide) (by decide) (by decide) (by decide), fiveCut2_3, fiveCut2_4]
  decide +kernel

private theorem fiveCut4_1 : C 15 4 1 = 4 := by
  rw [cut_transition 15 3 1 1 1 (by decide) (by decide) (by decide) (by decide), fiveCut3_1, fiveCut3_2]
  decide +kernel

private theorem fiveCut1_10 : C 15 1 10 = 10 := by
  rw [cut_one]
  rfl

private theorem fiveCut1_11 : C 15 1 11 = 11 := by
  rw [cut_one]
  rfl

private theorem fiveCut2_5 : C 15 2 5 = 10 := by
  rw [cut_transition 15 1 5 10 0 (by decide) (by decide) (by decide) (by decide), fiveCut1_10, fiveCut1_11]
  decide +kernel

private theorem fiveCut3_3 : C 15 3 3 = 9 := by
  rw [cut_transition 15 2 3 4 1 (by decide) (by decide) (by decide) (by decide), fiveCut2_4, fiveCut2_5]
  decide +kernel

private theorem fiveCut4_2 : C 15 4 2 = 8 := by
  rw [cut_transition 15 3 2 2 2 (by decide) (by decide) (by decide) (by decide), fiveCut3_2, fiveCut3_3]
  decide +kernel

private theorem fiveCut5_1 : C 15 5 1 = 5 := by
  rw [cut_transition 15 4 1 1 1 (by decide) (by decide) (by decide) (by decide), fiveCut4_1, fiveCut4_2]
  decide +kernel

private theorem fiveCut1_12 : C 15 1 12 = 12 := by
  rw [cut_one]
  rfl

private theorem fiveCut1_13 : C 15 1 13 = 13 := by
  rw [cut_one]
  rfl

private theorem fiveCut2_6 : C 15 2 6 = 12 := by
  rw [cut_transition 15 1 6 12 0 (by decide) (by decide) (by decide) (by decide), fiveCut1_12, fiveCut1_13]
  decide +kernel

private theorem fiveCut1_14 : C 15 1 14 = 14 := by
  rw [cut_one]
  rfl

private theorem fiveCut1_15 : C 15 1 15 = 15 := by
  rw [cut_one]
  rfl

private theorem fiveCut2_7 : C 15 2 7 = 14 := by
  rw [cut_transition 15 1 7 14 0 (by decide) (by decide) (by decide) (by decide), fiveCut1_14, fiveCut1_15]
  decide +kernel

private theorem fiveCut3_4 : C 15 3 4 = 12 := by
  rw [cut_transition 15 2 4 6 0 (by decide) (by decide) (by decide) (by decide), fiveCut2_6, fiveCut2_7]
  decide +kernel

private theorem fiveCut1_16 : C 15 1 16 = 15 := by
  rw [cut_one]
  rfl

private theorem fiveCut1_17 : C 15 1 17 = 15 := by
  rw [cut_one]
  rfl

private theorem fiveCut2_8 : C 15 2 8 = 15 := by
  rw [cut_transition 15 1 8 16 0 (by decide) (by decide) (by decide) (by decide), fiveCut1_16, fiveCut1_17]
  decide +kernel

private theorem fiveCut3_5 : C 15 3 5 = 14 := by
  rw [cut_transition 15 2 5 7 1 (by decide) (by decide) (by decide) (by decide), fiveCut2_7, fiveCut2_8]
  decide +kernel

private theorem fiveCut4_3 : C 15 4 3 = 12 := by
  rw [cut_transition 15 3 3 4 0 (by decide) (by decide) (by decide) (by decide), fiveCut3_4, fiveCut3_5]
  decide +kernel

private theorem fiveCut5_2 : C 15 5 2 = 10 := by
  rw [cut_transition 15 4 2 2 2 (by decide) (by decide) (by decide) (by decide), fiveCut4_2, fiveCut4_3]
  decide +kernel

private theorem fiveCut6_1 : C 15 6 1 = 6 := by
  rw [cut_transition 15 5 1 1 1 (by decide) (by decide) (by decide) (by decide), fiveCut5_1, fiveCut5_2]
  decide +kernel

private theorem fiveCut1_18 : C 15 1 18 = 15 := by
  rw [cut_one]
  rfl

private theorem fiveCut1_19 : C 15 1 19 = 15 := by
  rw [cut_one]
  rfl

private theorem fiveCut2_9 : C 15 2 9 = 15 := by
  rw [cut_transition 15 1 9 18 0 (by decide) (by decide) (by decide) (by decide), fiveCut1_18, fiveCut1_19]
  decide +kernel

private theorem fiveCut1_20 : C 15 1 20 = 15 := by
  rw [cut_one]
  rfl

private theorem fiveCut1_21 : C 15 1 21 = 15 := by
  rw [cut_one]
  rfl

private theorem fiveCut2_10 : C 15 2 10 = 15 := by
  rw [cut_transition 15 1 10 20 0 (by decide) (by decide) (by decide) (by decide), fiveCut1_20, fiveCut1_21]
  decide +kernel

private theorem fiveCut3_6 : C 15 3 6 = 15 := by
  rw [cut_transition 15 2 6 9 0 (by decide) (by decide) (by decide) (by decide), fiveCut2_9, fiveCut2_10]
  decide +kernel

private theorem fiveCut4_4 : C 15 4 4 = 14 := by
  rw [cut_transition 15 3 4 5 1 (by decide) (by decide) (by decide) (by decide), fiveCut3_5, fiveCut3_6]
  decide +kernel

private theorem fiveCut5_3 : C 15 5 3 = 14 := by
  rw [cut_transition 15 4 3 3 3 (by decide) (by decide) (by decide) (by decide), fiveCut4_3, fiveCut4_4]
  decide +kernel

private theorem fiveCut6_2 : C 15 6 2 = 11 := by
  rw [cut_transition 15 5 2 2 2 (by decide) (by decide) (by decide) (by decide), fiveCut5_2, fiveCut5_3]
  decide +kernel

private theorem fiveCut7_1 : C 15 7 1 = 7 := by
  rw [cut_transition 15 6 1 1 1 (by decide) (by decide) (by decide) (by decide), fiveCut6_1, fiveCut6_2]
  decide +kernel

private theorem fiveCut1_22 : C 15 1 22 = 15 := by
  rw [cut_one]
  rfl

private theorem fiveCut1_23 : C 15 1 23 = 15 := by
  rw [cut_one]
  rfl

private theorem fiveCut2_11 : C 15 2 11 = 15 := by
  rw [cut_transition 15 1 11 22 0 (by decide) (by decide) (by decide) (by decide), fiveCut1_22, fiveCut1_23]
  decide +kernel

private theorem fiveCut3_7 : C 15 3 7 = 15 := by
  rw [cut_transition 15 2 7 10 1 (by decide) (by decide) (by decide) (by decide), fiveCut2_10, fiveCut2_11]
  decide +kernel

private theorem fiveCut4_5 : C 15 4 5 = 15 := by
  rw [cut_transition 15 3 5 6 2 (by decide) (by decide) (by decide) (by decide), fiveCut3_6, fiveCut3_7]
  decide +kernel

private theorem fiveCut1_24 : C 15 1 24 = 15 := by
  rw [cut_one]
  rfl

private theorem fiveCut1_25 : C 15 1 25 = 15 := by
  rw [cut_one]
  rfl

private theorem fiveCut2_12 : C 15 2 12 = 15 := by
  rw [cut_transition 15 1 12 24 0 (by decide) (by decide) (by decide) (by decide), fiveCut1_24, fiveCut1_25]
  decide +kernel

private theorem fiveCut1_26 : C 15 1 26 = 15 := by
  rw [cut_one]
  rfl

private theorem fiveCut1_27 : C 15 1 27 = 15 := by
  rw [cut_one]
  rfl

private theorem fiveCut2_13 : C 15 2 13 = 15 := by
  rw [cut_transition 15 1 13 26 0 (by decide) (by decide) (by decide) (by decide), fiveCut1_26, fiveCut1_27]
  decide +kernel

private theorem fiveCut3_8 : C 15 3 8 = 15 := by
  rw [cut_transition 15 2 8 12 0 (by decide) (by decide) (by decide) (by decide), fiveCut2_12, fiveCut2_13]
  decide +kernel

private theorem fiveCut1_28 : C 15 1 28 = 15 := by
  rw [cut_one]
  rfl

private theorem fiveCut1_29 : C 15 1 29 = 15 := by
  rw [cut_one]
  rfl

private theorem fiveCut2_14 : C 15 2 14 = 15 := by
  rw [cut_transition 15 1 14 28 0 (by decide) (by decide) (by decide) (by decide), fiveCut1_28, fiveCut1_29]
  decide +kernel

private theorem fiveCut3_9 : C 15 3 9 = 15 := by
  rw [cut_transition 15 2 9 13 1 (by decide) (by decide) (by decide) (by decide), fiveCut2_13, fiveCut2_14]
  decide +kernel

private theorem fiveCut4_6 : C 15 4 6 = 15 := by
  rw [cut_transition 15 3 6 8 0 (by decide) (by decide) (by decide) (by decide), fiveCut3_8, fiveCut3_9]
  decide +kernel

private theorem fiveCut5_4 : C 15 5 4 = 15 := by
  rw [cut_transition 15 4 4 5 0 (by decide) (by decide) (by decide) (by decide), fiveCut4_5, fiveCut4_6]
  decide +kernel

private theorem fiveCut6_3 : C 15 6 3 = 14 := by
  rw [cut_transition 15 5 3 3 3 (by decide) (by decide) (by decide) (by decide), fiveCut5_3, fiveCut5_4]
  decide +kernel

private theorem fiveCut7_2 : C 15 7 2 = 13 := by
  rw [cut_transition 15 6 2 2 2 (by decide) (by decide) (by decide) (by decide), fiveCut6_2, fiveCut6_3]
  decide +kernel

theorem five_exception : a 5 ≠ c 4 := by
  have ha : a 5 = 15 := by
    unfold a
    apply le_antisymm
    · apply Finset.sup_le
      intro i hi
      obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hi
      interval_cases i <;> norm_num [Nat.nth_prime_zero_eq_two,Nat.nth_prime_one_eq_three,
        Nat.nth_prime_two_eq_five,Nat.nth_prime_three_eq_seven,Nat.nth_prime_four_eq_eleven]
    · simpa [Nat.nth_prime_two_eq_five] using
        (Finset.le_sup (s:=Finset.Icc 1 5) (f:=fun i => Nat.nth Nat.Prime (i-1)*(5+1-i))
            (b:=3) (by decide))
  intro he
  have hval : PS 7 7 ≤ 15 := by
    have hc : c 4 = PS 7 7 := by
      simp only [c,show 4-1=3 by decide,Nat.nth_prime_three_eq_seven,b,show 7+1-1=7 by decide]
      rw [stage_of_pos (t:=8) (by decide)]
      simp [applyP]
    omega
  have hf : ∀ k<7, PS 7 k ≤ 15 := (full_iff _ _ _).mp (by
    change 7 ≤ small 15 (PS 7) (1*7)
    exact (fiveCut7_1).ge)
  have all : 1*7+1 ≤ small 15 (PS 7) (1*7+1) := by
    apply (full_iff _ _ _).mpr
    intro k hk
    by_cases h : k<7
    · exact hf k h
    · have : k=7 := by omega
      simpa [this] using hval
  have ht := prime_full_block (by decide : Nat.Prime 7) (by decide : 0<1) all
  change 14 ≤ C 15 7 2 at ht
  have h14 := fiveCut7_2
  omega

end Kurkov

namespace KurkovCert
open scoped Nat.Prime
open KurkovGame

/-- Packed prime bits and radix-32 checkpoints computed by an Eratosthenes sieve.
The checks below verify the bit predicate against Mathlib and both initial-value recurrences. -/
def mask : Nat := 0x8820808808800008200208820000000800208220000028a00008820808200200008a08808220000000020020020a00200808020000820008800020200820200008008208220000828020020820200020828008020808208808200020800220020220200800a20000008800208000020020220208028028008000808200000000a20208000008228220000028000020a20000008800008200a00820028208800208200800008800000828820208200208a00000000800800a00028020220000200000200220000220808000000a00000808000820a08008800008820008008008200800200028000020220800800808200220808800000200020000228028020000800a20000208800a00a00800008000008020808200020200a00000020800a08000828208020800000008020200800020008220800a00008800008820800808800208220200000808000000a00020028008020008a20000228000000808000020020008228020200a00200028808208800008008000200220208808028200000808828008028200000a00000028000000020800020200a08000820008800800a08008220020808008820028000208820028000020200a00020020800a08820020008000000008808200200800208008208a00000a28028200820800208000020a20008808000200a20000200028008200208800820200220800220800020800800000808020a00200028828000000a08008020220800000020800008a00200a08028008800008800020208220800820808220220208000820028800200a00020200800008a00820200200000000820008800a08800000028020208020000020020800228800220800008228028020000800808820008000008208020228200200820008000020a00020000000800a00220808008200008a20800200200208200000220000000a20020008820008808820220000208800020008800a08220028028220208200808028220000a08000200020800020000020000a00028020028020008000000208820200828800208020000808000028200208000008020020008800808200220808208828028000000208808000800a08200020228800008028028000a00000220008020a00a00820028200020000800808000220a08028800020200000008020220000a00000820000020200820828200820208208028008020a08200800020220808a00000200800808028020200200a00820800208820200008800008200000020008008800008200028028220a08800820208200808800000020a20000208020220800200a28828000800000008020220820000008828008a00008a08000020a20800a20808208200000008800200800208200028200200000228800020020200808800208000000820828008220000808008000a00a08820800228020808228008020800200208020000000800220028228800000808000220a00008008008200820a08a00020000820808000820028000008a20800200a00008208820000a00200208000200820200a00800000020208028028200a00a00a08020000020000a20008228000800828008200020a00000828208a00200000800008800a08a08800020220008028800200a00008220008028200000820808020220800228008000820808220800200a00800a00828228020800808000028a20200020000208000a00028028008800a08820828000000800a28000020220208008820028800000200028020000208800820020220008808028000000a08220008008020208200808000220808220008000a20a00200800220200a00828808228820808a00800200220200028008000020a08808020000800000220808008220008208008220a20800208828200000a00220820228000808a00020208800000800020200a20a00028008028a00208020008028020808a20808200000a00028000208200200a28820008000808008020028820000820820200a00200a20000028820000200828228220008808808220800808008008228a00800828808228800200800020208200000000828008a20a08a00008020020a08220020208200808028000020820208228800020a00a00828028220020808208800208220200808800008a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28ac
private def piBasesPacked : Nat := 0x62161c61861461360f60b6076045fe5fc5fa5f65f35ef5ed5ea5e55e15dd5da5d65d15cd5ca5c65c35bf5bd5b95b45b15af5ac5a65a45a059e59a59659258f58d58758158157d57957757457157056d56856556255e55c55955555254d54c54854554153e53953853453152f52a52652352151e51a51751350f50b5095065035014fc4fa4f74f44f04ec4e64e44e14dd4da4d54d14cf4cd4cb4c64c44bf4bb4b84b34af4ac4a94a64a049f49c49949549248b48748548047c47a47647246e46a46746546145c45945545445144c44744544043c43743342f42c42a42442342141b41941541440f40b4074043ff3fe3fa3f53f23ef3ee3ea3e63e13de3db3d93d63d23cd3ca3c73c33be3b83b43af3ad3aa3a93a53a13a039c39739439238e38c38938538037a37937537136c36936536335d35935735434f34b34a34634434233e33833433032b32732432131c31931531130e30c3093073012fc2f82f52f12ee2ea2e32e22de2dc2d72d22ce2c92c42c22c02bc2b92b52b22ae2ad2a82a42a229b29729128e28b28a28628127f27b27727226f26b26726325f25c25825525224e24c24724223e23d23723423022d22622522221b21821421120d20a2062021fe1f91f61f11eb1e71e21e01de1d91d41ce1cd1c91c41c01bd1ba1b71b31af1ad1a81a51a119d19919419118d18617f17d17917717116f16c16816515e15915615114d14914614413e13813513112b12912512111b11911611210d1081051020fb0f70f20ef0e90e40de0dc0d90d60cf0cb0c60c20be0bb0b50b10ac0a70a209d09a09609108b08708207e07907306f06906406105c05605004c04604203d03603002b02501f01801200b000
def piBase (j : Nat) := (piBasesPacked >>> (12*j)) % 4096
private def costBasesPacked : Nat := 0x93c2d792c19f91f4619127b190f4ab9028ed8f5dbd8e93038dfb418ccca38c67ef8c03938b3b458aa56589de2f897ad788e61187eeef8729c386651985d1f7850e2f841a1b83575b82c5b38203e98172e380b22980521d7f925f7ea3497e14497db5477d26e97c0b297bacdb7af0b57a92e579d7c5791d197862d177d76d777abd76658f755145755145749a0b73e35d73883973000572782f724af571c3b570e31f705cad6fd6996f24636ecb856e46976d95db6d11af6c35f96c0a2d6b5b836ad8c96a2b0d69a92168d11f68a60d67fa576779eb672479664fb365a60765270764d2b564548763acdf632f736288c561e295613ce760ea45606ec55ff3af5fa1cd5ed5a95e84335e0a7f5d91455ceff75c4f2d5b5ecf5b0eff5a97ab59f8ed59822358bce7581f9757d12d5782ff57351d5673195625bb5564f354cb3f54584b539951530121528f53521de151accb50cb5d50a5eb5036114fc67f4f324f4ec36b4dc1a94d2eed4ce5cf4c2f8d4b9e614b55fd4ac5c14a360749a6cb49180b48ad6748669b47d95d47297b46c0674634c14611e745a9d344fcff4450d3440c3b43616542d933422f8941a85141219d40bcef407a013fb21b3f90e73f4ec93e892f3e47a93dc4f73da46f3d024f3c810f3c00633ba01d3b007d3ae0ab3a61eb39c40d3965b93907d738e89f386c6b37f0a93756b936fab3369f0936622d36074b358e9334f85b349e8f34451b33ce69333a913289ed3214b53182c93148a730f1dd30d5153062652ff0372fd3c52f62952ed5ab2e81792e49952dda532da2ef2d50412ce2832c5a032bb6ef2b9beb2b301f2ac4df2a3f7b29efdb29861329517728b469284c3d28185527cae7274a8f26e44f26cad72665a126333f260111259d5325087124a5b524436d23c9272367fd231f5922d725225f7922181321b947215aef21149d20e60120a0872072711fe8e91f76d51f1c0f1ed8491e7e931e3bad1de2e31d486f1d32791cdb531cafe51c44151bd8e71b83bf1b19d71ab0851a86bd1a5d1f1a0a5d19cc9b197adf193df718ed3d18d92318756518261917feb11775c517281116b443167abb164191162e9515e35b1585d11560ad1516d714cda11472c7143c8113f4bf13ad931366ff1320d712ec9f12a75f1273d51240b311fcef11db6711880911354110f37510e3251082051051d710120b0fe2910f74dd0f65490f36fb0ecbd50e9e590e62270e35550dfa150dcdf70d93b50d59eb0d20970cd9b50caf7b0c69c50c16eb0be02d0b9c8d0b81ad0b670b0b251b0ae3db0a964b0a89850a56ad0a17e309e62f09c137099cb50978950948df0919a909023b08c86308a6170878cf084c1b081fdb07e94307c8dd079e1b07542f070b2d06f68f06cdcb06b99b067dfb066a5d064d67062733060ae305c9b5059be30580bd05541b0530d9050e0f04f45504e37d04b1890480890468630448b70419e7040a7903ec2903ce7303a29d039441037f0903632d034115031fb5030c1302f8b902cc9f02b3e90295930283c10260e302447702230d02183302083101f8b501d54d01c18901a9950196df0184a701775f015d93014cdf0138910124d30111bf00ff6100f4b300e6ef00d64500c31300b6e100a83f009cfb008f9f0080650076b90068d3005de10057b3004dff00432d0039190032e1002a410024f1001ef100178b001205000e0b0009f30006990003ab0001e3000095000000
def costBase (j : Nat) := (costBasesPacked >>> (24*j)) % 16777216
private def primesPacked : Nat := 0xce0f37fcde7373cdaf367cd7f35bcd1f341ccd732fccaf325cc1f2f9cbcf2edcba72d1cb3f2cbcb272b7cacf2adca9f29fca6728dc9ef277c9d726fc9af263c977259c8d7229c877217c857209c7ff1f7c7b71dbc7571c7c70f1b1c6a719fc667191c5ff173c5b7167c58715dc52f145c50f139c4b7127c487119c427103c3f70fbc3bf0e5c37f0d7c3470cbc31f0bfc2e70a9c28f095c247085c1f7079c1c7067c16f059c15703bc0df029c08f00dc006ff9bfd6fedbf9efddbf6efd1bf3efc3becefabbe96f83be06f7dbdd6f6fbd5ef51bd36f4bbd16f41bca6f27bc46f0bbc26f05bbaeee7bb4eecdbb0eec1badeeb1ba96ea3ba76e97ba4ee85b9fee79b9bee5bb95ee3fb8e6e37b8cee2db896e1fb866e0db81ee03b806ddfb74edc7b716db5b6ceda9b686d9db626d71b596d61b536d49b50ed3bb47ed1db41ecffb3bece9b38ece1b36eccfb32ecb7b2cecadb27ec93b21ec81b1dec69b166c57b106c39b0d6c2fb08ec17b03ec09aff6bf9afcebebaf9ebcdaef6ba9ae96ba3ae66b97ae36b7badbeb6dada6b55ad3eb4bacfeb3dacceb31ac9eb13abeeaf1abaeae3ab76acdab16abbaae6a9daa5ea8baa26a83a9cea6da9aea65a97ea55a93ea2fa896a1da84ea01a7ce9eda7a69e3a75e9d5a70e9bfa6ae9a7a68699ba63e987a60e975a5be969a59695da51e93fa48e921a446905a40e8f7a3b68dfa36e8d9a3568c1a2f68bba27e897a206875a19e861a17685ba146849a0fe83da0c6821a07e81ba04e80da01e8039fbe7e39f467c59f067b99ece7af9e9e79d9e6e7959dfe7779dce76d9dae75f9d567539d367379cd67199c5e6f59bbe6dd9b566cb9b266c39ace6ad9a7e69b9a3e6839a0667b99be6699996659994e64b98fe63b98d6629989e615983e60b98165f997de5e197665cf97365bd96c65ab967e59d965e593963658195ce54f952e54394f6531949e519944e50794064fb93de4f5937e4dd93664d793364cb93164bb92d64af928649b921647f91f647991ae467917e44d910e44190f64299066417902e4058fe63f38fbe3e38f763d58f263c58efe3b18eb63a78e5638f8e0e36b8d8e3598d4e3518d163358cce32f8ca63278c2e3098c0e2f78bb62e58b862db8af62b78a8e29f8a762918a1e28589fe27589ce267898e24f892e23988c622b8896221886e20f882620387ee1f587c61e987961dd875e1c787061b586ce1af8686197865618585f6173857e15b856614f852614184d611384360ff83ee0ef83b60e7838e0c5830e0b982c60ab828608981f607781a6065818e05f814604d811e03380b6029809e01d806e0117ffdff37fadfe77f85fd37eedfb57ebdfa57e75f997e5df917e15f7b7dd5f677d45f4b7d25f397c6df0f7c35f017bf5ef77bbdee37b75ecb7b1dec57b05ebb7ab5ea17a55e8f7a25e7179b5e4f7935e4978f5e2f78ade25785de13782de077805df977d5de1776ddd77715db776cdda77695d9f7665d957625d8775f5d7b75d5d7175a5d637575d53752dd4174fdd3974d5d237485d1b7425cf973cdce17325cb772d5ca5728dc997235c8b7205c737155c4f712dc4570f5c3370b5c2b709dc19704dc096fddbef6f65bd76f45bc56efdba76e75b916e0db7f6dcdb6b6d95b596d55b4f6d1db416cedb376cc5b2f6c95b236c15aff6bedaf36b8dad76b55acf6b25ab96ac5aad6aadaa76a4da896a1da7d69eda6b69a5a516935a3f68d5a2f68b5a236885a176845a05680d9fd67b59db673d9c766d59b166ad9a9668d999665d9936605979656d951652594564cd931646d91563f58f563ad8e5637d8d9635d8d1631d8c162e58b362b58a7627589b623d88561fd87d61dd871619d8556135849610d83b60dd8356075813601d7ff5fd57f35fa57e15f557cb5f257bf5ee57b35e9579f5e6d7955e3577b5ddd7635d757415ccd7275c8d70f5c256f95bdd6ed5bad6e55b856db5b656d35b3d6c35af56b55abd6a95a7d6975a4d67559bd66d59a5655593d64558f563958cd625586d6195855613583d609581d5f7575d5cd57155c156ed5b5566d597564558f560d57f55f556b559d565557d549550d54154f553754ad529549551f545d511542d505539d4e353554cb52f54b752c54a1527d499523547551c546f51ad459513544550ed43350bd421506d3ff4fe53f34fb53eb4f7d3d94f553c34eed3af4e7d39d4e4d3914e2d3874e0537b4db53694d9d35d4d5d34f4d253454d0d3374cb53274c6530d4c1d2fd4b7d2d14b352c14afd2b94ad52b34abd2974a3d27d49e527349c525f494d247490523748c522b48a5223487d21d48351fb47d51ef479d1d747451c5470d1ab469d1a5468519b4635183460516f45a5163457d159451d14544e512d449d115442d10543f50f343c50e743250c142ed0b142bd0a5428d09d424d091421d08541ed07941cd069414503f40f503940ad025408501f403d0033ff4ffb3fbcfe93f64fd33f44fbb3ed4fb33eb4fa73e8cfa13e54f7f3dacf673d6cf593d4cf4f3d34f473d0cf313ca4f253c5cf0d3c2cf073be4eef3bb4edb3b54ed13b0ceb93adceb13a6ce953a3ce8739f4e7539c4e6b3974e59395ce4b38ece3538bce273884e1d385ce0937fcdfd37ccde73794ddb3754dd33734dc9371cdbd36dcdab368cd8d362cd873614d8135e4d693554d4f34fcd3d34b4d2b3484d1f344cd0f340cd0133eccf733c4ceb3394ce3331ccbb32e4cb532ccc9d3254c913224c8331dcc7331b4c61317cc5b3104c3130bcc253044c0b301cbfb2fd4be92f84bdd2f3cbcb2f0cbb92edcb9b2e64b932e34b892decb6f2d94b5d2d5cb512d1cb3f2cb4b292c8cb1b2c54b112c0caf32bc4aed2b9cae52b64acf2b04abd2ad4aab2aa4a9f2a64a972a4ca8b2a14a8129fca7b29d4a6f299ca632984a572924a3d28e4a312884a1f284c9fd27dc9f527bc9eb278c9d9271c9ad26a49a3266c98f262498525dc97125ac95f2564955253c94d252494324d492f24ac925248c91d241c90523e48f523bc8e923848dd236c8cb230c8bf22f48ad229489f226c88321c4869217c85d2164853214484120fc83320a4827208c821205480f20147f71fb47eb1f847db1f4c7cf1f347c91f0c7bb1ed479f1e7478d1e2c7791dcc76d1d847571d547511d3c74b1d147371c9c71f1c4c7091bf46fb1bdc6f11b7c6d91b4c6cd1b146bb1ae46ad1a8c6a11a746851a0c67f19e4665196c655194c64d1924647190463d18bc62b188c61f185c611183460717ec5f3179c5db17545d1173c5cb17245bf16cc5ad16ac5a7167c5991654593163c58115dc5651574557154452f14a4527146c5171454511142c509140c4ff13f44eb13844d5133c4cd131c4c112f44b112a44a31274493122c48111fc469118c45d115444f1124445110c43f10b4427109441b106440f10244070ff43fb0fd43f10f943df0f5c3d10f2c3c70ee43b30eb43a90e843970e3c38b0ddc3730dc436d0d7c35b0d643550d1c33d0cec3370cd432b0ca431d0c4c3050c042f90bd42ef0b9c2e30b742d70b3c2c50af42b30aac2a50a842950a4c28d0a1c2830a0427709ac269099425f0964257094424b090423b08e423308b4223087420b08241fd07dc1f307ac1e7077c1d3073c1cd07241c106ec1b706c41af06941a30664191063418505fc17b05d416f059c161057415b054414b04f413904dc133049411b0464115043c10d041c10103ec0f103bc0e903940e3037c0d3031c0c503040bf02d40b302b40a7028c09d025c095022c089020c07f01c406d01ac06701940610164053013c049011c04300f403b00d402f00ac029009401f0074017004c011003400b001c005000c002
def nthR (j : Nat) := (primesPacked >>> (14*j)) % 16384

def primeR (i : Nat) : Bool := mask.testBit i

def tail (s : Nat) : Nat → Nat × Nat
  | 0 => (0,0)
  | j+1 =>
    let z := tail s j
    if primeR (s+j+1) then (z.1+1,z.2+(s+j)) else z

def piR (x : Nat) := piBase (x/32) + (tail (x/32*32) (x%32)).1
def costR (x : Nat) := costBase (x/32) + (tail (x/32*32) (x%32)).2

def blockCheck (j : Nat) : Bool :=
  let z := tail (j*32) 32
  piBase (j+1) == piBase (j)+z.1 && costBase (j+1) == costBase (j)+z.2


def allBelow (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | k+1 => allBelow f k && f k

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem below_of_true (f : Nat → Bool) {i k : Nat} (h : allBelow f k=true) (hi : i<k) : f i=true := by
  induction k with
  | zero => omega
  | succ k ih =>
    obtain ⟨hc,hl⟩ := Bool.and_eq_true_iff.mp h
    by_cases he : i=k
    · simpa [he] using hl
    · exact ih hc (by omega)


structure ArithmeticFacts : Prop where
  primes_ok : ∀ {x : Nat}, x ≤ 13200 → primeR x = decide x.Prime
  rates : ∀ (x : Nat), x ≤ 13200 → π x = piR x ∧ cost x = costR x
  nths : ∀ {i : Nat}, i < 1564 → Nat.nth Nat.Prime i = nthR i

end KurkovCert

/- Prime masks, SWAR popcount, and the prime-count tables through 14,090,240 are
from @dsquirrel, proof of Colton's conjecture, PR 26509. Original file and credit:
https://github.com/lefttosolve2/open-math-agents/blob/10dfe8d5c83a4931a36cb62040b8ae5460348a73/proofs/OeisA111291.colton_conjecture.lean
https://github.com/lefttosolve2/open-math-agents/pull/26509
Only the standalone prime-count modules are used. -/

namespace ColtonSieve

open Finset

def pulses (step len : Nat) : Nat :=
  ((2 ^ step) ^ len - 1) / (2 ^ step - 1)

lemma pulses_succ {step : Nat} (hs : 0 < step) (len : Nat) :
    pulses step (len + 1) = (pulses step len <<< step) ||| 1 := by
  have hbase : 2 ≤ (2 : Nat) ^ step := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (show 1 ≤ step by omega)
  unfold pulses
  rw [← Nat.geomSum_eq hbase, ← Nat.geomSum_eq hbase, geom_sum_succ]
  rw [← Nat.shiftLeft_add_eq_or_of_lt (show 1 < (2 : Nat) ^ step by omega)]
  rw [Nat.shiftLeft_eq, Nat.mul_comm]

theorem pulses_bit {step : Nat} (hs : 0 < step) (len i : Nat) :
    (pulses step len).testBit i = true ↔ ∃ j < len, i = step * j := by
  induction len generalizing i with
  | zero => simp [pulses]
  | succ len ih =>
    rw [pulses_succ hs, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, ih, Nat.testBit_one_eq_true_iff_self_eq_zero]
    constructor
    · rintro (⟨hi, j, hj, h⟩ | rfl)
      · refine ⟨j + 1, by omega, ?_⟩
        rw [Nat.mul_succ]; omega
      · exact ⟨0, by omega, by simp⟩
    · rintro ⟨j, hj, h⟩
      cases j with
      | zero => exact Or.inr (by simpa using h)
      | succ j =>
        rw [Nat.mul_succ] at h
        exact Or.inl ⟨by omega, j, by omega, by omega⟩

lemma pulses_lt (step len : Nat) : pulses step len < 2 ^ (step * len) := by
  unfold pulses
  rw [Nat.pow_mul]
  have hp : 0 < (2 ^ step : Nat) ^ len := by positivity
  exact (Nat.div_le_self _ _).trans_lt (by omega)

def phase (lo p : Nat) : Nat := p * ((lo + p - 1) / p) - lo

lemma phase_bounds {p : Nat} (hp : 0 < p) (lo : Nat) :
    phase lo p < p ∧ p ∣ lo + phase lo p := by
  have hmod := Nat.mod_lt (lo + p - 1) hp
  have hdiv := Nat.mod_add_div (lo + p - 1) p
  unfold phase
  constructor
  · omega
  · refine ⟨(lo + p - 1) / p, ?_⟩; omega

lemma divides_phase {p : Nat} (hp : 0 < p) (lo i : Nat) :
    p ∣ lo + i ↔ ∃ j, i = phase lo p + p * j := by
  have ⟨hbound, q, hq⟩ := phase_bounds hp lo
  constructor
  · rintro ⟨r, hr⟩
    have hqr : q ≤ r := by
      by_contra h
      push Not at h
      have hm := Nat.mul_le_mul_left p (show r + 1 ≤ q by omega)
      rw [Nat.mul_succ] at hm; omega
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hqr
    rw [Nat.mul_add] at hr
    exact ⟨j, by omega⟩
  · rintro ⟨j, rfl⟩
    refine ⟨q + j, ?_⟩
    rw [Nat.mul_add]; omega

def progressionMask (lo len p : Nat) : Nat :=
  pulses p (len / p + 1) <<< phase lo p

lemma progression_bit {p : Nat} (hp : 0 < p) (lo len i : Nat) (hi : i < len) :
    (progressionMask lo len p).testBit i = true ↔ p ∣ lo + i := by
  rw [progressionMask, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    pulses_bit hp, divides_phase hp]
  constructor
  · rintro ⟨hle, j, _, he⟩
    exact ⟨j, by omega⟩
  · rintro ⟨j, rfl⟩
    have hj : j < len / p + 1 := by
      have h : p * j ≤ len := by omega
      exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hp).mpr (by simpa [Nat.mul_comm] using h))
    exact ⟨Nat.le_add_right _ _, j, hj, by omega⟩

def primesLe64 : List Nat :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]

private def eligible3760 : List Nat :=
  (List.range 3761).filter (fun p => decide (2 ≤ p ∧ (p ∈ primesLe64 ∨ Nat.Coprime p (Nat.factorial 64))))

def primes3760 : List Nat := [
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
  67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151,
  157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251,
  257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359,
  367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463,
  467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593,
  599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701,
  709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827,
  829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953,
  967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069,
  1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213,
  1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321,
  1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481,
  1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601,
  1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733,
  1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877,
  1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017,
  2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143,
  2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297,
  2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423,
  2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593,
  2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713,
  2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851,
  2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011,
  3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181,
  3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323,
  3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467,
  3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607,
  3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem primes3760_eq : primes3760 = eligible3760 := by decide +kernel

private lemma mem_primesLe64_of_prime {p : Nat} (hp : p.Prime) (h : p ≤ 64) : p ∈ primesLe64 := by
  have : ∀ k : Fin 65, k.val.Prime → k.val ∈ primesLe64 := by decide +kernel
  exact this ⟨p, by omega⟩ hp

private lemma mem_primes3760 {p : Nat} :
    p ∈ primes3760 ↔ p < 3761 ∧ 2 ≤ p ∧ (p ∈ primesLe64 ∨ Nat.Coprime p (Nat.factorial 64)) := by
  rw [primes3760_eq, eligible3760, List.mem_filter, List.mem_range, decide_eq_true_eq]

private lemma prime_mem_primes3760 {p : Nat} (hp : p.Prime) (hb : p < 3761) :
    p ∈ primes3760 := by
  refine mem_primes3760.mpr ⟨hb, hp.two_le, ?_⟩
  by_cases h : p ≤ 64
  · exact Or.inl (mem_primesLe64_of_prime hp h)
  · exact Or.inr (hp.coprime_factorial_of_lt (by omega))

def properMask (lo len p : Nat) : Nat :=
  progressionMask lo len p ^^^
    (if lo ≤ p ∧ p < lo + len then (1 : Nat) <<< (p - lo) else 0)

private lemma properMask_bit {lo len p i : Nat} (hp : 0 < p) (hi : i < len) :
    (properMask lo len p).testBit i = true ↔ p ∣ lo + i ∧ p ≠ lo + i := by
  have singleton :
      (if lo ≤ p ∧ p < lo + len then (1 : Nat) <<< (p - lo) else 0).testBit i = true ↔ p = lo + i := by
    split
    · next h =>
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
        Nat.testBit_one_eq_true_iff_self_eq_zero]
      omega
    · next h =>
      simp only [Nat.zero_testBit, Bool.false_eq_true, false_iff]
      omega
  unfold properMask
  rw [Nat.testBit_xor]
  by_cases h : p = lo + i
  · have hm := (progression_bit hp lo len i hi).mpr (h ▸ (dvd_rfl : p ∣ p))
    rw [hm, singleton.mpr h]
    simp [h]
  · have hs : (if lo ≤ p ∧ p < lo + len then (1 : Nat) <<< (p - lo) else 0).testBit i = false :=
      Bool.eq_false_iff.mpr (h ∘ singleton.mp)
    rw [hs, Bool.xor_false, progression_bit hp lo len i hi]
    simp [h]

def rejectMask (lo len : Nat) : List Nat → Nat
  | [] => 0
  | p :: ps => (properMask lo len p) ||| rejectMask lo len ps

private lemma rejectMask_bit {lo len i : Nat} (hi : i < len)
    (ps : List Nat) (hps : ∀ p ∈ ps, 0 < p) :
    (rejectMask lo len ps).testBit i = true ↔ ∃ p ∈ ps, p ∣ lo + i ∧ p ≠ lo + i := by
  induction ps with
  | nil => simp [rejectMask]
  | cons p ps ih =>
    rw [rejectMask, Nat.testBit_or, Bool.or_eq_true, properMask_bit (hps p (by simp)) hi,
      ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))]
    simp only [List.mem_cons]
    constructor
    · rintro (hp | ⟨q, hq, hd⟩)
      · exact ⟨p, Or.inl rfl, hp⟩
      · exact ⟨q, Or.inr hq, hd⟩
    · rintro ⟨q, rfl | hq, hd⟩
      · exact Or.inl hd
      · exact Or.inr ⟨q, hq, hd⟩

def intervalDivisors (limit : Nat) : List Nat :=
  primes3760.filter (fun p => decide (p * p < limit))

private lemma mem_intervalDivisors {limit p : Nat} :
    p ∈ intervalDivisors limit ↔ p ∈ primes3760 ∧ p * p < limit := by
  rw [intervalDivisors, List.mem_filter, decide_eq_true_eq]

private lemma no_small_factor {n limit : Nat} (hlo : 2 ≤ n) (hn : n < limit)
    (hhi : limit ≤ 14137600) :
    (¬ ∃ p ∈ intervalDivisors limit, p ∣ n ∧ p ≠ n) ↔ n.Prime := by
  constructor
  · intro h
    by_contra hnot
    have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hs : n.minFac * n.minFac ≤ n := by
      simpa [sq] using Nat.minFac_sq_le_self (by omega : 0 < n) hnot
    have hmin : n.minFac < 3761 := by
      by_contra hbig
      push Not at hbig
      have : 3761 * 3761 ≤ n.minFac * n.minFac := Nat.mul_le_mul hbig hbig
      omega
    exact h ⟨n.minFac, mem_intervalDivisors.mpr ⟨prime_mem_primes3760 hp hmin, hs.trans_lt hn⟩,
      n.minFac_dvd, ne_of_lt ((Nat.not_prime_iff_minFac_lt hlo).mp hnot)⟩
  · intro h ⟨p, hp, hd, hne⟩
    obtain ⟨_, hp2, _⟩ := mem_primes3760.mp (mem_intervalDivisors.mp hp).1
    exact hne ((Nat.dvd_prime_two_le h hp2).mp hd)

def primeMask (lo len : Nat) : Nat :=
  let box := pulses 1 len
  box ^^^ (box &&& rejectMask lo len (intervalDivisors (lo + len)))

theorem primeMask_lt (lo len : Nat) : primeMask lo len < 2 ^ len := by
  by_contra hge
  push Not at hge
  have hsub : ∀ i, (primeMask lo len).testBit i = true → (pulses 1 len).testBit i = true := by
    intro i hi
    unfold primeMask at hi
    rw [Nat.testBit_xor, Nat.testBit_and] at hi
    cases h : (pulses 1 len).testBit i <;> simp [h] at hi ⊢
  have hne : primeMask lo len >>> len ≠ 0 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact (Nat.div_pos hge (by positivity)).ne'
  obtain ⟨j, hj⟩ := Nat.exists_testBit_of_ne_zero hne
  have hbit : (primeMask lo len).testBit (len + j) = true := by
    simpa [Nat.testBit_shiftRight, Nat.add_comm] using hj
  obtain ⟨k, hk, heq⟩ := (pulses_bit (by decide : 0 < 1) len (len + j)).mp (hsub _ hbit)
  omega

theorem primeMask_bit {lo len i : Nat} (hlo : 2 ≤ lo) (hhi : lo + len ≤ 14137600)
    (hi : i < len) : (primeMask lo len).testBit i = true ↔ (lo + i).Prime := by
  unfold primeMask
  rw [Nat.testBit_xor, Nat.testBit_and]
  have hbox : (pulses 1 len).testBit i = true :=
    (pulses_bit (by decide : 0 < 1) len i).mpr ⟨i, hi, by omega⟩
  rw [hbox, Bool.true_and, Bool.true_xor]
  have hit := rejectMask_bit (lo := lo) hi (intervalDivisors (lo + len))
      (fun p hp => by have := (mem_primes3760.mp (mem_intervalDivisors.mp hp).1).2.1; omega)
  have hbool : ∀ b : Bool, ((!b) = true) ↔ b = false := fun b => by cases b <;> decide
  rw [hbool, ← Bool.not_eq_true, hit, no_small_factor (by omega) (by omega) hhi]

theorem primeCounting'_add_range (lo len : Nat) :
    Nat.primeCounting' (lo + len) = Nat.primeCounting' lo +
      ∑ i ∈ range len, (decide ((lo + i).Prime)).toNat := by
  induction len with
  | zero => simp
  | succ len ih =>
    rw [← Nat.add_assoc, Nat.primeCounting', Nat.count_succ, ← Nat.primeCounting', ih,
      sum_range_succ, Nat.add_assoc]
    congr 1
    by_cases hp : (lo + len).Prime <;> simp [hp]

end ColtonSieve

/- ### SWAR Popcount for Width-1 Bitmasks -/

namespace ColtonSWAR

open Finset ColtonSieve

def laneSum (w len : Nat) (f : Nat → Nat) : Nat :=
  ∑ i ∈ range len, f i * 2 ^ (w * i)

private lemma laneSum_lt {w len : Nat} {f : Nat → Nat} (hf : ∀ i < len, f i < 2 ^ w) :
    laneSum w len f < 2 ^ (w * len) := by
  induction len with
  | zero => simp [laneSum]
  | succ len ih =>
    unfold laneSum at ih ⊢
    rw [sum_range_succ]
    have h1 := ih (fun i hi => hf i (by omega))
    have h2 : f len ≤ 2 ^ w - 1 := by have := hf len (by omega); omega
    have h3 : f len * 2 ^ (w * len) ≤ (2 ^ w - 1) * 2 ^ (w * len) := Nat.mul_le_mul_right _ h2
    have h4 : 2 ^ (w * (len + 1)) = 2 ^ w * 2 ^ (w * len) := by
      rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm]
    have hpos : 0 < 2 ^ w := by positivity
    have h5 : (2 ^ w - 1) * 2 ^ (w * len) + 2 ^ (w * len) = 2 ^ w * 2 ^ (w * len) := by
      have : (2 ^ w - 1) * 2 ^ (w * len) + 2 ^ (w * len) = (2 ^ w - 1 + 1) * 2 ^ (w * len) := by ring
      rw [this, Nat.sub_add_cancel hpos]
    omega

private lemma laneSum_testBit {w len : Nat} {f : Nat → Nat} (hw : 0 < w)
    (hf : ∀ i < len, f i < 2 ^ w) (k : Nat) :
    (laneSum w len f).testBit k = (if k / w < len then (f (k / w)).testBit (k % w) else false) := by
  induction len with
  | zero => simp [laneSum]
  | succ len ih =>
    have hsplit : laneSum w (len + 1) f = (f len <<< (w * len)) ||| laneSum w len f := by
      rw [← Nat.shiftLeft_add_eq_or_of_lt (laneSum_lt (fun i hi => hf i (by omega)))]
      unfold laneSum
      rw [sum_range_succ, Nat.shiftLeft_eq, Nat.add_comm]
    rw [hsplit, Nat.testBit_or, Nat.testBit_shiftLeft, ih (fun i hi => hf i (by omega))]
    by_cases hk : k < w * len
    · have hdiv : k / w < len := (Nat.div_lt_iff_lt_mul hw).mpr (by rw [Nat.mul_comm]; exact hk)
      have hnot : ¬ (w * len ≤ k) := by omega
      simp [hnot, hdiv, show k / w < len + 1 by omega]
    · by_cases hk2 : k < w * (len + 1)
      · have hdiv : k / w = len := by
          have h1 : len ≤ k / w := (Nat.le_div_iff_mul_le hw).mpr (by rw [Nat.mul_comm]; omega)
          have h2 : k / w < len + 1 := (Nat.div_lt_iff_lt_mul hw).mpr (by rw [Nat.mul_comm]; exact hk2)
          omega
        have hrem : k - w * len = k % w := by
          have := Nat.div_add_mod k w
          rw [hdiv] at this; omega
        have hge : w * len ≤ k := by omega
        have hlt1 : k / w < len + 1 := by omega
        have hnotl : ¬ (k / w < len) := by omega
        simp [hge, hdiv, hrem]
      · have hdiv : ¬ (k / w < len + 1) := by
          intro h
          have := (Nat.div_lt_iff_lt_mul hw).mp h
          rw [Nat.mul_comm] at this; omega
        have hnotl : ¬ (k / w < len) := by omega
        have hbig : w ≤ k - w * len := by rw [Nat.mul_succ] at hk2; omega
        have hzero : (f len).testBit (k - w * len) = false :=
          Nat.testBit_lt_two_pow ((hf len (by omega)).trans_le (Nat.pow_le_pow_right (by decide) hbig))
        simp [hnotl, hdiv, hzero]

private lemma laneMask_testBit {w len : Nat} (hw : 0 < w) (k : Nat) :
    ((2 ^ w - 1) * pulses (2 * w) len).testBit k = decide (k / (2 * w) < len ∧ k % (2 * w) < w) := by
  have heq : (2 ^ w - 1) * pulses (2 * w) len = laneSum (2 * w) len (fun _ => 2 ^ w - 1) := by
    have hbase : 2 ≤ (2 : Nat) ^ (2 * w) := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (show 1 ≤ 2 * w by omega)
    unfold pulses laneSum
    rw [← Nat.geomSum_eq hbase, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← Nat.pow_mul]
  rw [heq, laneSum_testBit (by omega) (fun _ _ => by
    have : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by decide) (by omega)
    have : 0 < 2 ^ w := by positivity
    omega)]
  by_cases h1 : k / (2 * w) < len
  · simp only [h1, ite_true, true_and]
    simp [Nat.testBit_two_pow_sub_one]
  · simp [h1]

private lemma swarStep {w len : Nat} (hw : 0 < w) {f : Nat → Nat}
    (hf : ∀ i < 2 * len, f i < 2 ^ w) :
    let x := laneSum w (2 * len) f
    let m := (2 ^ w - 1) * pulses (2 * w) len
    (x &&& m) + ((x >>> w) &&& m) = laneSum (2 * w) len (fun j => f (2 * j) + f (2 * j + 1)) := by
  intro x m
  have h1 : x &&& m = laneSum (2 * w) len (fun j => f (2 * j)) := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, laneSum_testBit hw hf, laneMask_testBit hw,
      laneSum_testBit (by omega) (fun j hj => (hf (2 * j) (by omega)).trans_le
        (Nat.pow_le_pow_right (by decide) (by omega)))]
    by_cases hlen : k / (2 * w) < len
    · by_cases hrem : k % (2 * w) < w
      · have hmul2 : 2 * w * (k / (2 * w)) = w * (2 * (k / (2 * w))) := by ring
        have hq : k = w * (2 * (k / (2 * w))) + k % (2 * w) := by
          have := Nat.div_add_mod k (2 * w); omega
        have hd : k / w = 2 * (k / (2 * w)) := by
          conv_lhs => rw [hq]
          rw [Nat.mul_add_div hw, Nat.div_eq_of_lt hrem, add_zero]
        have hr : k % w = k % (2 * w) := by
          conv_lhs => rw [hq]
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
        simp [hlen, hrem, hd, hr, show 2 * (k / (2 * w)) < 2 * len by omega]
      · have hbig : (f (2 * (k / (2 * w)))).testBit (k % (2 * w)) = false :=
          Nat.testBit_lt_two_pow ((hf (2 * (k / (2 * w))) (by omega)).trans_le
            (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [hlen, hrem, hbig]
    · simp [hlen]
  have h2 : (x >>> w) &&& m = laneSum (2 * w) len (fun j => f (2 * j + 1)) := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, Nat.testBit_shiftRight, laneSum_testBit hw hf, laneMask_testBit hw,
      laneSum_testBit (by omega) (fun j hj => (hf (2 * j + 1) (by omega)).trans_le
        (Nat.pow_le_pow_right (by decide) (by omega)))]
    by_cases hlen : k / (2 * w) < len
    · by_cases hrem : k % (2 * w) < w
      · have hmul2 : 2 * w * (k / (2 * w)) = w * (2 * (k / (2 * w))) := by ring
        have hq : w + k = w * (2 * (k / (2 * w)) + 1) + k % (2 * w) := by
          have := Nat.div_add_mod k (2 * w)
          rw [Nat.mul_add, Nat.mul_one]; omega
        have hd : (w + k) / w = 2 * (k / (2 * w)) + 1 := by
          conv_lhs => rw [hq]
          rw [Nat.mul_add_div hw, Nat.div_eq_of_lt hrem, add_zero]
        have hr : (w + k) % w = k % (2 * w) := by
          conv_lhs => rw [hq]
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
        simp [hlen, hrem, hd, hr, show 2 * (k / (2 * w)) + 1 < 2 * len by omega]
      · have hbig : (f (2 * (k / (2 * w)) + 1)).testBit (k % (2 * w)) = false :=
          Nat.testBit_lt_two_pow ((hf (2 * (k / (2 * w)) + 1) (by omega)).trans_le
            (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [hlen, hrem, hbig]
    · simp [hlen]
  rw [h1, h2]
  unfold laneSum
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => by ring

private lemma laneSum_mod_eq (len : Nat) (f : Nat → Nat) :
    laneSum 16 len f ≡ ∑ i ∈ range len, f i [MOD 65535] := by
  have hm : (2 ^ 16 : Nat) ≡ 1 [MOD 65535] := by decide
  induction len with
  | zero => simp [laneSum, Nat.ModEq]
  | succ len ih =>
    unfold laneSum at ih ⊢
    rw [sum_range_succ, sum_range_succ]
    apply ih.add
    rw [Nat.pow_mul]
    simpa using (Nat.ModEq.refl (f len)).mul (hm.pow len)

private lemma laneSum_mod {len : Nat} {f : Nat → Nat}
    (hsum : ∑ i ∈ range len, f i < 65535) :
    laneSum 16 len f % 65535 = ∑ i ∈ range len, f i := by
  have hrel := laneSum_mod_eq len f
  unfold Nat.ModEq at hrel
  exact hrel.trans (Nat.mod_eq_of_lt hsum)

private lemma eq_laneSum_one {len word : Nat} (hword : word < 2 ^ len) :
    word = laneSum 1 len (fun i => (word.testBit i).toNat) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [laneSum_testBit (by decide : 0 < 1) (fun i _ => by cases word.testBit i <;> decide)]
  simp only [Nat.div_one, Nat.mod_one]
  by_cases hk : k < len
  · simp only [hk, ite_true]
    cases h : word.testBit k <;> decide
  · simp only [hk, ite_false]
    exact Nat.testBit_lt_two_pow (hword.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))

/-- SWAR popcount of a `(16 * m)`-bit mask (`16 * m < 65535`). -/
def swarPop (m w : Nat) : Nat :=
  let m1 := pulses 2 (8 * m)
  let m2 := 3 * pulses 4 (4 * m)
  let m4 := 15 * pulses 8 (2 * m)
  let m8 := 255 * pulses 16 m
  let w1 := (w &&& m1) + ((w >>> 1) &&& m1)
  let w2 := (w1 &&& m2) + ((w1 >>> 2) &&& m2)
  let w3 := (w2 &&& m4) + ((w2 >>> 4) &&& m4)
  let w4 := (w3 &&& m8) + ((w3 >>> 8) &&& m8)
  w4 % 65535

theorem swarPop_eq {m w : Nat} (hm : 16 * m < 65535) (hw : w < 2 ^ (16 * m)) :
    swarPop m w = ∑ i ∈ range (16 * m), (w.testBit i).toNat := by
  unfold swarPop
  let f0 : Nat → Nat := fun i => (w.testBit i).toNat
  let f1 : Nat → Nat := fun j => f0 (2 * j) + f0 (2 * j + 1)
  let f2 : Nat → Nat := fun j => f1 (2 * j) + f1 (2 * j + 1)
  let f3 : Nat → Nat := fun j => f2 (2 * j) + f2 (2 * j + 1)
  let f4 : Nat → Nat := fun j => f3 (2 * j) + f3 (2 * j + 1)
  have hf0 : ∀ i < 2 * (8 * m), f0 i < 2 ^ 1 := fun i _ => by
    dsimp [f0]; cases w.testBit i <;> decide
  have hf1 : ∀ i < 2 * (4 * m), f1 i < 2 ^ 2 := fun i hi => by
    dsimp [f1]; have := hf0 (2 * i) (by omega); have := hf0 (2 * i + 1) (by omega); omega
  have hf2 : ∀ i < 2 * (2 * m), f2 i < 2 ^ 4 := fun i hi => by
    dsimp [f2]; have := hf1 (2 * i) (by omega); have := hf1 (2 * i + 1) (by omega); omega
  have hf3 : ∀ i < 2 * m, f3 i < 2 ^ 8 := fun i hi => by
    dsimp [f3]; have := hf2 (2 * i) (by omega); have := hf2 (2 * i + 1) (by omega); omega
  have hw0 : w = laneSum 1 (2 * (8 * m)) f0 := by
    simpa [show 2 * (8 * m) = 16 * m by omega] using eq_laneSum_one hw
  have hs1 := swarStep (w := 1) (len := 8 * m) (by decide) hf0
  have hs2 := swarStep (w := 2) (len := 4 * m) (by decide) hf1
  have hs3 := swarStep (w := 4) (len := 2 * m) (by decide) hf2
  have hs4 := swarStep (w := 8) (len := m) (by decide) hf3
  dsimp only at hs1 hs2 hs3 hs4
  have hsum_pair : ∀ (g : Nat → Nat) (n : Nat),
      ∑ j ∈ range n, (g (2 * j) + g (2 * j + 1)) = ∑ i ∈ range (2 * n), g i := by
    intro g n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih, show 2 * (n + 1) = 2 * n + 1 + 1 by omega,
        sum_range_succ, sum_range_succ, Nat.add_assoc]
  have hsum_eq : ∑ j ∈ range m, f4 j = ∑ i ∈ range (16 * m), f0 i := by
    calc ∑ j ∈ range m, f4 j
        = ∑ j ∈ range (2 * m), f3 j := hsum_pair f3 m
      _ = ∑ j ∈ range (2 * (2 * m)), f2 j := hsum_pair f2 (2 * m)
      _ = ∑ j ∈ range (2 * (4 * m)), f1 j := by
          simpa [show 2 * (2 * m) = 4 * m by omega] using hsum_pair f1 (4 * m)
      _ = ∑ i ∈ range (16 * m), f0 i := by
          simpa [show 2 * (4 * m) = 8 * m by omega, show 2 * (8 * m) = 16 * m by omega]
            using hsum_pair f0 (8 * m)
  have hsum_lt : ∑ j ∈ range m, f4 j < 65535 := by
    rw [hsum_eq]
    have hle : ∑ i ∈ range (16 * m), f0 i ≤ 16 * m := by
      calc _ ≤ ∑ _i ∈ range (16 * m), 1 := sum_le_sum fun i _ => by
            dsimp [f0]; cases w.testBit i <;> decide
        _ = 16 * m := by simp
    omega
  conv_lhs => rw [hw0]
  have hm1 : pulses 2 (8 * m) = (2 ^ 1 - 1) * pulses (2 * 1) (8 * m) := by simp
  have hm2 : 3 * pulses 4 (4 * m) = (2 ^ 2 - 1) * pulses (2 * 2) (4 * m) := by norm_num
  have hm4 : 15 * pulses 8 (2 * m) = (2 ^ 4 - 1) * pulses (2 * 4) (2 * m) := by norm_num
  have hm8 : 255 * pulses 16 m = (2 ^ 8 - 1) * pulses (2 * 8) m := by norm_num
  dsimp only
  rw [hm1, hs1]
  have h2eq : laneSum (2 * 1) (8 * m) f1 = laneSum 2 (2 * (4 * m)) f1 := by
    simp [show 8 * m = 2 * (4 * m) by omega]
  rw [h2eq, hm2, hs2]
  have h4eq : laneSum (2 * 2) (4 * m) f2 = laneSum 4 (2 * (2 * m)) f2 := by
    simp [show 4 * m = 2 * (2 * m) by omega]
  rw [h4eq, hm4, hs3]
  have h8eq : laneSum (2 * 4) (2 * m) f3 = laneSum 8 (2 * m) f3 := by simp
  rw [h8eq, hm8, hs4]
  have h16eq : laneSum (2 * 8) m f4 = laneSum 16 m f4 := by simp
  rw [h16eq, laneSum_mod hsum_lt, hsum_eq]

/-- Precomputed SWAR masks for `m = 1024` (`len = 16384`), avoiding repeated mask synthesis. -/
def m1_16k : Nat := pulses 2 (8 * 1024)
def m2_16k : Nat := 3 * pulses 4 (4 * 1024)
def m4_16k : Nat := 15 * pulses 8 (2 * 1024)
def m8_16k : Nat := 255 * pulses 16 1024

def pop16k (w : Nat) : Nat :=
  let w1 := (w &&& m1_16k) + ((w >>> 1) &&& m1_16k)
  let w2 := (w1 &&& m2_16k) + ((w1 >>> 2) &&& m2_16k)
  let w3 := (w2 &&& m4_16k) + ((w2 >>> 4) &&& m4_16k)
  let w4 := (w3 &&& m8_16k) + ((w3 >>> 8) &&& m8_16k)
  w4 % 65535

lemma pop16k_eq (w : Nat) : pop16k w = swarPop 1024 w := rfl

/-- Exact prime count on `[lo, lo + 16 * m)`. -/
def countBlock (m lo : Nat) : Nat := swarPop m (primeMask lo (16 * m))

theorem countBlock_correct {m lo : Nat} (hm : 16 * m < 65535)
    (hlo : 2 ≤ lo) (hhi : lo + 16 * m ≤ 14137600) :
    Nat.primeCounting' (lo + 16 * m) = Nat.primeCounting' lo + countBlock m lo := by
  rw [countBlock, swarPop_eq hm (primeMask_lt lo (16 * m)), primeCounting'_add_range]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have hilt := mem_range.mp hi
  have hbit := primeMask_bit hlo hhi hilt
  by_cases hp : (lo + i).Prime
  · rw [hbit.mpr hp]; simp [hp]
  · have hf : (primeMask lo (16 * m)).testBit i = false := Bool.eq_false_iff.mpr (hp ∘ hbit.mp)
    rw [hf]; simp [hp]

def count16k (lo : Nat) : Nat := pop16k (primeMask lo 16384)

theorem count16k_correct {lo : Nat} (hlo : 2 ≤ lo) (hhi : lo + 16384 ≤ 14137600) :
    Nat.primeCounting' (lo + 16384) = Nat.primeCounting' lo + count16k lo := by
  simpa [count16k, pop16k_eq, countBlock] using countBlock_correct (m := 1024) (by decide) hlo hhi

/-- Extract a sub-block of width `16 * m` at offset `off` from a precomputed primeMask `word`. -/
def slicePop (m word off : Nat) : Nat :=
  swarPop m ((word >>> off) % (1 <<< (16 * m)))

theorem slicePop_correct {lo len m off : Nat} (hm : 16 * m < 65535)
    (hlo : 2 ≤ lo) (hhi : lo + len ≤ 14137600) (hsub : off + 16 * m ≤ len) :
    Nat.primeCounting' (lo + off + 16 * m) =
      Nat.primeCounting' (lo + off) + slicePop m (primeMask lo len) off := by
  have hpow : (1 <<< (16 * m)) = 2 ^ (16 * m) := by simp [Nat.shiftLeft_eq]
  unfold slicePop
  rw [hpow, swarPop_eq hm (Nat.mod_lt _ (by positivity)), primeCounting'_add_range]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have hilt := mem_range.mp hi
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, decide_eq_true hilt, Bool.true_and]
  have hbit := primeMask_bit hlo hhi (show off + i < len by omega)
  rw [show lo + (off + i) = lo + off + i by omega] at hbit
  by_cases hp : (lo + off + i).Prime
  · rw [hbit.mpr hp]; simp [hp]
  · have hf : (primeMask lo len).testBit (off + i) = false := Bool.eq_false_iff.mpr (hp ∘ hbit.mp)
    rw [hf]; simp [hp]

end ColtonSWAR

/- ### Exact Small Prime Counter up to 8192 -/

namespace ColtonSmall

open Finset ColtonSieve

def popByte (word : Nat) : Nat :=
  (0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110 >>> (4 * (word % 256))) % 16

private lemma popByte_checked : ∀ b : Fin 256,
    popByte b.val = ∑ i ∈ range 8, (b.val.testBit i).toNat := by
  decide +kernel

private lemma popByte_eq (word : Nat) :
    popByte word = ∑ i ∈ range 8, (word.testBit i).toNat := by
  have h := popByte_checked ⟨word % 256, Nat.mod_lt _ (by decide)⟩
  have hp : popByte (word % 256) = popByte word := by simp [popByte]
  change popByte (word % 256) = ∑ i ∈ range 8, ((word % 256).testBit i).toNat at h
  rw [hp] at h
  rw [h]
  refine sum_congr rfl fun i hi => ?_
  have hlt := mem_range.mp hi
  rw [show (256 : Nat) = 2 ^ 8 by decide, Nat.testBit_mod_two_pow]
  simp [hlt]

def popBytes : Nat → Nat → Nat
  | 0, _ => 0
  | len + 1, word => popByte word + popBytes len (word >>> 8)

private lemma popBytes_eq (len word : Nat) :
    popBytes len word = ∑ i ∈ range (8 * len), (word.testBit i).toNat := by
  induction len generalizing word with
  | zero => simp [popBytes]
  | succ len ih =>
    rw [popBytes, popByte_eq, ih, show 8 * (len + 1) = 8 + 8 * len by omega, sum_range_add]
    simp [Nat.testBit_shiftRight, Nat.add_comm]

def popPrefix (word len : Nat) : Nat :=
  popBytes (len / 8) word + popByte ((word >>> (8 * (len / 8))) % (2 ^ (len % 8)))

theorem popPrefix_eq (word len : Nat) :
    popPrefix word len = ∑ i ∈ range len, (word.testBit i).toNat := by
  unfold popPrefix
  rw [popBytes_eq, popByte_eq]
  let base := 8 * (len / 8)
  let tail := len % 8
  have hsum : base + tail = len := by dsimp [base, tail]; omega
  conv_rhs => rw [← hsum, sum_range_add]
  apply congrArg (fun x : Nat => (∑ i ∈ range base, (word.testBit i).toNat) + x)
  rw [← sum_filter_add_sum_filter_not (s := range 8) (p := fun i => i < tail)]
  rw [show (range 8).filter (fun i => i < tail) = range tail by
    ext i; rw [mem_filter, mem_range, mem_range]; dsimp [tail]; omega]
  have hz : (∑ i ∈ (range 8).filter (fun i => ¬ i < tail),
      (((word >>> base) % (2 ^ tail)).testBit i).toNat) = 0 := by
    apply sum_eq_zero
    intro i hi
    have hi' := (mem_filter.mp hi).2
    simp [Nat.testBit_mod_two_pow, hi']
  rw [hz, add_zero]
  refine sum_congr rfl fun i hi => ?_
  have h : i < len % 8 := mem_range.mp hi
  simp [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, h, base, Nat.add_comm]

def smallMask : Nat :=
  0x20020220800200000208200808a08008020800200000828000800000020028008820200208000228820008008008208000008800000028800800220800220220808800008220000800220028208800a00a08808208020200a08800028200008000820000800000800028000a00800a00800200000008220808020a20008200800020200000a08008200000200800800220020208008820208220a00a00000008220200020028208000808a20000200a00a00028000008800200828028020800a08000800020020200008828200a20000808000000200808800028000020800000808020820a08020808208200a00200828208020000808820228000008020020200a00808008028020820008220808000220000208000000800200220000208000a00a08828220020808208020220000000828800008200808820008028a20a00020000000200808820800000220a00228000228200000828820028820208208000000220008020008208000a08008000008a20000800808020220008200000020820a00208800020200200028028220820008a00820208a00200820008008200800000020008800a08a20000020200008828000200200208020828228000800020820200020800a00000228820008028000208220800028008008200008020808028020000000808200a00a08028028028200800000800028800208a00020020a00208000828000020a08228008000020000220028228220000808800200a20008028000208800200a08000020820200808820008a00200020820208820008028020028020a08a00820020200000a28808000800008200028000a00a00220028220820a00000020028a00000808808200220800a20000008000a00800008220020800808800220200a00000028208800200200808208020200008820208800200028828008020008808028020a20208a20820228020008008808000a00200000828220200800020000008820200208800208200208828820008220a08000028008820808a00020228000808220000020000808028828000a00200a28008200800200a00820228820208000028000a00008208008028a20800200020200200800a20800020820808028008028800000a20800008020a08a08800220220208820020200200208a28020020a20208a20008020000808208000000020a00228828228000200800828208800808208020200a00000820808208a20000828028020a00a08800820208220008208808020220000228800228800200a28028008020008808820220820200808020208800a08228020028820a08200828208020800028008220220200228808220a00a00808808220820208a00820008a20008028828208200a08a20020028a00a08220828028220008a28808220a20a08228828228a2b

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem smallMask_eq : smallMask = primeMask 2 8192 := by decide +kernel

def smallPref : Array Nat :=
  #[0, 55, 97, 136, 172, 207, 242, 278, 309, 342, 375, 409, 439, 469, 502, 532, 564,
    594, 623, 651, 685, 708, 739, 775, 801, 834, 857, 889, 916, 941, 974, 1003, 1028]

private def smallWindow (row len : Nat) : Nat :=
  popPrefix (smallMask >>> (256 * row)) len

set_option maxHeartbeats 0 in
private lemma smallPref_step : ∀ row : Fin 32,
    smallPref[row.val + 1]! = smallPref[row.val]! + smallWindow row.val 256 := by decide +kernel

private lemma smallWindow_correct {row len : Nat} (hrow : row < 32) (hlen : len ≤ 256) :
    Nat.primeCounting' ((2 + 256 * row) + len) =
      Nat.primeCounting' (2 + 256 * row) + smallWindow row len := by
  rw [primeCounting'_add_range, smallWindow, popPrefix_eq]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have hilt := mem_range.mp hi
  rw [smallMask_eq, Nat.testBit_shiftRight]
  have hbit := primeMask_bit (lo := 2) (len := 8192) (i := 256 * row + i)
    (by omega) (by omega) (by omega)
  rw [show 2 + (256 * row + i) = (2 + 256 * row) + i by omega] at hbit
  by_cases hp : ((2 + 256 * row) + i).Prime
  · rw [hbit.mpr hp]; simp [hp]
  · have hf : (primeMask 2 8192).testBit (256 * row + i) = false :=
      Bool.eq_false_iff.mpr (hp ∘ hbit.mp)
    rw [hf]; simp [hp]

def exactPiSmall (n : Nat) : Nat :=
  if n < 2 then 0
  else smallPref[(n - 1) / 256]! + smallWindow ((n - 1) / 256) ((n - 1) % 256)

theorem exactPiSmall_correct {n : Nat} (hn : n ≤ 8192) :
    exactPiSmall n = n.primeCounting := by
  have hpref : ∀ row ≤ 32, smallPref[row]! = Nat.primeCounting' (2 + 256 * row) := by
    intro row
    induction row with
    | zero => intro _; decide
    | succ row ih =>
      intro hr
      have hstep := smallPref_step ⟨row, by omega⟩
      rw [hstep, ih (by omega), show 2 + 256 * (row + 1) = (2 + 256 * row) + 256 by omega,
        smallWindow_correct (by omega) (by omega)]
  unfold exactPiSmall
  split
  · next h =>
    have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl | rfl <;> decide
  · next h =>
    let row := (n - 1) / 256
    let len := (n - 1) % 256
    have hrow : row < 32 := by dsimp [row]; omega
    have hlen : len ≤ 256 := by dsimp [len]; omega
    have he : (2 + 256 * row) + len = n + 1 := by dsimp [row, len]; omega
    change smallPref[row]! + smallWindow row len = Nat.primeCounting' (n + 1)
    rw [hpref row (by omega), ← smallWindow_correct hrow hlen, he]

end ColtonSmall
namespace ColtonTables

open Finset ColtonSieve ColtonSWAR ColtonSmall

def P1 : Array Nat := #[
  1028, 1035, 1044, 1049, 1057, 1060, 1068, 1075, 1084, 1093, 1100, 1108, 1113, 1121, 1127, 1134,
  1142, 1148, 1157, 1163, 1173, 1180, 1184, 1193, 1199, 1208, 1215, 1222, 1229, 1233, 1242, 1249,
  1254, 1264, 1271, 1276, 1283, 1289, 1295, 1303, 1310, 1315, 1322, 1329, 1336, 1342, 1349, 1356,
  1362, 1369, 1374, 1381, 1389, 1393, 1399, 1405, 1409, 1421, 1426, 1434, 1440, 1446, 1455, 1460,
  1469, 1475, 1482, 1489, 1498, 1505, 1514, 1519, 1526, 1532, 1540, 1547, 1555, 1560, 1569, 1574,
  1580, 1586, 1592, 1600, 1605, 1611, 1619, 1628, 1633, 1641, 1648, 1654, 1659, 1664, 1671, 1675,
  1681, 1686, 1696, 1700, 1709, 1716, 1722, 1733, 1739, 1746, 1753, 1757, 1764, 1771, 1777, 1786,
  1794, 1801, 1808, 1814, 1820, 1830, 1836, 1844, 1848, 1857, 1862, 1868, 1877, 1882, 1889, 1893,
  1900
]

def P2 : Array Nat := #[
  1900, 1912, 1924, 1938, 1948, 1962, 1975, 1986, 2002, 2016, 2029, 2042, 2053, 2068, 2082, 2097,
  2110, 2125, 2133, 2146, 2154, 2165, 2176, 2190, 2205, 2222, 2231, 2243, 2257, 2271, 2286, 2298,
  2312, 2323, 2334, 2346, 2360, 2373, 2388, 2397, 2413, 2429, 2441, 2455, 2466, 2482, 2493, 2507,
  2517, 2531, 2546, 2557, 2571, 2585, 2597, 2608, 2618, 2635, 2647, 2663, 2676, 2692, 2701, 2714,
  2725, 2735, 2745, 2757, 2769, 2781, 2795, 2810, 2818, 2832, 2845, 2858, 2870, 2883, 2896, 2909,
  2918, 2936, 2948, 2961, 2975, 2984, 2993, 3005, 3016, 3031, 3045, 3059, 3070, 3080, 3092, 3104,
  3124, 3136, 3149, 3159, 3172, 3185, 3199, 3208, 3221, 3230, 3242, 3251, 3267, 3279, 3288, 3301,
  3314, 3325, 3338, 3350, 3365, 3380, 3388, 3401, 3414, 3423, 3432, 3447, 3459, 3476, 3489, 3503,
  3512, 3525, 3540, 3553, 3562, 3577, 3590, 3607, 3619, 3631, 3642, 3652, 3666, 3678, 3692, 3705,
  3716, 3728, 3738, 3751, 3764, 3776, 3788, 3795, 3808, 3819, 3833, 3844, 3857, 3868, 3882, 3894,
  3908, 3922, 3934, 3945, 3958, 3969, 3985, 3995, 4006, 4018, 4025, 4038, 4052, 4059, 4072, 4087,
  4098, 4109, 4124, 4136, 4150, 4161, 4172, 4183, 4197, 4209, 4222, 4231, 4240, 4252, 4263, 4275,
  4288, 4300, 4314, 4326, 4337, 4349, 4363, 4375, 4391, 4403, 4417, 4428, 4446, 4455, 4471, 4483,
  4495, 4506, 4515, 4523, 4535, 4547, 4557, 4568, 4583, 4596, 4611, 4618, 4631, 4643, 4656, 4668,
  4678, 4690, 4700, 4714, 4723, 4735, 4746, 4756, 4767, 4780, 4791, 4802, 4815, 4827, 4840, 4849,
  4858, 4870, 4883, 4893, 4908, 4923, 4934, 4946, 4956, 4966, 4977, 4990, 5002, 5014, 5029, 5038,
  5051, 5065, 5075, 5089, 5100, 5113, 5124, 5137, 5152, 5162, 5175, 5186, 5196, 5204, 5216, 5229,
  5239, 5249, 5265, 5279, 5291, 5304, 5315, 5327, 5339, 5349, 5358, 5371, 5384, 5394, 5407, 5420,
  5432, 5442, 5453, 5466, 5477, 5489, 5503, 5512, 5520, 5532, 5548, 5562, 5573, 5582, 5593, 5605,
  5616, 5627, 5637, 5650, 5662, 5679, 5688, 5700, 5711, 5722, 5737, 5749, 5763, 5777, 5788, 5802,
  5814, 5825, 5835, 5848, 5862, 5872, 5885, 5900, 5908, 5922, 5932, 5943, 5949, 5963, 5979, 5993,
  6003, 6018, 6028, 6042, 6050, 6060, 6073, 6083, 6094, 6104, 6116, 6129, 6141, 6151, 6160, 6168,
  6179, 6194, 6208, 6217, 6226, 6240, 6253, 6263, 6270, 6283, 6294, 6304, 6316, 6328, 6336, 6348,
  6363, 6377, 6393, 6406, 6413, 6424, 6434, 6444, 6453, 6465, 6474, 6485, 6495, 6510, 6521, 6532,
  6542
]

def P3 : Array Nat := #[
  6542, 6595, 6636, 6682, 6734, 6780, 6820, 6864, 6906, 6951, 6999, 7047, 7095, 7145, 7190, 7234,
  7281, 7325, 7371, 7416, 7465, 7508, 7550, 7595, 7649, 7691, 7733, 7777, 7824, 7870, 7915, 7965,
  8009, 8057, 8103, 8148, 8187, 8235, 8277, 8321, 8363, 8413, 8453, 8499, 8548, 8580, 8630, 8677,
  8727, 8771, 8812, 8859, 8899, 8951, 9000, 9043, 9087, 9132, 9180, 9228, 9271, 9315, 9357, 9399,
  9439, 9485, 9533, 9580, 9618, 9663, 9708, 9756, 9805, 9847, 9886, 9924, 9971, 10021, 10062, 10105,
  10151, 10198, 10236, 10278, 10324, 10369, 10416, 10460, 10499, 10543, 10585, 10630, 10674, 10721, 10761, 10804,
  10846, 10888, 10930, 10981, 11021, 11066, 11110, 11156, 11196, 11240, 11282, 11328, 11371, 11419, 11462, 11510,
  11554, 11593, 11641, 11684, 11729, 11772, 11816, 11859, 11900, 11939, 11987, 12033, 12079, 12125, 12163, 12211,
  12251, 12291, 12333, 12376, 12425, 12466, 12507, 12549, 12589, 12641, 12680, 12732, 12777, 12819, 12861, 12907,
  12941, 12990, 13032, 13080, 13125, 13169, 13212, 13252, 13289, 13333, 13372, 13414, 13452, 13499, 13546, 13586,
  13631, 13672, 13712, 13756, 13807, 13850, 13894, 13937, 13982, 14030, 14072, 14117, 14159, 14200, 14242, 14282,
  14327, 14372, 14407, 14450, 14497, 14535, 14577, 14618, 14662, 14707, 14750, 14790, 14835, 14873, 14915, 14959,
  14999, 15045, 15086, 15121, 15167, 15204, 15247, 15294, 15334, 15368, 15408, 15450, 15495, 15541, 15585, 15624,
  15670, 15713, 15758, 15795, 15843, 15882, 15925, 15955, 16003, 16056, 16097, 16132, 16173, 16219, 16264, 16313,
  16357, 16399, 16433, 16472, 16519, 16563, 16601, 16647, 16690, 16731, 16775, 16822, 16869, 16910, 16954, 16993,
  17032, 17075, 17119, 17164, 17200, 17243, 17282, 17326, 17369, 17418, 17457, 17502, 17536, 17580, 17623, 17666,
  17704, 17745, 17789, 17833, 17877, 17917, 17957, 18001, 18038, 18079, 18118, 18166, 18205, 18243, 18285, 18322,
  18367, 18407, 18450, 18496, 18535, 18577, 18624, 18667, 18710, 18755, 18798, 18848, 18889, 18930, 18974, 19010,
  19045, 19089, 19130, 19173, 19213, 19254, 19290, 19328, 19370, 19415, 19453, 19493, 19541, 19580, 19628, 19666,
  19709, 19751, 19797, 19833, 19876, 19918, 19960, 20002, 20043, 20088, 20126, 20168, 20206, 20251, 20288, 20335,
  20379, 20428, 20476, 20513, 20552, 20595, 20632, 20672, 20709, 20745, 20787, 20835, 20870, 20908, 20946, 20986,
  21022, 21062, 21109, 21149, 21191, 21234, 21272, 21314, 21359, 21405, 21446, 21483, 21527, 21563, 21613, 21649,
  21695, 21735, 21776, 21815, 21859, 21906, 21950, 21990, 22031, 22069, 22106, 22151, 22196, 22236, 22276, 22310,
  22358, 22396, 22435, 22481, 22525, 22564, 22599, 22641, 22678, 22722, 22765, 22803, 22845, 22883, 22925, 22962,
  23000, 23042, 23079, 23125, 23168, 23202, 23247, 23287, 23332, 23371, 23413, 23469, 23509, 23543, 23589, 23631,
  23672, 23716, 23755, 23795, 23841, 23876, 23918, 23951, 23992, 24033, 24075, 24117, 24162, 24204, 24240, 24278,
  24318, 24363, 24397, 24438, 24477, 24525, 24564, 24615, 24651, 24694, 24729, 24768, 24812, 24858, 24897, 24933,
  24973, 25009, 25045, 25080, 25120, 25168, 25208, 25248, 25293, 25333, 25373, 25411, 25454, 25490, 25524, 25570,
  25607, 25647, 25684, 25723, 25768, 25805, 25844, 25884, 25919, 25961, 26000, 26039, 26086, 26125, 26167, 26202,
  26248, 26291, 26334, 26376, 26424, 26466, 26503, 26543, 26588, 26630, 26661, 26701, 26741, 26784, 26820, 26862,
  26899, 26938, 26979, 27019, 27063, 27103, 27150, 27188, 27223, 27267, 27307, 27352, 27393, 27434, 27480, 27521,
  27566, 27608, 27651, 27689, 27730, 27772, 27813, 27852, 27891, 27925, 27970, 28017, 28057, 28102, 28137, 28175,
  28223
]

def P4 : Array Nat := #[
  28223, 28546, 28865, 29181, 29504, 29828, 30152, 30480, 30789, 31107, 31431, 31725, 32055, 32366, 32683, 32995,
  33335, 33647, 33961, 34262, 34579, 34891, 35213, 35531, 35851, 36168, 36493, 36809, 37126, 37450, 37757, 38057,
  38368, 38666, 38980, 39311, 39627, 39949, 40264, 40558, 40883, 41202, 41519, 41817, 42132, 42445, 42745, 43073,
  43390, 43703, 44011, 44319, 44622, 44930, 45235, 45544, 45858, 46170, 46463, 46769, 47088, 47401, 47711, 48018,
  48340, 48640, 48954, 49258, 49569, 49878, 50185, 50505, 50805, 51101, 51392, 51709, 51999, 52297, 52609, 52915,
  53228, 53520, 53828, 54141, 54439, 54748, 55056, 55362, 55672, 55969, 56277, 56576, 56884, 57205, 57510, 57808,
  58096, 58417, 58720, 59019, 59323, 59627, 59906, 60209, 60509, 60807, 61124, 61432, 61737, 62044, 62336, 62648,
  62946, 63247, 63560, 63864, 64162, 64459, 64761, 65057, 65348, 65668, 65978, 66270, 66570, 66867, 67166, 67463,
  67763, 68052, 68356, 68662, 68970, 69274, 69571, 69872, 70169, 70474, 70767, 71065, 71357, 71654, 71971, 72262,
  72547, 72848, 73166, 73460, 73747, 74046, 74349, 74640, 74928, 75224, 75507, 75810, 76114, 76401, 76708, 76999,
  77279, 77584, 77869, 78155, 78460, 78769, 79063, 79368, 79667, 79968, 80265, 80563, 80844, 81150, 81432, 81737,
  82025, 82314, 82604, 82894, 83184, 83478, 83772, 84073, 84379, 84665, 84953, 85251, 85557, 85846, 86152, 86452,
  86756, 87054, 87337, 87616, 87917, 88221, 88507, 88795, 89082, 89378, 89667, 89975, 90288, 90580, 90871, 91155,
  91465, 91767, 92066, 92361, 92654, 92943, 93230, 93503, 93794, 94092, 94388, 94671, 94964, 95255, 95521, 95821,
  96113, 96416, 96693, 96996, 97291, 97588, 97887, 98187, 98460, 98751, 99045, 99349, 99627, 99915, 100205, 100493,
  100786, 101066, 101361, 101663, 101953, 102222, 102512, 102808, 103109, 103388, 103670, 103960, 104248, 104543, 104826, 105118,
  105407, 105715, 105991, 106286, 106565, 106870, 107179, 107454, 107738, 108040, 108293, 108580, 108870, 109162, 109464, 109764,
  110056, 110337, 110630, 110918, 111213, 111505, 111800, 112075, 112363, 112648, 112944, 113231, 113528, 113827, 114100, 114390,
  114700, 114992, 115273, 115562, 115842, 116124, 116400, 116684, 116973, 117251, 117542, 117826, 118120, 118415, 118688, 118973,
  119268, 119553, 119833, 120114, 120390, 120669, 120955, 121241, 121550, 121827, 122106, 122387, 122682, 122968, 123265, 123563,
  123841, 124107, 124403, 124690, 124972, 125261, 125545, 125825, 126129, 126411, 126711, 126986, 127265, 127546, 127829, 128130,
  128413, 128697, 128981, 129262, 129549, 129816, 130109, 130386, 130666, 130960, 131235, 131526, 131836, 132109, 132369, 132647,
  132937, 133210, 133500, 133800, 134085, 134354, 134650, 134930, 135227, 135510, 135805, 136082, 136361, 136639, 136942, 137232,
  137524, 137778, 138069, 138350, 138630, 138931, 139223, 139508, 139802, 140085, 140360, 140644, 140930, 141218, 141504, 141794,
  142071, 142341, 142626, 142919, 143210, 143489, 143764, 144066, 144348, 144622, 144917, 145200, 145481, 145760, 146045, 146330,
  146605, 146867, 147139, 147415, 147705, 147989, 148272, 148557, 148858, 149135, 149417, 149712, 150005, 150284, 150571, 150843,
  151128, 151423, 151693, 151982, 152252, 152526, 152798, 153099, 153384, 153659, 153947, 154214, 154499, 154765, 155064, 155341,
  155611
]

def P5 : Array Nat := #[
  155611, 156742, 157880, 159005, 160144, 161261, 162373, 163488, 164598, 165704, 166849, 167986, 169084, 170208, 171292, 172410,
  173514, 174621, 175761, 176861, 177974, 179082, 180197, 181311, 182420, 183536, 184634, 185766, 186866, 187974, 189111, 190210,
  191308, 192426, 193540, 194642, 195746, 196861, 198007, 199062, 200167, 201277, 202376, 203470, 204613, 205731, 206843, 207937,
  209014, 210106, 211205, 212305, 213390, 214492, 215594, 216703, 217807, 218882, 219973, 221051, 222165, 223284, 224358, 225464,
  226549, 227641, 228754, 229861, 230984, 232077, 233182, 234274, 235370, 236466, 237544, 238636, 239725, 240777, 241873, 242977,
  244069, 245167, 246282, 247365, 248429, 249467, 250562, 251628, 252687, 253764, 254867, 255943, 257024, 258142, 259244, 260285,
  261378, 262479, 263582, 264661, 265772, 266856, 267908, 268984, 270055, 271158, 272244, 273336, 274394, 275467, 276570, 277639,
  278737, 279821, 280882, 281955, 282992, 284073, 285162, 286283, 287346, 288429, 289511, 290594, 291640, 292690, 293777, 294847,
  295947, 297032, 298101, 299161, 300236, 301298, 302351, 303421, 304473, 305562, 306607, 307697, 308758, 309807, 310902, 312001,
  313085, 314161, 315260, 316324, 317368, 318408, 319493, 320569, 321634, 322699, 323777, 324836, 325892, 326952, 328041, 329116,
  330177, 331257, 332309, 333368, 334421, 335471, 336536, 337600, 338677, 339741, 340814, 341911, 342978, 344032, 345106, 346174,
  347259, 348326, 349373, 350444, 351487, 352552, 353610, 354678, 355720, 356781, 357854, 358907, 359952, 360995, 362075, 363140,
  364195, 365268, 366338, 367390, 368456, 369492, 370564, 371617, 372663, 373745, 374778, 375840, 376903, 377957, 379014, 380061,
  381113, 382158, 383218, 384250, 385311, 386360, 387408, 388460, 389513, 390544, 391581, 392626, 393710, 394772, 395817, 396868,
  397906, 398949, 399988, 401052, 402094, 403146, 404178, 405238, 406315, 407392, 408459, 409507, 410554, 411589, 412629, 413695,
  414771, 415781, 416825, 417873, 418899, 419976, 421016, 422062, 423119, 424172, 425185, 426258, 427276, 428335, 429386, 430437,
  431502, 432589, 433628, 434669, 435711, 436730, 437744, 438800, 439839, 440862, 441921, 442963, 443987, 445061, 446095, 447139,
  448182, 449226, 450297, 451338, 452412, 453415, 454451, 455486, 456517, 457564, 458636, 459679, 460717, 461774, 462805, 463830,
  464881, 465925, 466969, 468044, 469089, 470142, 471172, 472203, 473247, 474316, 475356, 476388, 477415, 478480, 479543, 480585,
  481615, 482659, 483715, 484731, 485755, 486794, 487820, 488857, 489887, 490926, 491960, 493002, 494051, 495089, 496118, 497156,
  498177, 499213, 500242, 501294, 502304, 503346, 504378, 505433, 506439, 507493, 508496, 509527, 510553, 511619, 512631, 513645,
  514705, 515749, 516787, 517818, 518854, 519884, 520939, 521964, 522988, 524007, 525034, 526068, 527072, 528136, 529148, 530217,
  531252, 532286, 533328, 534348, 535375, 536417, 537431, 538473, 539493, 540516, 541542, 542558, 543605, 544630, 545637, 546646,
  547712, 548711, 549752, 550772, 551814, 552858, 553883, 554925, 555941, 556957, 557991, 559035, 560059, 561070, 562129, 563125,
  564163, 565183, 566214, 567228, 568234, 569251, 570304, 571334, 572365, 573414, 574442, 575460, 576520, 577541, 578580, 579591,
  580619, 581656, 582667, 583706, 584751, 585791, 586799, 587845, 588867, 589896, 590909, 591933, 592937, 593958, 594980, 596002,
  597016, 598071, 599086, 600100, 601108, 602155, 603142, 604155, 605170, 606182, 607198, 608243, 609268, 610262, 611306, 612312,
  613334, 614374, 615393, 616438, 617464, 618492, 619511, 620525, 621559, 622560, 623600, 624624, 625656, 626659, 627670, 628688,
  629686, 630704, 631720, 632732, 633754, 634771, 635804, 636804, 637820, 638886, 639915, 640927, 641939, 642973, 643991, 645020,
  646005, 647025, 648052, 649084, 650082, 651087, 652114, 653129, 654170, 655160, 656180, 657175, 658197, 659197, 660196, 661227,
  662226, 663239, 664228, 665236, 666269, 667292, 668323, 669331, 670352, 671367, 672389, 673402, 674425, 675424, 676427, 677426,
  678426, 679461, 680470, 681498, 682513, 683511, 684518, 685553, 686547, 687583, 688588, 689632, 690646, 691663, 692668, 693707,
  694716, 695742, 696756, 697748, 698782, 699810, 700802, 701815, 702826, 703836, 704869, 705868, 706919, 707937, 708964, 709967,
  710976, 711975, 712974, 713971, 714998, 715981, 717019, 718038, 719035, 720039, 721070, 722087, 723104, 724117, 725124, 726127,
  727128, 728126, 729131, 730170, 731186, 732205, 733217, 734214, 735203, 736235, 737255, 738275, 739284, 740277, 741275, 742309,
  743287, 744299, 745299, 746316, 747323, 748329, 749316, 750331, 751333, 752342, 753327, 754335, 755375, 756375, 757391, 758371,
  759401, 760435, 761445, 762447, 763448, 764503, 765518, 766491, 767514, 768489, 769517, 770519, 771517, 772530, 773528, 774522,
  775549, 776559, 777578, 778539, 779563, 780581, 781575, 782592, 783618, 784612, 785647, 786640, 787643, 788622, 789635, 790634,
  791652, 792661, 793650, 794640, 795652, 796654, 797672, 798664, 799658, 800645, 801664, 802685, 803671, 804683, 805680, 806702,
  807738, 808716, 809705, 810773, 811762, 812763, 813783, 814786, 815780, 816777, 817804, 818756, 819768, 820783, 821758, 822738,
  823749, 824752, 825769, 826788, 827785, 828770, 829785, 830774, 831786, 832799, 833832, 834840, 835855, 836832, 837842, 838845,
  839845, 840867, 841864, 842861, 843828, 844809, 845800, 846798, 847799, 848777, 849802, 850804, 851788, 852777, 853752, 854735,
  855732, 856716, 857730, 858720, 859709, 860730, 861740, 862738, 863735, 864739, 865712, 866728, 867718, 868736, 869725, 870712,
  871735, 872717, 873728, 874707, 875703, 876692, 877667, 878665, 879662, 880642, 881639, 882625, 883619, 884622, 885626, 886658,
  887642, 888640, 889642, 890670, 891663, 892651, 893652, 894632, 895638, 896615, 897665, 898651, 899638, 900646, 901652, 902654,
  903648, 904679, 905678, 906669, 907634, 908609, 909582, 910568, 911572, 912579, 913538, 914551, 915556
]

/- ### Tier verification via width-1 SWAR segmented sieve -/

def checkSeg (arr : Array Nat) (base m perSeg segLen segIdx : Nat) : Bool :=
  let mask := primeMask (base + 1 + segLen * segIdx) segLen
  (List.range perSeg).all (fun r =>
    let j := perSeg * segIdx + r
    decide (arr[j + 1]! = arr[j]! + slicePop m mask (16 * m * r)))

def checkSegRange (arr : Array Nat) (base m perSeg segLen lo cnt : Nat) : Bool :=
  (List.range cnt).all (fun i => checkSeg arr base m perSeg segLen (lo + i))

private lemma checkSegRange_at {arr : Array Nat} {base m perSeg segLen lo cnt s : Nat}
    (h : checkSegRange arr base m perSeg segLen lo cnt = true) (h1 : lo ≤ s) (h2 : s < lo + cnt) :
    checkSeg arr base m perSeg segLen s = true := by
  unfold checkSegRange at h
  rw [List.all_eq_true] at h
  have hmem : s - lo ∈ List.range cnt := List.mem_range.mpr (by omega)
  have hres := h (s - lo) hmem
  rwa [show lo + (s - lo) = s by omega] at hres

private lemma checkSeg_at {arr : Array Nat} {base m perSeg segLen segIdx r : Nat}
    (h : checkSeg arr base m perSeg segLen segIdx = true) (hr : r < perSeg) :
    arr[perSeg * segIdx + r + 1]! =
      arr[perSeg * segIdx + r]! + slicePop m (primeMask (base + 1 + segLen * segIdx) segLen) (16 * m * r) := by
  unfold checkSeg at h
  dsimp only at h
  rw [List.all_eq_true] at h
  have hres := h r (List.mem_range.mpr hr)
  exact decide_eq_true_eq.mp hres

private theorem tier_correct {arr : Array Nat} {base m perSeg segLen numSegs : Nat}
    (hm : 16 * m < 65535) (hper : 0 < perSeg) (hseg : perSeg * (16 * m) = segLen)
    (hlo : 1 ≤ base) (hhi : base + 1 + segLen * numSegs ≤ 14137600)
    (h0 : arr[0]! = Nat.primeCounting base)
    (hall : ∀ s < numSegs, checkSeg arr base m perSeg segLen s = true) :
    ∀ j ≤ perSeg * numSegs, arr[j]! = Nat.primeCounting (base + 16 * m * j) := by
  intro j
  induction j with
  | zero => intro _; simpa using h0
  | succ j ih =>
    intro hj
    have hjlt : j < perSeg * numSegs := by omega
    let s := j / perSeg
    let r := j % perSeg
    have hs : s < numSegs := (Nat.div_lt_iff_lt_mul hper).mpr (by rw [Nat.mul_comm]; exact hjlt)
    have hr : r < perSeg := Nat.mod_lt j hper
    have hj_eq : perSeg * s + r = j := Nat.div_add_mod j perSeg
    have hstep := checkSeg_at (hall s hs) hr
    rw [hj_eq] at hstep
    rw [hstep, ih (by omega)]
    have hsub : 16 * m * r + 16 * m ≤ segLen := by
      have : 16 * m * (r + 1) ≤ 16 * m * perSeg := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_comm] at hseg
      rw [Nat.mul_succ] at this
      omega
    have hseg_hi : base + 1 + segLen * s + segLen ≤ 14137600 := by
      have : segLen * (s + 1) ≤ segLen * numSegs := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_succ] at this
      omega
    have hcor := slicePop_correct (lo := base + 1 + segLen * s) (len := segLen)
      (m := m) (off := 16 * m * r) hm (by omega) hseg_hi hsub
    have hidx : base + 1 + segLen * s + 16 * m * r = base + 16 * m * j + 1 := by
      have hmul : segLen * s = 16 * m * (perSeg * s) := by
        rw [← hseg]; ring
      have hmul2 : 16 * m * j = 16 * m * (perSeg * s) + 16 * m * r := by
        rw [← hj_eq, Nat.mul_add]
      omega
    have hidx2 : base + 16 * m * j + 1 + 16 * m = base + 16 * m * (j + 1) + 1 := by
      rw [Nat.mul_succ]; omega
    rw [hidx, hidx2] at hcor
    simpa only [Nat.primeCounting] using hcor.symm

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p1Check : PLift (checkSegRange P1 8192 4 128 8192 0 1 = true) := ⟨by decide +kernel⟩

theorem P1_correct : ∀ j ≤ 128, P1[j]! = Nat.primeCounting (8192 + 64 * j) := by
  have h0 : P1[0]! = Nat.primeCounting 8192 := by
    rw [← exactPiSmall_correct (by decide : 8192 ≤ 8192)]; decide +kernel
  exact tier_correct (m := 4) (perSeg := 128) (segLen := 8192) (numSegs := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) h0
    (fun s hs => checkSegRange_at p1Check.down (by omega) (by omega))

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p2Check : PLift (checkSegRange P2 16384 8 128 16384 0 3 = true) := ⟨by decide +kernel⟩

theorem P2_correct : ∀ j ≤ 384, P2[j]! = Nat.primeCounting (16384 + 128 * j) := by
  have h0 : P2[0]! = Nat.primeCounting 16384 := by
    have h1 := P1_correct 128 le_rfl
    have h2 : P2[0]! = P1[128]! := by decide +kernel
    simpa using h2.trans h1
  exact tier_correct (m := 8) (perSeg := 128) (segLen := 16384) (numSegs := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) h0
    (fun s hs => checkSegRange_at p2Check.down (by omega) (by omega))

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p3Check : PLift (checkSegRange P3 65536 32 32 16384 0 16 = true) := ⟨by decide +kernel⟩

theorem P3_correct : ∀ j ≤ 512, P3[j]! = Nat.primeCounting (65536 + 512 * j) := by
  have h0 : P3[0]! = Nat.primeCounting 65536 := by
    have h1 := P2_correct 384 le_rfl
    have h2 : P3[0]! = P2[384]! := by decide +kernel
    simpa using h2.trans h1
  exact tier_correct (m := 32) (perSeg := 32) (segLen := 16384) (numSegs := 16)
    (by decide) (by decide) (by decide) (by decide) (by decide) h0
    (fun s hs => checkSegRange_at p3Check.down (by omega) (by omega))

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p4Batch0 : PLift (checkSegRange P4 327680 256 4 16384 0 18 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p4Batch1 : PLift (checkSegRange P4 327680 256 4 16384 18 18 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p4Batch2 : PLift (checkSegRange P4 327680 256 4 16384 36 18 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p4Batch3 : PLift (checkSegRange P4 327680 256 4 16384 54 18 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p4Batch4 : PLift (checkSegRange P4 327680 256 4 16384 72 18 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p4Batch5 : PLift (checkSegRange P4 327680 256 4 16384 90 18 = true) := ⟨by decide +kernel⟩


theorem P4_correct : ∀ j ≤ 432, P4[j]! = Nat.primeCounting (327680 + 4096 * j) := by
  have h0 : P4[0]! = Nat.primeCounting 327680 := by
    have h1 := P3_correct 512 le_rfl
    have h2 : P4[0]! = P3[512]! := by decide +kernel
    simpa using h2.trans h1
  refine tier_correct (m := 256) (perSeg := 4) (segLen := 16384) (numSegs := 108)
    (by decide) (by decide) (by decide) (by decide) (by decide) h0 (fun s hs => ?_)
  have hcases : (0 ≤ s ∧ s < 18) ∨ (18 ≤ s ∧ s < 36) ∨ (36 ≤ s ∧ s < 54) ∨ (54 ≤ s ∧ s < 72) ∨ (72 ≤ s ∧ s < 90) ∨ (90 ≤ s ∧ s < 108) := by omega
  rcases hcases with h | h | h | h | h | h
  · exact checkSegRange_at p4Batch0.down (by omega) (by omega)
  · exact checkSegRange_at p4Batch1.down (by omega) (by omega)
  · exact checkSegRange_at p4Batch2.down (by omega) (by omega)
  · exact checkSegRange_at p4Batch3.down (by omega) (by omega)
  · exact checkSegRange_at p4Batch4.down (by omega) (by omega)
  · exact checkSegRange_at p4Batch5.down (by omega) (by omega)

def checkP5Batch (lo cnt : Nat) : Bool :=
  (List.range cnt).all (fun i =>
    let j := lo + i
    decide (P5[j + 1]! = P5[j]! + count16k (2097153 + 16384 * j)))

private lemma checkP5Batch_at {lo cnt j : Nat}
    (h : checkP5Batch lo cnt = true) (h1 : lo ≤ j) (h2 : j < lo + cnt) :
    P5[j + 1]! = P5[j]! + count16k (2097153 + 16384 * j) := by
  unfold checkP5Batch at h
  rw [List.all_eq_true] at h
  have hres := h (j - lo) (List.mem_range.mpr (by omega))
  dsimp only at hres
  rw [show lo + (j - lo) = j by omega] at hres
  exact decide_eq_true_eq.mp hres

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p5Batch0 : PLift (checkP5Batch 0 25 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p5Batch1 : PLift (checkP5Batch 25 25 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p5Batch2 : PLift (checkP5Batch 50 25 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p5Batch3 : PLift (checkP5Batch 75 25 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p5Batch4 : PLift (checkP5Batch 100 25 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p5Batch5 : PLift (checkP5Batch 125 25 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p5Batch6 : PLift (checkP5Batch 150 25 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p5Batch7 : PLift (checkP5Batch 175 25 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p5Batch8 : PLift (checkP5Batch 200 25 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p5Batch9 : PLift (checkP5Batch 225 25 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p5Batch10 : PLift (checkP5Batch 250 25 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p5Batch11 : PLift (checkP5Batch 275 25 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p5Batch12 : PLift (checkP5Batch 300 25 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p5Batch13 : PLift (checkP5Batch 325 25 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p5Batch14 : PLift (checkP5Batch 350 25 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p5Batch15 : PLift (checkP5Batch 375 25 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p5Batch16 : PLift (checkP5Batch 400 25 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p5Batch17 : PLift (checkP5Batch 425 25 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p5Batch18 : PLift (checkP5Batch 450 25 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p5Batch19 : PLift (checkP5Batch 475 25 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p5Batch20 : PLift (checkP5Batch 500 25 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p5Batch21 : PLift (checkP5Batch 525 25 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p5Batch22 : PLift (checkP5Batch 550 25 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p5Batch23 : PLift (checkP5Batch 575 25 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p5Batch24 : PLift (checkP5Batch 600 25 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p5Batch25 : PLift (checkP5Batch 625 25 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p5Batch26 : PLift (checkP5Batch 650 25 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p5Batch27 : PLift (checkP5Batch 675 25 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p5Batch28 : PLift (checkP5Batch 700 25 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def p5Batch29 : PLift (checkP5Batch 725 7 = true) := ⟨by decide +kernel⟩


private lemma P5_step : ∀ j < 732, P5[j + 1]! = P5[j]! + count16k (2097153 + 16384 * j) := by
  intro j hj
  have hcases : (0 ≤ j ∧ j < 25) ∨ (25 ≤ j ∧ j < 50) ∨ (50 ≤ j ∧ j < 75) ∨ (75 ≤ j ∧ j < 100) ∨ (100 ≤ j ∧ j < 125) ∨ (125 ≤ j ∧ j < 150) ∨ (150 ≤ j ∧ j < 175) ∨ (175 ≤ j ∧ j < 200) ∨ (200 ≤ j ∧ j < 225) ∨ (225 ≤ j ∧ j < 250) ∨ (250 ≤ j ∧ j < 275) ∨ (275 ≤ j ∧ j < 300) ∨ (300 ≤ j ∧ j < 325) ∨ (325 ≤ j ∧ j < 350) ∨ (350 ≤ j ∧ j < 375) ∨ (375 ≤ j ∧ j < 400) ∨ (400 ≤ j ∧ j < 425) ∨ (425 ≤ j ∧ j < 450) ∨ (450 ≤ j ∧ j < 475) ∨ (475 ≤ j ∧ j < 500) ∨ (500 ≤ j ∧ j < 525) ∨ (525 ≤ j ∧ j < 550) ∨ (550 ≤ j ∧ j < 575) ∨ (575 ≤ j ∧ j < 600) ∨ (600 ≤ j ∧ j < 625) ∨ (625 ≤ j ∧ j < 650) ∨ (650 ≤ j ∧ j < 675) ∨ (675 ≤ j ∧ j < 700) ∨ (700 ≤ j ∧ j < 725) ∨ (725 ≤ j ∧ j < 732) := by omega
  rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact checkP5Batch_at p5Batch0.down (by omega) (by omega)
  · exact checkP5Batch_at p5Batch1.down (by omega) (by omega)
  · exact checkP5Batch_at p5Batch2.down (by omega) (by omega)
  · exact checkP5Batch_at p5Batch3.down (by omega) (by omega)
  · exact checkP5Batch_at p5Batch4.down (by omega) (by omega)
  · exact checkP5Batch_at p5Batch5.down (by omega) (by omega)
  · exact checkP5Batch_at p5Batch6.down (by omega) (by omega)
  · exact checkP5Batch_at p5Batch7.down (by omega) (by omega)
  · exact checkP5Batch_at p5Batch8.down (by omega) (by omega)
  · exact checkP5Batch_at p5Batch9.down (by omega) (by omega)
  · exact checkP5Batch_at p5Batch10.down (by omega) (by omega)
  · exact checkP5Batch_at p5Batch11.down (by omega) (by omega)
  · exact checkP5Batch_at p5Batch12.down (by omega) (by omega)
  · exact checkP5Batch_at p5Batch13.down (by omega) (by omega)
  · exact checkP5Batch_at p5Batch14.down (by omega) (by omega)
  · exact checkP5Batch_at p5Batch15.down (by omega) (by omega)
  · exact checkP5Batch_at p5Batch16.down (by omega) (by omega)
  · exact checkP5Batch_at p5Batch17.down (by omega) (by omega)
  · exact checkP5Batch_at p5Batch18.down (by omega) (by omega)
  · exact checkP5Batch_at p5Batch19.down (by omega) (by omega)
  · exact checkP5Batch_at p5Batch20.down (by omega) (by omega)
  · exact checkP5Batch_at p5Batch21.down (by omega) (by omega)
  · exact checkP5Batch_at p5Batch22.down (by omega) (by omega)
  · exact checkP5Batch_at p5Batch23.down (by omega) (by omega)
  · exact checkP5Batch_at p5Batch24.down (by omega) (by omega)
  · exact checkP5Batch_at p5Batch25.down (by omega) (by omega)
  · exact checkP5Batch_at p5Batch26.down (by omega) (by omega)
  · exact checkP5Batch_at p5Batch27.down (by omega) (by omega)
  · exact checkP5Batch_at p5Batch28.down (by omega) (by omega)
  · exact checkP5Batch_at p5Batch29.down (by omega) (by omega)

theorem P5_correct : ∀ j ≤ 732, P5[j]! = Nat.primeCounting (2097152 + 16384 * j) := by
  intro j
  induction j with
  | zero =>
    intro _
    have h1 := P4_correct 432 le_rfl
    have h2 : P5[0]! = P4[432]! := by decide +kernel
    simpa using h2.trans h1
  | succ j ih =>
    intro hj
    rw [P5_step j (by omega), ih (by omega)]
    have hcor := count16k_correct (lo := 2097153 + 16384 * j) (by omega) (by omega)
    rw [show 2097153 + 16384 * j + 16384 = 2097152 + 16384 * (j + 1) + 1 by omega] at hcor
    have hlo : (2097153 + 16384 * j).primeCounting' = (2097152 + 16384 * j).primeCounting := by
      rw [Nat.primeCounting, show 2097153 + 16384 * j = 2097152 + 16384 * j + 1 by omega]
    rw [hlo] at hcor
    exact hcor.symm

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def pi10MCheck : PLift (P5[482]! + countBlock 360 9994241 = 664579) := ⟨by decide +kernel⟩

theorem pi_10M_eq : Nat.primeCounting 10000000 = 664579 := by
  have h1 := P5_correct 482 (by decide)
  have h2 := countBlock_correct (m := 360) (lo := 9994241) (by decide) (by decide) (by decide)
  have h3 := pi10MCheck.down
  have hidx1 : 2097152 + 16384 * 482 = 9994240 := by decide
  rw [hidx1] at h1
  have h4 : Nat.primeCounting' 10000001 = Nat.primeCounting' 9994241 + countBlock 360 9994241 := h2
  change Nat.primeCounting' 10000001 = 664579
  rw [h4]
  change P5[482]! = Nat.primeCounting' 9994241 at h1
  omega

/- ### Lookup functions `piLoTbl` and `piHiTbl` on `[0, 14090240]` -/

def piLoTbl (n : Nat) : Nat :=
  if n ≤ 8192 then exactPiSmall n
  else if n ≤ 16384 then P1[(n - 8192) / 64]!
  else if n ≤ 65536 then P2[(n - 16384) / 128]!
  else if n ≤ 327680 then P3[(n - 65536) / 512]!
  else if n ≤ 2097152 then P4[(n - 327680) / 4096]!
  else P5[(n - 2097152) / 16384]!

def piHiTbl (n : Nat) : Nat :=
  if n ≤ 8192 then exactPiSmall n
  else if n ≤ 16384 then P1[(n - 8192 + 63) / 64]!
  else if n ≤ 65536 then P2[(n - 16384 + 127) / 128]!
  else if n ≤ 327680 then P3[(n - 65536 + 511) / 512]!
  else if n ≤ 2097152 then P4[(n - 327680 + 4095) / 4096]!
  else P5[(n - 2097152 + 16383) / 16384]!

theorem piLoTbl_le {n : Nat} (hn : n ≤ 14090240) : piLoTbl n ≤ n.primeCounting := by
  unfold piLoTbl
  split_ifs with h1 h2 h3 h4 h5
  · rw [exactPiSmall_correct h1]
  · rw [P1_correct ((n - 8192) / 64) (by omega)]
    exact Nat.monotone_primeCounting (by omega)
  · rw [P2_correct ((n - 16384) / 128) (by omega)]
    exact Nat.monotone_primeCounting (by omega)
  · rw [P3_correct ((n - 65536) / 512) (by omega)]
    exact Nat.monotone_primeCounting (by omega)
  · rw [P4_correct ((n - 327680) / 4096) (by omega)]
    exact Nat.monotone_primeCounting (by omega)
  · rw [P5_correct ((n - 2097152) / 16384) (by omega)]
    exact Nat.monotone_primeCounting (by omega)

theorem le_piHiTbl {n : Nat} (hn : n ≤ 14090240) : n.primeCounting ≤ piHiTbl n := by
  unfold piHiTbl
  split_ifs with h1 h2 h3 h4 h5
  · rw [exactPiSmall_correct h1]
  · rw [P1_correct ((n - 8192 + 63) / 64) (by omega)]
    exact Nat.monotone_primeCounting (by omega)
  · rw [P2_correct ((n - 16384 + 127) / 128) (by omega)]
    exact Nat.monotone_primeCounting (by omega)
  · rw [P3_correct ((n - 65536 + 511) / 512) (by omega)]
    exact Nat.monotone_primeCounting (by omega)
  · rw [P4_correct ((n - 327680 + 4095) / 4096) (by omega)]
    exact Nat.monotone_primeCounting (by omega)
  · rw [P5_correct ((n - 2097152 + 16383) / 16384) (by omega)]
    exact Nat.monotone_primeCounting (by omega)


end ColtonTables

namespace KurkovCert
open KurkovGame
open scoped Nat.Prime
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem bits_ok : mask = ColtonSieve.primeMask 2 13199 <<< 2 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def block_ok : PLift (allBelow blockCheck 412 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem prime_ok {x : Nat} (hx : x ≤ 13200) : primeR x = decide x.Prime := by
  by_cases h : x < 2
  · interval_cases x <;> decide +kernel
  · apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,primeR,bits_ok,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
    have hb := ColtonSieve.primeMask_bit (lo:=2) (len:=13199) (i:=x-2) (by decide) (by decide) (by omega)
    rw [hb,show 2+(x-2)=x by omega]
    simp [show 2 ≤ x by omega]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem tail_correct (s m : Nat) (hm : s+m ≤ 13200) :
    π (s+m) = π s + (tail s m).1 ∧ cost (s+m) = cost s + (tail s m).2 := by
  induction m with
  | zero => simp [tail]
  | succ m ih =>
    obtain ⟨h₁,h₂⟩ := ih (by omega)
    simp only [Nat.add_succ,pi_step,cost,tail,prime_ok (x:=s+m+1) (by omega),h₁,h₂]
    by_cases hp : (s+m+1).Prime <;> simp [hp] <;> omega

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem bases_ok (j : Nat) (hj : j ≤ 412) :
    π (j*32) = piBase (j) ∧ cost (j*32) = costBase (j) := by
  induction j with
  | zero => decide +kernel
  | succ j ih =>
    obtain ⟨h₁,h₂⟩ := ih (by omega)
    have ht := tail_correct (j*32) 32 (by omega)
    have hb := below_of_true blockCheck (i:=j) block_ok.down (by omega)
    change blockCheck j = true at hb
    simp only [blockCheck,Bool.and_eq_true,beq_iff_eq] at hb
    rw [Nat.succ_mul]
    omega

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem rates_ok (x : Nat) (hx : x ≤ 13200) : π x = piR x ∧ cost x = costR x := by
  have hd : x/32*32 + x%32 = x := by omega
  have ha := bases_ok (x/32) (by omega)
  have ht := tail_correct (x/32*32) (x%32) (by omega)
  rw [hd] at ht
  unfold piR costR
  omega

private def nthCheck (i : Nat) : Bool :=
  let p := nthR i
  p ≤ 13200 && primeR p && piR p == i+1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def nth_checked : PLift (allBelow nthCheck 1564 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem nth_ok {i : Nat} (hi : i < 1564) : Nat.nth Nat.Prime i = nthR i := by
  have hc := below_of_true nthCheck nth_checked.down hi
  change nthCheck i = true at hc
  simp only [nthCheck,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hc
  obtain ⟨⟨hbound,hp⟩,hcount⟩ := hc
  rw [prime_ok hbound, decide_eq_true_eq] at hp
  have hpi := (rates_ok _ hbound).1.trans hcount
  simpa only [hpi,Nat.add_sub_cancel] using nth_pi hp

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem certified_facts : ArithmeticFacts := ⟨prime_ok,rates_ok,nth_ok⟩

end KurkovCert

namespace KurkovSmall
open Kurkov KurkovGame KurkovCert OMA.S_oeis_a073818

structure Row where
  low : Nat
  vals : Array Nat
  err : Nat

def Row.entry (v : Row) (B w q : Nat) : Nat :=
  let i := q-v.low-1
  if v.low < q && i < v.vals.size then v.vals[i]!
  else let x := q*w
       if x+v.err ≤ B then x else if B+v.err ≤ x then B else 0

def nextEntry (B t : Nat) (v : Row) (desc : Bool) (q : Nat) :=
  let k := q + q/t
  let r := q%t
  let l := v.entry B t k
  let h := v.entry B t (k+1)
  if desc then max l (h-(t-r)) else min (l+r) h

def nextRow (B t : Nat) (v : Row) (desc : Bool) : Row :=
  let e := v.err + (if desc then t-1 else 0)
  let w := t+1
  let lo := (B-e)/w
  let hi := (B+e+t)/w
  ⟨lo,Array.ofFn (n:=hi-lo-1) (fun i => nextEntry B t v desc (lo+i.val+1)),e⟩

def rows (B : Nat) : Nat → Row
  | 0 => ⟨0,#[],0⟩
  | j+1 => nextRow B (j+1) (rows B j) (primeR (j+1))

theorem rows_sound (facts : ArithmeticFacts) (B j : Nat) (hj : j ≤ 13200) :
    (rows B j).err = cost j ∧ ∀ q, 0 < q → (rows B j).entry B (j+1) q ≤ C B (j+1) q := by
  induction j with
  | zero =>
    constructor
    · rfl
    · intro q _
      simp [rows,Row.entry,cut_one]
      split <;> (try split) <;> omega
  | succ j ih =>
    have ⟨herr,hprev⟩ := ih (by omega)
    let t := j+1
    have ht : 0 < t := by simp [t]
    have hprime : primeR t = decide t.Prime := facts.primes_ok hj
    have enext : (rows B (j+1)).err = cost (j+1) := by
      change (rows B j).err + (if primeR t then t-1 else 0) = _
      rw [herr,hprime]
      simp [t,cost]
    refine ⟨enext,?_⟩
    intro q hq
    let v := rows B (j+1)
    change v.entry B (t+1) q ≤ C B (t+1) q
    simp only [Row.entry]
    split
    · rename_i hr
      simp only [Bool.and_eq_true,decide_eq_true_eq] at hr
      obtain ⟨hlo,hsize⟩ := hr
      rw [getElem!_pos v.vals (q-v.low-1) hsize]
      simp only [v,rows,nextRow,Array.getElem_ofFn]
      let i := q-v.low-1
      have eqi : v.low+i+1=q := by dsimp [i]; omega
      change nextEntry B t (rows B j) (primeR t) (v.low+i+1) ≤ _
      rw [eqi]
      let k := q+q/t
      let r := q%t
      have hr : r < t := Nat.mod_lt q ht
      have he : q*(t+1)=k*t+r := by
        dsimp [k,r]
        rw [Nat.mul_succ,Nat.add_mul,Nat.add_assoc,Nat.div_add_mod']
      have hk : 0 < k := hq.trans_le (Nat.le_add_right q (q/t))
      have h0 := hprev k hk
      have h1 := hprev (k+1) (Nat.succ_pos _)
      rw [cut_transition B t q k r ht hk hr.le he]
      unfold nextEntry
      rw [hprime]
      change (if decide t.Prime then max ((rows B j).entry B t k) ((rows B j).entry B t (k+1)-(t-r))
        else min ((rows B j).entry B t k+r) ((rows B j).entry B t (k+1))) ≤ _
      change (rows B j).entry B t k ≤ C B t k at h0
      change (rows B j).entry B t (k+1) ≤ C B t (k+1) at h1
      by_cases hp : t.Prime <;> simp only [hp,decide_true,decide_false,ite_true,ite_false,
          Bool.false_eq_true] <;> omega
    · have herr' : v.err = cost t := enext
      split
      · rename_i h
        apply budget (system B) t q _ hq le_rfl (Or.inl (by omega))
      · split
        · rename_i h
          apply budget (system B) t q B hq (by omega) (Or.inr ⟨le_rfl,by omega⟩)
        · omega

def score (n : Nat) := (Finset.Icc 1 n).sup (fun i => nthR (i-1)*(n+1-i))

theorem score_eq (facts : ArithmeticFacts) {n : Nat} (hn : n ≤ 1563) : a n = score n := by
  unfold a score
  apply Finset.sup_congr rfl
  intro i hi
  have h := (Finset.mem_Icc.mp hi).2
  rw [facts.nths (i:=i-1) (by omega)]

def pass (n : Nat) : Bool :=
  let A := score n
  let p := nthR (n-2)
  2*p ≤ (rows A (p-1)).entry A p 2 &&
    p ≤ (rows (A-1) (p-1)).entry (A-1) p 1

theorem pass_eq (facts : ArithmeticFacts) {n : Nat} (hlo : 2 ≤ n) (hhi : n ≤ 13) (ok : pass n = true) :
    a n = c (n-1) := by
  let p := nthR (n-2)
  have hep : endpoint n = p := facts.nths (by omega)
  have hp : p.Prime := hep ▸ Nat.prime_nth_prime (n-2)
  have hpn : ∀ i : Fin 13, nthR i.val ≤ 13200 := by decide +kernel
  have hb := hpn ⟨n-2,by omega⟩
  change p ≤ 13200 at hb
  have hp' : p-1+1=p := Nat.sub_add_cancel hp.pos
  simp only [pass,Bool.and_eq_true,decide_eq_true_eq] at ok
  have h0 := (rows_sound facts (score n) (p-1) (by omega)).2 2 (by decide)
  have h1 := (rows_sound facts (score n-1) (p-1) (by omega)).2 1 (by decide)
  rw [hp'] at h0 h1
  apply peak_eq hlo
  · rw [hep,score_eq facts (by omega)]
    exact ok.1.trans h0
  · rw [hep,score_eq facts (by omega)]
    exact ok.2.trans h1

private def directPass (i : Nat) := i+2 == 5 || pass (i+2)

private def direct_checks : PLift (allBelow directPass 12 = true) := ⟨by decide +kernel⟩

theorem tiny_eq (facts : ArithmeticFacts) {n : Nat} (hl : 2 ≤ n) (hh : n ≤ 13) (hne : n≠5) :
    a n = c (n-1) := by
  apply pass_eq facts hl hh
  have h := below_of_true directPass (i:=n-2) direct_checks.down (by omega)
  simpa [directPass,show n-2+2=n by omega,hne] using h

end KurkovSmall

namespace KurkovGame

/-- A bound for the sum of the two available margins in the rank inequality. -/
def Good {B : ℕ} (C : ℕ → ℕ → ℕ) (t q e : ℕ) :=
  ∀ a ≤ B, a ≤ q*(t+1) → e ≤ (B-a)+(q*(t+1)-a) → a ≤ C (t+1) q

theorem transfer {B t q k r e e₀ e₁ : ℕ} {C : ℕ → ℕ → ℕ} (sys : Cuts B C)
    (ht : 0<t) (hk : 0<k) (hr : r<t) (hx : q*(t+1)=k*t+r)
    (h₀ : @Good B C (t-1) k e₀) (h₁ : @Good B C (t-1) (k+1) e₁)
    (hp : t.Prime → (r=0 → e₀≤e) ∧ (0<r → t-1≤e ∧ e₀+r≤e ∧ e₁+(t-r)≤e))
    (hc : ¬t.Prime → e₀≤e+r ∧ e₁≤e+(t-r)) : @Good B C t q e := by
  have ha0 : t-1+1 = t := by omega
  simp only [Good,ha0] at h₀ h₁
  intro a ha hax he
  rw [sys.step t q k r ht hk hr.le hx]
  have hu : (k+1)*t = k*t+t := Nat.succ_mul _ _
  by_cases prime : t.Prime
  · rw [if_pos prime]
    have h := hp prime
    by_cases rz : r = 0
    · apply le_max_of_le_left
      exact h₀ a ha (by omega) (by have := h.1 rz; omega)
    · obtain ⟨hw,hl,hh⟩ := h.2 (by omega)
      by_cases left : a ≤ k*t
      · exact le_max_of_le_left (h₀ a ha left (by omega))
      · apply le_max_of_le_right
        have hy := h₁ (a+(t-r)) (by omega) (by omega) (by omega)
        omega
  · rw [if_neg prime]
    obtain ⟨hl,hh⟩ := hc prime
    apply le_min
    · by_cases h : a ≤ r
      · omega
      · have hy := h₀ (a-r) (by omega) (by omega) (by omega)
        omega
    · exact h₁ a ha (by omega) (by omega)

theorem good_cost {B : ℕ} {C : ℕ → ℕ → ℕ} (sys : Cuts B C) (t q : ℕ) (hq : 0<q) :
    @Good B C t q (cost t) := by
  induction t generalizing q with
  | zero =>
    intro a ha hx _
    rw [sys.base]
    exact le_min ha (by simpa using hx)
  | succ u ih =>
    let t := u+1
    let x := q*(t+1)
    let k := x/t
    let r := x%t
    have hx : t ≤ x := (Nat.le_succ t).trans (by simpa [x] using Nat.mul_le_mul_right (t+1) hq)
    have hk : 0<k := Nat.div_pos hx (by simp [t])
    have hr : r<t := Nat.mod_lt _ (by simp [t])
    have he : q*(t+1) = k*t+r := by simpa [x,k,r,Nat.mul_comm] using (Nat.div_add_mod x t).symm
    apply transfer sys (by simp [t]) hk hr he (ih k hk) (ih (k+1) (by omega))
    · intro hp
      change (u+1).Prime at hp
      simp only [cost, if_pos hp]
      dsimp [t] at hr ⊢
      omega
    · intro hp
      change ¬(u+1).Prime at hp
      simp only [cost, if_neg hp]
      omega

def window (s L : ℕ) : ℕ → ℕ
  | 0 => cost s
  | j+1 =>
    let t := s+j+1
    if t.Prime then max (t-1) (window s L j+(t-L)) else window s L j-L

theorem good_window {B : ℕ} {C : ℕ → ℕ → ℕ} (sys : Cuts B C)
    (s L j q : ℕ) (hq : 0<q) (hlo : L≤q) (hhi : q+j+L ≤ s) :
    @Good B C (s+j) q (window s L j) := by
  induction j generalizing q with
  | zero => simpa only [Nat.add_zero,window] using good_cost sys s q hq
  | succ j ih =>
    let t := s+j+1
    have ht : 0<t := by simp [t]
    have hr : q<t := by dsimp [t]; omega
    have hsub : t-1 = s+j := by simp [t]
    have h₀ := ih q hq hlo (by omega)
    have h₁ := ih (q+1) (by omega) (by omega) (by omega)
    rw [←hsub] at h₀ h₁
    apply transfer sys ht hq hr (Nat.mul_succ q t) h₀ h₁
    · intro hp
      simp only [window,show (s+j+1).Prime from hp,ite_true]
      dsimp [t] at *
      omega
    · intro hn
      simp only [window,show ¬(s+j+1).Prime from hn,ite_false]
      dsimp [t] at *
      omega

end KurkovGame

namespace RankSearch
open OMA.S_oeis_a073818
open scoped Nat.Prime
open KurkovGame

private theorem bank_down (u q Q : ℕ) : bank u q Q ≤ bank (u+1) q Q :=
  Nat.mul_le_mul_left _ (by omega)

private theorem bank_up (u q Q : ℕ) :
    bank u (q+1) Q ≤ bank (u+1) q Q + (u+1-q) := by
  calc
    _ ≤ ((q-Q)+1)*(u+1-q) := by
      unfold bank
      exact Nat.mul_le_mul (by omega) (by omega)
    _ ≤ _ := by
      rw [Nat.succ_mul]
      exact Nat.add_le_add_right (bank_down u q Q) _

private theorem bank_prime_up (u q Q : ℕ) :
    bank u (q+1) (Q+1) ≤ bank (u+1) q Q := by
  unfold bank
  rw [Nat.add_sub_add_right]
  exact Nat.mul_le_mul_left _ (by omega)

private theorem bank_prime_down {u q Q b : ℕ} (h : 2*q ≤ u+1)
    (hb : bank (u+1) q Q ≤ b) (hr : q ≤ b) : bank u q (Q+1) ≤ b-q := by
  by_cases hh : q ≤ Q+1
  · simp [bank,Nat.sub_eq_zero_of_le hh]
  · have he : q-Q = (q-(Q+1))+1 := by omega
    have hc : bank u q (Q+1) + q ≤ bank (u+1) q Q := by
      unfold bank
      rw [he,Nat.succ_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (by omega)
    omega

private theorem canonical_of_short {t q Q b : ℕ} (h : 2*q ≤ t)
    (hb : bank t q Q ≤ b) (hr : b < q) : q ≤ Q := by
  by_contra! hq
  have he : 1 ≤ q-Q := by omega
  have hx : t+1-q ≤ bank t q Q := by
    simpa [bank] using Nat.mul_le_mul_right (t+1-q) he
  omega


theorem flex_meet {B S : ℕ} {Q : ℕ → ℕ} {C : ℕ → ℕ → ℕ}
    (sys : Cuts B C)
    (shift : ∀ u<S, Q u = Q (u+1) + if (u+1).Prime then 1 else 0)
    (cap : ∀ t≤S, t.Prime → (Q t+1)*t ≤ B)
    (exits : ∀ t q a b, 0<t → t≤S → t<2*q → 2*q≤t+3 → a+b=q*(t+1) →
        a≤B → bank t q (Q t)≤b → a ≤ C (t+1) q)
    (t q a b : ℕ) (hS : t≤S) (hq : 0<q) (hwidth : 2*q≤t+3)
    (hab : a+b=q*(t+1)) (ha : a≤B) (hb : bank t q (Q t)≤b) : a ≤ C (t+1) q := by
  induction t generalizing q a b with
  | zero =>
    apply budget sys 0 q a hq (by omega) (Or.inl ?_)
    simpa [cost] using ha
  | succ u ih =>
    by_cases wide : u+1 < 2*q
    · exact exits (u+1) q a b (by omega) hS wide hwidth hab ha hb
    have hn : 2*q ≤ u+1 := by omega
    have hsolve (v x y : ℕ) (hvp : 0 < v) (hw : 2*v ≤ u+3)
        (hsum : x+y = v*(u+1)) (hx : x ≤ B) (hy : bank u v (Q u) ≤ y) :
        x ≤ C (u+1) v :=
      ih v x y (by omega) hvp hw hsum hx hy
    have hl : q*(u+1+1) = q*(u+1)+q := Nat.mul_succ _ _
    have hu : (q+1)*(u+1) = q*(u+1)+(u+1) := Nat.succ_mul _ _
    rw [sys.step (u+1) q q q (by omega) hq (by omega) hl]
    have shift := shift u (by omega)
    by_cases hp : (u+1).Prime
    · rw [if_pos hp]
      simp only [if_pos hp] at shift
      by_cases hbq : q ≤ b
      · apply le_max_of_le_left
        apply hsolve q a (b-q) hq (by omega) (by omega) ha
        rw [shift]
        exact bank_prime_down hn hb hbq
      · apply le_max_of_le_right
        have hc := canonical_of_short hn hb (by omega : b < q)
        have hquota := cap (u+1) hS hp
        have hsize : (q+1)*(u+1) ≤ (Q (u+1)+1)*(u+1) :=
          Nat.mul_le_mul_right _ (by omega)
        have hright : a+(u+1-q) ≤ C (u+1) (q+1) := by
          apply hsolve (q+1) (a+(u+1-q)) b (by omega) (by omega) (by omega) (by omega)
          rw [shift]
          exact (bank_prime_up u q _).trans hb
        omega
    · rw [if_neg hp]
      simp only [if_neg hp, Nat.add_zero] at shift
      apply le_min
      · by_cases hx : a ≤ q
        · omega
        · have hleft : a-q ≤ C (u+1) q := by
            apply hsolve q (a-q) b hq (by omega) (by omega) (by omega)
            rw [shift]
            exact (bank_down u q _).trans hb
          omega
      · apply hsolve (q+1) a (b+(u+1-q)) (by omega) (by omega) (by omega) ha
        rw [shift]
        exact (bank_up u q _).trans (Nat.add_le_add_right hb _)


/-- A single bound on the wide exits suffices for both threshold cuts. -/
def Wide (n : ℕ) := ∀ (d t q a b : ℕ), d≤1 → 0<t → t ≤ stop n → t<2*q → 2*q≤t+3 →
    a+b=q*(t+1) → a≤OMA.S_oeis_a073818.a n-d → bank t q (n-d-π t)≤b →
    ∀ C, Cuts (OMA.S_oeis_a073818.a n-d) C → a≤C (t+1) q

theorem finite_prefixes {n d : ℕ} (good : Wide n) (hn : 2≤n) (hd : d≤1)
    {C : ℕ → ℕ → ℕ} (sys : Cuts (a n-d) C) :
    (2-d)*(stop n+1) ≤ C (stop n+1) (2-d) := by
  have countle {t : ℕ} (h : t ≤ stop n) : π t ≤ n-2 :=
    (Nat.monotone_primeCounting h).trans_eq (pi_stop n)
  let Q := fun t => n-d-π t
  have shift (u : ℕ) (hu : u<stop n) : Q u = Q (u+1) + if (u+1).Prime then 1 else 0 := by
    have hc := countle (t:=u+1) (by omega)
    have hs := pi_step u
    unfold Q
    by_cases hp : (u+1).Prime <;> simp only [hp,ite_true,ite_false] at hs ⊢ <;> omega
  have cap (t : ℕ) (hs : t ≤ stop n) (hp : t.Prime) : (Q t+1)*t ≤ a n-d := by
    have hc := countle hs
    have hj : (Q t+1)+d = n+1-π t := by unfold Q; omega
    have hfull := prime_product_le hp (by omega : π t ≤ n)
    have hval : t*(n+1-π t) = (Q t+1)*t + d*t := by rw [←hj]; ring
    have ht : d ≤ d*t := by simpa using Nat.mul_le_mul_left d hp.pos
    omega
  let p := Nat.nth Nat.Prime (n-2)
  have hprime : p.Prime := Nat.prime_nth_prime _
  have hp : stop n+1 = p := Nat.sub_add_cancel hprime.pos
  have hc : π p = n-1 := by rw [pi_nth]; omega
  have hf := prime_product_le hprime (by omega : π p ≤ n)
  rw [show n+1-π p=2 by omega] at hf
  have hB : (2-d)*(stop n+1) ≤ a n-d := by
    rcases (show d=0 ∨ d=1 by omega) with h | h <;> rw [h,hp] <;> simp <;> have := hprime.pos <;> omega
  have hwidth : 2*(2-d) ≤ stop n+3 := by have := hprime.two_le; omega
  apply flex_meet sys shift cap (fun t q x b h1 h2 h3 h4 he ha hb =>
    good d t q x b hd h1 h2 h3 h4 he ha hb C sys) (stop n) (2-d) _ 0 le_rfl
    (by omega) hwidth (by omega) hB
  simp [Q,bank,pi_stop]
  omega

end RankSearch

namespace KurkovRanges
open KurkovGame KurkovCert RankSearch
open OMA.S_oeis_a073818
open scoped Nat.Prime

def qAt (k : ℕ) := min (k/2/2+1+k%2) ((k/2+3)/2)
theorem qAt_mono {i j : ℕ} (h : i ≤ j) : qAt i ≤ qAt j := by
  unfold qAt
  omega

structure Band where
  hi : Nat
  start : Nat
  gap : Nat
  sw : Nat
  prime : Nat

def finiteWindow (s L : ℕ) : ℕ → ℕ
  | 0 => costR s
  | j+1 =>
    let t := s+j+1
    if primeR t then max (t-1) (finiteWindow s L j+(t-L)) else finiteWindow s L j-L

theorem window_eq (facts : ArithmeticFacts) (s L j : ℕ) (h : s+j ≤ 13200) : window s L j = finiteWindow s L j := by
  induction j with
  | zero => exact (facts.rates _ (by omega)).2
  | succ j ih =>
    simp only [finiteWindow,window,facts.primes_ok (x:=s+j+1) (by omega),decide_eq_true_eq,ih (by omega)]

def extent (lo : ℕ) (v : Band) : ℕ :=
  if v.gap=0 then costR (v.hi/2) else finiteWindow v.start v.gap (lo/2-v.start)

def sane (lo : ℕ) (v : Band) : Bool :=
  let l := lo/2
  let h := v.hi/2
  let u := qAt lo
  let z := qAt v.hi
  let D := l+1-z
  let E := extent lo v
  let count := piR l
  let m := v.sw
  let p := v.prime
  (lo ≤ v.hi && h ≤ 13200) &&
  (v.gap=0 || (l=h && v.start ≤ l && v.gap ≤ u && z+(l-v.start)+v.gap ≤ v.start)) &&
  (m ≤ max 121 (count+2) || E ≤ (u-(m-1-count))*D) &&
  (1564 ≤ m || (p ≤ 13200 && primeR p && piR p ≤ m && 2*D ≤ p &&
    z*(h+1)+E+1 ≤ p*(m+1-piR p)+2*((u-(m-count))*D)))

theorem row_good (facts : ArithmeticFacts) {lo k : ℕ} {v : Band} (ok : sane lo v = true)
    (hk : lo ≤ k) (hk' : k ≤ v.hi) {n d a b : ℕ} (hn : 121 ≤ n) (hn' : n ≤ 1563) (hd : d ≤ 1)
    (ht : 0 < k/2) (hp : k/2 ≤ stop n)
    (hab : a+b=qAt k*(k/2+1)) (ha : a ≤ OMA.S_oeis_a073818.a n-d)
    (hb : bank (k/2) (qAt k) (n-d-π (k/2)) ≤ b)
    {C : ℕ → ℕ → ℕ} (sys : Cuts (OMA.S_oeis_a073818.a n-d) C) :
    a ≤ C (k/2+1) (qAt k) := by
  let t := k/2
  let q := qAt k
  let l := lo/2
  let h := v.hi/2
  let u := qAt lo
  let z := qAt v.hi
  let D := l+1-z
  let E := extent lo v
  let m := v.sw
  let p := v.prime
  let count := piR l
  let B := OMA.S_oeis_a073818.a n-d
  have htl : l ≤ t := by dsimp [l,t]; omega
  have hth : t ≤ h := by dsimp [t,h]; omega
  have hqu : u ≤ q := qAt_mono hk
  have hqz : q ≤ z := qAt_mono hk'
  have hq : 0 < q := by dsimp [q,qAt]; omega
  change a+b=q*(t+1) at hab
  change a ≤ B at ha
  change bank t q (n-d-π t) ≤ b at hb
  simp only [sane,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨_,hmax⟩,hw⟩,hsmall⟩,hbig⟩ := ok
  change h ≤ 13200 at hmax
  change v.gap=0 ∨ ((l=h ∧ v.start ≤ l) ∧ v.gap ≤ u) ∧ z+(l-v.start)+v.gap ≤ v.start at hw
  change m ≤ max 121 (count+2) ∨ E ≤ (u-(m-1-count))*D at hsmall
  change 1564 ≤ m ∨ (((p ≤ 13200 ∧ primeR p=true) ∧ piR p ≤ m) ∧ 2*D ≤ p) ∧
    z*(h+1)+E+1 ≤ p*(m+1-piR p)+2*((u-(m-count))*D) at hbig
  have hgood : @Good B C t q E := by
    rcases hw with hs | ⟨⟨⟨hh,hs⟩,hg⟩,hz⟩
    · intro a ha hx he
      have hh : cost t ≤ E := by
        have hmono : Monotone cost := monotone_nat_of_le_succ (fun i => by simp [cost])
        calc
          cost t ≤ cost h := hmono hth
          _ = E := by simpa [E,extent,hs,h] using (facts.rates h hmax).2
      exact good_cost sys t q hq a ha hx (hh.trans he)
    · have hgap : v.gap ≠ 0 ∨ v.gap=0 := (em (v.gap=0)).symm
      rcases hgap with hg' | hg'
      · have ht' : v.start+(l-v.start)=t := by omega
        have gg := good_window sys v.start v.gap (l-v.start) q hq (by omega) (by omega)
        rw [window_eq facts _ _ _ (by omega),ht'] at gg
        simpa only [E,extent,if_neg hg',l] using gg
      · intro a ha hx he
        have hte : E=cost t := by
          have hr := (facts.rates h hmax).2
          have hth' : h=t := by omega
          simpa [E,extent,hg',hth',h] using hr.symm
        exact good_cost sys t q hq a ha hx (hte ▸ he)
  have hpi : count ≤ π t := by
    have hh := (facts.rates l (by omega)).1
    change piR l ≤ π t
    rw [←hh]
    exact Nat.monotone_primeCounting htl
  have hpc : π t ≤ n-2 := (Nat.monotone_primeCounting hp).trans_eq (pi_stop n)
  have hD : D ≤ t+1-q := by dsimp [D]; omega
  have hbank : (u-(n-count))*D ≤ b := by
    apply le_trans _ hb
    exact Nat.mul_le_mul (by omega) hD
  have hx : q*(t+1) ≤ z*(h+1) := Nat.mul_le_mul hqz (by omega)
  apply hgood a ha (by omega)
  by_cases small : n < m
  · have hneed : E ≤ (u-(m-1-count))*D := hsmall.resolve_left (by omega)
    have hl := Nat.mul_le_mul_right D (show u-(m-1-count) ≤ u-(n-count) by omega)
    omega
  · obtain ⟨⟨⟨⟨hpl,hprime⟩,hpm⟩,hr⟩,hbase⟩ := hbig.resolve_left (by omega)
    rw [facts.primes_ok hpl,decide_eq_true_eq] at hprime
    have hpa := (facts.rates p hpl).1
    have hpA := prime_product_le hprime (by omega : π p ≤ n)
    rw [hpa] at hpA
    have dif := Nat.mul_le_mul_right D
      (show u-(m-count) ≤ (u-(n-count))+(n-m) by omega)
    rw [Nat.add_mul] at dif
    have hg := Nat.mul_le_mul_right (n-m) hr
    have hprod : p*(n+1-piR p)=p*(m+1-piR p)+p*(n-m) := by
      rw [←Nat.mul_add]
      congr 1
      omega
    have hadj : (2*D)*(n-m) = 2*((n-m)*D) := by ring
    dsimp [B] at ha ⊢
    omega

end KurkovRanges

namespace KurkovRanges
open KurkovCert KurkovGame RankSearch Kurkov OMA.S_oeis_a073818

/-- Each row covers a consecutive interval of wide exits. All row bounds, prime
witnesses and arithmetic margins are checked by the kernel. -/
private def ends : Nat := 0x19a36675c019668eb37d33ba00f39b66d04cd298d930165cfcb3895a52a7e535ca38940b274a4cf496b92712416468c89e90d720e240247d18f3d1dae3a8c7378e3d1c1237546d08d6f1a76341c6698ca118da30ec6038bd517422db45a98b39160e2b4c55d8aa114da295451d8a21140e27b44e989b9133e261c4b689531272248448388fb11da234c46388bb115e228444a888710f621b44308853108e20e4416881f1026203440287f90fda1f843e987c70f821ee43d687a70f3e1e643c9878d0f0e1e043bd87750ee21db43b387650ec21d6c3ac87570ea61d443a687470e8a1d0439e87390e6e1ccc398872f0e5a1cac39387250e461c8438f871d0e361c6438b87150e1e1c2c38387050e021bfc37d86f90dea1bcc37886ef0dda1bac37486e70dca1b8436d86d90dae1b4c36886cd0d8e1b1436086bd0d721adc35a86b30d621ab435586a90d4e1a8c34f869d0d321a4c348868d0d121a1433f867d0cf219dc33a86730cde19b433586690cca197c32e86590cae195432986510c9a191c32286410c7a18e431986310c5a18ac31486270c4a188c310861f0c3a186c30c86170c2a184c308860f0c1a182c30486070c0a180c30085ff0bfa17ec2fc85f70bea17cc2f885ef0bda17ac2f485e70bca178c2f085df0bba176c2ec85d70baa174c2e885cf0b9a172c2e485c70b8a170c2e085bf0b7a16ec2dc85b70b6a16cc2d885af0b5a16ac2d485a70b4a168c2d0859f0b3a166c2cc85970b2a164c2c8858f0b1a162c2c485870b0a160c2c0857f0afa15ec2bc85770aea15cc2b8856f0ada15ac2b485670aca158c2b0855f0aba156c2ac85570aaa154c2a8854f0a9a152c2a485470a8a150c2a0853f0a7a14ec29c85370a6a14cc298852f0a5a14ac29485270a4a148c290851f0a3a146c28c85170a2a144c288850f0a1a142c28485070a0a140c28084ff09fa13ec27c84f709ea13cc27884ef09da13ac27484e709ca138c27084df09ba136c26c84d709aa134c26884cf099a132c26484c7098a130c26084bf097a12ec25c84b7096a12cc25884af095a12ac25484a7094a128c250849f093a126c24c8497092a124c248848f091a122c2448487090a120c240847f08fa11ec23c847708ea11cc238846f08da11ac234846708ca118c230845f08ba116c22c845708aa114c228844f089a112c2248447088a110c220843f087a10ec21c8437086a10cc218842f085a10ac2148427084a108c210841f083a106c20c8417082a104c208840f081a102c2048407080a100c20083ff07fa0fec1fc83f707ea0fcc1f883ef07da0fac1f483e707ca0f8c1f083df07ba0f6c1ec83d707aa0f4c1e883cf079a0f2c1e483c7078a0f0c1e083bf077a0eec1dc83b7076a0ecc1d883af075a0eac1d483a7074a0e8c1d0839f073a0e6c1cc8397072a0e4c1c8838f071a0e2c1c48387070a0e0c1c0837f06fa0dec1bc837706ea0dcc1b8836f06da0dac1b4836706ca0d8c1b0835f06ba0d6c1ac835706aa0d4c1a8834f069a0d2c1a48347068a0d0c1a0833f067a0cec19c8337066a0ccc198832f065a0cac1948327064a0c8c190831f063a0c6c18c8317062a0c4c188830f061a0c2c1848307060a0c0c18082ff05fa0bec17c82f705ea0bcc17882ef05da0bac17482e705ca0b8c17082df05ba0b6c16c82d705aa0b4c16882cf059a0b2c16482c7058a0b0c16082bf057a0aec15c82b7056a0acc15882af055a0aac15482a7054a0a8c150829f053a0a6c14c8297052a0a4c148828f051a0a2c1448287050a0a0c140827f04fa09ec13c827704ea09cc138826f04da09ac134826704ca098c130825f04ba096c12c825704aa094c128824f049a092c1248247048a090c120823f047a08ec11c8237046a08cc118822f045a08ac1148227044a088c110821f043a086c10c8217042a084c108820f041a082c1048207040a080c10081ff03fa07ec0fc81f703ea07cc0f881ef03da07ac0f481e703ca078c0f101e103be07780ee81db03b2075c0eb01d503a607480e881cf039c07340e581ca0392071c0e301c5038607040df81be037a06ec0dc81b7036a06cc0d881af035c06b40d581aa0352069c0d301a5034606880d0819f033c06740cd819a0332065c0cb0195032606440c7818d031606240c38185030606040bf817d02f605e40bb817502e605bc0b5816502be054409b80cf
private def starts : Nat := 0x199800000000cb4196000006520000000032300000000000031c00000c6418c0317062c0000189831206220c40187830e061a0c3018580000000000019180000640000018e800006340c6418c0317062c0c5418a031300000000186830c00000c24000000006060000000000005f80bec17d02f900000bd817a82f400000000177800000000ba400000000000000016f800005b80b6c16d000005ae0b5816a800000000b3c00002cc05960b28164800000000b0c00000000000000015c8000056c0ad415a02b305640ac415802af055c0ab415602ab05540aa415402a7054c0a9415202a305440a84150029f053c0a7414e029b05340a6414c0297052c0a5414a029305240a44148028f051c0a34146028b05140a241440287050c0a14142028305040a04140027f04fc09f413e027b04f409e413c027704ec09d413a027304e409c4138026f04dc09b4136026b04d409a4134026704cc0994132026304c40984130025f04bc097412e025b04b4096412c025704ac095412a025304a40944128024f049c0934126024b049409241240247048c0914122024304840904120023f047c08f411e023b047408e411c0237046c08d411a0233046408c4118022f045c08b4116022b045408a41140227044c0894112024304840904120023f047c08f411e023b047408e411c0237046c08d411a0233046408c4118022f045c08b4116022b045408a41140227044c0894112022304440884110021f043c087410e021b0434086410c0217042c085410a021304240844108020f041c0834106020b041408241040207040c081410202030404080410001ff03fc07f40fe01fb03f407e40fc01f703ec07d40fa01f303e407c40f801ef03dc07b40f601eb03d407a40f401e703cc07940f201e303c407840f001df03bc07740ee01db03b407640ec01d703ac07540ea01d303a407440e801cf039c07340e601cb039407240e401c7038c07140e201c3038407040e001bf037c06f40de01bb037406e40dc01b7036c06d40da01b3036406c40d801af035c06b40d601ab035406a40d401a7034c06940d201a3034406840d0019f033c06740ce019b033406640cc0197032c06540ca0193032406440c8018f031c06340c6018b031406240c40187030c06140c20193032406440c8018f031c06340c6018b031406240c40187030c06140c20183030406040c0017f02fc05f40be017b02f405e40bc017702ec05d40ba017302e405c40b8016f02dc05b40b6016b02d405a40b4016702cc05940b2016302c405840b0015f02bc05740ae015b02b405640ac015702ac05540aa015302a405440a8014f029c05340a6014b029405240a40147028c05140a20143028405040a0013f027c04f409e013b027404e409c0137026c04d409a0133026404c4098012f025c04b4096012b025404a40940127024c0494092012302440484090011f023c047408e011b0234046408c0117022c045408a012302440484090011f023c047408e011b0234046408c0117022c045408a011302240444088010f021c0434086010b021404240840107020c041408201030204040408000ff01fc03f407e00fb01f403e407c00f701ec03d407a00f301e403c407800ef01dc03b407600eb01d403a407400e701cc039407200e301c4038407000df01bc037406e00db01b4036406c00d701ac035406a00d301a4034406880d0019e033c06700cd0198032c06580ca0192032406400c7018e031806280c50188032c06180ca0192032006380c7018c031406200c30184030406000bf017e02f805e80bd017802ec05d80ba017202e405c00b7016e02d805a80b5016802cc05980b2016202c005780ae015a02b005580aa015202a005380a6014a029005180a2000000000000000000000000000000
private def gaps : Nat := 0x6c00000000035406a800001a6000000000d00000000000000cd0000032c06580ca0194000006400c8018e031c06300c6018a0314062000000000000080000001fe000007e800001f803ec07d80fa01f403e407c80f80000000007a80f5000003cc000000001e00000000000001da03b007600eb000003a807480e90000000007300000000038c00000000000000006f000001ba037006e000001b4036806c80000000035800000d501a8035006980000000034000000000000000006580000194032406480c80190031c06380c6018c031406280c40188030c06180c20184030406080c0018002fc05f80be017c02f405e80bc017802ec05d80ba017402e405c80b8017002dc05b80b6016c02d405a80b4016802cc05980b2016402c405880b0016002bc05780ae015c02b405680ac015802ac05580aa015402a405480a80150029c05380a6014c029405280a40148028c05180a20144028405080a00140027c04f809e013c027404e809c0138026c04d809a0134026404c80980130025c04b8096012c025404a80940128024c04980920124024404880900120023c047808e011c0234046808c0118022c045808a0114022404480880110021c0438086010c021404280840108020c04180820104020404080c0018002fc05f80be017c02f405e80bc017802ec05d80ba017402e405c80b8017002dc05b80b6016c02d405a80b4016802cc05980b2016402c405880b0016002bc05780ae015c02b405680ac015802ac05580aa015402a405480a80150029c05380a6014c029405280a40148028c05180a20144028405080a00140027c04f809e013c027404e809c0138026c04d809a0134026404c80980130025c04b8096012c025404a80940128024c04980920124024404880900120023c047808e011c0234046808c0118022c045808a0114022404480880110021c0438086010c021404280840108020c0418082010402040408080010001fc03f807e00fc01f403e807c00f801ec03d807a00f401e403c807800f001dc03b807600ec01d403a807400e801cc039807200e401c4038807000e001bc037806e00dc01b4036806c00d801ac035806a00d401a4034806800d0019c033806600cc0194032806400c8018c031806200c401840308080010001fc03f807e00fc01f403e807c00f801ec03d807a00f401e403c807800f001dc03b807600ec01d403a807400e801cc039807200e401c4038807000e001bc037806e00dc01b4036806c00d801ac035806a00d401a4034806800d0019c033806600cc0194032806400c8018c031806200c40184030806000c0017c02f805e00bc017402e805c00b8016c02d805a00b4016402c805800b0015c02b805600ac015402a805400a8014c029805200a40144028805000a0013c027804e009c0134026804c0098012c025804a0094012402480480090011c0238046008c011402280440088010c021804200840104020806000c0017c02f805e00bc017402e805c00b8016c02d805a00b4016402c805800b0015c02b805600ac015402a805400a8014c029805200a40144028805000a0013c027804e009c0134026804c0098012c025804a0094012402480480090011c0238046008c011402280440088010c0218042008401040208040008000fc01f803e007c00f401e803c007800ec01d803a007400e401c8038007000dc01c0037006c00dc01b0035006a00d001a8034006600d00198032006600c80188032006201000188040007e00fc01f003f007c00f401e803c007800ec01d803a007600e801c803a007200e001c8038006e00e001b8036006e00d801a8036006a00d001a8034006600cc0190032006200c40180030005e00bc017002e005a00b4016002c000000000000000000000000000000
private def switches : Nat := 0x187030e061c0c38187030e061c0c38187030e06050b9e164c2b0055c0a7814ac28a84f509bc1300251848c08e01168222042008100fc81eb03bd07720eac1d0039307040dd81b4835d06a00d00199032406360c3818182f305cc0b9417002ce05860b0415c02aa05460a6c149829105100a1813f027704dc09a4132025b04b00944127024c0488090011e823a046a08cc117822d045808a0111821f043c086010c021304240848107020a040e0818100820103fa07ec0fd81f703ee07d40fa01f403e207c00f681ec03d807a811201e903ce088011081e6043c07940f1821b03c207800ef821803ba085410a821304280768108821104200840107020f041c083810681d503a6074810401d0040c073810181cc0404080410081ff040007fc0ff81fd038e071c0fd81fc038a07e40e181c103ea06fc0de81bd03e407c00f881f0037607c00f701ef037206e00f581b60368079c0d901b1036006b80f081ac03c0077c0f001ab03ba07780ee81a9035007640d301d803ac075c0eb01a40344074c0d0019e033a06700e6819a039607280e501c8039207200e401c6038c07140e281c4038807080e101c1038206fc0e001bf037e06f40df01bd037a06ec0dd81ba037406e40dd01b8037006dc0dc01b6036c06d40da81b3036806cc0d981b1036206c00d801ae035e06b80d701ad035c06b00d601ab035606a40d501a90352069c0d381a6034e06940d281a4034806880d101a1034406800d0019f033e06780cf019c0338066c0ce019a033406640cc8197032e06580cb8195032a06500ca0192032406440c8818f0320063c0c7818d031a06300c6018a031606280c501880310061c0c40186030c06140c301840308060c0c18181030206000c0017e02fc05f40bf017c02fa05f00be017a02f405e40bd017802f005dc0bb817502ec05d40ba817302e805cc0ba017302e605c40b8817002e005b80b7016d02dc05b40b6816b02d605a80b5016802d0059c0b3816502cc05940b3016502ca058c0b2016302c605840b0816002c2057c0af815e02bc05740af015c02ba05700ae015a02b405640ad015902b2055c0ab815602ae05540aa815402a805480a9015102a205400a8814f029e05380a7014c029a05300a6814c029605280a50149029405200a40147028e05140a30145028a05100a20142028405040a0813f028004fc09f813d027a04f009e813b027604e809d0139027204dc09b8136026c04d009a0133026604c40988130026204bc098012f025e04b4096812c025804ac0958129025204a00948127024e04980930124024a049009201220246048809101200240047c08f811d023c047408e811b0238046c08d81190232046008c0116022e045808b01140228044c089811102220440088010e021e0438087010c021a0430086810b021604280858109021204200840106020c041408301040208040c0818102020604040808100020203fc07f80fe01fc03f007e80fc01fa03ec07d80fa01f403e407c80f701ee03d807b80f501ec03d407a80f301e603c807900f001e003bc07800ef01de03b407680ec01d803a807580ea01d403a007480e801d0039807300e501ca038c07200e301c6038407080e001c2037c06f80de01be037406e80dc01b8036806d80da01b4036406c80d701b0035c06b80d501aa035006a00d201a6034806900d001a0033c06800ce019c033406700cc019a033006600ca0194032406480c7018e031406300c5018a030c06180c20186030406080c0018002f805f00bd017a02ec05d80ba017402e005c80b8017002dc05c00b6016e02d805b00b4016a02d005a00b2016402c405880af015e02b805700ac015802ac05600aa015402a405480a80150029805300a5014c029005280a40148028805180a201440280050009f0140027804f809e013c027004e009b0138026804d00990132025c04c0097012e025404a8094012a024c049809201240240048008f011e0238047008e011a0234046808c0118022c045808a0114022404500890112022004400870110021c0438087010c02180428085010a02100420082010402040408080010001fc03f807e00fc01f403e807d00fa01f003e007b00f601e803d007900f201e403c807900f201e403c807900f201e403c807900f201e403c807900f201e403c807900f201e403c807900f201e403c8079
private def witnesses : Nat := 0x1835306a581ca8295052a0a5414a82950526864d0c9a1921d243a456483990731f423e846e38dc71b8e371c6c08d8119c6338c6718ce319c6316c62d8c5b18b6316c5308a6114c229845308a6114c229845308a6114c2298448e891d11b6236c46d88bd117a22f445e88bd117a22f444d889b0f6a1ed43da87b50f6a1ed43da87b50f6a1ed43da87b50f6a1ed43da87b50f6a1ed43a287450e8a1d143a287450e8a1d143a287450e8a1d143a287450e8a1d143a287450e8a1d143da87450e8a1ed43da87450f6a1d1434e87b50d3a1a7431e87b50c0e1ed43da87b50f6a181c3a287450e8a1d143a287450e8a1d143a286070b1e163c3a2858f0e8a163c3a2858f0e8a1d143a287450e8a1d143a287450b1e163c3a287450b1e1d142c7858f0e8a163c2c7858f0e8a1d143a287450b1e1d143a287450b1e163c3a2858f0b1e1d142c7858f0b1e163c34e858f0d3a18f434e858f0c0e181c303858f0b1e181c2c786070c0e181c303858f0b1e163c2c7858f0b1e163c2c7858f0b1e163c2c7858f0b1e163c2c7858f0b1e163c2c7858f0b1e163c2c7858f0b1e163c2c7858f0b1e163c2c7858f0b1e163c2c7858f0b1e163c2c7858f0b1e163c2c7858f0b1e163c2c7858f0b1e163c2c7858f0b1e163c2c7858f0b1e163c2c7858f0b1e163c2c7858f0b1e163c2c7858f0b1e163c2c7858f0b1e163c2c7858f0b1e163c2c7858f0b1e163c2c7858f0b1e163c2c7858f0b1e163c2c7858f0b1e163c2c7858f0b1e163c2c7858f0b1e163c2c7858f0b1e163c2c7858f0b1e163c2c7858f0b1e163c2c7858f0b1e163c2c7858f0b1e163c2c7858f0b1e163c2c7858f0b1e163c2c7858f0b1e163c2c7858f0b1e163c2c784fd0b1e13f427e84fd09fa13f427e84fd09fa13f427e84fd09fa13f427e84fd09fa13f427e84fd09fa13f427e84fd09fa13f427e84fd09fa13f427e84fd09fa13f427e84fd09fa13f427e84fd09fa13f427e84fd09fa12f425e84bd097a12f425e84bd097a12f425e84bd097a12f425e84bd097a12f425e84bd097a11fc25e847f08fe11fc23f847f08fe10fc21f843f087e10fc21f843f087e10fc21f83f107e20fc41f883f107e20fc41f883f107e20fc41f883f107e20fc41f883f107e20fc41f883f107e20fc41f883f107e20fc41f883f107e20fc41f883f107e20fc41f883f107e20fc41f883f107e20fc41f883f107e20fc41f883f107e20f1c1e383c7078e0f1c1e383c7078e0f1c1e383c7078e0f1c1e383c7078e0f1c1e383c7078e0f1c1e383c7078e0f1c1e383c7078e0f1c1e383c7078e0f1c1e383a907520ea41d483a907520ea41d483a907520ea41d4835506aa0d541aa835506aa0d541aa832906520ca4194832906520ca4194832906520ca4194832906520ca4194832906520ca4194832906520ca4194832906520ca4194832906520ca4194832906520ca4194832906520ca4194832906520ca4194832906520ca4194832906520ca4194832906520ca4194832906520ca4194832906520ca4194832906520ca419482d705ae0b5c16b82d705ae0b5c16b82d705ae0b5c16b82d705ae0b5c16b82d705ae0b5c16b828105ae0a04140828105020a04140828105020a04140828105020a04140828105020a04140825704ae095c12b825704ae095c12b825704ae095c12b825104a20944128824b04a2092c125824b0496092c1258239047208e411c8239047208cc119822d046608b4116822d045a08b4116822d045a08b4116822d045a08b4116822d045a08b4116822d045a08b4116822d045a08b4116822d045a08b4116822d045a08b4116822d045a08b4116822d045a08b4116821d043a087410e81af043a06bc0d781af035e06bc0d781af035e06bc0d781af035e06bc0d781af035e06bc0d781af035e06bc0d781af035e068c0d781a30346068c0d181a30346068c0d181a30346068c0d181a30346068c0d181a30346068c0d181a30346068c0d181a30346056c0d1815b02b6056c0ad815b02b6056c0ad815b02b6056c0ad815b02b6056c0ad815b02b6056c0ad815b02b6056c0ad815b02b6056c0ad815b02b6056c0ad815b02b6056c0ad815b02b6056c0ad815b02b6056c0ad815b02b6056c0ad815b02b6056c0ad815b02b6056c0ad815b02b6056c0ad815b02b6056c0ad815b

private def digit (w i : Nat) := (w >>> (15*i)) % 32768
private def band (i : Nat) : Band := ⟨digit ends i,digit starts i,digit gaps i,digit switches i,digit witnesses i⟩
private def bottom (i : Nat) := if i=0 then 2 else (band (i-1)).hi+1
private def tested (i : Nat) := sane (bottom i) (band i)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def bandCheck0 : PLift (allBelow (fun i => tested (0+i)) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def bandCheck32 : PLift (allBelow (fun i => tested (32+i)) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def bandCheck64 : PLift (allBelow (fun i => tested (64+i)) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def bandCheck96 : PLift (allBelow (fun i => tested (96+i)) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def bandCheck128 : PLift (allBelow (fun i => tested (128+i)) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def bandCheck160 : PLift (allBelow (fun i => tested (160+i)) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def bandCheck192 : PLift (allBelow (fun i => tested (192+i)) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def bandCheck224 : PLift (allBelow (fun i => tested (224+i)) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def bandCheck256 : PLift (allBelow (fun i => tested (256+i)) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def bandCheck288 : PLift (allBelow (fun i => tested (288+i)) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def bandCheck320 : PLift (allBelow (fun i => tested (320+i)) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def bandCheck352 : PLift (allBelow (fun i => tested (352+i)) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def bandCheck384 : PLift (allBelow (fun i => tested (384+i)) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def bandCheck416 : PLift (allBelow (fun i => tested (416+i)) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def bandCheck448 : PLift (allBelow (fun i => tested (448+i)) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def bandCheck480 : PLift (allBelow (fun i => tested (480+i)) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def bandCheck512 : PLift (allBelow (fun i => tested (512+i)) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def bandCheck544 : PLift (allBelow (fun i => tested (544+i)) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def bandCheck576 : PLift (allBelow (fun i => tested (576+i)) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def bandCheck608 : PLift (allBelow (fun i => tested (608+i)) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def bandCheck640 : PLift (allBelow (fun i => tested (640+i)) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def bandCheck672 : PLift (allBelow (fun i => tested (672+i)) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def bandCheck704 : PLift (allBelow (fun i => tested (704+i)) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def bandCheck736 : PLift (allBelow (fun i => tested (736+i)) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def bandCheck768 : PLift (allBelow (fun i => tested (768+i)) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def bandCheck800 : PLift (allBelow (fun i => tested (800+i)) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def bandCheck832 : PLift (allBelow (fun i => tested (832+i)) 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem allBands (i : Nat) (hi : i < 839) : tested i = true := by
  by_cases h13 : i < 416
  ·
    by_cases h6 : i < 192
    ·
      by_cases h3 : i < 96
      ·
        by_cases h1 : i < 32
        ·
          have h := below_of_true (fun v => tested (0+v)) (i:=i-0) bandCheck0.down (by omega)
          change tested (0+(i-0)) = true at h
          simpa only [show 0+(i-0)=i by omega] using h
        ·
          by_cases h2 : i < 64
          ·
            have h := below_of_true (fun v => tested (32+v)) (i:=i-32) bandCheck32.down (by omega)
            change tested (32+(i-32)) = true at h
            simpa only [show 32+(i-32)=i by omega] using h
          ·
            have h := below_of_true (fun v => tested (64+v)) (i:=i-64) bandCheck64.down (by omega)
            change tested (64+(i-64)) = true at h
            simpa only [show 64+(i-64)=i by omega] using h
      ·
        by_cases h4 : i < 128
        ·
          have h := below_of_true (fun v => tested (96+v)) (i:=i-96) bandCheck96.down (by omega)
          change tested (96+(i-96)) = true at h
          simpa only [show 96+(i-96)=i by omega] using h
        ·
          by_cases h5 : i < 160
          ·
            have h := below_of_true (fun v => tested (128+v)) (i:=i-128) bandCheck128.down (by omega)
            change tested (128+(i-128)) = true at h
            simpa only [show 128+(i-128)=i by omega] using h
          ·
            have h := below_of_true (fun v => tested (160+v)) (i:=i-160) bandCheck160.down (by omega)
            change tested (160+(i-160)) = true at h
            simpa only [show 160+(i-160)=i by omega] using h
    ·
      by_cases h9 : i < 288
      ·
        by_cases h7 : i < 224
        ·
          have h := below_of_true (fun v => tested (192+v)) (i:=i-192) bandCheck192.down (by omega)
          change tested (192+(i-192)) = true at h
          simpa only [show 192+(i-192)=i by omega] using h
        ·
          by_cases h8 : i < 256
          ·
            have h := below_of_true (fun v => tested (224+v)) (i:=i-224) bandCheck224.down (by omega)
            change tested (224+(i-224)) = true at h
            simpa only [show 224+(i-224)=i by omega] using h
          ·
            have h := below_of_true (fun v => tested (256+v)) (i:=i-256) bandCheck256.down (by omega)
            change tested (256+(i-256)) = true at h
            simpa only [show 256+(i-256)=i by omega] using h
      ·
        by_cases h11 : i < 352
        ·
          by_cases h10 : i < 320
          ·
            have h := below_of_true (fun v => tested (288+v)) (i:=i-288) bandCheck288.down (by omega)
            change tested (288+(i-288)) = true at h
            simpa only [show 288+(i-288)=i by omega] using h
          ·
            have h := below_of_true (fun v => tested (320+v)) (i:=i-320) bandCheck320.down (by omega)
            change tested (320+(i-320)) = true at h
            simpa only [show 320+(i-320)=i by omega] using h
        ·
          by_cases h12 : i < 384
          ·
            have h := below_of_true (fun v => tested (352+v)) (i:=i-352) bandCheck352.down (by omega)
            change tested (352+(i-352)) = true at h
            simpa only [show 352+(i-352)=i by omega] using h
          ·
            have h := below_of_true (fun v => tested (384+v)) (i:=i-384) bandCheck384.down (by omega)
            change tested (384+(i-384)) = true at h
            simpa only [show 384+(i-384)=i by omega] using h
  ·
    by_cases h20 : i < 640
    ·
      by_cases h16 : i < 512
      ·
        by_cases h14 : i < 448
        ·
          have h := below_of_true (fun v => tested (416+v)) (i:=i-416) bandCheck416.down (by omega)
          change tested (416+(i-416)) = true at h
          simpa only [show 416+(i-416)=i by omega] using h
        ·
          by_cases h15 : i < 480
          ·
            have h := below_of_true (fun v => tested (448+v)) (i:=i-448) bandCheck448.down (by omega)
            change tested (448+(i-448)) = true at h
            simpa only [show 448+(i-448)=i by omega] using h
          ·
            have h := below_of_true (fun v => tested (480+v)) (i:=i-480) bandCheck480.down (by omega)
            change tested (480+(i-480)) = true at h
            simpa only [show 480+(i-480)=i by omega] using h
      ·
        by_cases h18 : i < 576
        ·
          by_cases h17 : i < 544
          ·
            have h := below_of_true (fun v => tested (512+v)) (i:=i-512) bandCheck512.down (by omega)
            change tested (512+(i-512)) = true at h
            simpa only [show 512+(i-512)=i by omega] using h
          ·
            have h := below_of_true (fun v => tested (544+v)) (i:=i-544) bandCheck544.down (by omega)
            change tested (544+(i-544)) = true at h
            simpa only [show 544+(i-544)=i by omega] using h
        ·
          by_cases h19 : i < 608
          ·
            have h := below_of_true (fun v => tested (576+v)) (i:=i-576) bandCheck576.down (by omega)
            change tested (576+(i-576)) = true at h
            simpa only [show 576+(i-576)=i by omega] using h
          ·
            have h := below_of_true (fun v => tested (608+v)) (i:=i-608) bandCheck608.down (by omega)
            change tested (608+(i-608)) = true at h
            simpa only [show 608+(i-608)=i by omega] using h
    ·
      by_cases h23 : i < 736
      ·
        by_cases h21 : i < 672
        ·
          have h := below_of_true (fun v => tested (640+v)) (i:=i-640) bandCheck640.down (by omega)
          change tested (640+(i-640)) = true at h
          simpa only [show 640+(i-640)=i by omega] using h
        ·
          by_cases h22 : i < 704
          ·
            have h := below_of_true (fun v => tested (672+v)) (i:=i-672) bandCheck672.down (by omega)
            change tested (672+(i-672)) = true at h
            simpa only [show 672+(i-672)=i by omega] using h
          ·
            have h := below_of_true (fun v => tested (704+v)) (i:=i-704) bandCheck704.down (by omega)
            change tested (704+(i-704)) = true at h
            simpa only [show 704+(i-704)=i by omega] using h
      ·
        by_cases h25 : i < 800
        ·
          by_cases h24 : i < 768
          ·
            have h := below_of_true (fun v => tested (736+v)) (i:=i-736) bandCheck736.down (by omega)
            change tested (736+(i-736)) = true at h
            simpa only [show 736+(i-736)=i by omega] using h
          ·
            have h := below_of_true (fun v => tested (768+v)) (i:=i-768) bandCheck768.down (by omega)
            change tested (768+(i-768)) = true at h
            simpa only [show 768+(i-768)=i by omega] using h
        ·
          by_cases h26 : i < 832
          ·
            have h := below_of_true (fun v => tested (800+v)) (i:=i-800) bandCheck800.down (by omega)
            change tested (800+(i-800)) = true at h
            simpa only [show 800+(i-800)=i by omega] using h
          ·
            have h := below_of_true (fun v => tested (832+v)) (i:=i-832) bandCheck832.down (by omega)
            change tested (832+(i-832)) = true at h
            simpa only [show 832+(i-832)=i by omega] using h

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem covered (i k : ℕ) (h : k ≤ (band i).hi) (hl : 2 ≤ k) :
    ∃ j ≤ i, bottom j ≤ k ∧ k ≤ (band j).hi := by
  induction i with
  | zero => exact ⟨0,le_rfl,by simpa [bottom] using hl,h⟩
  | succ i ih =>
    by_cases hp : k ≤ (band i).hi
    · obtain ⟨j,hj,hb,he⟩ := ih hp
      exact ⟨j,by omega,hb,he⟩
    · exact ⟨i+1,le_rfl,by simp [bottom]; omega,h⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem finite_wide (facts : ArithmeticFacts) {n : Nat} (hn : 121 ≤ n) (hh : n ≤ 1563) : Wide n := by
  intro d t q a b hd ht hstop hlo hhi he ha hb C sys
  have hmax : stop n ≤ 13126 := by
    have hp := Nat.nth_monotone Nat.infinite_setOfPred_prime (show n-2 ≤ 1561 by omega)
    rw [facts.nths (i:=1561) (by decide)] at hp
    change Nat.nth Nat.Prime (n-2) ≤ nthR 1561 at hp
    have hv : nthR 1561=13127 := by decide +kernel
    unfold stop
    omega
  let k := 2*t+(if q=t/2+1 then 0 else 1)
  have hkt : k/2=t := by dsimp [k]; split <;> omega
  have hkq : qAt k=q := by dsimp [qAt,k]; split <;> omega
  have he_last : (band 838).hi=26253 := by decide +kernel
  have hc := covered 838 k (by rw [he_last]; omega) (by omega)
  obtain ⟨i,hi,hstart,hend⟩ := hc
  have ok := allBands i (by omega)
  rw [←hkt,←hkq] at he hb ⊢
  exact row_good facts ok hstart hend hn hh hd (hkt ▸ ht) (hkt ▸ hstop) he ha hb sys

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem medium_eq (facts : ArithmeticFacts) {n : ℕ} (hn : 121 ≤ n) (hh : n ≤ 1563) : a n = c (n-1) := by
  have hs : stop n+1 = endpoint n := Nat.sub_add_cancel (Nat.prime_nth_prime _).pos
  have hw := finite_wide facts hn hh
  apply peak_eq (by omega)
  · simpa [hs] using finite_prefixes hw (by omega) (d:=0) (by decide) (system (a n-0))
  · simpa [hs] using finite_prefixes hw (by omega) (d:=1) (by decide) (system (a n-1))

end KurkovRanges

namespace KurkovGame
open Finset
open scoped Nat.Prime

def DensityBase : Prop := ∀ x : ℕ, 1000000 ≤ x → x ≤ 134217730 →
  12 * π x ≤ x

/-- Every prime in (m+1,x] divides the middle binomial coefficient. Taking
m=floor(x/2) gives an upper bound for their count in a doubling interval. -/
theorem doubling {x m : ℕ} (hm : m = x/2) (hx : 134217730 < x) :
    12 * (π x - π m) ≤ m := by
  let s := x.primesLE \ (m+1).primesLE
  have hmx : m+1 ≤ x := by omega
  have member {p : ℕ} (hp : p ∈ s) : p.Prime ∧ m+1 < p ∧ p ≤ x := by
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hp
    obtain ⟨hp',hprime⟩ := Nat.mem_primesLE.mp h₁
    refine ⟨hprime,?_,hp'⟩
    by_contra! hf
    exact h₂ (Nat.mem_primesLE.mpr ⟨hf,hprime⟩)
  have hdiv : (∏ p ∈ s, p) ∣ x.choose m := by
    apply prod_primes_dvd _ (fun _ hp => (member hp).1.prime)
    intro p hp
    obtain ⟨hprime,hlo,hhi⟩ := member hp
    exact hprime.dvd_choose (by omega) (by omega) hhi
  have hprod : (4^13)^s.card ≤ ∏ p ∈ s, p := by
    calc
      _ = ∏ _ ∈ s, 4^13 := by simp
      _ ≤ _ := by
        apply prod_le_prod'
        intro p hp
        have hp' := (member hp).2.1
        norm_num
        omega
  have hbound : 2^(26*s.card) ≤ 2^(2*(m+1)) := by
    calc
      _ = (4^13)^s.card := by rw [pow_mul]; norm_num
      _ ≤ ∏ p ∈ s, p := hprod
      _ ≤ x.choose m := Nat.le_of_dvd (Nat.choose_pos (by omega)) hdiv
      _ ≤ 2^x := Nat.choose_le_two_pow _ _
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hexp := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hbound
  have hcard : s.card = π x - π (m+1) := by
    simpa [s] using card_sdiff_of_subset (Nat.primesLE_mono hmx)
  have hstep := pi_step m
  split at hstep <;> omega

theorem density_of_base (base : DensityBase) : Density := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hx
    by_cases h0 : x ≤ 134217730
    · exact base x hx h0
    · have h₁ := ih (x/2) (by omega) (by omega)
      have h₂ := doubling (m := x/2) rfl (by omega : 134217730 < x)
      have h₃ := Nat.monotone_primeCounting (show x/2 ≤ x by omega)
      omega

end KurkovGame

namespace KurkovGame
open Finset
open scoped Nat.Prime

private def gridEnd (j : ℕ) := min 14090240 (32768*(j+1)-1)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem grid_rates : ∀ j : Fin 431,
    (1000000 ≤ gridEnd j → 12*ColtonTables.piHiTbl (gridEnd j) ≤ 32768*j.val) ∧
    (7000000 ≤ gridEnd j → 100*ColtonTables.piHiTbl (gridEnd j) ≤ 7*(32768*j.val)) := by
  decide +kernel

private theorem from_grid (x : ℕ) (h : x ≤ 14090240) :
    (1000000 ≤ x → 12*π x ≤ x) ∧ (7000000 ≤ x → 100*π x ≤ 7*x) := by
  let j := x/32768
  have hj : j < 431 := by dsimp [j]; omega
  have lo : 32768*j ≤ x := by dsimp [j]; omega
  have hi : x ≤ gridEnd j := by dsimp [gridEnd,j]; omega
  have lim : gridEnd j ≤ 14090240 := Nat.min_le_left _ _
  have gh := grid_rates ⟨j,hj⟩
  change (1000000 ≤ gridEnd j → 12*ColtonTables.piHiTbl (gridEnd j) ≤ 32768*j) ∧
    (7000000 ≤ gridEnd j → 100*ColtonTables.piHiTbl (gridEnd j) ≤ 7*(32768*j)) at gh
  have hc := (Nat.monotone_primeCounting hi).trans (ColtonTables.le_piHiTbl lim)
  obtain ⟨h₁,h₂⟩ := gh
  exact ⟨fun hx => by have := h₁ (hx.trans hi); omega,
    fun hx => by have := h₂ (hx.trans hi); omega⟩

/-- A rational logarithmic bound for a single half interval. -/
private theorem half_bound {x m L K : ℕ} (hx : 1 ≤ x) (hm : m = (x+1)/2)
    (hl : 2^L ≤ (m+1)^K) : L*(π x-π m) ≤ K*(2*(x/2)) := by
  let s := x.primesLE \ m.primesLE
  have hmx : m ≤ x := by omega
  have member {p : ℕ} (hp : p ∈ s) : p.Prime ∧ m < p ∧ p ≤ x := by
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hp
    obtain ⟨hp',hprime⟩ := Nat.mem_primesLE.mp h₁
    exact ⟨hprime, by by_contra! hf; exact h₂ (Nat.mem_primesLE.mpr ⟨hf,hprime⟩),hp'⟩
  have hdiv : (∏ p ∈ s, p) ∣ x.choose m := by
    apply prod_primes_dvd _ (fun _ hp => (member hp).1.prime)
    intro p hp
    obtain ⟨hprime,hlo,hhi⟩ := member hp
    exact hprime.dvd_choose hlo (by omega) hhi
  have hlow : (m+1)^s.card ≤ ∏ p ∈ s, p := by
    calc
      _ = ∏ _ ∈ s, (m+1) := by simp
      _ ≤ _ := prod_le_prod' fun _ h => (member h).2.1
  have hchoose : x.choose m ≤ 2^(2*(x/2)) := by
    obtain ⟨u,hu⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
    have hh := Nat.choose_succ_le_two_pow u m
    rw [hu]
    exact hh.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have he : 2^(L*s.card) ≤ 2^(K*(2*(x/2))) := by
    calc
      _ = (2^L)^s.card := pow_mul _ _ _
      _ ≤ ((m+1)^K)^s.card := Nat.pow_le_pow_left hl _
      _ = ((m+1)^s.card)^K := by rw [←pow_mul,←pow_mul,Nat.mul_comm K]
      _ ≤ (x.choose m)^K := Nat.pow_le_pow_left (hlow.trans (Nat.le_of_dvd (Nat.choose_pos hmx) hdiv)) _
      _ ≤ (2^(2*(x/2)))^K := Nat.pow_le_pow_left hchoose _
      _ = _ := by rw [←pow_mul,Nat.mul_comm K]
  have hcard : s.card = π x-π m := by
    simpa [s] using card_sdiff_of_subset (Nat.primesLE_mono hmx)
  rw [←hcard]
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp he

private theorem at14m {x : ℕ} (hlo : 14090240 < x) (hhi : x ≤ 16777216) :
    25*π x ≤ 2*x := by
  let m := (x+1)/2
  have hm : 7000000 ≤ m := by dsimp [m]; omega
  have hu : m ≤ 14090240 := by dsimp [m]; omega
  have s := (from_grid m hu).2 hm
  have power : 2^45 ≤ (m+1)^2 := by norm_num; nlinarith
  have h := half_bound (x := x) (m := m) (by omega) rfl power
  have he : m = (x+1)/2 := rfl
  omega

theorem certified_density : Density := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hx
    by_cases ht : x ≤ 14090240
    · exact (from_grid x ht).1 hx
    let m := (x+1)/2
    have he : m = (x+1)/2 := rfl
    have hm : 7000000 ≤ m := by omega
    have hmx : m ≤ x := by omega
    have hmono := Nat.monotone_primeCounting hmx
    by_cases hsmall : m ≤ 14090240
    · have h := (from_grid m hsmall).2 hm
      have hp : 2^45 ≤ (m+1)^2 := by norm_num; nlinarith
      have h' := half_bound (x := x) (m := m) (by omega) he hp
      omega
    by_cases hmid : m ≤ 16777216
    · have h := at14m (by omega : 14090240 < m) hmid
      have hp : 2^47 ≤ (m+1)^2 := by norm_num; nlinarith
      have h' := half_bound (x := x) (m := m) (by omega) he hp
      omega
    · have h := ih m (by omega) (by omega)
      have hp : 2^24 ≤ (m+1)^1 := by norm_num; omega
      have h' := half_bound (x := x) (m := m) (by omega) he hp
      omega

theorem certified_density_base : DensityBase :=
  fun x hx _ => certified_density x hx

end KurkovGame

namespace KurkovGrid

def points (i : ℕ) : ℕ := (0x2e0000b70002d8000b50002d0000b30002c8000b10002c0000af0002b8000ad0002b0000ab0002a8000a90002a0000a7000298000a5000290000a3000288000a10002800009f0002780009d0002700009b00026800099000260000970002580009500025000093000248000910002400008f0002380008d0002300008b00022800089000220000870002180008500021000083000208000810002000007fc001fe0007f4001fc0007ec001fa0007e4001f80007dc001f60007d4001f40007cc001f20007c4001f00007bc001ee0007b4001ec0007ac001ea0007a4001e800079c001e6000794001e400078c001e2000784001e000077c001de000774001dc00076c001da000764001d800075c001d6000754001d400074c001d2000744001d000073c001ce000734001cc00072c001ca000724001c800071c001c6000714001c400070c001c2000704001c00006fc001be0006f4001bc0006ec001ba0006e4001b80006dc001b60006d4001b40006cc001b20006c4001b00006bc001ae0006b4001ac0006ac001aa0006a4001a800069c001a6000694001a400068c001a2000684001a000067c0019e0006740019c00066c0019a0006640019800065c001960006540019400064c001920006440019000063c0018e0006340018c00062c0018a0006240018800061c001860006140018400060c00182000604001800005fc0017e0005f40017c0005ec0017a0005e4001780005dc001760005d4001740005cc001720005c4001700005bc0016e0005b40016c0005ac0016a0005a40016800059c001660005940016400058c001620005840016000057c0015e0005740015c00056c0015a0005640015800055c001560005540015400054c001520005440015000053c0014e0005340014c00052c0014a0005240014800051c001460005140014400050c00142000504001400004fc0013e0004f40013c0004ec0013a0004e4001380004dc001360004d4001340004cc001320004c4001300004bc0012e0004b40012c0004ac0012a0004a40012800049c001260004940012400048c001220004840012000047c0011e0004740011c00046c0011a0004640011800045c001160004540011400044c001120004440011000043c0010e0004340010c00042c0010a0004240010800041c001060004140010400040c00102000404001000003fc000fe0003f4000fc0003ec000fa0003e4000f80003dc000f60003d4000f40003cc000f20003c4000f00003bc000ee0003b4000ec0003ac000ea0003a4000e800039c000e6000394000e400038c000e2000384000e000037c000de000374000dc00036c000da000364000d800035c000d6000354000d400034c000d2000344000d000033c000ce000334000cc00032c000ca000324000c800031c000c6000314000c400030c000c2000304000c00002fc000be0002f4000bc0002ec000ba0002e4000b80002dc000b60002d4000b40002cc000b20002c4000b00002bc000ae0002b4000ac0002ac000aa0002a4000a800029c000a6000294000a400028c000a2000284000a000027c0009e0002740009c00026c0009a0002640009800025c000960002540009400024c000920002440009000023c0008e0002340008c00022c0008a0002240008800021c000860002140008400020c00082000204000800001fc0007e0001f40007c0001ec0007a0001e4000780001dc000760001d4000740001cc000720001c4000700001bc0006e0001b40006c0001ac0006a0001a40006800019c000660001940006400018c000620001840006000017c0005e0001740005c00016c0005a0001640005800015c000560001540005400014c000520001440005000013f8004fc0013e8004f80013d8004f40013c8004f00013b8004ec0013a8004e8001398004e4001388004e0001378004dc001368004d8001358004d4001348004d0001338004cc001328004c8001318004c4001308004c00012f8004bc0012e8004b80012d8004b40012c8004b00012b8004ac0012a8004a8001298004a4001288004a00012780049c0012680049800125800494001248004900012380048c0012280048800121800484001208004800011f80047c0011e8004780011d8004740011c8004700011b80046c0011a80046800119800464001188004600011780045c0011680045800115800454001148004500011380044c0011280044800111800444001108004400010f80043c0010e8004380010d8004340010c8004300010b80042c0010a80042800109800424001088004200010780041c0010680041800105800414001048004100010380040c001028004080010180040400100800400000ff8003fc000fe8003f8000fd8003f4000fc8003f0000fb8003ec000fa8003e8000f98003e4000f88003e0000f78003dc000f68003d8000f58003d4000f48003d0000f38003cc000f28003c8000f18003c4000f08003c0000ef8003bc000ee8003b8000ed8003b4000ec8003b0000eb8003ac000ea8003a8000e98003a4000e88003a0000e780039c000e6800398000e5800394000e4800390000e380038c000e2800388000e1800384000e0800380000df80037c000de800378000dd800374000dc800370000db80036c000da800368000d9800364000d8800360000d780035c000d6800358000d5800354000d4800350000d380034c000d2800348000d1800344000d0800340000cf80033c000ce800338000cd800334000cc800330000cb80032c000ca800328000c9800324000c8800320000c780031c000c6800318000c5800314000c4800310000c380030c000c2800308000c1800304000c0800300000bf8002fc000be8002f8000bd8002f4000bc8002f0000bb8002ec000ba8002e8000b98002e4000b88002e0000b78002dc000b68002d8000b58002d4000b48002d0000b38002cc000b28002c8000b18002c4000b08002c0000af8002bc000ae8002b8000ad8002b4000ac8002b0000ab8002ac000aa8002a8000a98002a4000a88002a0000a780029c000a6800298000a5800294000a4800290000a380028c000a2800288000a1800284000a08002800009f80027c0009e8002780009d8002740009c8002700009b80026c0009a80026800099800264000988002600009780025c0009680025800095800254000948002500009380024c0009280024800091800244000908002400008f80023c0008e8002380008d8002340008c8002300008b80022c0008a80022800089800224000888002200008780021c0008680021800085800214000848002100008380020c0008280020800081800204000808002000007f8001fc0007e8001f80007d8001f40007c8001f00007b8001ec0007a8001e8000798001e4000788001e0000778001dc000768001d8000758001d4000748001d0000738001cc000728001c8000718001c4000708001c00006f8001bc0006e8001b80006d8001b40006c8001b00006b8001ac0006a8001a8000698001a4000688001a00006780019c0006680019800065800194000648001900006380018c0006280018800061800184000608001800005f80017c0005e8001780005d8001740005c8001700005b80016c0005a80016800059800164000588001600005780015c0005680015800055800154000548001500005380014c0005280014800051800144000508001400004f80013c0004e8001380004d8001340004c8001300004b80012c0004a80012800049800124000488001200004780011c0004680011800045800114000448001100004380010c0004280010800041800104000408001000003fe000ff0003fa000fe0003f6000fd0003f2000fc0003ee000fb0003ea000fa0003e6000f90003e2000f80003de000f70003da000f60003d6000f50003d2000f40003ce000f30003ca000f20003c6000f10003c2000f00003be000ef0003ba000ee0003b6000ed0003b2000ec0003ae000eb0003aa000ea0003a6000e90003a2000e800039e000e700039a000e6000396000e5000392000e400038e000e300038a000e2000386000e1000382000e000037e000df00037a000de000376000dd000372000dc00036e000db00036a000da000366000d9000362000d800035e000d700035a000d6000356000d5000352000d400034e000d300034a000d2000346000d1000342000d000033e000cf00033a000ce000336000cd000332000cc00032e000cb00032a000ca000326000c9000322000c800031e000c700031a000c6000316000c5000312000c400030e000c300030a000c2000306000c1000302000c00002fe000bf0002fa000be0002f6000bd0002f2000bc0002ee000bb0002ea000ba0002e6000b90002e2000b80002de000b70002da000b60002d6000b50002d2000b40002ce000b30002ca000b20002c6000b10002c2000b00002be000af0002ba000ae0002b6000ad0002b2000ac0002ae000ab0002aa000aa0002a6000a90002a2000a800029e000a700029a000a6000296000a5000292000a400028e000a300028a000a2000286000a1000282000a000027e0009f00027a0009e0002760009d0002720009c00026e0009b00026a0009a000266000990002620009800025e0009700025a00096000256000950002520009400024e0009300024a00092000246000910002420009000023e0008f00023a0008e0002360008d0002320008c00022e0008b00022a0008a000226000890002220008800021e0008700021a00086000216000850002120008400020e0008300020a0008200020600081000202000800001fe0007f0001fa0007e0001f60007d0001f20007c0001ee0007b0001ea0007a0001e6000790001e2000780001de000770001da000760001d6000750001d2000740001ce000730001ca000720001c6000710001c2000700001be0006f0001ba0006e0001b60006d0001b20006c0001ae0006b0001aa0006a0001a6000690001a20006800019e0006700019a00066000196000650001920006400018e0006300018a00062000186000610001820006000017e0005f00017a0005e0001760005d0001720005c00016e0005b00016a0005a000166000590001620005800015e0005700015a00056000156000550001520005400014e0005300014a00052000146000510001420005000013e0004f00013a0004e0001360004d0001320004c00012e0004b00012a0004a000126000490001220004800011e0004700011a00046000116000450001120004400010e0004300010a0004200010600041000102000400000ff0003f8000fd0003f0000fb0003e8000f90003e0000f70003d8000f50003d0000f30003c8000f10003c0000ef0003b8000ed0003b0000eb0003a8000e90003a0000e7000398000e5000390000e3000388000e1000380000df000378000dd000370000db000368000d9000360000d7000358000d5000350000d3000348000d1000340000cf000338000cd000330000cb000328000c9000320000c7000318000c5000310000c3000308000c1000300000bf0002f8000bd0002f0000bb0002e8000b90002e0000b70002d8000b50002d0000b30002c8000b10002c0000af0002b8000ad0002b0000ab0002a8000a90002a0000a7000298000a5000290000a3000288000a10002800009f0002780009d0002700009b00026800099000260000970002580009500025000093000248000910002400008f0002380008d0002300008b00022800089000220000870002180008500021000083000208000810002000007fc001fe0007f4001fc0007ec001fa0007e4001f80007dc001f60007d4001f40007cc001f20007c4001f00007bc001ee0007b4001ec0007ac001ea0007a4001e800079c001e6000794001e400078c001e2000784001e000077c001de000774001dc00076c001da000764001d800075c001d6000754001d400074c001d2000744001d000073c001ce000734001cc00072c001ca000724001c800071c001c6000714001c400070c001c2000704001c00006fc001be0006f4001bc0006ec001ba0006e4001b80006dc001b60006d4001b40006cc001b20006c4001b00006bc001ae0006b4001ac0006ac001aa0006a4001a800069c001a6000694001a400068c001a2000684001a000067c0019e0006740019c00066c0019a0006640019800065c001960006540019400064c001920006440019000063c0018e0006340018c00062c0018a0006240018800061c001860006140018400060c00182000604001800005fc0017e0005f40017c0005ec0017a0005e4001780005dc001760005d4001740005cc001720005c4001700005bc0016e0005b40016c0005ac0016a0005a40016800059c001660005940016400058c001620005840016000057c0015e0005740015c00056c0015a0005640015800055c001560005540015400054c001520005440015000053c0014e0005340014c00052c0014a0005240014800051c001460005140014400050c00142000504001400004fc0013e0004f40013c0004ec0013a0004e4001380004dc001360004d4001340004cc001320004c4001300004bc0012e0004b40012c0004ac0012a0004a40012800049c001260004940012400048c001220004840012000047c0011e0004740011c00046c0011a0004640011800045c001160004540011400044c001120004440011000043c0010e0004340010c00042c0010a0004240010800041c001060004140010400040c00102000404001000003ff000ff8003fd000ff0003fb000fe8003f9000fe0003f7000fd8003f5000fd0003f3000fc8003f1000fc0003ef000fb8003ed000fb0003eb000fa8003e9000fa0003e7000f98003e5000f90003e3000f88003e1000f80003df000f78003dd000f70003db000f68003d9000f60003d7000f58003d5000f50003d3000f48003d1000f40003cf000f38003cd000f30003cb000f28003c9000f20003c7000f18003c5000f10003c3000f08003c1000f00003bf000ef8003bd000ef0003bb000ee8003b9000ee0003b7000ed8003b5000ed0003b3000ec8003b1000ec0003af000eb8003ad000eb0003ab000ea8003a9000ea0003a7000e98003a5000e90003a3000e88003a1000e800039f000e780039d000e700039b000e6800399000e6000397000e5800395000e5000393000e4800391000e400038f000e380038d000e300038b000e2800389000e2000387000e1800385000e1000383000e0800381000e000037f000df80037d000df00037b000de800379000de000377000dd800375000dd000373000dc800371000dc00036f000db80036d000db00036b000da800369000da000367000d9800365000d9000363000d8800361000d800035f000d780035d000d700035b000d6800359000d6000357000d5800355000d5000353000d4800351c00d4600351400d4400350c00d4200350400d400034fc00d3e0034f400d3c0034ec00d3a0034e400d380034dc00d360034d400d340034cc00d320034c400d300034bc00d2e0034b400d2c0034ac00d2a0034a400d2800349c00d2600349400d2400348c00d2200348400d2000347c00d1e00347400d1c00346c00d1a00346400d1800345c00d1600345400d1400344c00d1200344400d1000343c00d0e00343400d0c00342c00d0a00342400d0800341c00d0600341400d0400340c00d0200340400d000033fc00cfe0033f400cfc0033ec00cfa0033e400cf80033dc00cf60033d400cf40033cc00cf20033c400cf00033bc00cee0033b400cec0033ac00cea0033a400ce800339c00ce600339400ce400338c00ce200338400ce000337c00cde00337400cdc00336c00cda00336400cd800335c00cd600335400cd400334c00cd200334400cd000333c00cce00333400ccc00332c00cca00332400cc800331c00cc600331400cc400330c00cc200330400cc00032fc00cbe0032f400cbc0032ec00cba0032e400cb80032dc00cb60032d400cb40032cc00cb20032c400cb00032bc00cae0032b400cac0032ac00caa0032a400ca800329c00ca600329400ca400328c00ca200328400ca000327c00c9e00327400c9c00326c00c9a00326400c9800325c00c9600325400c9400324c00c9200324400c9000323c00c8e00323400c8c00322c00c8a00322400c8800321c00c8600321400c8400320c00c8200320400c800031fc00c7e0031f400c7c0031ec00c7a0031e400c780031dc00c760031d400c740031cc00c720031c400c700031bc00c6e0031b400c6c0031ac00c6a0031a400c6800319c00c6600319400c6400318c00c6200318400c6000317c00c5e00317400c5c00316c00c5a00316400c5800315c00c5600315400c5400314c00c5200314400c5000313c00c4e00313400c4c00312c00c4a00312400c4800311c00c4600311400c4400310c00c4200310400c400030fc00c3e0030f400c3c0030ec00c3a0030e400c380030dc00c360030d400c340030cc00c320030c400c300030bc00c2e0030b400c2c0030ac00c2a0030a400c2800309c00c2600309400c2400308c00c2200308400c2000307c00c1e00307400c1c00306c00c1a00306400c1800305c00c1600305400c1400304c00c1200304400c1000303c00c0e00303400c0c00302c00c0a00302400c0800301c00c0600301400c0400300c00c0200300400c00002ffc00bfe002ff400bfc002fec00bfa002fe400bf8002fdc00bf6002fd400bf4002fcc00bf2002fc400bf0002fbc00bee002fb400bec002fac00bea002fa400be8002f9c00be6002f9400be4002f8c00be2002f8400be0002f7c00bde002f7400bdc002f6c00bda002f6400bd8002f5c00bd6002f5400bd4002f4c00bd2002f4400bd0002f3c00bce002f3400bcc002f2c00bca002f2400bc8002f1c00bc6002f1400bc4002f0c00bc2002f0400bc0002efc00bbe002ef400bbc002eec00bba002ee400bb8 >>> (22*i)) % 4194304

def upperCost (i : ℕ) : ℕ := (0x126823ec95a46d17db534813fefafb8ea043fe931a35620e5e2e74fc3ea450e568c20889e9a20d70e4a3052be16cb80c72421e799d2a82c30b43050292909781ff253952bbf2df6ae9d7cef0665d0f70146dcf9e8583ddc7bc5ef97fae774a650850ebc623220dd205c6669b9914e512171c222aaf6e0c5276765bc2dcef11b6db14a26e6c574a4dbed60710accda6d1817bfb42ed733eb67136c706acb8bdcf24591f2ca073319a13c54061ed7e9336c1561937bd7da54a9242f16c056945ce86cb610b75dd67d6d69e1ad1d5aca0152809581386588aadbbf8c2a556c701a79aa3e897964534875fbbaa4410a08bd43e6b4342a7e9d74ae04eb0a69e709b1cfc4e5531a360c0425a4805c6d4a280ec1be9216329529231e6532c24413df76d483806b1308febd4e6891ebce3d5fa3b68febca4725f7d9d48dc450f7f51a7015f8d23290c1047460f6c22ae8b98c9c9a51629e79bba2a207c4984502680b4c8975a25b3511d72cbf5221a0698fa43eed2f4328757532cc10d951862aa18f463d7c42db13fd2c8531e0bead0944dd86c2106b901f541ca49c620830e1090b10509fd2a72080b3e66240c163cee48107b621e1010d9c4c5a0005f5aa83fbe39f78a7efa7d3370fcefbc6fa9f7d25ff103eb605406e7ced7a0524f8d6fc1319ef82563913db12e89487ae29456ecf4bb2ab6f1e75fd68033cab21924078dba7a8b8f0bc475a19df6c10c653bacfd9b0676d8533a8cecafb27e09d762310dd3aaec663e074df400c2ce8b8a82189cf76c554e39ae1dace472d7131e7ce4b6f645b9c77ee19d038afeb75e670f0776fc4e0e16ee8a9bfc87fe3737b713becc6ef55801f0dcf8be0c99b812252a836c299e79e6d0b5313a8d9176a3099b04eac72b35ca8790a66b2242e580d551d3d3e9a8a5e3ba934d747f996693b1fb770d1818f77f1a12f1501433ef4ba230676c3808a4cdd54c1af999c53748232ff732b2a6584e0daecca21e1be99927a108e83212e2541a63b7feec60c6848fe1b98b3d34d50312daf9cd861e7b83e20c2e980851983eb0e1d030442c85d6601703d010bf4d85a8d97ce18a62e2f60224eb45e4fa221d0bbad044d21759ce0abc2e7b4f17b05c8450f3e4b82a1df0996e906ef322d97f3e0b45ac7bd4590b4b64a93d1679c1f3a42cb9cc299a5904b6d7acb12543b8916098f482b2bdd71d284575094695cadb494dc6159b457caa2b00147b9055962c3b7caa5b307f99530d9610c2a2cecc44853eeb24d04a70024a3414c55e65852957d10d2c5241df5ef4a3a98ac71945aea19ff28801e76445099e370e0a05f8aeac93f1f11e7527b17b3f124efc3e028c9d2d0c0dd938b7452dc26e42467ea4d5f0fd46499df4fb279321ee177126131271044bbb9126b496a3fc56b12bb103bf52541ce7a3a4a1f23b8e89373c77ad12565ea06d24792c0328488c8b0ae0904bf81ef91f08904ff23ae6ccc4846fbfb5cf48d2f36c30918c31998d22e4c6b5764566086f7c8a06f4e8091288e4e2022265e5e3a43e6fd412c870f2a8b390cade027a216222475e425eb35380840420afb906819c71e20a2a6906440dff025988102385439008654bab1fe2a3598c3f6557f7b47e0feff868faa8ea02f1f27acc2923df5b5c9807b2a979c68f4db174b51e6d396bae3c85129b907852a14030ef28389341db6a554b63b1584adcc7573e964c0e980f2db81d0316ddb439ad05bfe872ae778880e3e6df2401c4fc866cc38469e12246fe6e02cd0de614c6c61b9ee74fe236e42f64686d16e8d208d8c274b701aeeeb590a358396f6d06a59cdf6c0d350880041a42d7821c34302548c467b49c9ab0ce1eb04711998c40b3232db199b0c650df73f30c8e1578f718f2f7b42c31933e2cdc627f6262e0c3af6fd83184b973d5c3041f2ff705fd5860890be6ca822e17a4f1c6a22ef89e91d45d439f2d70b932c26e216fe8d10062dabe024ac5abacc5250b43bb8b6a1660a499102c6f0d36e0583bd87728af4bfbffc15c3a2c22e2b37d3090455ce261b88aa5eb849d15237f8b9e29fb13dbc05355fbc110a5752994c14893d34d828c876ee2850f325e5e0a0b110de913f0859e1e27961bc0d44e98f38ab89c0c81279135d07a73626718712f04c530e2ee097764d70d12cbd0304e254c05e5644a0dbdd39092f74db9c123aa8798a242c1fb7c847c76b78e88e689004e11a9c182e8230994caa44581cf9ed089f4254f8111cd76c2a21f1e69d1843608d42f085b16d981109280756820e2942f4c4139086818815bebe32100b27be9a1fd2f581d43f236b0ca87d40412b80f8600e7ce1ec92414483d127a31887920427570f00f0d12a1dbfbe67083b02ccd6f875081cc020e7ea6da7e1cbd3479a038fcf0fc6070faf40b60e002e43b61bbfba4c30370228a1a86d07865620d81e80d161ac4941eec3509a0477869170aa210d03b556a219cc6e71c8331efcecf0654dd2ec70c8ba71fe418dbd9046c31402a12386198c836b0c1485894217ea3b17842f62ca38205ddf7c82c0b9ebd12b4170456ea0c2d9699dd685a45a3cdd0b2b0e3c2c161d613d0c2bcb02836856ad3d1a50aba90a592153c778ff02a08f129685330e66610a49528f3c145ccea320284dcd4fa04fc301b2309df94f87413896df5a826a7fbf4d04c7ee6fc509758721e812b39208d42504241aa8493c9247f090da88b6011e515dbc42362b3c12845fdae95008a624d508111b456eb421d0d2e71842da07e15084249fe921052c9c1f820461f8d403fc4f42e107e041882a0f929a14e41ec36433903cc8ba7a407810551b80ed45a28181d5058594039e0c1c650726367b100e2032fac01be755fee03711ec11c06cbc1449e0d6a8c4e101a7b32a5d83447d55eb0672982e4a0cbab56144191adacc98318a38ac6061bc897f80c0c77f4d417c1b5f3a02edd45fa605c7ea81960b6617080c1678c619e82c4e994720575de6b460ac3bbdb5c153959c03029d51793a052715f4dc0a26bdae9c13fe3b67202759bee2c04d8c2deb0098b50824412ca570e602505802f6048dcdc86608f5e9d5c8119fa7b5b822b6a57dd0444ae7230086492696810818cdcb0206e68ce103fc529c3607d7c2bd140f6b7d83e01e54e71a803ba1fa5b60751c2507c0e60a6aae01c3d396980376d4efba06cd28a4680d595152d01a32b0b9803364c99b4064dd338480c5dbc7a7818471207c02f9dbc36c05d6298bb80b6c93221016655e57a02be1f0d6e055fff5fb80a84b2c9c014a0e3a5e0285df774404f01b738009ab1af0a812e6bdf5d024f3cc142048394879408d22b1940113de2464021af68b46041c605b98083140b8b01056a633c020977debe040f6ff6300818a9eda01022c13e302029a602004029430c807ff23e2c80ff243a8001fcb4dd5203f6302b4c07e61717e00fc08bf2201f66ce69a03e9a57ddc07cc6ffd200f8c671cd01efcdd3f603dc80009007b2cb42680f57fca7a01e97d554403cfaa4b38079a1117880f28b8f1701e354368c03c3aa2db80780c15cd00ef593bc201dd2bafd603b771284807696451b80ec655e6101d775dd0a03abbec2c007519786c00e976810001d1c96a3e03a07e0524073a648bb00e691619e01cbc90b8603948287b407220910e80e37de64701c56cb4e40387bc92740708d326580e078caee01bf6e6630037c0ef4fc06f15eab700dd78fb9501b98cdf78037019ef9806db3660480dab09c3101b3fe90b003655d59f406c45b75500d7db04d101ae67e1ec0359fe847806aec90a180d50a7d7101a8e40b26034f4376dc069885af100d267320801a36a246003440d09600681dc94280cf8a62ad019db305aa0338168c14066aab19680ccbb715001983ac2e8032dfe6660065684ce000ca3361e4019312bc16032304c8e406401093280c758f88c018d82f95e03181edb68062b63b7f00c490ed310187d2b2b0030c6de6200613a40d780c1c54bd801826887f40301d2a89c05fe5552780bf297675017d220d3202f77e0b0c05e90d57800bc70cf1a0177808e8802ec5115b405d344acb00b9dea7b701725edfc202e276c81005bef411900b738925a016d2e2d0202d784fab405a9c0f6b00b48b330001679c565c02cd0add400594f7bbc00b1ba27b001621dbfb402c1c08804057dca91700af172256015cc20d0602b75eca94056952d6800ac7146fe0157b9664602acd17d340554e2fb980aa08a9980152c2a38402a328d7a005411c30900a78d0238014dc60cc60298d5ba3c052d1df5a00a4feb2de0148eade02028f7324a00519874aa00a27d95820143cbb352028549373c0504c26ff80a014d221013ef4e492027b8189c404f19b54f009d86cccb0139f251e002719ff45804de5d69f809b337d67013518db260267695f0804c99fbf70098a0ce1501300cd47c025dc0699804b61cd4a00963ce2b8012b0455d40253f00c3804a2c319d0093cf155f01266e8310024a3516d8048f3aaf180914cca0d012182846602408ed178047c51244008ef834b0011c9a31be0236ef241c0469ca495808ca8995301183ee2f2022e5a567c0458c66e1008a6cadf20113accc380225577900044690732808843de8d010f814564021ca1d3740434f5e8200861c5f29010ae73eb202131ef62804216dedb0083899be501061160140209b0f8dc040f4372e80815712870101a7b55a0200e3436803fd5f081807f1bd52d00fd183aae01f7f2e60403eb520d6007cefe9d000f8a7e3fc01ef1778a003d9a5f29807ab4ca7900f427155201e643534003c782a8000786ae52800efd8da9c01dd5c0dec03b65f1d280764e4fcb00ebaf3fde01d543186003a66c320007440c46b00e775c12801ccae23000395ce471807245110700e36d826601c4c9dd70038573fc280700df3b700df086fc401bbd1b83c03735af1d006de2a46500da9b212801b322b2f803626ca72806bbcc11300d66b6a7c01aae1959803515e2c98069b86fb800d26bafc401a2fff02003423aa178067b3345f00ce76510c019af51abc03325fb6a0065c58f0000ca975e500193487d40032265fbe0063c7b7a800c6860fa8018b1ed7f40312adb118061d50c4e00c2a970f20183470294030366863805fe792f400bee8ce36017b90553002f32e2bb805de4dda300bae5d3940173d66fd402e467e0c805c0a8e4600b716bce4016c3da27402d4fa462005a2f76eb00b3634e2e0164f2f50002c5b8ab7805831cb9e00af6ab794015d06e7cc02b64650f005647c64c00abbafce401558b1a7802a700766805473e4f400a82bba2c014e8825000299484b60052a2ab9d00a44f3f940146a8cfe00289d5e108050dbda4400a0da0cda013f78b288027ae9669004f0cc8f0009d33ca360138c7fd08026d93fb9004d5081970099b35b880131a1dfbc025f7dc0e804b89a64400962dace0012a7caa780251539658049bdd6f50092ad6e3a0123fd4cfc0244c69b3804820c196008f667b82011d552f98023706e0a0046888a37008c42ccc00116b82a38022a5055b0044dc62e20088e81618011057bcc8021d36baf80434467870085b5d7640109b3877c02100d10580419e043400827098bc010372421002035bc5980400456de007f61560200fd15c4b801f6d48ad803e7be183007c31935a00f6e17f5801eaaf800003cecd22d00791614ae00f06eaa1c01dd9cd5a003b5080df0075d6e21600ea240cd801d0a55b48039b0a3950072ac077a00e3e5c79801c4a190980383a823b006fa2fcd400dda3626401b8a445f8036b7ace9006cc3822000d804a4f001ad81cb080355909890069f74b6800d271b78001a1db3068033d4463d0066f4bcce00cc47726001964ce5d00326838e800641f422400c6dd74f0018ac92b48030ecad9d006137438800c0bfe7e0017eebd10002f872e4a005e6684e600bb7ea2700173e1066802e251ef8005ba0ee4400b6009d280169813b9002cd087a200590a3f9000b0a8cfd8015e7d212002b75705200562f610400ab2f4aa40153e3169002a2968fd0053a9b25200a60a2d500149661c08028db21ac005100c3b800a0dbd00c013f23a1780278ad45f004e75c114009b8802e8013495c7280263e4513004be2fa7a00968595a4012ac72c8802505e1bf00496da3d600919940600120f88200023c49e730046f4ed3a008cc28b1c01173917880229c391c0044adb288008816cdcc010dd09cf80216d15cc00424b1bec00836bd8880104c932480204f3e750040015548007ed7234400fb4cc7f801f245d29003dcc0a9e007a651df800f2743d6001e08fdd7003b8e04000075dbb8c800e960330801cefc2870039646d5c0071c10b6000e11d984801bd91339003726eecc006d38d64c00d8a02dc801acc6be800350758300068f9411800d0128370019c3a49800330a998400651153b800c82968c8018bf0d490030f29af20060e10e9800bfc81e90017bb89fd002eebbc5c005cb1598800b7a0b450016b25cb9002cf2b1c40058f2043800afbe0a00015b77f6f002ae70f420055211f0400a8337f90014c8fc20002927b89000514761e800a0d5c520013e150d0002755b1f4004db3e4a80099d80a8801301b37e00258ef758004a2c6f700092a0e04001216003a0023bce8ce0046982254008b6606200113778f0002209e23400434af510008494ebd00105d87a70020589fa2003fe907f0007e0cd16800f8dec5a001eb2e910003c9e72d0007795e71800ec1950f001d1f527800396255b8007120acf000deff5ce001b786bfc00363030ac006afb62a800d310481001a0e495200335d635c00650dc85800c72a53900189202c400304e5e5c00604cbd0800bfe9d2c0017e7506e002f92fb18005ed6968000bcfee5b00178e12c8002eeccdc0005d92bbc800ba8848300173d6d1a002e4fcc60005c68e8f800b8071ac0016e1c378002d8d2b28005aa616c800b4928e5001682e1da002cd78be4005952d82800b20c40f00162c7a34002c274a9c005819357000af9a3b80015da998a002b80274c0056bc3ee000acf0a65001583b8e6002acf140800554ba86800aa1f915001533243c002a4104a0005428c9a000a7909c10014dbdb9a002992c35c0052d4671000a5159ec00148ad5f20028f1080c0051a7905800a282d1900143e2646002845cec80050431de0009fbbaca0013da95b4002782bfa0004eda5f70009d16f79001390fb060026effa44004da6f4c8009a78a28001338066a00264ca8fc004c3672680097b5ada0012e521c80025a3adbc004af35bd80095232890012913b280024f1ca88004982758000925ecbc001231f39600243e01580048306308008fbc26d0011e81eec002396341c0046daa898008d049a000118f9f540022fa08d40045a9d200008ab204c001143c6ae002269638000448937580088579f90010f054120021b8d05400433ca0e80086024a60010a9356800212af30000420db65800837135800105c30c6002097cdb40040e19bc800811aa0600100e4e26001ffc5874003fa50150007ea30b7000fc5f780001f6bfb28003e8b76b0007c7e4e2000f7e57da001ed38de8003d5b5c30007a06694000f27ad48001e3006b8003c218dc00077a1045000ee178a2001daa2164003b1663180075a4fee000ea09df6001d2288140039e930a00073338a1000e55af58001c83dce40038c50a200070e0c52000e0d04b8001befeda8003791dbb8006eb8000000dc09e1e001b5d846c003673c938006c4d9b4000d79757e001ad577240035702e98006a53bdf000d3a65d4001a4915e400343afc40006802092000ced773e0019b856ac00333ceda0006612a3d000cafbe9400193d45580032309b180063e46ee000c6cfff20018b5561800312ccc880061e969b000c2dcb4c00183a1ec80030422dd8005fe90c9000bef4da60017bd837c002f440748005e046f5000baec80400173cd838002e3300d8005c1a1a2000b6efd620016baf0f8002d2542680059d49d8000b2d37c400163a77b8002c352fd0005815a02000af6d2160015d0ae58002b625d100056471ae000ab4037c0015509d1c002a43dac8005415ee4000a70b1e40014c28bf800293318700051eb91a000a2b9e50001438c4d0002839d9f8004ffa94b0009edb6b20013bd5594002739ab90004dfbb7e0009b1cd12001345e25400265f54f0004c6612700097cd0680012dc49000025745270004a7dbd900094265c800126a3dbc0024911be80048af189000903f5300011edb48c0023a729700046c04bd0008c8b394001180f1440022c042f80045070ec000898bbe60011159ffc0021f8605000439491400086032480010a736bc0021131de00041c234700082aaea6001035c18400202c8378003fed67b0007ee0912000fc39450001f4d7908003e39aac0007b7c974000f576d14001e75fa90003caeed9000788d5ca000ef7b3c4001db757f0003afef8b0007552b2a000e90be84001cf2bd60003977639000720288e000e27194c001c1393080037d3b6b0006ef08ec000dc53a08001b58f47000362631f0006b77858000d505aec001a7c262000348f151000682c4c0000ceb6fb40019b2dfb00032f6304000651e022000c8226880018d50d7000313473d00061dc48c000c2a073c001821aee0002fdf0690005f430e2000bcbac0000175e2878002e6131b0005bfdc50000b6b02cc0016a54600002ce974d000594d0ac000b1369880015ebd390002b958fb000567ba0e000abf124000154f04e8002a5d12600053f0e68000a66db0400149f66700028f7dd800051381ca000a11ebc40013ddd8280027681110004e29a3a0009b3f09c00134211900026245400004b89e9c000957cf7400128a7f400024c45f400049105fa00091312180011f7c4a0002399d21000469625a0008b560fc00114d8240002246ed500043e67c4000867fdbc0010a9bbd8002101008000415de2a000815c08c0010128158001fc7bba0003ee23900007c9cf50000f6edf00001e949ec0003caffec000786ec00000eecd858001d8c1980003aad54200073e0ac4000e55e5f0001c4e4ce00038111b40006e991ac000db663a8001b2de0000035d34180006a69c68000d25d940001a0e2b3000337578400065b5340000c9b26d00018e9be8000315bde6000615dc0c000c0e28700017d181c0002f238500005cf50e0000b74a2400016ba4d10002cd8fc000058a5db4000af0dbd80015a49870002ad9d2400054d6474000a77c9580014b3f3700028d3c8c0005094d500009f07b100013a6d6e00026f70ee0004ca902000097180b80012a0f2500024dac6000048e8aec00090a96180011d97500002369eb000045c3f9c00089b3fa00010f3783000216ab2200041cd080000821915800100aab80001fa538a0003e5ab4c0007a95718000f2446e0001ddbaf60003acea240007453498000e511a10001c40b5a00037bfee40006e9fe00000dc40c40001b5089600036520400006b888c8000d5989f0001a8c048000348bfb4000689bf88000cf49f900019bb1fe00032dd2240006503478000c89a1500018de538000315338c00061b6758000c1533400017fdc740002f93e040005e59440000bbc78c0001745c260002e259680005b9d300000b4bf2b000166cc620002c755e000057ea408000aef185000159791e0002ae8d500005529ad0000a9745e00014fdfca00029b6ea800052e4578000a480350001460578000285431000050216480009e5f12000139663400026dce800004d3552800098c4ad00012f136600025940e40004a8c1f80009415840001248c1a000245174800047d6ed00008e4aa10001196d5200022e24bc00045159b000089327b00010eea08000218712c0004231aa0000830e1b000103754400020264a00003f749880007dfa760000f89dfe0001ecce140003d0cc5800078a3930000ef76300001d640900003a6c14000073c5ae0000e569680001c7fee0000384be000006f5e870000dd00180001b5294c00036212c80006b10200000d3bf4e0001a370b400033d79a00006683fb0000cab5040001921d1c00031b0a700006213560000c234b80001808b880002f81f480005e382e0000ba396a00016e28fc0002d6122000059ac0b0000b0912800015eae600002b4d4f8000558b660000a8fbda00014c96d80002920de000050ee050000a0b01200013d4d4000026f0ad00004d04e000009778d200012b8bbc00024e17b800048c8be00008fe78800011b673000023156880004514d900008846c000010bbca400020de99000040d0f900007f8a020000fd85100001f2ca600003db59100007922340000eebd840001db7b180003b0f96000075df6e0000ebbedc0001d581c80003a70db000073e4be0000e74b400001cc9e90000397463000072aa080000e459980001c7b93800038f727000071b0100000e1eb6c0001c1e6e800037feff00006fc0400000dd93900001ba31280003708c700006dd4500000dab4280001b4745800036701c00006ce0380000d854bc0001afb780000359c6300006ac04a0000d417e00001a64fd000034ac0b000068e09a0000d149f80001a0b80000033dba2000067058a0000cd1e9c0001968d580003296cd000064b81e0000c885c400018e4da0000318f56000062e46e0000c554a0000188d95000030fe3b000061fc760000c385b00001853f70000306e90000060a3e20000bff11000017efe280002fdfc500005f86cc0000bdb9e4000179afd80002ee16e00005d52600000ba348400017389100002e553300005c032c0000b7971c00016e50400002dae5900005aee360000b56e3000016924700002cedb00000596de40000b194140001609a400002bc1bb00005783760000ae9ab000015aad780002b3ac00000560a040000ab3d90000154cf300002a49d90000545e740000a7e87000014e28f0000299040000052ebc20000a56e4800014938a000028be5800005114340000a157f0000141dfe800028220e000050105e00009f524400013d089800027540600004e0e5200009bb668000136a0d800026d41b00004d42ba000099bafc000131e208000263c4100004c1406000098280c00012ec02800025a62700004a85560000944434000126fc7800024ae31000048f9e60000912f5400011f4ec800023d16a000047721600008dc0780001193b08000232761000045ee4600008b7c50000114b8b80002267390000449eb40000887ef000010ec3f800021c0d0000042f3e600008589900001099b30000211bf70000420930000083b524000106b05000020a7ac0000414f58000081e6380001025c800001fefd400003f566e00007df6640000fa80d80001f22bd00003dbdc000007b7b800000f643080001e851400003cdd6a000079085c0000effad00001de92b00003b215e0000753a080000e9c4180001d388300003a454800007384dc0000e5adc80001cb5b9000038e9b800007126f80000e0f6000001bde73000037922800006e249c0000daf5480001b1f1c000035bf7e00006ad6840000d5ad080001a8bc3000034edc800006988540000d11ec00001a0f29000033cbd600006745700000cd42f0000197f80000032d6420000650a0c0000c8d02800018f1a7000031bb1000006376200000c50c580001879ad0000307c20000060a9040000c0b4100001802d300002f68ae00005de6a80000bb3158000172bde00002e0a4000005adf900000b52528000167e4700002cd65000005914280000b1905800016320b00002c189a0000579abc0000acdd9800015890400002aecca0000558f580000a8ced00001519da000029ea3800005341f80000a56000000147573000028a26a000050fc980000a0d94000013f74a000027a71800004ebfb800009d7f70000136932000026af2600004c8b98000099173000012ee9900002597b600004aa4f4000094bff00001275a0000024c902000049098c0000907b3000011fe77000023fcee000047736400008ddad800011894e000022aee2000044d94c00008826b000010f467000021c81000004390200000859a580001082be000020e53e0000414a040000821410000103287000020650e000040ca1c00008114c00001012ad000020255a0000404ab400008095680001002d200002005a400003f8cb000007f19600000fe32c00001fc65800003f8cb000007f19600000fd37100001f877400003ed01c00007d22c00000fa45800001f296200003dd5ac00007bab580000f756b00001ecba800003d975000007b2ea00000f65d400001ecba800003d975000007ab2a80000f565500001eacaa00003d595400007ab2a80000f46ea00001e6f0600003cde0c000079bc180000f18cd00001e319a00003c25e800007756e00000eeadc00001db72a00003b314800007662900000ecc5200001d98a400003af47c000075e8f80000eadf400001d3d9a00003a7b34000074f6680000e9ecd00001d1f6c00003a3ed800007405380000e719c00001cc52a0000398a5400007314a80000e539a00001ca7340000394e68000071ade00000e35bc00001c6b78000038d6f0000071ade00000e26e100001c301400003824dc00007049b80000e093700001c126e000037e9d000006fd3a00000debb900001bba04000037393c00006e72780000dce4f00001b9c9e000037393c00006e72780000dbfb400001b623a000036c47400006d14700000da28e00001b280e000036501c00006c2c400000d858800001aee22000035a27800006b44f00000d5a3300001ab46600003568cc00006a5ea00000d3d7900001a5e44000034bc8800006979100000d20d700001a41ae000034835c00006906b80000d129c00001a08ca0000341194000067b1b00000cf636000019d01e00003367b00000665e680000ccbcd0000197b6c000032f6d8000065edb00000cafab0000195f56000032beac0000649d680000c93ad000019275a00003216e80000642dd00000c85ba000018d3d8000031a7b00000634f600000c5c110000189c74000031019c00006194c00000c24cd0000182e0c0000305c180000604a380000c0947000017f72000002fee4000005fdc800000bede5000017dbca00002f810800005f02100000be042000017c08400002f810800005e95980000bc528000017543400002e725c00005ce4b80000b8f1c0000171e3800002e3c7000005c78e00000b81b1000017036200002e06c400005c0d880000b81b1000016e8b400002dd16800005b38580000b670b000016ce1600002d9c2c00005b38580000b670b000016ce1600002d9c2c00005b38580000b670b000016ce1600002d673400005ace680000b4c91000016992200002d324400005a64880000b4c91000016992200002d324400005a64880000b4c91000016992200002d324400005a64880000b4c91000016992200002d324400005a64880000b3f650000167eca00002cc8ec00005991d80000b323b000016647600002cc8ec00005991d80000b323b000016647600002cc8ec00005991d80000b251b0000164a3600002c5ff4000058bfe80000b17fd0000162ffa00002c5ff4000058bfe80000b17fd0000162ffa00002c5ff4000058bfe80000b17fd0000162ffa00002c2bac00005857580000b0aeb00001615d600002bf774000057eee80000afddd000015fbba00002bf774000057eee80000afddd000015fbba00002bf774000057eee80000afddd000015fbba00002bc36c00005786d80000ae3db000015c7b600002b8f6c0000571ed80000ae3db000015c7b600002b5b84000056b7080000ad6e1000015adc200002b27ac0000564f580000ac9eb00001593d600002b27ac0000564f580000abcfb00001579f600002af3ec000055e7d80000abcfb00001579f600002ac04400005580880000ab011000015602200002ac04400005580880000aa32d000015465a00002a592c000054b2580000a964b0000152c9600002a592c000054b2580000a964b0000152c9600002a592c000054b2580000a964b0000152c9600002a592c000054b2580000a964b0000152c9600002a592c000054b2580000a964b0000152c9600002a592c000054b2580000a964b0000152c9600002a592c000054b2580000a964b0000152c9600002a26140000544c280000a8985000015130a00002a26140000544c280000a8985000015130a00002a26140000544c280000a8985000015130a000029f32c000053e6580000a7013000014e026000029c04c00005380980000a635f000014c6be0000295ab4000052b5680000a56ad000014ad5a0000295ab4000052b5680000a56ad000014ad5a0000295ab4000052b5680000a56ad000014ad5a0000295ab4000052b5680000a56ad000014ad5a0000295ab4000052b5680000a56ad000014ad5a0000295ab4000052b5680000a4a110000149422000029284400005250880000a4a110000149422000029284400005250880000a3d7d0000147afa000028f5f4000051ebe80000a30ed00001461da000028c3b400005187680000a30ed00001461da000028c3b400005187680000a246500001448ca000028919400005123280000a246500001448ca0000285f8c000050bf180000a17e30000142fc60000285f8c000050bf180000a17e30000142fc60000285f8c000050bf180000a17e30000142fc60000282db40000505b680000a0b6d00001416da000027fbec00004ff7d800009fefb000013fdf6000027fbec00004ff7d800009f28f000013e51e000027ca3c00004f947800009f28f000013e51e000027ca3c00004f947800009f28f000013e51e000027ca3c00004f947800009e62f000013cc5e000027674400004ece8800009d9d1000013b3a200002735dc00004e6bb800009cd770000139aee00002735dc00004e6bb800009cd770000139aee00002735dc00004e6bb800009cd770000139aee00002735dc00004e6bb800009cd770000139aee00002735dc00004e6bb800009cd770000139aee00002735dc00004e6bb800009cd770000139aee00002735dc00004e6bb800009c137000013826e00002704dc00004e09b800009c137000013826e00002704dc00004e09b800009c137000013826e00002704dc00004e09b800009c137000013826e00002704dc00004e09b800009b5070000136a0e000026a36400004d46c800009a8d900001351b2000026a36400004d46c800009a8d900001351b2000026a36400004d46c8000099cb5000013396a00002672d400004ce5a8000099cb5000013396a00002672d400004ce5a8000099cb5000013396a00002672d400004ce5a8000099cb5000013396a00002672d400004ce5a8000099cb5000013396a00002672d400004ce5a80000990a5000013214a000026429400004c85280000990a5000013214a000026126c00004c24d800009849b0000130936000025e25400004bc4a8000097895000012f12a000025e25400004bc4a8000097895000012f12a000025e25400004bc4a8000097895000012f12a000025b26c00004b64d8000096c9b000012d936000025b26c00004b64d80000960a7000012c14e000025829c00004b05380000960a7000012c14e000025829c00004b05380000960a7000012c14e000025829c00004b05380000954bf000012a97e00002552fc00004aa5f80000954bf000012a97e00002552fc00004aa5f80000948df00001291be000025237c00004a46f8000093d030000127a06000024f40c000049e818000093d030000127a06000024f40c000049e818000093d030000127a06000024f40c000049e818000093d030000127a06000024c4d400004989a8000093135000012626a00002495ac0000492b5800009256b0000124ad600002495ac0000492b5800009256b0000124ad600002466a4000048cd480000919a9000012335200002466a4000048cd480000919a9000012335200002466a4000048cd48000090df1 >>> (39*i)) % 549755813888

def safeN (i : ℕ) : ℕ := (0x2ded096d661b5b275a58b2cec37655d9b1adad8565abeaef5d528ada74d65322ae935554cfa9a4e54519e9e89d4d45ba59d4524f328e77745396a19b0d04cfe7e6733d3099d95a4e4b266e5573525d999384c48b65e4292d1e8958e24a46a64e2f52516291883c844763e1e71d0b58d85a4641162e08314fe1897e3c43f921df5d0cf7a857a9423c7e0ddbf04ed981755403a6e01aa1005337fe873fd4ddfda14fe5157ee73bf53c1f99aafc4be7de723ed339f597efa4967ce533e51d9f1906f84887be32bdd19ded898f644a7ae2d3d5151e9858f444579e1fbcd0d1e584cf243178e123c5065e17daf03d177de4bbcf19dd76cee3a876dc93b4ea1d971aec36d75dc8bacde9d56c0ea35b74db1ba4da5d1694e832c73d96b9cc8dcd63ee631972d8c394bf5c95cee42f071d7038cb55c55e2e22e270d65384bb1c153ce029d6fd4637cab5bd538de28e6ed35b749ddb94badc2716dd2936c9b9b5488da22c6cd1db6491db1440d82276bd1435c7ddad378d61de6acf4b54709a939ed41c269ccfb4c6dda530cd218368cb8b44599a12b6d013c67ca9b3c5219d274ce12d66c7fb34455991e0cc11065c7db2c3a9951d4ca0d664c61b243859116cc808f63c48b1c2718d110c609462c433141d989084c406561c2d30c1558508cc202c60c0e30401580fdebfff65fbfaafbf197cf88bdfca5ebdaaf3eed78f38bbf985dbc8aebdd574eccb9f4b5cba4ae3cb170e28b7f335bb9dadbc1d6ce12b5f115ab7e2d3c1168de6b3ef559b64acbb2164d7ab1ec058b57ac3ad560d2eafe8857b432bba4d5cd1aade8656b4e2b38ed58c9eabe4855b06aab86954c72a9e1354b10aa37a150c06a7df453afaa9b75d4cbb2a5dca52ae3a936dd48b16a3d9051ac8a8b66944acaa1d4d50aaaa8357540a769fd374fa93a7b4753ca329dce74ea79a733b9389ea9bcbc4da5da6b2e93496c99ca74ca60a632393093297c864ba52a5b19d2c8b295c594aa1c2530b92886093c3649a04a4afd9247c691bd6489e4a42f052076e8fbd7479de23aeb91c7188db9a469d8a32e6d187368bb89459bd22ad55146ae89b6a449a5a22c991063287b1c43988a1ac890c60285b0a42986212bf5085aa83ada4196ea0ab450459281ab940954202a65005127fa653f93d1fa924fc4c47da373e9179f2880f84387ba0e3d90b9ea7e8f440079a113c8fe1e2744f03ce779c03b8cf9da6c8ec316759883a8cb9d25c0e82d6739533989a9ca4cce426a71917388779c2424e02226f8f2378629ba380dc1b06d8c03685c1b226cd813a6b88c358431aa1c4d40cc69865348311a21a8d0092678413381819a098cc02865810327f5191f78c8006637e8317e9189f34c3f78617a7307ca981e84bff305f77b2f7c7179da4bbeca5d7592e7a5971d84b7ea05b73f2d7a6169c3cb3e08596ff2c775961b34afde8576cf2b75b159a70abd5e556b02a74b151a68a7cf25367729735949988a3cca51644287229419309fc3c4f621277081398609bc1a4d5d5266f793173897b664b58c256cd92963493b004957f246b31215b88fa8847556236a31194e48ba58455372269b11141c879f8434fa21679109378839aa414bd206579012707f91c3f47e1f64f8f91ec7b8de3d4781e6258f110c778703b4591d6128e905473830394011c60c8e10786f7ea373f21b5e88d8eb06b762353a91a5ca8d0e706771e3338a195be8c8e08636dc31373185a50c0cf85f6222f338175910b8c705b5ec2d31b1656c0b0b5c575a62b2a9155550a8a8c535382929a145430a09d4504ea28275140db8a02984ff5c27ea513ed609f2e84f75a27aaa13cd289e28c4ef48276a613ace89d27c4e738272a3138ce89c2944df4826e9f136d389b2844d75826aa2134ca89a2844cf36266a1132cf09927c4c73a26293130cc8982304bf2025e8e12eca8971f84b6f625a8312cc20961e84aee62567f12abf0951fc4a6fa2528c128be89420049eea24e82126bf8931e0496fe24a73124b90921c048ec62466c122b5891188486c624255120b209016847e9a23e5211ea608f1244768423a4a11ca388e0f446e962364d11aa288d0f846668232351189608c08445e4e22e2d1169708b0784564c22a101149288a06044e4e226211129388904c446362221a1108b88802c43e0e21e0d10e860870304361621a1110c7f88601442de4215fc10a7d084fc4425ec211f310877083ff441dde20ddc1067b882fe8415e0209f710478081ff440dd6205e91027a880fa8405da201ea1006f87ff883fdb21fddd0fe6987ef483f5b41f9cf0fc6a87df283ed821f5c00fa6507cf1c3e5701f1cb0f85e07bee43dd641edb40f65f07aedc3d55e1e9ae0f453879e943cd581e5b20f256078eac3c5441e1af0f04d077ebc3bd401dda80ee4f076e5c3b5361d9a00ec51875e643ad341d59b0ea48874e703a53a1d1920e848073e2c39d121cd740e63f872e10394f61c9720e439071d9838cd21c5670e22b070d64384c81c1620e03806fd8437cd41bd610de3206ed5c374ba1b95a0dc2c06dd5c36caa1b55b0da2506cd403649c1b1530d82186bd4435c881ad500d62786ad083548e1a94a0d423069ce834c701a5320d219868cb83446e1a12d0d00f067c8433c3e19d130ce10066c7833442199210cc0e065c9432c4c1951a0ca10064c8832434191230c80b863c6831c2618d050c609862c303141a188ff0c402061c0030bf0184f80c1fc860bf0303f8180f10bff805fbb82fbf217ce40bdf585eb702f3ce178e50bbf505db842ebd0174d70b9ec85cb682e3ba170d80b7e705bb442db9016ccb0b5e885ab502d39e168cb0b3ea859b242cb8c164d10b1e8058af82c374160b50afdf057af82bb8a15cc80addc856aa42b36e158cd0abd9055ad42ab4e154b60a9d3054aa42a34a150ae0a7d1853a8429b4814ca80a5d3852aa4293321488d0a3ca051a6428b10144950a1c28509f4283081407c09fbe84f9fc27ae213c7709db784e9ac272da1386f09bb584d9b026ab813463099b484c954262ac1305b097aa04b94825a9a12c48095a584a908252901284a093a384992024a7c1244b091a7048920242801204608f9d0478f023a8e11c3c08d9e0468c42326e1182c08b9204588422a3e1141c089920448682225a110160878d84386021a2210c0a0858f04282c2123c108170838a04184020a081040e0818604082c2020c0fff807f8283f7d41f9ec0fbf707d7a83e8041f1f00f7f207b7703d7b81e9d20f3eb0797183c7bc1e1c60efde0777283b7781d9ca0ebdf0757203a7781d1c20e7d50736b8397501c9b20e3c80716b03874c1c19e0dfca06f650376f41b9820dbbe06d608366ec1b17c0d7b206b560356bc1a95a0d3b1069588346801a1440cfa506752033654199380cba60654e8326481910e0c78b06347831638189280c38206141030614181160bf8205f3f02f5dc178ea0bb6d05d3702e5cc170e40b77005b3302d598168ee0b3690593802c59c160bc0af640573102b5dc158ae0ab5c0553082a540150b60a75405329829520148a40a344051208284f81408409f3904f208274f81387609b3e04d1e8264dc1304c0973604b1b0254c01284a0932b049138244a01204208f240470f82345c1183808b1c0450e02248011040087180430c021428108040830d041080203f0101f8080ce040468201201002007fcd03fc701fd200fe1607ec703f4201f9040fc0807db903ebb81f4f40f9fc07cc403e4381f0fc0f7fe07bc103dbf01ecec0f60407aba03d3a01e8d00f3f6079b803cb801e4c40f1ee078b903c3a01e0c00efd8077aa03bb601dcb80edd6076ab03b3281d8a40ebd20759f03ab281d4740e9ca0749f03a2f81d0900e7dc073a3039b181cc700e5c8072990392f01c8840e3b60719e038b101c4780e1b80709a0382f81c0680dfb806fa0037ae81bc8c0ddc406ea00373181b85c0dbc206da0036b201b4800d9be06c9d0362f01b0780d7b206b95035aa01ac700d5c006a9b0352901a8580d3ae06993034ab01a4580d1a2068900342881a0540cf9e06790033aa819c400cd980668c033260198240cb9606588032a40194480c99e0648a0322581903c0c79206385031a1018c180c57c06283031228188080c38a06180030a30183fc0c184060870301e81800c0bf8605f8102fa2017c0c0bd8205e7d02f1e8177e00bb7405d8202e9e0173f80b98205c7d02e1b016fdc0b76c05b7802d9b816bcc0b56c05a7502d190167bc0b3640596902c978163a80b1580586702c13015f9c0af4c0576c02b8f815b8c0ad440566802b1381578c0ab440556602a900153680a9300545702a09814f740a7200535d0298c014b6c0a52e0525e0290e01477c0a3400515d0288d0143780a1380505e0280f013f6c09f3c04f5a02789013b5009d2204e550270a01374809b1a04d510268681334c0992404c4c02608012f5c0971404b4c02589812b200951004a47024ff81271c093060494502481812300091020484402400811f1808f04047440237f811b1008d0004646022fd8116e808af2045390227e0112dc088ee04433021f9010ed8086e6043380217a010ac4084e00422a020f90106c0082f204131020778102cc080ee0402e01ff800feb007eec03f3201f7d00fad807cdc03e2e01ef980f69c07ad203d2e01e7600f2bc078d603c2b01df780eea0076c603b2d01d7300eaa0074c003a2401ced80e674072b80391f01c6c80e268070a20382001bef80de8006eb80371701b6c00da6006cbc0361a01aee00d66006a9e0351101a6900d228068b003410019e800ce40066a20330e0196700ca34064a803208018e500c634062980310b0186580c2200608802fff017e180bde005e7a02efa0176080b9e805c8a02e01016de80b5e805a7402cfe0165c00b1e80587e02bf8015dd80add00567602af60155c00a9cc0546c029ff014da80a5e00526e028f90145c80a1dc05062027f4013d7809dc804e64026f50135b0099a404c5e025f2012da8095cc04a66024e80125680918004846023e0011d1808d8804650022e3011510089800443e021e6010d080857c04248020dc0104f0081700408e0202a01002007f9803f8001fa500fc2807d7c03e8c01f1f00f81007b7403d8801ea300f4080798403c8001e2000f0280778c03b8601da600ec000758003a8201d1b00e820073880398001ca700e3f0071980388601c2400dff006f800377c01b9b00dbc806d600367801b1600d7c806b700357801a9700d3d0069600346e01a1700cf880675c033640199400cb9806558032660191500c7780634c031620189500c3a806158030640181800bf8805f5802f6a0179200bbb005d3402e740171500b7a005b5002d5a0168f00b3880593402c5a0160b00af580573002b540158900ab480552c02a4e0150500a7400531c0294a0148600a310050fc0284c01402009f0004f180274001380009af804cf402644012fd00972004af802534012810092e8049040243c01200008f00046f4023420117b008ae8044e802238011000086f004310021360107e0082c0040ec0207601035008180040a002038010140080500402001ffc00ff7007f7003f9001fba00fd5007e5803f0001f7400fb2007d5803e7c01f3800f92007c6003e0801ef600f72007b5003d7401eb000f4d007a3803cfc01e7200f3200794003c8401e2e00f0f00783003c0001dee00ef300775803b8c01db400ed400766803b1401d7600eb400756003a8401d2e00e8f007440039f401cf200e710073300396c01caa00e4c007230038fc01c6c00e2d0071180387801c2a00e0c007010037ec01be200de9006f080376001ba200dcb006e38036f001b6200dac006d100366801b2400d89006c20035e801ae600d6b006b200356c01aa200d47006a18034ec01a6800d2b0069100346401a2200d08006808033f0019e600ceb0066f80335c0199e00cc90065e8032dc0195800ca40064d0032580191c00c860063f0031d8018d800c69006300031540189c00c4a0061f0030e00185a00c27006100030580181a00c08005fe802fe0017dc00be7005ef002f540179800bc2005de802ec40175200b9f005cd002e500171800b84005bd802ddc016d800b61005ae002d480169200b440059c002ccc0165e00b270058e002c440161600b050057c002bc8015d400ae10056e002b440159600ac20055d802ad40155e00aa30054e002a4c0151200a840053d0029cc014d200a610052d0029400149000a400051c8028c40144800a1e0050a8028400140e009fe004f90027b4013d0009dd004eb80273401394009c0004dc8026bc01350009a0004ca002630013040097f004bb8025b8012c400960004aa002530012880093b0049a8024b8012480091c0048a0024300120c008f80047a8023a8011cc008d90046980232c01188008ba004598022a4011400089b00449802218010fc00875004370021a0010be0085a004288021240107800835004180020980104c00825004128020880103e0081d0040e80206801030008140040a00203c0101e0080e004060020240100e008030040080200000ffc007fe003fd001fe000ff0007f7003f9801fcc00fe0007ee003f5801fa400fca007e5003f1001f8000fba007da003ec001f6000faa007d1003e8801f3c00f98007cc003e5001f2400f90007c6003e1801f0000f7e007bc003dd001ee800f6e007b5003d8801ec400f5a007ac003d5001ea400f4e007a3003d1801e8000f380079c003cd801e6000f2c00792003c8801e3c00f1e0078c003c5001e1800f0c00782003c0801dfc00efe0077c003bd001ddc00eea00771003b8001dbc00ed80076b003b4001d9c00ec800763003af801d7800eba0075a003ac801d5c00ea600752003a8001d4000e9a0074a003a4801d1c00e88007410039f801cfc00e760073b0039b801cd800e680073400398001cc000e5a0072a00394801c9c00e440072200390801c7400e3a0071a0038b001c5800e2a0071100388001c3800e1a0070b00385001c2400e0c0070500381001c0400dfe006fb0037d801bdc00dee006f400379001bbc00dd8006ea00374001ba000dd0006e400372001b8400dbe006db0036d801b6000dac006d300367801b3c00d96006cb00365001b2800d92006c800363801b1c00d8c006c600362801b1400d8a006c500362001b1000d86006c300361001b0800d82006c00035f801afc00d7c006be0035e801af400d78006bc0035d801aec00d76006bb0035d001ae800d72006b80035b801adc00d6c006b60035b001ad800d6a006b50035a001ad000d66006b300359001ac400d60006b000357801abc00d5e006af00357001ab800d5a006ad00356001ab000d56006ab00355001aa400d50006a800353801a9c00d4e006a700353801a9800d4a006a500352001a9000d48006a400351801a8c00d44006a200350801a8400d40006a000350001a7c00d3c0069e0034e801a7400d3a0069d0034e001a6c00d340069a0034d001a6800d34006990034c001a6000d2e006970034b001a5800d2a0069400349801a4c00d240069200348801a4400d200068f00347001a3800d1a0068d00346001a3000d160068a00344801a2400d120068900344001a2000d0e0068600342801a1400d080068400341801a0c00d060068300341001a0800d020068100340801a0400d02006800033f8019fc00cfc0067e0033e8019f400cf80067b0033d0019e800cf2006790033c0019dc00cec006760033a8019d400ce8006740033a0019cc00ce400672003388019c400ce000670003380019bc00cdc0066e003370019b800cda0066d003360019ac00cd40066a003350019a800cd200669003340019a000cce006670033300199800cca006650033200198c00cc4006620033080198400cc2006610033000198000cbe0065f0032f00197800cba0065d0032e00197000cb60065b0032d00196800cb2006580032b80195c00cac006560032b00195800cac006550032a00195000ca8006540032980194c00ca4006510032800194000c9e0064f0032700193800c9a0064c0032580192c00c940064a0032480192400c90006470032300191800c8a006450032280191400c88006430032100190800c8200641003200018fc00c7c0063e0031e8018f400c780063c0031e0018f000c760063b0031d0018e800c72006390031c0018dc00c6c006360031b0018d800c6a006350031a0018cc00c6400632003188018c400c6000630003178018b800c5a0062d003160018b000c560062b003158018a800c5200629003140018a000c50006270031300189800c4c006260031280189400c48006230031100188800c42006210031000188000c400061f0030f00187800c3a0061d0030e80187400c380061b0030d00186800c32006190030c00186000c2e006170030b00185800c2a006150030a00184c00c24006120030900184800c22006110030880184000c1e0060f0030700183800c1a0060d0030600182c00c140060a0030480182400c12006090030400182000c0e006070030300181800c0a006040030180180c00c06006030030100180800c0200600002ff8017fc00bfc005fe >>> (21*i)) % 2097152

def starts (i : ℕ) : ℕ := (0xf4240b87158a5b7690635064d3e47c30b4b26bad1ecbf18bcc14185106f20d8bf0b4a3097f80808e06d6505df90515d046c503e2f036d9030cc02bac02733023630204801d8101b0b018f00170f0156a01403012bf011a2010a100fcf00f0000e4000d9300cfa00c6d00bf300b7c00b1200ab400a5b00a0e009cb0098d0095500925008f7008ca0089c0087600852008310080f007e9007cb007b0007960077b0075e007480073500723007170070b006f9006eb006dc006cc006c0006b2006a80069a0068e00687006820067c006750066e006660065d006550064b006450063f0063b00637006330062f0062c0062800624006210061f0061e0061c >>> (20*i)) % 1048576

def witness (i : ℕ) : ℕ := (0x8d485d8027bf78e76a74f7256a76475fd5c359557255553b4ef4b24804564344173ff3eb3d93ca3bd3a739438337436735c3523493423303162fe2e92d62c52b62a729a28e28327a27126a26325d25825224c24824323f23021e20f2021f51e71d91ce1c41bc1b61af1a71a019719017a15e1471281141080f90f00e30d40c40b20a009008507c07206a06405e05705004804103e03a >>> (12*i)) % 4096

def primeFloor (i : ℕ) : ℕ := (0xa60000f400016a00022000033a0004f00007b0000c000012e0001e00003080004e8000808000d48001620002500003e80006a8000b700013c0002280003ca0006b4000be8001530002640004500007e0000e50001a4000304000598000a7000136000244000448000810000f40001ce000370000688000c80001800002e0000588000aa00014800027c0004d0000970001260002400004680008a00010e000214000410000800000fba001eca003c9800778000ebd001d1a0039180070b000deb001b900036b0006c9000d6b001aaa0034d00068b000cfe0019b400332400651000c8a0018f40031bc00631800c5900189a0030ec00613000c1a001806002fe4005f8000be50017be002f64005e9000bcd00178c002eec005d8800bb100175c >>> (23*i)) % 8388608

def steps : ℕ := 2342
def groups : ℕ := 100

end KurkovGrid

namespace KurkovGrid
open KurkovGame
open ColtonTables

abbrev point (i : ℕ) := points i
abbrev upper (i : ℕ) := upperCost i
abbrev safe (i : ℕ) := safeN i
abbrev first (i : ℕ) := starts i
abbrev key (i : ℕ) := witness i
abbrev floorP (i : ℕ) := primeFloor i

abbrev timeGood (i : ℕ) : Prop :=
  let x := point i
  let y := point (i+1)
  let lp := piLoTbl x
  let hp := piHiTbl y
  let c := if y = x+1 then upper i else upper (i+1)
  x < y ∧ y ≤ 14090240 ∧
  (i+1 < steps → safe i ≤ safe (i+1)) ∧
  upper i + (hp-lp)*(y-1) ≤ upper (i+1) ∧
  c ≤ bank x (x/2+1) (safe i-lp) ∧
  c ≤ bank x ((x+1)/2+1) (safe i-lp)

abbrev groupGood (i : ℕ) : Prop :=
  let l := first i
  let u := first (i+1)
  let k := key i
  let T := point k
  let z := floorP i
  k < steps ∧ l < u ∧ u-1 ≤ safe k ∧
  piHiTbl T + 2 ≤ l ∧ piHiTbl z < l/2 ∧ z ≤ 14090240 ∧
  net T (T/2) (u-1-piLoTbl T) + upper k < (z+1)*(l+1-l/2)

def allBelow (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => allBelow f n && f n

private theorem below_of_true {f : ℕ → Bool} {n : ℕ} (h : allBelow f n = true) (i : ℕ) (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
    by_cases e : i = n
    · simpa [e] using h₂
    · exact ih h₁ (by omega)


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times0 : PLift (allBelow (fun j => decide (timeGood (0+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times32 : PLift (allBelow (fun j => decide (timeGood (32+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times64 : PLift (allBelow (fun j => decide (timeGood (64+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times96 : PLift (allBelow (fun j => decide (timeGood (96+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times128 : PLift (allBelow (fun j => decide (timeGood (128+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times160 : PLift (allBelow (fun j => decide (timeGood (160+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times192 : PLift (allBelow (fun j => decide (timeGood (192+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times224 : PLift (allBelow (fun j => decide (timeGood (224+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times256 : PLift (allBelow (fun j => decide (timeGood (256+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times288 : PLift (allBelow (fun j => decide (timeGood (288+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times320 : PLift (allBelow (fun j => decide (timeGood (320+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times352 : PLift (allBelow (fun j => decide (timeGood (352+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times384 : PLift (allBelow (fun j => decide (timeGood (384+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times416 : PLift (allBelow (fun j => decide (timeGood (416+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times448 : PLift (allBelow (fun j => decide (timeGood (448+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times480 : PLift (allBelow (fun j => decide (timeGood (480+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times512 : PLift (allBelow (fun j => decide (timeGood (512+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times544 : PLift (allBelow (fun j => decide (timeGood (544+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times576 : PLift (allBelow (fun j => decide (timeGood (576+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times608 : PLift (allBelow (fun j => decide (timeGood (608+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times640 : PLift (allBelow (fun j => decide (timeGood (640+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times672 : PLift (allBelow (fun j => decide (timeGood (672+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times704 : PLift (allBelow (fun j => decide (timeGood (704+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times736 : PLift (allBelow (fun j => decide (timeGood (736+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times768 : PLift (allBelow (fun j => decide (timeGood (768+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times800 : PLift (allBelow (fun j => decide (timeGood (800+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times832 : PLift (allBelow (fun j => decide (timeGood (832+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times864 : PLift (allBelow (fun j => decide (timeGood (864+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times896 : PLift (allBelow (fun j => decide (timeGood (896+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times928 : PLift (allBelow (fun j => decide (timeGood (928+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times960 : PLift (allBelow (fun j => decide (timeGood (960+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times992 : PLift (allBelow (fun j => decide (timeGood (992+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times1024 : PLift (allBelow (fun j => decide (timeGood (1024+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times1056 : PLift (allBelow (fun j => decide (timeGood (1056+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times1088 : PLift (allBelow (fun j => decide (timeGood (1088+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times1120 : PLift (allBelow (fun j => decide (timeGood (1120+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times1152 : PLift (allBelow (fun j => decide (timeGood (1152+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times1184 : PLift (allBelow (fun j => decide (timeGood (1184+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times1216 : PLift (allBelow (fun j => decide (timeGood (1216+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times1248 : PLift (allBelow (fun j => decide (timeGood (1248+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times1280 : PLift (allBelow (fun j => decide (timeGood (1280+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times1312 : PLift (allBelow (fun j => decide (timeGood (1312+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times1344 : PLift (allBelow (fun j => decide (timeGood (1344+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times1376 : PLift (allBelow (fun j => decide (timeGood (1376+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times1408 : PLift (allBelow (fun j => decide (timeGood (1408+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times1440 : PLift (allBelow (fun j => decide (timeGood (1440+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times1472 : PLift (allBelow (fun j => decide (timeGood (1472+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times1504 : PLift (allBelow (fun j => decide (timeGood (1504+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times1536 : PLift (allBelow (fun j => decide (timeGood (1536+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times1568 : PLift (allBelow (fun j => decide (timeGood (1568+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times1600 : PLift (allBelow (fun j => decide (timeGood (1600+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times1632 : PLift (allBelow (fun j => decide (timeGood (1632+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times1664 : PLift (allBelow (fun j => decide (timeGood (1664+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times1696 : PLift (allBelow (fun j => decide (timeGood (1696+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times1728 : PLift (allBelow (fun j => decide (timeGood (1728+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times1760 : PLift (allBelow (fun j => decide (timeGood (1760+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times1792 : PLift (allBelow (fun j => decide (timeGood (1792+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times1824 : PLift (allBelow (fun j => decide (timeGood (1824+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times1856 : PLift (allBelow (fun j => decide (timeGood (1856+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times1888 : PLift (allBelow (fun j => decide (timeGood (1888+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times1920 : PLift (allBelow (fun j => decide (timeGood (1920+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times1952 : PLift (allBelow (fun j => decide (timeGood (1952+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times1984 : PLift (allBelow (fun j => decide (timeGood (1984+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times2016 : PLift (allBelow (fun j => decide (timeGood (2016+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times2048 : PLift (allBelow (fun j => decide (timeGood (2048+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times2080 : PLift (allBelow (fun j => decide (timeGood (2080+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times2112 : PLift (allBelow (fun j => decide (timeGood (2112+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times2144 : PLift (allBelow (fun j => decide (timeGood (2144+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times2176 : PLift (allBelow (fun j => decide (timeGood (2176+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times2208 : PLift (allBelow (fun j => decide (timeGood (2208+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times2240 : PLift (allBelow (fun j => decide (timeGood (2240+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times2272 : PLift (allBelow (fun j => decide (timeGood (2272+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times2304 : PLift (allBelow (fun j => decide (timeGood (2304+j))) 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def times2336 : PLift (allBelow (fun j => decide (timeGood (2336+j))) 6 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem times (i : ℕ) (h : i < steps) : timeGood i := by
  change i<2342 at h
  by_cases h37 : i < 1184
  ·
    by_cases h18 : i < 576
    ·
      by_cases h9 : i < 288
      ·
        by_cases h4 : i < 128
        ·
          by_cases h2 : i < 64
          ·
            by_cases h1 : i < 32
            ·
              have hx := below_of_true times0.down (i-0) (by omega)
              change decide (timeGood (0+(i-0))) = true at hx
              rw [show 0+(i-0)=i by omega] at hx
              exact of_decide_eq_true hx
            ·
              have hx := below_of_true times32.down (i-32) (by omega)
              change decide (timeGood (32+(i-32))) = true at hx
              rw [show 32+(i-32)=i by omega] at hx
              exact of_decide_eq_true hx
          ·
            by_cases h3 : i < 96
            ·
              have hx := below_of_true times64.down (i-64) (by omega)
              change decide (timeGood (64+(i-64))) = true at hx
              rw [show 64+(i-64)=i by omega] at hx
              exact of_decide_eq_true hx
            ·
              have hx := below_of_true times96.down (i-96) (by omega)
              change decide (timeGood (96+(i-96))) = true at hx
              rw [show 96+(i-96)=i by omega] at hx
              exact of_decide_eq_true hx
        ·
          by_cases h6 : i < 192
          ·
            by_cases h5 : i < 160
            ·
              have hx := below_of_true times128.down (i-128) (by omega)
              change decide (timeGood (128+(i-128))) = true at hx
              rw [show 128+(i-128)=i by omega] at hx
              exact of_decide_eq_true hx
            ·
              have hx := below_of_true times160.down (i-160) (by omega)
              change decide (timeGood (160+(i-160))) = true at hx
              rw [show 160+(i-160)=i by omega] at hx
              exact of_decide_eq_true hx
          ·
            by_cases h7 : i < 224
            ·
              have hx := below_of_true times192.down (i-192) (by omega)
              change decide (timeGood (192+(i-192))) = true at hx
              rw [show 192+(i-192)=i by omega] at hx
              exact of_decide_eq_true hx
            ·
              by_cases h8 : i < 256
              ·
                have hx := below_of_true times224.down (i-224) (by omega)
                change decide (timeGood (224+(i-224))) = true at hx
                rw [show 224+(i-224)=i by omega] at hx
                exact of_decide_eq_true hx
              ·
                have hx := below_of_true times256.down (i-256) (by omega)
                change decide (timeGood (256+(i-256))) = true at hx
                rw [show 256+(i-256)=i by omega] at hx
                exact of_decide_eq_true hx
      ·
        by_cases h13 : i < 416
        ·
          by_cases h11 : i < 352
          ·
            by_cases h10 : i < 320
            ·
              have hx := below_of_true times288.down (i-288) (by omega)
              change decide (timeGood (288+(i-288))) = true at hx
              rw [show 288+(i-288)=i by omega] at hx
              exact of_decide_eq_true hx
            ·
              have hx := below_of_true times320.down (i-320) (by omega)
              change decide (timeGood (320+(i-320))) = true at hx
              rw [show 320+(i-320)=i by omega] at hx
              exact of_decide_eq_true hx
          ·
            by_cases h12 : i < 384
            ·
              have hx := below_of_true times352.down (i-352) (by omega)
              change decide (timeGood (352+(i-352))) = true at hx
              rw [show 352+(i-352)=i by omega] at hx
              exact of_decide_eq_true hx
            ·
              have hx := below_of_true times384.down (i-384) (by omega)
              change decide (timeGood (384+(i-384))) = true at hx
              rw [show 384+(i-384)=i by omega] at hx
              exact of_decide_eq_true hx
        ·
          by_cases h15 : i < 480
          ·
            by_cases h14 : i < 448
            ·
              have hx := below_of_true times416.down (i-416) (by omega)
              change decide (timeGood (416+(i-416))) = true at hx
              rw [show 416+(i-416)=i by omega] at hx
              exact of_decide_eq_true hx
            ·
              have hx := below_of_true times448.down (i-448) (by omega)
              change decide (timeGood (448+(i-448))) = true at hx
              rw [show 448+(i-448)=i by omega] at hx
              exact of_decide_eq_true hx
          ·
            by_cases h16 : i < 512
            ·
              have hx := below_of_true times480.down (i-480) (by omega)
              change decide (timeGood (480+(i-480))) = true at hx
              rw [show 480+(i-480)=i by omega] at hx
              exact of_decide_eq_true hx
            ·
              by_cases h17 : i < 544
              ·
                have hx := below_of_true times512.down (i-512) (by omega)
                change decide (timeGood (512+(i-512))) = true at hx
                rw [show 512+(i-512)=i by omega] at hx
                exact of_decide_eq_true hx
              ·
                have hx := below_of_true times544.down (i-544) (by omega)
                change decide (timeGood (544+(i-544))) = true at hx
                rw [show 544+(i-544)=i by omega] at hx
                exact of_decide_eq_true hx
    ·
      by_cases h27 : i < 864
      ·
        by_cases h22 : i < 704
        ·
          by_cases h20 : i < 640
          ·
            by_cases h19 : i < 608
            ·
              have hx := below_of_true times576.down (i-576) (by omega)
              change decide (timeGood (576+(i-576))) = true at hx
              rw [show 576+(i-576)=i by omega] at hx
              exact of_decide_eq_true hx
            ·
              have hx := below_of_true times608.down (i-608) (by omega)
              change decide (timeGood (608+(i-608))) = true at hx
              rw [show 608+(i-608)=i by omega] at hx
              exact of_decide_eq_true hx
          ·
            by_cases h21 : i < 672
            ·
              have hx := below_of_true times640.down (i-640) (by omega)
              change decide (timeGood (640+(i-640))) = true at hx
              rw [show 640+(i-640)=i by omega] at hx
              exact of_decide_eq_true hx
            ·
              have hx := below_of_true times672.down (i-672) (by omega)
              change decide (timeGood (672+(i-672))) = true at hx
              rw [show 672+(i-672)=i by omega] at hx
              exact of_decide_eq_true hx
        ·
          by_cases h24 : i < 768
          ·
            by_cases h23 : i < 736
            ·
              have hx := below_of_true times704.down (i-704) (by omega)
              change decide (timeGood (704+(i-704))) = true at hx
              rw [show 704+(i-704)=i by omega] at hx
              exact of_decide_eq_true hx
            ·
              have hx := below_of_true times736.down (i-736) (by omega)
              change decide (timeGood (736+(i-736))) = true at hx
              rw [show 736+(i-736)=i by omega] at hx
              exact of_decide_eq_true hx
          ·
            by_cases h25 : i < 800
            ·
              have hx := below_of_true times768.down (i-768) (by omega)
              change decide (timeGood (768+(i-768))) = true at hx
              rw [show 768+(i-768)=i by omega] at hx
              exact of_decide_eq_true hx
            ·
              by_cases h26 : i < 832
              ·
                have hx := below_of_true times800.down (i-800) (by omega)
                change decide (timeGood (800+(i-800))) = true at hx
                rw [show 800+(i-800)=i by omega] at hx
                exact of_decide_eq_true hx
              ·
                have hx := below_of_true times832.down (i-832) (by omega)
                change decide (timeGood (832+(i-832))) = true at hx
                rw [show 832+(i-832)=i by omega] at hx
                exact of_decide_eq_true hx
      ·
        by_cases h32 : i < 1024
        ·
          by_cases h29 : i < 928
          ·
            by_cases h28 : i < 896
            ·
              have hx := below_of_true times864.down (i-864) (by omega)
              change decide (timeGood (864+(i-864))) = true at hx
              rw [show 864+(i-864)=i by omega] at hx
              exact of_decide_eq_true hx
            ·
              have hx := below_of_true times896.down (i-896) (by omega)
              change decide (timeGood (896+(i-896))) = true at hx
              rw [show 896+(i-896)=i by omega] at hx
              exact of_decide_eq_true hx
          ·
            by_cases h30 : i < 960
            ·
              have hx := below_of_true times928.down (i-928) (by omega)
              change decide (timeGood (928+(i-928))) = true at hx
              rw [show 928+(i-928)=i by omega] at hx
              exact of_decide_eq_true hx
            ·
              by_cases h31 : i < 992
              ·
                have hx := below_of_true times960.down (i-960) (by omega)
                change decide (timeGood (960+(i-960))) = true at hx
                rw [show 960+(i-960)=i by omega] at hx
                exact of_decide_eq_true hx
              ·
                have hx := below_of_true times992.down (i-992) (by omega)
                change decide (timeGood (992+(i-992))) = true at hx
                rw [show 992+(i-992)=i by omega] at hx
                exact of_decide_eq_true hx
        ·
          by_cases h34 : i < 1088
          ·
            by_cases h33 : i < 1056
            ·
              have hx := below_of_true times1024.down (i-1024) (by omega)
              change decide (timeGood (1024+(i-1024))) = true at hx
              rw [show 1024+(i-1024)=i by omega] at hx
              exact of_decide_eq_true hx
            ·
              have hx := below_of_true times1056.down (i-1056) (by omega)
              change decide (timeGood (1056+(i-1056))) = true at hx
              rw [show 1056+(i-1056)=i by omega] at hx
              exact of_decide_eq_true hx
          ·
            by_cases h35 : i < 1120
            ·
              have hx := below_of_true times1088.down (i-1088) (by omega)
              change decide (timeGood (1088+(i-1088))) = true at hx
              rw [show 1088+(i-1088)=i by omega] at hx
              exact of_decide_eq_true hx
            ·
              by_cases h36 : i < 1152
              ·
                have hx := below_of_true times1120.down (i-1120) (by omega)
                change decide (timeGood (1120+(i-1120))) = true at hx
                rw [show 1120+(i-1120)=i by omega] at hx
                exact of_decide_eq_true hx
              ·
                have hx := below_of_true times1152.down (i-1152) (by omega)
                change decide (timeGood (1152+(i-1152))) = true at hx
                rw [show 1152+(i-1152)=i by omega] at hx
                exact of_decide_eq_true hx
  ·
    by_cases h55 : i < 1760
    ·
      by_cases h46 : i < 1472
      ·
        by_cases h41 : i < 1312
        ·
          by_cases h39 : i < 1248
          ·
            by_cases h38 : i < 1216
            ·
              have hx := below_of_true times1184.down (i-1184) (by omega)
              change decide (timeGood (1184+(i-1184))) = true at hx
              rw [show 1184+(i-1184)=i by omega] at hx
              exact of_decide_eq_true hx
            ·
              have hx := below_of_true times1216.down (i-1216) (by omega)
              change decide (timeGood (1216+(i-1216))) = true at hx
              rw [show 1216+(i-1216)=i by omega] at hx
              exact of_decide_eq_true hx
          ·
            by_cases h40 : i < 1280
            ·
              have hx := below_of_true times1248.down (i-1248) (by omega)
              change decide (timeGood (1248+(i-1248))) = true at hx
              rw [show 1248+(i-1248)=i by omega] at hx
              exact of_decide_eq_true hx
            ·
              have hx := below_of_true times1280.down (i-1280) (by omega)
              change decide (timeGood (1280+(i-1280))) = true at hx
              rw [show 1280+(i-1280)=i by omega] at hx
              exact of_decide_eq_true hx
        ·
          by_cases h43 : i < 1376
          ·
            by_cases h42 : i < 1344
            ·
              have hx := below_of_true times1312.down (i-1312) (by omega)
              change decide (timeGood (1312+(i-1312))) = true at hx
              rw [show 1312+(i-1312)=i by omega] at hx
              exact of_decide_eq_true hx
            ·
              have hx := below_of_true times1344.down (i-1344) (by omega)
              change decide (timeGood (1344+(i-1344))) = true at hx
              rw [show 1344+(i-1344)=i by omega] at hx
              exact of_decide_eq_true hx
          ·
            by_cases h44 : i < 1408
            ·
              have hx := below_of_true times1376.down (i-1376) (by omega)
              change decide (timeGood (1376+(i-1376))) = true at hx
              rw [show 1376+(i-1376)=i by omega] at hx
              exact of_decide_eq_true hx
            ·
              by_cases h45 : i < 1440
              ·
                have hx := below_of_true times1408.down (i-1408) (by omega)
                change decide (timeGood (1408+(i-1408))) = true at hx
                rw [show 1408+(i-1408)=i by omega] at hx
                exact of_decide_eq_true hx
              ·
                have hx := below_of_true times1440.down (i-1440) (by omega)
                change decide (timeGood (1440+(i-1440))) = true at hx
                rw [show 1440+(i-1440)=i by omega] at hx
                exact of_decide_eq_true hx
      ·
        by_cases h50 : i < 1600
        ·
          by_cases h48 : i < 1536
          ·
            by_cases h47 : i < 1504
            ·
              have hx := below_of_true times1472.down (i-1472) (by omega)
              change decide (timeGood (1472+(i-1472))) = true at hx
              rw [show 1472+(i-1472)=i by omega] at hx
              exact of_decide_eq_true hx
            ·
              have hx := below_of_true times1504.down (i-1504) (by omega)
              change decide (timeGood (1504+(i-1504))) = true at hx
              rw [show 1504+(i-1504)=i by omega] at hx
              exact of_decide_eq_true hx
          ·
            by_cases h49 : i < 1568
            ·
              have hx := below_of_true times1536.down (i-1536) (by omega)
              change decide (timeGood (1536+(i-1536))) = true at hx
              rw [show 1536+(i-1536)=i by omega] at hx
              exact of_decide_eq_true hx
            ·
              have hx := below_of_true times1568.down (i-1568) (by omega)
              change decide (timeGood (1568+(i-1568))) = true at hx
              rw [show 1568+(i-1568)=i by omega] at hx
              exact of_decide_eq_true hx
        ·
          by_cases h52 : i < 1664
          ·
            by_cases h51 : i < 1632
            ·
              have hx := below_of_true times1600.down (i-1600) (by omega)
              change decide (timeGood (1600+(i-1600))) = true at hx
              rw [show 1600+(i-1600)=i by omega] at hx
              exact of_decide_eq_true hx
            ·
              have hx := below_of_true times1632.down (i-1632) (by omega)
              change decide (timeGood (1632+(i-1632))) = true at hx
              rw [show 1632+(i-1632)=i by omega] at hx
              exact of_decide_eq_true hx
          ·
            by_cases h53 : i < 1696
            ·
              have hx := below_of_true times1664.down (i-1664) (by omega)
              change decide (timeGood (1664+(i-1664))) = true at hx
              rw [show 1664+(i-1664)=i by omega] at hx
              exact of_decide_eq_true hx
            ·
              by_cases h54 : i < 1728
              ·
                have hx := below_of_true times1696.down (i-1696) (by omega)
                change decide (timeGood (1696+(i-1696))) = true at hx
                rw [show 1696+(i-1696)=i by omega] at hx
                exact of_decide_eq_true hx
              ·
                have hx := below_of_true times1728.down (i-1728) (by omega)
                change decide (timeGood (1728+(i-1728))) = true at hx
                rw [show 1728+(i-1728)=i by omega] at hx
                exact of_decide_eq_true hx
    ·
      by_cases h64 : i < 2048
      ·
        by_cases h59 : i < 1888
        ·
          by_cases h57 : i < 1824
          ·
            by_cases h56 : i < 1792
            ·
              have hx := below_of_true times1760.down (i-1760) (by omega)
              change decide (timeGood (1760+(i-1760))) = true at hx
              rw [show 1760+(i-1760)=i by omega] at hx
              exact of_decide_eq_true hx
            ·
              have hx := below_of_true times1792.down (i-1792) (by omega)
              change decide (timeGood (1792+(i-1792))) = true at hx
              rw [show 1792+(i-1792)=i by omega] at hx
              exact of_decide_eq_true hx
          ·
            by_cases h58 : i < 1856
            ·
              have hx := below_of_true times1824.down (i-1824) (by omega)
              change decide (timeGood (1824+(i-1824))) = true at hx
              rw [show 1824+(i-1824)=i by omega] at hx
              exact of_decide_eq_true hx
            ·
              have hx := below_of_true times1856.down (i-1856) (by omega)
              change decide (timeGood (1856+(i-1856))) = true at hx
              rw [show 1856+(i-1856)=i by omega] at hx
              exact of_decide_eq_true hx
        ·
          by_cases h61 : i < 1952
          ·
            by_cases h60 : i < 1920
            ·
              have hx := below_of_true times1888.down (i-1888) (by omega)
              change decide (timeGood (1888+(i-1888))) = true at hx
              rw [show 1888+(i-1888)=i by omega] at hx
              exact of_decide_eq_true hx
            ·
              have hx := below_of_true times1920.down (i-1920) (by omega)
              change decide (timeGood (1920+(i-1920))) = true at hx
              rw [show 1920+(i-1920)=i by omega] at hx
              exact of_decide_eq_true hx
          ·
            by_cases h62 : i < 1984
            ·
              have hx := below_of_true times1952.down (i-1952) (by omega)
              change decide (timeGood (1952+(i-1952))) = true at hx
              rw [show 1952+(i-1952)=i by omega] at hx
              exact of_decide_eq_true hx
            ·
              by_cases h63 : i < 2016
              ·
                have hx := below_of_true times1984.down (i-1984) (by omega)
                change decide (timeGood (1984+(i-1984))) = true at hx
                rw [show 1984+(i-1984)=i by omega] at hx
                exact of_decide_eq_true hx
              ·
                have hx := below_of_true times2016.down (i-2016) (by omega)
                change decide (timeGood (2016+(i-2016))) = true at hx
                rw [show 2016+(i-2016)=i by omega] at hx
                exact of_decide_eq_true hx
      ·
        by_cases h69 : i < 2208
        ·
          by_cases h66 : i < 2112
          ·
            by_cases h65 : i < 2080
            ·
              have hx := below_of_true times2048.down (i-2048) (by omega)
              change decide (timeGood (2048+(i-2048))) = true at hx
              rw [show 2048+(i-2048)=i by omega] at hx
              exact of_decide_eq_true hx
            ·
              have hx := below_of_true times2080.down (i-2080) (by omega)
              change decide (timeGood (2080+(i-2080))) = true at hx
              rw [show 2080+(i-2080)=i by omega] at hx
              exact of_decide_eq_true hx
          ·
            by_cases h67 : i < 2144
            ·
              have hx := below_of_true times2112.down (i-2112) (by omega)
              change decide (timeGood (2112+(i-2112))) = true at hx
              rw [show 2112+(i-2112)=i by omega] at hx
              exact of_decide_eq_true hx
            ·
              by_cases h68 : i < 2176
              ·
                have hx := below_of_true times2144.down (i-2144) (by omega)
                change decide (timeGood (2144+(i-2144))) = true at hx
                rw [show 2144+(i-2144)=i by omega] at hx
                exact of_decide_eq_true hx
              ·
                have hx := below_of_true times2176.down (i-2176) (by omega)
                change decide (timeGood (2176+(i-2176))) = true at hx
                rw [show 2176+(i-2176)=i by omega] at hx
                exact of_decide_eq_true hx
        ·
          by_cases h71 : i < 2272
          ·
            by_cases h70 : i < 2240
            ·
              have hx := below_of_true times2208.down (i-2208) (by omega)
              change decide (timeGood (2208+(i-2208))) = true at hx
              rw [show 2208+(i-2208)=i by omega] at hx
              exact of_decide_eq_true hx
            ·
              have hx := below_of_true times2240.down (i-2240) (by omega)
              change decide (timeGood (2240+(i-2240))) = true at hx
              rw [show 2240+(i-2240)=i by omega] at hx
              exact of_decide_eq_true hx
          ·
            by_cases h72 : i < 2304
            ·
              have hx := below_of_true times2272.down (i-2272) (by omega)
              change decide (timeGood (2272+(i-2272))) = true at hx
              rw [show 2272+(i-2272)=i by omega] at hx
              exact of_decide_eq_true hx
            ·
              by_cases h73 : i < 2336
              ·
                have hx := below_of_true times2304.down (i-2304) (by omega)
                change decide (timeGood (2304+(i-2304))) = true at hx
                rw [show 2304+(i-2304)=i by omega] at hx
                exact of_decide_eq_true hx
              ·
                have hx := below_of_true times2336.down (i-2336) (by omega)
                change decide (timeGood (2336+(i-2336))) = true at hx
                rw [show 2336+(i-2336)=i by omega] at hx
                exact of_decide_eq_true hx

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def bands0 : PLift (allBelow (fun j => decide (groupGood (0+j))) 16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def bands16 : PLift (allBelow (fun j => decide (groupGood (16+j))) 16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def bands32 : PLift (allBelow (fun j => decide (groupGood (32+j))) 16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def bands48 : PLift (allBelow (fun j => decide (groupGood (48+j))) 16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def bands64 : PLift (allBelow (fun j => decide (groupGood (64+j))) 16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def bands80 : PLift (allBelow (fun j => decide (groupGood (80+j))) 16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private def bands96 : PLift (allBelow (fun j => decide (groupGood (96+j))) 4 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem bands (i : ℕ) (h : i < groups) : groupGood i := by
  change i<100 at h
  by_cases h3 : i < 48
  ·
    by_cases h1 : i < 16
    ·
      have hx := below_of_true bands0.down (i-0) (by omega)
      change decide (groupGood (0+(i-0))) = true at hx
      rw [show 0+(i-0)=i by omega] at hx
      exact of_decide_eq_true hx
    ·
      by_cases h2 : i < 32
      ·
        have hx := below_of_true bands16.down (i-16) (by omega)
        change decide (groupGood (16+(i-16))) = true at hx
        rw [show 16+(i-16)=i by omega] at hx
        exact of_decide_eq_true hx
      ·
        have hx := below_of_true bands32.down (i-32) (by omega)
        change decide (groupGood (32+(i-32))) = true at hx
        rw [show 32+(i-32)=i by omega] at hx
        exact of_decide_eq_true hx
  ·
    by_cases h5 : i < 80
    ·
      by_cases h4 : i < 64
      ·
        have hx := below_of_true bands48.down (i-48) (by omega)
        change decide (groupGood (48+(i-48))) = true at hx
        rw [show 48+(i-48)=i by omega] at hx
        exact of_decide_eq_true hx
      ·
        have hx := below_of_true bands64.down (i-64) (by omega)
        change decide (groupGood (64+(i-64))) = true at hx
        rw [show 64+(i-64)=i by omega] at hx
        exact of_decide_eq_true hx
    ·
      by_cases h6 : i < 96
      ·
        have hx := below_of_true bands80.down (i-80) (by omega)
        change decide (groupGood (80+(i-80))) = true at hx
        rw [show 80+(i-80)=i by omega] at hx
        exact of_decide_eq_true hx
      ·
        have hx := below_of_true bands96.down (i-96) (by omega)
        change decide (groupGood (96+(i-96))) = true at hx
        rw [show 96+(i-96)=i by omega] at hx
        exact of_decide_eq_true hx

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem cost_initial (facts : KurkovCert.ArithmeticFacts) : cost (point 0) ≤ upper 0 := by
  have he : point 0 = 3000 := by decide +kernel
  rw [he,(facts.rates _ (by decide)).2]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem edge_initial : first 0 = 1564 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem edge_final : first groups = 1000000 := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem time_final : 3000300 < point steps := by decide +kernel

end KurkovGrid

namespace KurkovGrid
open KurkovGame ColtonTables
open scoped Nat.Prime

private theorem cost_mono : Monotone cost := monotone_nat_of_le_succ fun t => by
  rw [cost]
  omega

private theorem cost_step_bound {x y : ℕ} (hxy : x ≤ y) :
    cost y ≤ cost x + (π y - π x)*(y-1) := by
  induction y with
  | zero =>
    have he : x=0 := by omega
    rw [he]
    simp
  | succ y ih =>
    by_cases eq : x = y+1
    · rw [eq]
      simp
    have h₀ : x ≤ y := by omega
    have h₁ := ih h₀
    have h₂ := Nat.monotone_primeCounting h₀
    have h₃ := Nat.mul_le_mul_left (π y-π x) (show y-1 ≤ y by omega)
    rw [cost,pi_step]
    by_cases hp : (y+1).Prime
    · simp only [if_pos hp]
      have h₄ : π y + 1 - π x = (π y-π x)+1 := by omega
      rw [h₄,Nat.succ_mul]
      simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero]
      omega
    · simp only [if_neg hp,Nat.add_zero,Nat.succ_sub_succ_eq_sub,Nat.sub_zero]
      omega

private theorem budget_entries (facts : KurkovCert.ArithmeticFacts) (j : ℕ) (hj : j ≤ steps) :
    cost (point j) ≤ upper j := by
  induction j with
  | zero => exact cost_initial facts
  | succ j ih =>
    obtain ⟨hxy,hlim,_,hc,_,_⟩ := times j (by omega)
    have h₁ := cost_step_bound hxy.le
    have h₂ := piLoTbl_le (hxy.le.trans hlim)
    have h₃ := le_piHiTbl hlim
    have h₄ : π (point (j+1))-π (point j) ≤ piHiTbl (point (j+1)) - piLoTbl (point j) := by omega
    exact h₁.trans ((Nat.add_le_add (ih (by omega)) (Nat.mul_le_mul_right _ h₄)).trans hc)

private theorem region {f : ℕ → ℕ} {i j x : ℕ} (hij : i ≤ j)
    (hl : f i ≤ x) (hu : x < f j) : ∃ k, i ≤ k ∧ k < j ∧ f k ≤ x ∧ x < f (k+1) := by
  induction j with
  | zero =>
    have hi : i=0 := by omega
    rw [hi] at hl
    omega
  | succ j ih =>
    have hij' : i ≤ j := by
      by_contra! hb
      have e : i = j+1 := by omega
      rw [e] at hl
      omega
    by_cases hlast : f j ≤ x
    · exact ⟨j,hij',by omega,hlast,hu⟩
    · obtain ⟨k,h₁,h₂,h₃,h₄⟩ := ih hij' (by omega)
      exact ⟨k,h₁,by omega,h₃,h₄⟩

private theorem safe_mono {i j : ℕ} (hij : i ≤ j) (hj : j < steps) : safe i ≤ safe j := by
  induction j with
  | zero =>
    have he : i=0 := by omega
    rw [he]
  | succ j ih =>
    by_cases he : i = j+1
    · rw [he]
    · exact (ih (by omega) (by omega)).trans ((times j (by omega)).2.2.1 hj)

private theorem time_interval (facts : KurkovCert.ArithmeticFacts) {i t q n : ℕ} (hi : i < steps) (hl : point i ≤ t)
    (hu : t < point (i+1)) (hn : n ≤ safe i) (h₂ : t < 2*q) (h₃ : 2*q ≤ t+3) :
    cost t ≤ bank t q (n-π t) := by
  obtain ⟨hxy,hlim,_,_,hc₁,hc₂⟩ := times i hi
  have hlp := (piLoTbl_le (hxy.le.trans hlim)).trans (Nat.monotone_primeCounting hl)
  have hcost : cost t ≤ if point (i+1) = point i + 1 then upper i else upper (i+1) := by
    split
    · next e =>
      have eq : t = point i := by omega
      rw [eq]
      exact budget_entries facts i hi.le
    · exact (cost_mono hu.le).trans (budget_entries facts (i+1) (by omega))
  rcases (show q = t/2+1 ∨ q = (t+1)/2+1 by omega) with he | he
  · apply (hcost.trans hc₁).trans
    unfold bank
    exact Nat.mul_le_mul (by omega) (by omega)
  · apply (hcost.trans hc₂).trans
    unfold bank
    exact Nat.mul_le_mul (by omega) (by omega)

private theorem net_mono_last {t q x y : ℕ} (hq : q ≤ t+1) (hxy : x ≤ y) :
    net t q x ≤ net t q y := by
  have hbank : bank t q y ≤ bank t q x := Nat.mul_le_mul_right _ (by omega)
  have hx := net_add_bank t q x hq
  have hy := net_add_bank t q y hq
  omega

theorem certified_middle (facts : KurkovCert.ArithmeticFacts) : MiddleWitness := by
  intro n hlo hhi
  obtain ⟨j,_,hj,hjlo,hjhi⟩ := region (f := first) (i := 0) (j := groups)
    (Nat.zero_le _) (edge_initial ▸ hlo) (edge_final ▸ hhi)
  obtain ⟨hk,_,hsafe,hpiT,hpiZ,hZ,hnet⟩ := bands j hj
  let k := key j
  let T := point k
  let z := floorP j
  change first (j+1)-1 ≤ safe k at hsafe
  have hTlim : T ≤ 14090240 := (times k hk).1.le.trans (times k hk).2.1
  have hpT : π T + 2 ≤ first j := (Nat.add_le_add_right (le_piHiTbl hTlim) 2).trans hpiT
  have hpZ : π z < first j / 2 := (le_piHiTbl hZ).trans_lt hpiZ
  have hstop : T ≤ stop n := by
    have he := pi_nth (n-2)
    have hlt : T < Nat.nth Nat.Prime (n-2) := by
      by_contra! hn
      have := Nat.monotone_primeCounting hn
      omega
    unfold stop
    omega
  refine ⟨T,hstop,?_,?_⟩
  · intro t q ht he h₂ h₃
    have hlast := he.trans_lt time_final
    obtain ⟨i,hi₀,hi₁,hi₂,hi₃⟩ := region (f := point) (i := k) (j := steps) hk.le ht hlast
    apply time_interval facts hi₁ hi₂ hi₃ _ h₂ h₃
    exact le_trans (show n ≤ safe k by omega) (safe_mono hi₀ hi₁)
  · have hp := pi_nth (n/2-1)
    have hpos : 0 < n/2 := by omega
    have hp' : z+1 ≤ Nat.nth Nat.Prime (n/2-1) := by
      by_contra! h
      have order : Nat.nth Nat.Prime (n/2-1) ≤ z := by omega
      have := Nat.monotone_primeCounting order
      omega
    have hlen : first j + 1 - first j/2 ≤ n+1-n/2 := by omega
    have hprod := Nat.mul_le_mul hp' hlen
    have hlow := piLoTbl_le hTlim
    have hq : n-π T ≤ first (j+1)-1-piLoTbl T := by omega
    have hc := budget_entries facts k hk.le
    exact (Nat.add_le_add (net_mono_last (q := T/2) (by omega) hq) hc).trans_lt
      (hnet.trans_le hprod)

end KurkovGrid

namespace KurkovTiny
open KurkovGame

private def loBits : Nat := 0x71e1c37efddbb6edd9b35ebd5ab4e9d1a33e7cd9b2e5c9931e3c58b0e1c182fdfbd7aeddb972ddbb56acd9b162bd7ad5aad5a9529d3a54a8d1a1427cf9d3a6cd99325cb952a4c991223c78d1a2c589121c3850a0c18101fbf7cf9ebd78f1dbb74e9cb970e1bb76cd9ab568d19b364c98b160c17af5cb96ad58b15ab54a94a950a13a74c992a548911a344890a14080f9f3c78e9d3870d9b3468c993060b972c58a9528509932448891204078f1c3868d183058b14284891020409163879126580000000000
def lo (i : Nat) := (loBits >>> (7*i)) % 128

private def spanBits : Nat := 0x11084218ca4318e74252a5ad8c739ce7be3094a73a56b5b5af6bd6d5b56b5b56d5b56d6bdad6b56d6bdef6bdaf7bdaf5ad6d5ad295ad29294a52a4a739ca5294a539ce93a5292a5294a4e94a52b4ad6d4ad6b4a529294a72946529467294a929ce539ca529ce94ace51942308c674b5b199ceb4b5f3adf378c66f9ac673a4e73a4a0d7c18c618631840000000
def span (i : Nat) := (spanBits >>> (5*i)) % 32

private def offsetBits : Nat := 0xf85f83f81f7ff7df7af77f72f6ef68f62f5bf54f4cf43f3af30f25f1af0ef02ef4ee6ed8ecaebbeace9be8be79e67e54e41e2de18e03deedd8dc2dabd95d7ed69d53d3ed28d13cfece9cd3cbeca8c93c7dc68c52c3cc25c0fbf9be3bcdbb8ba2b8cb75b5eb47b31b1ab04aedad6abfaa9a92a7da68a53a3da28a139ff9eb9d69c19ad99998797596395193f92b9199068f38e08ce8bc8aa89888687486184e83b8278148007ec7d87c67b279e78a77676274f73b7277136ff6ea6d66c16ac69668266d65864362f61b6075f35e15cf5bd5aa59858657556355153f52e51b5094f74e54d14bf4ac49948747446144f43d42b4184053f13dd3c83b53a339238037035f34f33e32d31a3062f02da2c22a929628326e25a24422d2141fa1df1c31a819017815f14812f11a1090f60e30cf0bc0a909608207006005304403402801c01000a007004001000000000000000000000
def offset (i : Nat) := (offsetBits >>> (12*i)) % 4096

private def entryBits : Nat := 0x23e31c88c0c44a1d50c383dc3a60ab0c2817bf9e1370547e1441617f02e7cebd561310087e0bcc6201071815be71e1aec586c424e00af777983a8a1f306c7efbe65e18e7f71bc34608b0007ba3ba1d42e15854c195fb4f4f784b9f9be6dab823c009eeceea751b85db16d42690bf61e9af0773e37c5b52d89680b2e2070fae7b4bb7dcaae0e6f7b5a1a40c99806bf25e80eb7738b94db9ad8668031e98630277cfbc5dda4eb571837a9acace064c304dff8f75798bc55d22e4c6e435119fac795faaeb1fa2f8e7b9bbc1d58e296d335819bac5a6092e3e056fe97e7bd35e14e887033705a7ecbd63b2fd16e4b8482140a5f50f66772b991c40d9f68f33618aebd65ecadca002fc07a03b01cfadfd6beb4e1970c3861e2f596aab7280c3e65e34ed872cb769b2cd1764c3275870bb85ddad55fe0f72798bacdc6adf26ba33d99f8c9860cb075770b4c5aabc71db4e5b6ee3661a32c9a645b0e9774bb15ababa95cead57b83cbdd62e336f835c99e8ce664b305d81ebb65a52d2166eab955db975bbcd9a68db27190ec3c5de2eb56b2aec571ab5d4b0a555123abdc62dee6b833c99bcc9460ab01d768b485a02cd556eab5542a8f13eae82720370da8cd3367531b18bec0d5d12e6d722b14589ab91538a5650f3a41c28d986c334f9982cb56322fe97e8beb5b7adbd682afa55aa9f94429e76e2b521a4ecec637314d81eba45c7ae2962cb075732a794b0a204e1261d2c2d966bb34f197eca56312fe17c8be05b6ad7d67eaf8559a9f143e9e54e0260d2c2d4a691b3b98e0c4f608ae99716b7858c2c0d5d0aa052d28893889894b1a4952048e969d32f593ac605fb2f71794b6b5abacf55ecab153d28753c69be4c0a57d28e8d1474b4219d2cad62230ad834bbc5d4ae41694b0656829d1476a174eda6e934692e498a345a66cf864831e18d0c0b5fcaf85738b595922b25522a6e519a84d3fa9894c6a4b91aa8d16a0b369986cb462c311d860bec5d52dd9638ae5561aa254d4a554f1279d31293149722f1a44d0c67f328d926c7d61d2fe578cb6d59bac595baabf555a8e547e9e24c5a6252308ea45cb5199d8cdd664321988cc145de2e1d6ceb2f5892bfd51ca9551ca78d3c49724a2a45519cd33692b4459a0c9163030257aabb65bfad8d6a2ae1574aa39472a394e526792de92947222c1a30cda6553151842c035e6aec9742b3259dab8551aa8e51027d538e98249f242d1b8d2167932758d6c4e60caffd7deb815c5acc95beae153a292943a9d94cb259126c8cb45db159846bfe5e7aeb972ab3458cab8d51ea7a51127dd3929844a024351bc872430a0c98d2c4560bafdd7beb7f5b2acc15baac953929214369d74ca25892688c945ca22d0b28175e8aea9716b3658aab95522a7651227e53969864a1243d1c0874431a0d10027be3d3af456fab5d5972b6d582a7052328653aa9924b024c918e8b7444a15d02a7ff3db1e9d784ba35baac8d614aba548a9954449e04d7a60923090946e22ad0d48554069ffcf22be75dd2da56a2b0256d2abd4daa2c4fe27412ce959496a3f517a8a94312154fd07bb3c8aeb572cb48590abdd56ca76523a8713689a74be253521c8fb45aa2a507a8113f41e417b2b8c5b32cf55faabe54829993fe9f34e4a66d2ba94b48323ed12086541e9f98f7677b590abe5570a78524a87936c99b4bf253d2208fd45ba2a107e8133f51e48ecc725387aced5f6abc54729913fa9e34e3a6652b694948223d911c86341d9f90f727793b21c3ce1eafe568aaa1484a2950727853489934a7a5091b68b144520d10147cb3db9d8cec86fa5892ba950aa6d529a89d3d69db4cc263124c8fd46ba2090b281b4041ed4f6e74e38e1be9654ac6557aa594d6a30510a77d3a896f4a3a48919c8a6434a15d00a8083d01dbce9c70e582abbd5aeaad539a995448a1a4db263d2d6918478a2d514885342b9fc0f807a03b09c8cdfca86536a8c941a9e14e025c529292446822a10d68584039fe0f447713a81c40da26ab34129c549aa2250126d131a96948b23bd1668a1428a10cfdc7be3cf1d7ce426fc36a1ab8cfaa8b530a9093ea9cf4d625692688f947422651188384049fa8f5876f3a59c90dfe6cf34d2a01468a0f4f6a6712ee93d496a37d1a688042920d0fee7bb3cc1dc8e9c71f3759a98d089ce4d5257126c8fb46e226d10083a4059fb0f5c7713a69c98e026d134e1958c6660c4f3a6692ea93b48ea37518687e42820c8fea7b93cb1dc0e9871d3749a90d0465c31c18413ac9b24bca57123a904460224d0ec83a3ff9f74f707953b39cd0de06cf3551a1ccc063b4f6a6d533295b4a1a4011a88b843ea10d0447fe3ee1ebcefa73a38d1bd8da86ae34518b4c829ef4ea265d30093e489a3e117c885432a1090427f53e21e08ec674038f9be8dae67b33f18d93a29bb4bd254126c8fd462a29910886441ca024f907aa3c41da0e887223639b2cd0865e322a50122a8ee460221d0cc8444119fdcf8c7843b29d08e426fc36c99f4ce863830897dcba094e49423ed1868a3441218906e8073e31ea0f0c7663a11c80d8a6bd3411970c8661d2fc97712688fd46f22f913e8754232018fd27c83d49e18eca70b3821b28d4a68d3341914c5260449aa45d1f08da458a20d0888284041fa8f907a83a79d24e206ec36a9ac4d1e67432817c4c0a94e498244d1d68be440219508c8294041fa4f2278c3aa1cc4e366f836b9af4d3463c31f97c529492347ba2e914088243321190507d13e69e58ee875f39e9c74e086e23429a24c786122f9a30110485b42120950147eb3c99de0eac73338e9be8db26bf34e18f8c6a5f32e416a0b248b844921e90bc8444131f3cf6a7943b91d74e7671b3811b80d0667b31d1840be25dc2d396490368003f39e54ee875839a9c68df86db3609a78c806312fa9728b545942af1520a6a81e3e69eb4f247703ab1ce4e3270036f1a04ce663830717bcbb45a52c815f8a785354019f90f947a93c81dd0eaa73d38e1b00d6667932818c8c3c5ea2eb1714b0857e29da0650007e03e41eb4f1e7783ac1bf4de26b834819cccc062d30d1828b945c52c19564a708153ff1f90f8e7b13c91ce0e5a6f53671ac8d4066e32e1934c1c60a2e49680b0055940c9ff4fd07ca3b89d9ce6070a3779b78d5a69c3471940c9a60d2f29718b405462aba0750007a83cf9da4e8872a38d1ba8db46cd3481a38c9e6283051794b1858f2a31f74faa7a03be1d8cea872538b1c28d9c6cd34799a4c986282e81750b1854c2a320410127d53d91e68f1875e3a81d14e1470a3669aa0d18669309185cba05912c615090107e63e79f08f2a7883bf1d10e8a7093729b28d5065232c1848ba85d02c3958ca6c78d3bb9d80e7e7333861bc4d9e6aa34719acc286052e9164cb1454428f93c49b67933b99da0e847283839b8cd906a63281908c205d22e51614ac253428f93b89b670e3769b44d586903369858c025d42ca9618a8c52127993749564972429c14dc26c63521938c7460e2e81708b0655f29914749d84d926411e490a71437d1b64d086713231824bf85be2cd95bcab652b28c94249764be23a1c30d706a633e1900c685f72ea96a8b2e5682ab95209f64ff25b12208e86ea36c9ac0cea66a3171834bc65d12d1964cb0a53929f13d89924b62391c68e146e23541a78cc664330d1824bb85cd2e015d4af653428413d896649323199dccac6303079794b985a52c81608a7652c27c132c97047422990888226863309904c306002ed1718b725732b294c8a0c4f425892448c245120d1044d2067132498c8c1a5fa2f716a4b3856a29f94b89d84cd24f123c8b245120099e0cc463e3161884bba5d12d015d8acc5252839364996496247910083e40130797b8bba5ab2c815b0a8252c277133c94049122d91488063e11e10ec8c185db2e09678ae856029194149ae4c924a123087c41d1ff8fc07483b230497c0b9c5a52c91558a7250c27f932c98847722b90e88583e11f20e8cbf85d42e1161cad653f29994009f44ae24791cc8cc41c2100f807463a330097c0b6c59b2b81594a6652e271931495449e22a91688363df1f00e50bc65c92cf9654ac856028b13e49be4d424612488a841920d8f4073c39430717d4b985c32c99640a8e52b28914209824c824591448a840a1ec8f407225f72f79700b7c5762ad950ca744f427e130090e48b22110488143cc1d80e1cc325eb2f5168cb125722b51494a5c4f325d93008f044922110147d43c21d29850c285ce2da967cb305542af14909da4f325611f88f043c2110fec7be3a11cc17dcbbe5ca2e21604b1855328e94909bc4b125611c48b043220b8f687a43a130397ccbdc5ac2dc1600a9655328713889bc4a4246119c89a4112050f687223a130d1858baa5e22d595dcb0053c28894389aa4be24d120488c4402088f247983912fe1828ba85a12d595a0a7c53c28213b89964b323c91d088c3ff2018f2471c3912bc9560a7c51327c135c98049c24191208724131e58f087263571aa0d24b3e57f2b314f0a44502276132496247723491107fa3f51e38e3071438019d0d24b4858c2b19528a5651627a137494849723990b484c3f91df8ef876a3701b98ce8b105702a914f8a3a507267930c94045b22a90a47e03f01f40e907503701a38ce8a7c52728513d89ae4a624591d485e41a1fd8f047643b31b90da46783121820bd4a5c51b27e933496649e22c911484e3ee1f00f8874439a1b70d1467032a17c0bd49a64a824391b88624161fe8f0c75c3a11ba0d9467c3141830bdc5882c0159132c95649322b90f484a3ec1ec0f307403921b60d0c66c32817b0bcc5cc2b6159133496c47b231112c8264001fa8f2877a3981b80d906ae3261920c605d22e6160127490a46f21c10988383f21f30f087363901c20d506a634818d0c605e62cb164115887e4151fa0f8c7983b11cd0dc86ba3531940c646322eb1710b0853229513e117c86c4162030fc07ac3c01cc8e146f83521a20d146303101788b2458c2ae1458a047e03d11e10eb47283741ac8d186543151840bb45bc2c414d8a484fc25a12788e07e03e21e70ed872e37d1b58d4067833018b0c205de2c715f8ab051227f13489344744001f68f5877039f1c70dd06c235619e8cc06302f11750b6056c2ad14c09f44d624d2050fd07ae3bf1d78e5870837a1b10d5867e3191898c085c22d91628aac53427d120893472637c1b68d5468833b1920c645e62de16c8ae055229a13f89b449e212107884073238b1ba0d906b834619e0c5c6062ff16f8b445862a914c09ec47e23d11f88184183a71c88e086f63661ae8ce464c3231820bdc5d42d11608a944d426913608d046e2061cf0e6070837c1ac8d1c68a32718d8c3c5ee2e81668a4c526297130099046820b1030e807323771b30d9469033d1990c6c61a2f315d0aec58028a14789804702341018e4c7063831b38d746a633d1980c5c5be2e11738ac857028a131898046021c0fd8e7873e3841bd8dc86ba35119c8c0860a30c16c0b7c56428c145096c4902281088e7c72e38f1bd8dc06b23231938cbc5f830416c0acc564284139094c47a2111020d4467c3341820ba45dc2da1628ad051c27f12e89284542130f307603863501908c1c61a2fa1730b585622a314109c04a223b10788083dc1da0dc8cf064632a18c0c145ec2d21628a9452827613088d8454217102079039a33d1a28cd06443141788b9458c2b614c8a144b625011f08b041a1f70e7874069c33d1980c386062e516b0ae854e27e13a098c4a423410f87e03f41cf1a50ca463e30217a0b6458e29f14b0a184ec259122887c4441f80e8873c5de2e61650af0546280135898c4a823611087e83e21d10d486983362ff1720b5c57e29d1448a084e8257121887442a1f60e787343861940cd8bf05e02d915c0a9453e29213b098c47c23710c87cc3e41e90dd86f83222f11688afc5742ae1498a044ba25711d085442a20d0f007903701a50c88a6451028413c097c48022b10d87d43cc1e70de86d032617f0b5058055e29f14e0a444f225b12388e042620510387783ac1b60d1863c30c1660b00ac855029113a09844a622f11108943fa1f60eb87143641aa0c586182b82a714589e44d824911e89044342140fb07943a61cc0d706a83021710ab8a8051e28313089584b6235118084c4061f20f6073c3981a40ca85f02c82b31518a604ee26d139893849422e10f883c4141ee0f6071436e19f0c405a42c226212108e446e21c10a87f83e01e10e8870834c1970bf059828c13d096095449a24c11908b042c2090fd87b03bc1c30da867430c1670af853c27813810f88604301ff0fd07943b21cc0df06a032e1800b4052027e12e08d045420c21210707e83de1e30eb070436219b0c205942ba14d09d04d8250111087888c44020d10187e03d81d80e486d033c1800bc85a82b01550a404c826211110f08544162000f6877c3961b60cc864c30a1740b905982a215109904682221e20ec873c37a1b00ce86082da1680ad052c294134095844c1f40f0074078039e1c30d8865c30617f0b905902c814f0a384c023010f08403c41d01df0ea070c3541970ca06202f617c0b405842961340960498220108079878c3a61bb0d4869c3381900c905fc2f21640a7051c28412d09304481f20f30f087283721b80d7068c34c1940c785ec2cc1600ae052028412f08b84481f21d70e3871c37c1b40dc069c3461900be05dc2e81610ae052826612f08b83c81f21a50cb065c31e1860c585ec2f01660a9853c29413b09884642200fb06a83481a61a10d1867032819a0c586242f01660b1857c2a214809884a422a0f007703c01980d10b605942d815e0ae853427813a09b84a823610c07e835c19c0cd05802b415216b0b5857029814b0a484f425e12108983b81cc0e6065032018a0a905005a42b415a0ac8538282134093840c1f80fd07103841be0c405e02a42cc1670b385742a214509c845822011207c03e01ee0dd06b03101460a70b5057c2a8149093848824a10c08684341e80ee06e82f41800a30b585842ae13609904d823c12009084242080f406a836417a09e05184dc25210e08584381f20fc07b039c1be0bf05b029410a08204184d023411808e042021810707c83c81a60cb05d827013409c03f020c2481230940454234116084840c1ca0de06782c41600b304b026410612c09604c8240126091845c2240f507783841880c406402b016009b048822c26413300004a426012e091847c2060fe07883541ac0db06003141620a8051824426c13800004c027013709684a821e10b07f83901cc0ec069036018a0bd05c82a01280910848000000106000000020c104075039c1ae0c206283081660b3054028412607e03d01d0214000000042800000000000001e60f107103381a40d0061030c1720b3053024811e08a03c81d0216000000000000000000000001f40f907583601ba0dc06783441900c305b829014409e04702281020ff07f83c81c00e607303681ba0d506883181680b3058028413c09603f82141ae0d806602ec1840c305c02f016a0b2053025c12e090043820c0d606803503641b60d006003201940c006282fc17a0b2052029413e09704a01f40f607e03301a81660a904d028c14c09d051827813a093043022010607c03681900c605302801441660aa04e02981540a2054829414a09c048024c11e08903d81cc0e6064031019009e05105a82ac1380a7056029415a0aa055828c13009c04c825010e08004081cc0e407503081900a00b905702781500ac05302bc15a0af05402781460a104e824411608d040020010807103a81880b604f04701f410c0890410000000000044823010c07d04182080fe07403781c80cc06703181680a404a01e80dc10808c0470218000000000022411a088040021c10e08503d81dc0f607003901bc0ce06002c813409004301b823412809504600000000000458238110081044822811208003e82080f007b03c81c80d806602d815c0a604801f0250000000000023c12208a041022411608b041820410e07e04102040f6076038819c0c806102b813808203904a800011c0850458230116084041822810408704382080fc07a03881bc0da06402e014009204104a022811e08f046821410608b042022811608704202040f207803b81bc0d005d02b814008804303901d80ea07203481980da00000000000d806e03581a40ce06003001800b2052024810c06c03301701bc0d6071000000000006c03781b40d806b03281980ce06102d814c09c04202000f006e03202d01540b400000000000a20530000000000050028012c09a04f025011407c03801780b805402400f81580ae00000000000a005102681400a604f025811408003801c00d406002c01400880a405202681440aa052027812808c03f02000f807403701a00bc05005602a813c0a4055029814409a04a022011808a04202000f807403401480a00b405302a815c0a8051027013008e04a025012008e04602180f806803401581640b405b02b814c09e04c024013009a04c026013009404601e80f806c02d016811408003b01b80c800000000000dc06e03801c80e006a02d016808c04001d02080f006c000000000006e03801d00f007803a01980d0056029013807c04404301e000000000001c80e407403d01f00f406e03901880c005e0280158080088000000000007a03c01e00f807c03e01c80f006a03501a80bc066029012808806002e01680b805a02c000000000002a012009404c021011007403201401900c000000000000a804a027014809404e023010007003201300d8054000000000006402c01900b005002200b0048080032000000000003201700d8064030016008804001e011011007c000000000006c03001b00d006803201500a805403001900f806c03a01b00d006802e01800c807403e021009805002200f007000002e017006003802601600b800002e01600a0048000000000003001e01500680300000000018014010008004802401400c006003001a006
def entry (i : Nat) := (entryBits >>> (13*i)) % 8192

private def pisBits : Nat := 0xb96eddbb76eddbb76eddbb76ad5ab566cd8b162c57af5ebd7af5ebd6ad5ab56ad56ad5ab52a54a952a53a74a952a54a952a54a951a342850a142850a14284f9f3e7cf9f3e7ce9d3a74d9b366cd9b366cc993264c992e5cb972a54a952a54993264c993224489122448911e3c78f1e3c68d1a3458b1224489122448912243870e1c3870a142850a142850a142850a14183060c080fdfbf7ef9f3e7cf9f3e7cf9f3e7cf9f3d7af5ebd7af5ebd7af1e3b76eddba74e9d3a74e5cb870e1c3870ddbb76eddbb66cd9b366cd5ab56ad5ab56ad5ab468cd9b366cd9b264c993162c183060bd7af5ebd7af5ebd7af5eb972e5cb972e5cb972e5cb56ac58b162b56a952a54a952a54a952952a142850a14274e9d3a74e993264c952a54a952a44891224488d1a24489122448912244850a04081020407cf9f3e78f1e3c78f1e3c78f1e3c78f1d3a74e9c386cd9b3668d193264c983060c183060c172e5cb972e58b162c54a952a54a94284c993264891224489112240810204080f1e3c78f1e3870e1c3468c183060b162c58b162850912244891220408101c3860c183050a10204080c1820404000
def pis (i : Nat) := (pisBits >>> (7*i)) % 128

private def costsBits : Nat := 0x9bff3086610cc2198433086610cc2198433086610cc219843293e527ca4f949f2206440c6b58d6b1ad635ac4ed89db13b6276c4ed89db13b6276c32d865b0cb6196c32d865b05ce0b9c17382e6fef5fdebfbd7f7afef5fdebe0d7c1af17de2fbc5f78bef17de2fbc5f78bef17de2fbabb7576e465c8cb9197232e465c8cb9197232e465c8cb7816f02de05bc0b7816f02de05bc0b5f16be2d7c5af8b46568cad195a32b46568cad195a32b2e165c2cb85970b2e165c2c58d8b1b16362c6bfa57f4afe95fd2bfa57f4ae755ceab9d573aae755ceab41d683ad075a0eb41d683ad075a0eae855d0aba15742ae855d0aa415482a905520a8e551ca9e2d3c5a78b4f169e2d3c5a78b4f169e2d3c5a63b4c7698ed31da63b4c7693c5278a4f149e293c5278a4f149e293c5278a4f149e293c5278a3b5476a8ed51daa27d44fa851d0a3a147428e805500aa015402a805500aa015402a805500aa015402a805500a9ef13de27bc4f789ef13de27bc4f789ef13de2775ceeb9cbf397e72fce5f9bab37566eacdd59bab37566a74d4e999133226644cc899913322622cc45988b3116622cc45978b2f165e2cbc5978b2f165a44b4896912d225a44b4896912d225a44b4895a12b4252cca5994b3296652cca5993cb27964f2c9e592e725ce48149029205240a449c8939127224e449c8939127224e449c8939127224e415482a905520aa415482a905520aa415482a905520aa3e3c7c78ecb1d963b2c7658e0b1c1635346a68d4d1a9a35346a68d4d1a9a35346a68c9919322f9c5f38be717ce2f9c5f38b3b16762cec59d8b3b16762a5454a8a95152a27cc4f989f313e627cc4f9895712ae255c4ab895712ae2304460882d105a20b4416882d105a20b4416882d105a1e8c3d1871b0e361c6c38d871b0e361a6434c86990d32186c30d861b0c36186c30d861b0c36186c30d861b0c36186c30d85ab0b5616ac2d5853f0a7e135426a84d509aa11bc237840b0816102c20583ab07560eac1d583ab07560eac1d5835306a60d4c1a9835306a60c04180830106020acc15982b305660acc159826b04d608941128225044a078c0f181e303c6078c0f181a7034e05b40b6816d02da05b40b68139027204e409c81390272042c085810b0216038407080b9017202e405c8095012a025404a8095012a01dc03b805b00b6016c02d805b00b601140228045008a00cc01980230046008c0118017002e0034006800d001a001c0038003000600040000000
def costs (i : Nat) := (costsBits >>> (15*i)) % 32768

private def isPBits : Nat := 0x8008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28ac
def isP (i : Nat) := (isPBits >>> (1*i)) % 2

private def cutpointBits : Nat := 0xfaf9fafafaf9f9f9f8f8f7f7f7f6f6f6f6f5f5f5f4f4f3f3f3f2f3f3f3f2f2f2f1f1f1f1f1f0f1f1f0f0efefefeeefefefeeeeeeededecececebebebebeaebebeaeae9e9e9e8e8e8e8e7e8e8e7e7e6e6e6e5e6e6e6e5e5e5e4e4e3e3e3e2e3e3e3e2e3e3e2e2e1e1e1e0e0e0e0dfdfdfdededddddddcdddddddcdddddcdcdbdbdbdadadadad9d9d9d8d8d7d7d7d6d7d7d7d6d6d6d5d5d4d4d4d3d3d3d2d2d2d2d2d1d1d1d1d0d1d1d0d0cfcfcfcececececdcdcdcccccccccccbcbcbcbcacacac9c9c9c9c9c8c8c8c8c7c8c8c7c7c6c6c6c5c5c5c5c4c5c5c4c4c3c3c3c2c2c2c2c1c2c2c1c1c0c0c0bfbfbfbebebdbdbdbcbdbdbdbcbcbcbbbbbababab9bababab9b9b9b8b8b8b8b8b7b8b8b8b7b7b7b6b6b5b5b5b4b4b4b4b3b3b3b2b2b2b2b2b1b1b1b1b0b0b0afafafafafaeaeaeadadacacacababababaaaaaaa9a9a8a8a8a7a7a7a7a6a7a7a6a6a5a5a5a4a5a5a5a4a5a5a4a4a3a3a3a2a3a3a2a2a1a1a1a0a0a0a09f9f9f9e9e9d9d9d9c9c9c9c9b9b9b9a9a9a9a9a999999989897979796969696959595949494949493949494939393929292929291919190908f8f8f8e8f8f8f8e8f8f8e8e8d8d8d8c8c8c8c8b8c8c8b8b8a8a8a89898988888888888787878786868685858585858484848483838382828181818080807f7f7f7f7f7e7f7f7f7e7e7e7d7d7c7c7c7b7c7c7b7b7a7a7a797a7a7a797a7a797979797979797979797979797979797979797979797979797979797979797979797979797979797979797979787878787777777676767676757575757574747473747473737373737272727171707070706f6f6f6e6e6e6e6d6d6d6d6d6d6d6c6c6c6c6b6b6a6a6a6a6a6a6969696968686767676666666666656565646464646363636362616161606060605f5f5f5f5e5e5e5d5c5d5d5c5c5c5c5b5b5a5a5a5959595958585857575656565556565555555554545454535352525252525251515151505050504f4f4f4f4e4e4e4e4d4d4c4c4c4b4b4b4b4a4a4a4a4949494848484848474747464646464545454544444343434242424241414141404040403f3f3f3f3e3e3e3d3d3c3c3c3c3b3b3b3a3a3a3a3a39393938383837373737363636363535353534343333333332323231313131303030302f2f2f2e2e2e2e2d2d2c2c2c2b2b2b2a2a2a2a2a29292929282828282727272626262626252424242323232222222221212020201f1f1f1e1e1e1e1d1d1c1c1c1b1c1c1b1b1a1a1a191919181718181716161616151515141413131312121212111010100f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e00000000
def cutpoint (i : Nat) := (cutpointBits >>> (8*i)) % 256

private def wprimeBits : Nat := 0x56eb75badd6eb75badd6eb75badd6eb75badcceb75badd6e6733adcce673399cce673399cce673399cce673399cce673399cce673399cce673399cce673399cce673399c1e1b0d99c36030186c061b0d83c361b0d86bee1b0d80c361b0d86b7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7d7ebf6fafd7ebf5fafd7ebf5fafd7ebf56afd5aad5fa8d66b351acd2a9551a552a9551a552a954aa552a954aa552a954aa552a954aa552a954aa552a954aa552a954aa552a954aa252a954aa552a954a9fcfe7f3f9fcfe7f3f9fcfe7f3f9fcfe7f3f9fcfe7f3f9fcfe7f3f994fe7f32984c26130984c26130984c26130984c26130984c26130984c26130984c26130984c26130984c26130984c26130984c2612191c8e472190c8643218ec763b218ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec6a351d8d4763b1a8a45229148a45229148a45229148944a25128944a25128743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8441a0d05834160b0582c160b0382c0e070281c0a05010140402000000000
def wprime (i : Nat) := (wprimeBits >>> (9*i)) % 512

def stored (t q : Nat) := if lo t ≤ q ∧ q < lo t + span t then
    entry (offset t + (q-lo t)) else 0

def bound (t q : Nat) := if stored t q = 0 then costs t else stored t q - 1

def gate (t q : Nat) : Prop :=
  let k := q+q/t
  let r := q%t
  let e := bound t q
  let a := bound (t-1) k
  let b := bound (t-1) (k+1)
  if isP t = 1 then
    if r=0 then a≤e else t-1≤e ∧ a+r≤e ∧ b+(t-r)≤e
  else a≤e+r ∧ b≤e+(t-r)

instance (t q : Nat) : Decidable (gate t q) := by unfold gate; infer_instance

def gateB (t j : Nat) : Bool :=
  let q := lo t + j
  if stored t q = 0 then true else decide (gate t q)

def safe (t i : Nat) : Prop :=
  let q := if i=0 then t/2+1 else (t+1)/2+1
  let D := t+1-q
  let e := bound t q
  let m := cutpoint (2*t+i)
  let p := wprime (2*t+i)
  e=0 ∨
    ((m≤ max 14 (pis t+2) ∨ e≤(q-(m-1-pis t))*D) ∧
    (121≤ m ∨ (p<480 ∧ isP p=1 ∧ pis p≤ m ∧ 2*D≤ p ∧
      q*(t+1)+e+1 ≤ p*(m+1-pis p) + 2*((q-(m-pis t))*D))))

instance (t i : Nat) : Decidable (safe t i) := by unfold safe; infer_instance

def below (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | k+1 => below f k && f k

theorem below_true {f : Nat → Bool} {i k : Nat} (h : below f k=true) (hi : i<k) :
    f i=true := by
  induction k with
  | zero => omega
  | succ k ih =>
    obtain ⟨hc,hl⟩ := Bool.and_eq_true_iff.mp h
    by_cases he : i=k
    · simpa [he] using hl
    · exact ih hc (by omega)

def row (t : Nat) : Bool :=
  decide ((isP t=1 ↔ t.Prime) ∧
    (t=0 → pis t=0 ∧ costs t=0) ∧
    (0<t → pis t = pis (t-1) + (if isP t=1 then 1 else 0) ∧
      costs t = costs (t-1) + (if isP t=1 then t-1 else 0))) &&
  below (gateB t) (span t) &&
  decide (safe t 0 ∧ safe t 1)

end KurkovTiny

namespace KurkovTiny
open KurkovGame
open RankSearch
open scoped Nat.Prime

private abbrev Rows := ∀ {t : ℕ}, t<480 → row t = true

private theorem elts (rows : Rows) {t : ℕ} (ht : t<480) :
    ((isP t=1 ↔ t.Prime) ∧ (t=0 → pis t=0 ∧ costs t=0) ∧
    (0<t → pis t = pis (t-1) + (if isP t=1 then 1 else 0) ∧
      costs t = costs (t-1) + (if isP t=1 then t-1 else 0))) ∧
    (below (gateB t) (span t)=true) ∧ safe t 0 ∧ safe t 1 := by
  have h := rows ht
  simp only [row,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

private theorem rates (rows : Rows) {t : ℕ} (ht : t<480) :
    π t = pis t ∧ cost t = costs t := by
  induction t with
  | zero =>
    have h := (elts rows ht).1.2.1 rfl
    simp [cost,h.1,h.2]
  | succ t ih =>
    have ih := ih (by omega)
    have h := (elts rows ht).1
    have hs := h.2.2 (by omega)
    have hp := h.1
    simp only [Nat.add_one_sub_one] at hs
    rw [pi_step,cost,ih.1,ih.2]
    by_cases hprime : (t+1).Prime
    · simpa only [if_pos hprime,if_pos (hp.mpr hprime)] using And.intro hs.1.symm hs.2.symm
    · have hn := fun h => hprime (hp.mp h)
      simpa only [if_neg hprime,if_neg hn] using And.intro hs.1.symm hs.2.symm

private theorem good (rows : Rows) {B : ℕ} {C : ℕ → ℕ → ℕ} (sys : Cuts B C)
    (t q : ℕ) (ht : t<480) (hq : 0<q) : @Good B C t q (bound t q) := by
  induction t generalizing q with
  | zero =>
    intro a ha hx _
    rw [sys.base]
    exact le_min ha (by simpa using hx)
  | succ u ih =>
    let t := u+1
    change t<480 at ht
    change @Good B C t q (bound t q)
    have hpos : 0<t := by simp [t]
    by_cases he : stored t q=0
    · simpa only [bound,he,if_pos,(rates rows (t:=t) ht).2] using good_cost sys t q hq
    have win : lo t ≤ q ∧ q < lo t + span t := by
      by_contra h
      exact he (by simp [stored,h])
    have hb := below_true (elts rows (t:=t) ht).2.1 (i:=q-lo t) (by omega)
    change gateB t (q-lo t)=true at hb
    have hqeq : lo t+(q-lo t)=q := by omega
    simp only [gateB,hqeq,if_neg he,decide_eq_true_eq] at hb
    let k := q+q/t
    let r := q%t
    have hk : 0<k := Nat.add_pos_left hq _
    have hr : r<t := Nat.mod_lt _ hpos
    have hx : q*(t+1) = k*t+r := by
      rw [Nat.mul_succ,Nat.add_mul]
      simp only [r,Nat.mul_comm (q/t) t,Nat.add_assoc,Nat.div_add_mod]
    have h₀ := ih k (by omega) hk
    have h₁ := ih (k+1) (by omega) (by omega)
    change @Good B C (t-1) k (bound (t-1) k) at h₀
    change @Good B C (t-1) (k+1) (bound (t-1) (k+1)) at h₁
    apply transfer sys hpos hk hr hx h₀ h₁
    · intro hp
      have hz : isP t = 1 := ((elts rows (t:=t) ht).1.1).mpr hp
      simp only [gate,hz,if_pos] at hb
      rcases eq_or_ne r 0 with h | h
      · simp only [r] at h
        simp only [h,if_pos] at hb
        exact ⟨fun _ => hb,fun hpos => by dsimp [r] at hpos; omega⟩
      · have nz : q%t ≠ 0 := h
        simp only [if_neg nz] at hb
        exact ⟨fun h' => False.elim (h h'),fun _ => hb⟩
    · intro hp
      have hz : isP t ≠ 1 := fun h => hp (((elts rows (t:=t) ht).1.1).mp h)
      simpa only [gate,if_neg hz] using hb

theorem wide_of_rows (rows : Rows) {n : ℕ} (hn : 14≤n) (hh : n≤120) : Wide n := by
  intro d t q a b hd ht hstop hlo hhi hab ha hb C sys
  have hpi : π t≤n-2 := (Nat.monotone_primeCounting hstop).trans_eq (pi_stop n)
  have hq : 0<q := by omega
  have hbank : bank t q (n-π t) ≤ b :=
    (Nat.mul_le_mul_right (t+1-q) (show q-(n-π t)≤q-(n-d-π t) by omega)).trans hb
  by_cases hlarge : 480≤t
  · have hcost := exit_large (n:=n) (by omega : π t ≤ n) (by omega) hlo hhi
    exact good_cost sys t q hq a ha (by omega) (by omega)
  have hsmall : t<480 := by omega
  have hqcases : q=t/2+1 ∨ q=(t+1)/2+1 := by omega
  obtain ⟨i,hi,hqi⟩ : ∃ i, (i=0 ∨ i=1) ∧ q=(if i=0 then t/2+1 else (t+1)/2+1) := by
    rcases hqcases with e|e
    · exact ⟨0,Or.inl rfl,by simpa using e⟩
    · exact ⟨1,Or.inr rfl,by simpa using e⟩
  have hsafe : safe t i := by
    rcases hi with h|h
    · exact h ▸ (elts rows hsmall).2.2.1
    · exact h ▸ (elts rows hsmall).2.2.2
  let D := t+1-q
  let m := cutpoint (2*t+i)
  let p := wprime (2*t+i)
  let E := bound t q
  let pc := pis t
  change bank t q (n-π t) ≤ b at hbank
  rw [(rates rows hsmall).1] at hbank
  change (q-(n-pc))*D≤b at hbank
  unfold safe at hsafe
  rw [←hqi] at hsafe
  change E=0 ∨ ((m≤ max 14 (pc+2) ∨ E≤(q-(m-1-pc))*D) ∧
    (121≤ m ∨ (p<480 ∧ isP p=1 ∧ pis p≤ m ∧ 2*D≤ p ∧
     q*(t+1)+E+1 ≤ p*(m+1-pis p)+2*((q-(m-pc))*D)))) at hsafe
  have pcnt : pc≤n-2 := by
    change pis t≤n-2
    rw [←(rates rows hsmall).1]
    exact hpi
  apply good rows sys t q hsmall hq a ha (by omega)
  change E ≤ _+_
  rcases hsafe with e|⟨small,big⟩
  · omega
  by_cases test : n < m
  · have hx := small.resolve_left (by omega)
    have hmono := Nat.mul_le_mul_right D (show q-(m-1-pc)≤q-(n-pc) by omega)
    omega
  · obtain ⟨hpl,hpp,hpn,hsl,base⟩ := big.resolve_left (by omega)
    have hp := ((elts rows hpl).1.1).mp hpp
    have cnt := (rates rows hpl).1
    have peak := prime_product_le hp (show π p≤n by omega)
    rw [cnt] at peak
    have hdiff := Nat.mul_le_mul_right D (show q-(m-pc)≤q-(n-pc)+(n-m) by omega)
    rw [Nat.add_mul] at hdiff
    have hslope := Nat.mul_le_mul_right (n-m) hsl
    have hprod : p*(n+1-pis p) = p*(m+1-pis p)+p*(n-m) := by
      rw [←Nat.mul_add]
      congr 1
      omega
    have hdouble : (2*D)*(n-m) = 2*((n-m)*D) := by ring
    omega

end KurkovTiny

namespace KurkovTiny

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def checked0 : PLift (below (fun t => row (0+t)) 12=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def checked12 : PLift (below (fun t => row (12+t)) 12=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def checked24 : PLift (below (fun t => row (24+t)) 12=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def checked36 : PLift (below (fun t => row (36+t)) 12=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def checked48 : PLift (below (fun t => row (48+t)) 12=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def checked60 : PLift (below (fun t => row (60+t)) 12=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def checked72 : PLift (below (fun t => row (72+t)) 12=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def checked84 : PLift (below (fun t => row (84+t)) 12=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def checked96 : PLift (below (fun t => row (96+t)) 12=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def checked108 : PLift (below (fun t => row (108+t)) 12=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def checked120 : PLift (below (fun t => row (120+t)) 12=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def checked132 : PLift (below (fun t => row (132+t)) 12=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def checked144 : PLift (below (fun t => row (144+t)) 12=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def checked156 : PLift (below (fun t => row (156+t)) 12=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def checked168 : PLift (below (fun t => row (168+t)) 12=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def checked180 : PLift (below (fun t => row (180+t)) 12=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def checked192 : PLift (below (fun t => row (192+t)) 12=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def checked204 : PLift (below (fun t => row (204+t)) 12=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def checked216 : PLift (below (fun t => row (216+t)) 12=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def checked228 : PLift (below (fun t => row (228+t)) 12=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def checked240 : PLift (below (fun t => row (240+t)) 12=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def checked252 : PLift (below (fun t => row (252+t)) 12=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def checked264 : PLift (below (fun t => row (264+t)) 12=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def checked276 : PLift (below (fun t => row (276+t)) 12=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def checked288 : PLift (below (fun t => row (288+t)) 12=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def checked300 : PLift (below (fun t => row (300+t)) 12=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def checked312 : PLift (below (fun t => row (312+t)) 12=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def checked324 : PLift (below (fun t => row (324+t)) 12=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def checked336 : PLift (below (fun t => row (336+t)) 12=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def checked348 : PLift (below (fun t => row (348+t)) 12=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def checked360 : PLift (below (fun t => row (360+t)) 12=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def checked372 : PLift (below (fun t => row (372+t)) 12=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def checked384 : PLift (below (fun t => row (384+t)) 12=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def checked396 : PLift (below (fun t => row (396+t)) 12=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def checked408 : PLift (below (fun t => row (408+t)) 12=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def checked420 : PLift (below (fun t => row (420+t)) 12=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def checked432 : PLift (below (fun t => row (432+t)) 12=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def checked444 : PLift (below (fun t => row (444+t)) 12=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def checked456 : PLift (below (fun t => row (456+t)) 12=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def checked468 : PLift (below (fun t => row (468+t)) 12=true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem certified_rows {t : Nat} (h : t<480) : row t=true := by
  by_cases h20 : t < 240
  ·
    by_cases h10 : t < 120
    ·
      by_cases h5 : t < 60
      ·
        by_cases h2 : t < 24
        ·
          by_cases h1 : t < 12
          ·
            have hx := below_true (f:=fun v => row (0+v)) (i:=t-0) checked0.down (by omega)
            change row (0+(t-0))=true at hx
            simpa only [show 0+(t-0)=t by omega] using hx
          ·
            have hx := below_true (f:=fun v => row (12+v)) (i:=t-12) checked12.down (by omega)
            change row (12+(t-12))=true at hx
            simpa only [show 12+(t-12)=t by omega] using hx
        ·
          by_cases h3 : t < 36
          ·
            have hx := below_true (f:=fun v => row (24+v)) (i:=t-24) checked24.down (by omega)
            change row (24+(t-24))=true at hx
            simpa only [show 24+(t-24)=t by omega] using hx
          ·
            by_cases h4 : t < 48
            ·
              have hx := below_true (f:=fun v => row (36+v)) (i:=t-36) checked36.down (by omega)
              change row (36+(t-36))=true at hx
              simpa only [show 36+(t-36)=t by omega] using hx
            ·
              have hx := below_true (f:=fun v => row (48+v)) (i:=t-48) checked48.down (by omega)
              change row (48+(t-48))=true at hx
              simpa only [show 48+(t-48)=t by omega] using hx
      ·
        by_cases h7 : t < 84
        ·
          by_cases h6 : t < 72
          ·
            have hx := below_true (f:=fun v => row (60+v)) (i:=t-60) checked60.down (by omega)
            change row (60+(t-60))=true at hx
            simpa only [show 60+(t-60)=t by omega] using hx
          ·
            have hx := below_true (f:=fun v => row (72+v)) (i:=t-72) checked72.down (by omega)
            change row (72+(t-72))=true at hx
            simpa only [show 72+(t-72)=t by omega] using hx
        ·
          by_cases h8 : t < 96
          ·
            have hx := below_true (f:=fun v => row (84+v)) (i:=t-84) checked84.down (by omega)
            change row (84+(t-84))=true at hx
            simpa only [show 84+(t-84)=t by omega] using hx
          ·
            by_cases h9 : t < 108
            ·
              have hx := below_true (f:=fun v => row (96+v)) (i:=t-96) checked96.down (by omega)
              change row (96+(t-96))=true at hx
              simpa only [show 96+(t-96)=t by omega] using hx
            ·
              have hx := below_true (f:=fun v => row (108+v)) (i:=t-108) checked108.down (by omega)
              change row (108+(t-108))=true at hx
              simpa only [show 108+(t-108)=t by omega] using hx
    ·
      by_cases h15 : t < 180
      ·
        by_cases h12 : t < 144
        ·
          by_cases h11 : t < 132
          ·
            have hx := below_true (f:=fun v => row (120+v)) (i:=t-120) checked120.down (by omega)
            change row (120+(t-120))=true at hx
            simpa only [show 120+(t-120)=t by omega] using hx
          ·
            have hx := below_true (f:=fun v => row (132+v)) (i:=t-132) checked132.down (by omega)
            change row (132+(t-132))=true at hx
            simpa only [show 132+(t-132)=t by omega] using hx
        ·
          by_cases h13 : t < 156
          ·
            have hx := below_true (f:=fun v => row (144+v)) (i:=t-144) checked144.down (by omega)
            change row (144+(t-144))=true at hx
            simpa only [show 144+(t-144)=t by omega] using hx
          ·
            by_cases h14 : t < 168
            ·
              have hx := below_true (f:=fun v => row (156+v)) (i:=t-156) checked156.down (by omega)
              change row (156+(t-156))=true at hx
              simpa only [show 156+(t-156)=t by omega] using hx
            ·
              have hx := below_true (f:=fun v => row (168+v)) (i:=t-168) checked168.down (by omega)
              change row (168+(t-168))=true at hx
              simpa only [show 168+(t-168)=t by omega] using hx
      ·
        by_cases h17 : t < 204
        ·
          by_cases h16 : t < 192
          ·
            have hx := below_true (f:=fun v => row (180+v)) (i:=t-180) checked180.down (by omega)
            change row (180+(t-180))=true at hx
            simpa only [show 180+(t-180)=t by omega] using hx
          ·
            have hx := below_true (f:=fun v => row (192+v)) (i:=t-192) checked192.down (by omega)
            change row (192+(t-192))=true at hx
            simpa only [show 192+(t-192)=t by omega] using hx
        ·
          by_cases h18 : t < 216
          ·
            have hx := below_true (f:=fun v => row (204+v)) (i:=t-204) checked204.down (by omega)
            change row (204+(t-204))=true at hx
            simpa only [show 204+(t-204)=t by omega] using hx
          ·
            by_cases h19 : t < 228
            ·
              have hx := below_true (f:=fun v => row (216+v)) (i:=t-216) checked216.down (by omega)
              change row (216+(t-216))=true at hx
              simpa only [show 216+(t-216)=t by omega] using hx
            ·
              have hx := below_true (f:=fun v => row (228+v)) (i:=t-228) checked228.down (by omega)
              change row (228+(t-228))=true at hx
              simpa only [show 228+(t-228)=t by omega] using hx
  ·
    by_cases h30 : t < 360
    ·
      by_cases h25 : t < 300
      ·
        by_cases h22 : t < 264
        ·
          by_cases h21 : t < 252
          ·
            have hx := below_true (f:=fun v => row (240+v)) (i:=t-240) checked240.down (by omega)
            change row (240+(t-240))=true at hx
            simpa only [show 240+(t-240)=t by omega] using hx
          ·
            have hx := below_true (f:=fun v => row (252+v)) (i:=t-252) checked252.down (by omega)
            change row (252+(t-252))=true at hx
            simpa only [show 252+(t-252)=t by omega] using hx
        ·
          by_cases h23 : t < 276
          ·
            have hx := below_true (f:=fun v => row (264+v)) (i:=t-264) checked264.down (by omega)
            change row (264+(t-264))=true at hx
            simpa only [show 264+(t-264)=t by omega] using hx
          ·
            by_cases h24 : t < 288
            ·
              have hx := below_true (f:=fun v => row (276+v)) (i:=t-276) checked276.down (by omega)
              change row (276+(t-276))=true at hx
              simpa only [show 276+(t-276)=t by omega] using hx
            ·
              have hx := below_true (f:=fun v => row (288+v)) (i:=t-288) checked288.down (by omega)
              change row (288+(t-288))=true at hx
              simpa only [show 288+(t-288)=t by omega] using hx
      ·
        by_cases h27 : t < 324
        ·
          by_cases h26 : t < 312
          ·
            have hx := below_true (f:=fun v => row (300+v)) (i:=t-300) checked300.down (by omega)
            change row (300+(t-300))=true at hx
            simpa only [show 300+(t-300)=t by omega] using hx
          ·
            have hx := below_true (f:=fun v => row (312+v)) (i:=t-312) checked312.down (by omega)
            change row (312+(t-312))=true at hx
            simpa only [show 312+(t-312)=t by omega] using hx
        ·
          by_cases h28 : t < 336
          ·
            have hx := below_true (f:=fun v => row (324+v)) (i:=t-324) checked324.down (by omega)
            change row (324+(t-324))=true at hx
            simpa only [show 324+(t-324)=t by omega] using hx
          ·
            by_cases h29 : t < 348
            ·
              have hx := below_true (f:=fun v => row (336+v)) (i:=t-336) checked336.down (by omega)
              change row (336+(t-336))=true at hx
              simpa only [show 336+(t-336)=t by omega] using hx
            ·
              have hx := below_true (f:=fun v => row (348+v)) (i:=t-348) checked348.down (by omega)
              change row (348+(t-348))=true at hx
              simpa only [show 348+(t-348)=t by omega] using hx
    ·
      by_cases h35 : t < 420
      ·
        by_cases h32 : t < 384
        ·
          by_cases h31 : t < 372
          ·
            have hx := below_true (f:=fun v => row (360+v)) (i:=t-360) checked360.down (by omega)
            change row (360+(t-360))=true at hx
            simpa only [show 360+(t-360)=t by omega] using hx
          ·
            have hx := below_true (f:=fun v => row (372+v)) (i:=t-372) checked372.down (by omega)
            change row (372+(t-372))=true at hx
            simpa only [show 372+(t-372)=t by omega] using hx
        ·
          by_cases h33 : t < 396
          ·
            have hx := below_true (f:=fun v => row (384+v)) (i:=t-384) checked384.down (by omega)
            change row (384+(t-384))=true at hx
            simpa only [show 384+(t-384)=t by omega] using hx
          ·
            by_cases h34 : t < 408
            ·
              have hx := below_true (f:=fun v => row (396+v)) (i:=t-396) checked396.down (by omega)
              change row (396+(t-396))=true at hx
              simpa only [show 396+(t-396)=t by omega] using hx
            ·
              have hx := below_true (f:=fun v => row (408+v)) (i:=t-408) checked408.down (by omega)
              change row (408+(t-408))=true at hx
              simpa only [show 408+(t-408)=t by omega] using hx
      ·
        by_cases h37 : t < 444
        ·
          by_cases h36 : t < 432
          ·
            have hx := below_true (f:=fun v => row (420+v)) (i:=t-420) checked420.down (by omega)
            change row (420+(t-420))=true at hx
            simpa only [show 420+(t-420)=t by omega] using hx
          ·
            have hx := below_true (f:=fun v => row (432+v)) (i:=t-432) checked432.down (by omega)
            change row (432+(t-432))=true at hx
            simpa only [show 432+(t-432)=t by omega] using hx
        ·
          by_cases h38 : t < 456
          ·
            have hx := below_true (f:=fun v => row (444+v)) (i:=t-444) checked444.down (by omega)
            change row (444+(t-444))=true at hx
            simpa only [show 444+(t-444)=t by omega] using hx
          ·
            by_cases h39 : t < 468
            ·
              have hx := below_true (f:=fun v => row (456+v)) (i:=t-456) checked456.down (by omega)
              change row (456+(t-456))=true at hx
              simpa only [show 456+(t-456)=t by omega] using hx
            ·
              have hx := below_true (f:=fun v => row (468+v)) (i:=t-468) checked468.down (by omega)
              change row (468+(t-468))=true at hx
              simpa only [show 468+(t-468)=t by omega] using hx

end KurkovTiny

namespace KurkovTiny

theorem certified_wide {n : ℕ} (hn : 14≤n) (hh : n≤120) : RankSearch.Wide n :=
  wide_of_rows (fun h => certified_rows h) hn hh

end KurkovTiny

theorem OMA.solution : type_of% @OMA.S_oeis_a073818.main := by
  refine ⟨Kurkov.five_exception, ?_⟩
  intro n hn hne
  by_cases h13 : n ≤ 13
  · exact KurkovSmall.tiny_eq KurkovCert.certified_facts (by omega) h13 hne
  by_cases h120 : n ≤ 120
  · have wide := KurkovTiny.certified_wide (n:=n) (by omega) h120
    have hs : KurkovGame.stop n+1 = Kurkov.endpoint n := Nat.sub_add_cancel (Nat.prime_nth_prime _).pos
    apply Kurkov.peak_eq (by omega)
    · simpa [hs] using RankSearch.finite_prefixes wide (by omega) (d:=0) (by decide) (Kurkov.system (OMA.S_oeis_a073818.a n-0))
    · simpa [hs] using RankSearch.finite_prefixes wide (by omega) (d:=1) (by decide) (Kurkov.system (OMA.S_oeis_a073818.a n-1))
  by_cases h1563 : n ≤ 1563
  · exact KurkovRanges.medium_eq KurkovCert.certified_facts (by omega) h1563
  · exact Kurkov.large_eq KurkovGame.certified_density (KurkovGrid.certified_middle KurkovCert.certified_facts) (by omega)
