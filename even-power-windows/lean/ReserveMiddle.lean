import CorollaryRankin
import EvenPowerCover
import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic

/-!
# Cofactors of the two neighbors in the intermediate-prime sieve

The finite sets below keep the original argument m. The parameter in a fixed
progression is reconstructed as (m-b)/lcm(k,l), where b is its least retained
argument. This choice keeps all endpoints nonnegative.
-/

namespace EvenPowerCover.Middle

open Finset
open EvenPowerCover.Rankin

/-- The retained arguments from 2 to U. -/
noncomputable def survivors (U y z : ℕ) : Finset ℕ := by
  classical
  exact (Icc 2 U).filter fun m ↦ ∀ p : ℕ, p.Prime → y < p → p ≤ z →
    ¬ (p ∣ m-1 ∨ p ∣ m+1)

def largeFactor (v k z : ℕ) : Prop := ∃ p, p.Prime ∧ z < p ∧ v = k*p

noncomputable def fiber (U z k l : ℕ) : Finset ℕ := by
  classical
  exact (Icc 2 U).filter fun m ↦ largeFactor (m-1) k z ∧ largeFactor (m+1) l z

def pairs (K : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 K) ×ˢ (Icc 1 K)).filter fun t ↦ Nat.gcd t.1 t.2 ∣ 2

private theorem findCofactor {v B y z : ℕ} (hv : 0 < v) (hB : v ≤ B)
    (hns : v ∉ (y+1).smoothNumbers) (hmid : ∀ p : ℕ, p.Prime → y < p → p ≤ z → ¬ p ∣ v) :
    ∃ k, 1 ≤ k ∧ k ≤ B/(z+1) ∧ largeFactor v k z := by
  have h := mt Nat.mem_smoothNumbers'.mpr hns
  push Not at h
  obtain ⟨p, hprime, hpv, hyp⟩ := h
  have hz : z < p := lt_of_not_ge (fun hpz ↦ hmid p hprime (by omega) hpz hpv)
  obtain ⟨k, hk⟩ := hpv
  have hv' : v = k*p := by simpa [Nat.mul_comm] using hk
  have hk' : 0 < k := Nat.pos_of_ne_zero (by intro h; simp [h] at hv'; omega)
  refine ⟨k, hk', (Nat.le_div_iff_mul_le (by omega)).mpr ?_, p, hprime, hz, hv'⟩
  exact (Nat.mul_le_mul_left k hz).trans (hv' ▸ hB)

private theorem compatible {m k l z : ℕ} (hm : 2 ≤ m)
    (ha : largeFactor (m-1) k z) (hb : largeFactor (m+1) l z) : k.gcd l ∣ 2 := by
  obtain ⟨p, _, _, hp⟩ := ha
  obtain ⟨q, _, _, hq⟩ := hb
  have hk := (Nat.gcd_dvd_left k l).trans (show k ∣ m-1 from ⟨p,hp⟩)
  have hl := (Nat.gcd_dvd_right k l).trans (show l ∣ m+1 from ⟨q,hq⟩)
  simpa only [show m+1-(m-1)=2 by omega] using Nat.dvd_sub hl hk

/-- Every nonsmooth survivor has a bounded compatible pair of cofactors. -/
theorem survivors_subset (U y z K : ℕ) (hK : (U+1)/(z+1) ≤ K) :
    survivors U y z ⊆ smoothNeighborArgs U y ∪
      (pairs K).biUnion (fun t ↦ fiber U z t.1 t.2) := by
  classical
  intro m hm
  obtain ⟨hmI,hmid⟩ := mem_filter.mp hm
  obtain ⟨hmL,hmU⟩ := mem_Icc.mp hmI
  by_cases hs : m-1 ∈ (y+1).smoothNumbers ∨ m+1 ∈ (y+1).smoothNumbers
  · exact mem_union_left _ (mem_filter.mpr ⟨hmI,hs⟩)
  · obtain ⟨hsa,hsb⟩ := not_or.mp hs
    obtain ⟨k,hk,hkK,hka⟩ := findCofactor (B := U+1) (by omega) (by omega) hsa
      (fun p hp hy hz h ↦ hmid p hp hy hz (.inl h))
    obtain ⟨l,hl,hlK,hlb⟩ := findCofactor (B := U+1) (by omega) (by omega) hsb
      (fun p hp hy hz h ↦ hmid p hp hy hz (.inr h))
    exact mem_union_right _ (mem_biUnion.mpr ⟨(k,l),
      mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hk,hkK.trans hK⟩,
        mem_Icc.mpr ⟨hl,hlK.trans hK⟩⟩, compatible hmL hka hlb⟩,
      mem_filter.mpr ⟨hmI,hka,hlb⟩⟩)

private theorem dividesOfFactors {m b k l z U : ℕ} (hm : m ∈ fiber U z k l)
    (hb : b ∈ fiber U z k l) : k.lcm l ∣ m-b := by
  classical
  obtain ⟨Im,⟨P,_,_,ha⟩,⟨Q,_,_,hc⟩⟩ := mem_filter.mp hm
  obtain ⟨Ib,⟨P',_,_,hb⟩,⟨Q',_,_,hd⟩⟩ := mem_filter.mp hb
  have hm2 := (mem_Icc.mp Im).1
  have hb2 := (mem_Icc.mp Ib).1
  apply Nat.lcm_dvd
  · have := Nat.dvd_sub (show k ∣ m-1 from ⟨P,ha⟩) (show k ∣ b-1 from ⟨P',hb⟩)
    rwa [show (m-1)-(b-1)=m-b by omega] at this
  · simpa only [show (m+1)-(b+1)=m-b by omega] using
      Nat.dvd_sub (show l ∣ m+1 from ⟨Q,hc⟩) (show l ∣ b+1 from ⟨Q',hd⟩)

/-- The endpoints of every actual retained argument are exact. -/
theorem progressionIndex {m k l z U : ℕ} (hm : m ∈ fiber U z k l)
    (b : ℕ) (hb : b ∈ fiber U z k l) (hbm : b ≤ m) :
    m = b + k.lcm l * ((m-b)/k.lcm l) ∧ (m-b)/k.lcm l < U/k.lcm l+1 := by
  classical
  have he := Nat.mul_div_cancel' (dividesOfFactors hm hb)
  have hmU := (mem_Icc.mp (mem_filter.mp hm).1).2
  exact ⟨by omega, Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))⟩

/-- The two forbidden indices for a progression b+h*i: either neighbor would vanish. -/
noncomputable def forbidden (b h p : ℕ) : Finset (ZMod p) :=
  {(h : ZMod p)⁻¹ * (1-b), (h : ZMod p)⁻¹ * (-1-b)}

private theorem slope_ne {k l p : ℕ} (hp : p.Prime)
    (hk : 0 < k) (hl : 0 < l) (hkp : k < p) (hlp : l < p) : (k.lcm l : ZMod p) ≠ 0 := by
  intro h
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp h
  rcases hp.dvd_mul.mp (hd.trans (Nat.lcm_dvd_mul k l)) with H | H
  · exact (not_lt_of_ge (Nat.le_of_dvd hk H)) hkp
  · exact (not_lt_of_ge (Nat.le_of_dvd hl H)) hlp

theorem forbidden_card {b k l p : ℕ} (hp : p.Prime) (h2 : 2 < p)
    (hk : 0 < k) (hl : 0 < l) (hkp : k < p) (hlp : l < p) :
    (forbidden b (k.lcm l) p).card = 2 := by
  let : Fact p.Prime := ⟨hp⟩
  apply card_pair
  intro e
  have h := mul_left_cancel₀ (inv_ne_zero (slope_ne hp hk hl hkp hlp)) e
  have h2' : (2 : ZMod p) = 0 := by linear_combination h
  have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h2')
  exact (not_lt_of_ge (Nat.le_of_dvd (by decide) hd)) h2

private theorem prime_avoids {v k z p : ℕ} (hf : largeFactor v k z)
    (hprime : p.Prime) (hk : 0 < k) (hkp : k < p) (hpz : p ≤ z) : ¬ p ∣ v := by
  obtain ⟨P,hP,hPz,rfl⟩ := hf
  intro hd
  rcases hprime.dvd_mul.mp hd with h | h
  · exact (not_lt_of_ge (Nat.le_of_dvd hk h)) hkp
  · have := (Nat.dvd_prime hP).mp h
    rcases this with h | h
    · exact hprime.ne_one h
    · omega

noncomputable def sifted (Y : ℕ) (P : Finset ℕ) (bad : (p : ℕ) → Finset (ZMod p)) :
    Finset ℕ := by
  classical
  exact (range Y).filter (fun i ↦ ∀ p ∈ P, (i : ZMod p) ∉ bad p)

/-- Count a fixed pair of cofactors by an ordinary two-root sieve on indices.
The offset b need only be a lower bound in the fiber, for example its minimum. -/
theorem fiber_le_sifted {U z k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    {b : ℕ} (hb : b ∈ fiber U z k l) (hmin : ∀ m ∈ fiber U z k l, b ≤ m)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ k < p ∧ l < p ∧ p ≤ z) :
    (fiber U z k l).card ≤ (sifted (U/k.lcm l+1) P (forbidden b (k.lcm l))).card := by
  classical
  let i (m : ℕ) := (m-b)/k.lcm l
  apply card_le_card_of_injOn i
  · intro m hm
    obtain ⟨he,hi⟩ := progressionIndex hm b hb (hmin m hm)
    obtain ⟨hmI,hfa,hfb⟩ := mem_filter.mp hm
    have hm2 := (mem_Icc.mp hmI).1
    apply mem_filter.mpr
    refine ⟨mem_range.mpr hi, ?_⟩
    intro p hp hi'
    obtain ⟨hprime,hkp,hlp,hpz⟩ := hP p hp
    let : Fact p.Prime := ⟨hprime⟩
    have hh := slope_ne hprime hk hl hkp hlp
    have he' : (m : ZMod p) = b + (k.lcm l : ZMod p) * (i m : ℕ) := by
      simpa only [Nat.cast_add, Nat.cast_mul] using congrArg (fun v : ℕ ↦ (v : ZMod p)) he
    have ha := prime_avoids hfa hprime hk hkp hpz
    have hb' := prime_avoids hfb hprime hl hlp hpz
    rcases mem_insert.mp hi' with H | H
    · have hm1 : (m : ZMod p) = 1 := by rw [he', H, ← mul_assoc, mul_inv_cancel₀ hh]; ring
      apply ha
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one, hm1, sub_self]
    · have H' := mem_singleton.mp H
      have hm1 : (m : ZMod p) = -1 := by rw [he', H', ← mul_assoc, mul_inv_cancel₀ hh]; ring
      apply hb'
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      simp [Nat.cast_add, hm1]
  · intro a ha c hc e
    have h1 := (progressionIndex ha b hb (hmin a ha)).1
    have h2 := (progressionIndex hc b hb (hmin c hc)).1
    change (a-b)/k.lcm l = (c-b)/k.lcm l at e
    rw [e] at h1
    exact h1.trans h2.symm


/-- For a compatible pair the progression has density at most 2/(k*l). -/
theorem inv_lcm_le {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (hg : k.gcd l ∣ 2) :
    ((k.lcm l : ℕ) : ℝ)⁻¹ ≤ 2 * ((k : ℝ)⁻¹ * (l : ℝ)⁻¹) := by
  have hg2 : (k.gcd l : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_dvd (by decide : 0 < 2) hg
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have hh : (0 : ℝ) < k.lcm l := by exact_mod_cast Nat.lcm_pos hk hl
  have he : (k.gcd l : ℝ) * k.lcm l = (k : ℝ)*l := by exact_mod_cast Nat.gcd_mul_lcm k l
  calc
    _ = (k.gcd l : ℝ) * ((k : ℝ)⁻¹ * (l : ℝ)⁻¹) := by
      field_simp
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right hg2 (by positivity)

/-- Summing the progression densities costs at most two harmonic factors. -/
theorem sum_inv_lcm_le (K : ℕ) :
    ∑ t ∈ pairs K, ((t.1.lcm t.2 : ℕ) : ℝ)⁻¹ ≤ 2*(1+Real.log K)^2 := by
  let I := Icc 1 K
  let f (k : ℕ) : ℝ := (k : ℝ)⁻¹
  have hbound : (∑ k ∈ I, f k) ≤ 1+Real.log K := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, I, f]
      using harmonic_le_one_add_log K
  have hf : 0 ≤ ∑ k ∈ I, f k := sum_nonneg fun k _ ↦ by dsimp [f]; positivity
  calc
    _ ≤ ∑ t ∈ pairs K, 2 * (f t.1 * f t.2) := by
      refine sum_le_sum fun t ht ↦ ?_
      obtain ⟨ht, hg⟩ := mem_filter.mp ht
      obtain ⟨hk, hl⟩ := mem_product.mp ht
      exact inv_lcm_le (mem_Icc.mp hk).1 (mem_Icc.mp hl).1 hg
    _ ≤ ∑ t ∈ I ×ˢ I, 2*(f t.1 * f t.2) := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset ..)
      intro t _ _
      dsimp [f]
      positivity
    _ = 2 * (∑ k ∈ I, f k)^2 := by
      rw [← mul_sum, sum_product, sq, sum_mul_sum]
    _ ≤ _ := by gcongr

theorem survivors_card_le_sum (U y z K : ℕ) (hK : (U+1)/(z+1) ≤ K) :
    (survivors U y z).card ≤ (smoothNeighborArgs U y).card +
      ∑ t ∈ pairs K, (fiber U z t.1 t.2).card :=
  (card_le_card (survivors_subset U y z K hK)).trans
    ((card_union_le ..).trans (Nat.add_le_add_left (card_biUnion_le ..) _))

/-- A normalized uniform upper-bound sieve. The progression contains at most
U/lcm(k,l)+1 candidate indices. Each compatible pair can have its own sieve primes. -/
def PairSieveBound (U K : ℕ) (P : ℕ → ℕ → Finset ℕ) (C : ℝ) : Prop :=
  ∀ t ∈ pairs K, ∀ bad : (p : ℕ) → Finset (ZMod p),
    (∀ p ∈ P t.1 t.2, (bad p).card = 2) →
    ((sifted (U/t.1.lcm t.2+1) (P t.1 t.2) bad).card : ℝ) ≤
      C * ((t.1.lcm t.2 : ℕ) : ℝ)⁻¹

/-- The middle count follows from the uniform two-root sieve, with the full
loss from the two cofactor sums explicit. -/
theorem survivors_le_of_pairSieve (U y z K : ℕ) (P : ℕ → ℕ → Finset ℕ)
    (hK : (U+1)/(z+1) ≤ K) {C : ℝ} (hC : 0 ≤ C)
    (hP : ∀ t ∈ pairs K, ∀ p ∈ P t.1 t.2, p.Prime ∧ 2 < p ∧ K < p ∧ p ≤ z)
    (hS : PairSieveBound U K P C) :
    ((survivors U y z).card : ℝ) ≤ (smoothNeighborArgs U y).card + C * (2*(1+Real.log K)^2) := by
  have hcard := survivors_card_le_sum U y z K hK
  have hsum : (∑ t ∈ pairs K, ((fiber U z t.1 t.2).card : ℝ)) ≤
      C*(2*(1+Real.log K)^2) := by
    calc
      _ ≤ ∑ t ∈ pairs K, C*((t.1.lcm t.2 : ℕ) : ℝ)⁻¹ := by
        refine sum_le_sum fun t ht ↦ ?_
        obtain ⟨hk,hl⟩ := mem_product.mp (mem_filter.mp ht).1
        obtain ⟨hk0,hkK⟩ := mem_Icc.mp hk
        obtain ⟨hl0,hlK⟩ := mem_Icc.mp hl
        by_cases he : (fiber U z t.1 t.2).Nonempty
        · let b := (fiber U z t.1 t.2).min' he
          have bound := fiber_le_sifted hk0 hl0 (min'_mem _ he) (fun _ hm ↦ min'_le _ _ hm)
            (P t.1 t.2) (fun p hp ↦
              ⟨(hP t ht p hp).1,hkK.trans_lt (hP t ht p hp).2.2.1,
               hlK.trans_lt (hP t ht p hp).2.2.1,(hP t ht p hp).2.2.2⟩)
          have hs := hS t ht (forbidden b (t.1.lcm t.2)) (fun p hp ↦
            forbidden_card (hP t ht p hp).1 (hP t ht p hp).2.1 hk0 hl0
              (hkK.trans_lt (hP t ht p hp).2.2.1) (hlK.trans_lt (hP t ht p hp).2.2.1))
          exact (show ((fiber U z t.1 t.2).card : ℝ) ≤ _ by exact_mod_cast bound).trans hs
        · rw [not_nonempty_iff_eq_empty.mp he, card_empty, Nat.cast_zero]
          positivity
      _ = _ := (mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_inv_lcm_le K) hC
  exact (show ((survivors U y z).card : ℝ) ≤ (smoothNeighborArgs U y).card +
    ∑ t ∈ pairs K, ((fiber U z t.1 t.2).card : ℝ) by exact_mod_cast hcard).trans
      (add_le_add_right hsum _)

/-- The concrete middle bound at the manuscript's smoothness cutoff. -/
theorem survivors_at_cutoff (U z K : ℕ) {w : ℝ} (P : ℕ → ℕ → Finset ℕ)
    (hw : 1 < w) (hU : w ≤ ↑(U+1 : ℕ)) (hL : 4000000 ≤ Real.log w)
    (hK : (U+1)/(z+1) ≤ K) {C : ℝ} (hC : 0 ≤ C)
    (hP : ∀ t ∈ pairs K, ∀ p ∈ P t.1 t.2, p.Prime ∧ 2 < p ∧ K < p ∧ p ≤ z)
    (hS : PairSieveBound U K P C) :
    ((survivors U ⌊Real.exp (Real.log w / (10*Real.log (Real.log w)))⌋₊ z).card : ℝ) ≤
      2*((101 : ℝ)^3*(U+1 : ℕ)/(Real.log w)^7) + C*(2*(1+Real.log K)^2) :=
  (survivors_le_of_pairSieve U _ z K P hK hC hP hS).trans
    (add_le_add_left (smoothNeighbors_at_cutoff U hw hU hL) _)

/-- With phase p-1, one intermediate prime disposes of both actual labels. -/
theorem neighbor_divisor {d m p : ℕ} (hd : Even d) (hm : 1 ≤ m) (hp : p.Prime)
    (h : p ∣ m-1 ∨ p ∣ m+1) : p ∣ m^d + (p-1) ∧ p ∣ (p-1)*m^d+1 := by
  have phase : ((p-1 : ℕ) : ZMod p) = -1 := by
    rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one, ZMod.natCast_self, zero_sub]
  have root : (m : ZMod p) = 1 ∨ (m : ZMod p) = -1 := by
    rcases h with h | h
    · left
      have e := (ZMod.natCast_eq_zero_iff _ _).mpr h
      rw [Nat.cast_sub hm, Nat.cast_one] at e
      exact sub_eq_zero.mp e
    · right
      have e := (ZMod.natCast_eq_zero_iff _ _).mpr h
      rw [Nat.cast_add, Nat.cast_one] at e
      exact eq_neg_of_add_eq_zero_left e
  obtain ⟨ha,hb⟩ := evenPowerLocal hd phase root
  constructor
  · apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa only [Nat.cast_add, Nat.cast_pow, add_comm] using ha
  · apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one] using hb

/-- This actual failed-label set allows either polynomial to remain unsieved. -/
noncomputable def missedMiddle (d U y z : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 U).filter fun m ↦ ∀ p : ℕ, p.Prime → y < p → p ≤ z →
    ¬ (p ∣ m^d+(p-1) ∧ p ∣ (p-1)*m^d+1)

theorem missedMiddle_subset {d U y z : ℕ} (hd : Even d) (hex : ∃ p, p.Prime ∧ y < p ∧ p ≤ z) :
    missedMiddle d U y z ⊆ survivors U y z := by
  classical
  intro m hm
  obtain ⟨hI,hf⟩ := mem_filter.mp hm
  obtain ⟨hm1,hmU⟩ := mem_Icc.mp hI
  have hm2 : 2 ≤ m := by
    by_contra! hn
    have h1 : m=1 := by omega
    obtain ⟨p,hp,hy,hz⟩ := hex
    exact hf p hp hy hz (neighbor_divisor hd hm1 hp (.inl (by simp [h1])))
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hm2,hmU⟩,fun p hp hy hz h ↦
    hf p hp hy hz (neighbor_divisor hd hm1 hp h)⟩

/-- The canonical integer cutoff obeys the logarithmic cofactor bound from
the window U ≤ w L^e and the intermediate cutoff w ≤ 2(z+1). -/
theorem cofactor_log_bound {U z : ℕ} {w : ℝ} (e : ℕ) (hw : 1 < w) (hU : 1 ≤ U)
    (hL : 1 ≤ Real.log (Real.log w)) (hz : w ≤ 2*(z+1 : ℕ))
    (hmax : (U : ℝ) ≤ w*(Real.log w)^e) :
    1+Real.log ((U+1)/(z+1) : ℕ) ≤ ((e:ℝ)+4)*Real.log (Real.log w) := by
  let K := (U+1)/(z+1)
  have hw0 := zero_lt_one.trans hw
  have hL0 := Real.log_pos hw
  have hKz : (K:ℝ)*(z+1 : ℕ) ≤ (U+1 : ℕ) := by
    exact_mod_cast Nat.div_mul_le_self (U+1) (z+1)
  have hU' : (1 : ℝ) ≤ U := by exact_mod_cast hU
  have hK : (K : ℝ) ≤ 4*(Real.log w)^e := by
    apply (mul_le_mul_iff_right₀ hw0).mp
    calc
      w*(K:ℝ) ≤ (2*(z+1:ℕ)) * K := mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg K)
      _ ≤ 4 * (U : ℝ) := by push_cast at hKz ⊢; nlinarith
      _ ≤ w*(4*(Real.log w)^e) := by linarith
  by_cases hk : K=0
  · change 1+Real.log (K:ℝ) ≤ _
    rw [hk]
    simp only [Nat.cast_zero,Real.log_zero,add_zero]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) e) (zero_le_one.trans hL)]
  · have hh := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hk) hK
    rw [Real.log_mul (by norm_num) (pow_pos hL0 e).ne', Real.log_pow] at hh
    have h4 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
    change 1+Real.log (K:ℝ) ≤ _
    linarith

/-- The middle survivor bound with the manuscript's V^4/L^2 normalization.
Only the uniform two-root bound on the supplied primes is analytic input.
The hypotheses on U and z display the range used in choosing these primes. -/
theorem paper_middle_bound {U z : ℕ} {w A : ℝ} (e : ℕ) (P : ℕ → ℕ → Finset ℕ)
    (hw : 1 < w) (hU : w ≤ ↑(U+1 : ℕ)) (hL : 4000000 ≤ Real.log w)
    (hz : w ≤ 2*(z+1 : ℕ)) (hmax : (U : ℝ) ≤ w*(Real.log w)^e) (hA : 0 ≤ A)
    (hP : ∀ t ∈ pairs ((U+1)/(z+1)), ∀ p ∈ P t.1 t.2,
      p.Prime ∧ 2 < p ∧ (U+1)/(z+1) < p ∧ p ≤ z)
    (hS : PairSieveBound U ((U+1)/(z+1)) P
      (A*U*(Real.log (Real.log w))^2/(Real.log w)^2)) :
    ((survivors U ⌊Real.exp (Real.log w/(10*Real.log (Real.log w)))⌋₊ z).card : ℝ) ≤
      (4*101^3+2*A*((e:ℝ)+4)^2)*U*(Real.log (Real.log w))^4/(Real.log w)^2 := by
  let L := Real.log w
  let V := Real.log L
  let K := (U+1)/(z+1)
  have hL0 : 0 < L := Real.log_pos hw
  have hL1 : 1 ≤ L := by dsimp [L]; linarith
  have hV : 1 ≤ V := (Real.le_log_iff_exp_le hL0).mpr
    (Real.exp_one_lt_three.le.trans (by dsimp [L]; linarith))
  have hU' : 1 ≤ U := Nat.one_le_iff_ne_zero.mpr (by intro h; simp [h] at hU; linarith)
  have hck := cofactor_log_bound e hw hU' hV hz hmax
  have hkl : 0 ≤ 1+Real.log (K:ℝ) := by
    by_cases hk : K=0
    · simp [hk]
    · exact add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk))
  have hkc : (1+Real.log (K:ℝ))^2 ≤ (((e:ℝ)+4)*V)^2 := pow_le_pow_left₀ hkl hck 2
  have hU1 : (↑(U+1 : ℕ) : ℝ) ≤ 2*U := by exact_mod_cast (show U+1 ≤ 2*U by omega)
  have hV4 : 1 ≤ V^4 := one_le_pow₀ hV
  have hL5 : 1 ≤ L^5 := one_le_pow₀ hL1
  have hsmall : 2*((101:ℝ)^3*(U+1:ℕ)/L^7) ≤ 4*(101:ℝ)^3*U*V^4/L^2 := by
    rw [show L^7 = L^2*L^5 by ring, div_mul_eq_div_div]
    have h0 : 0 ≤ (101:ℝ)^3*(U+1:ℕ)/L^2 := by positivity
    have h1 := div_le_self h0 hL5
    calc
      _ ≤ 2*(101^3*(U+1:ℕ)/L^2) := by gcongr
      _ ≤ 2*(101^3*(2*(U:ℝ))/L^2) := by gcongr
      _ = (4*101^3*(U:ℝ)/L^2)*1 := by ring
      _ ≤ (4*101^3*(U:ℝ)/L^2)*V^4 := by gcongr
      _ = _ := by ring
  have hrough : A*U*V^2/L^2*(2*(1+Real.log (K:ℝ))^2) ≤
      2*A*((e:ℝ)+4)^2*U*V^4/L^2 := by
    calc
      _ ≤ (A*U*V^2/L^2)*(2*((e+4:ℝ)*V)^2) := by gcongr
      _ = _ := by ring
  have h := survivors_at_cutoff U z K P hw hU hL (le_refl _) (by positivity) hP hS
  exact h.trans ((add_le_add hsmall hrough).trans_eq (by ring))

#print axioms survivors_subset
#print axioms progressionIndex
#print axioms forbidden_card
#print axioms fiber_le_sifted
#print axioms sum_inv_lcm_le
#print axioms survivors_at_cutoff
#print axioms missedMiddle_subset
#print axioms paper_middle_bound
end EvenPowerCover.Middle
