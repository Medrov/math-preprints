import RowMoments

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
