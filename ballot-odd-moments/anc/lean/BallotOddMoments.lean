import Normalize
import PowerExpansion
import Ratio
import ShellSum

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
