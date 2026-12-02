import Mathlib

/-!
# Completing the finite additive covering for Corollary 2

The analytic sieve supplies a partial covering and a bound on the number of
missed arguments. Here the remaining primes are assigned injectively and
their residues are joined to the old coordinates. The product includes
unused primes, so it agrees with the modulus in the paper.

The library inputs are mathlib's finite Hall marriage theorem and finite
Chinese remainder theorem, together with coprimality of distinct primes.
-/

namespace EvenPowerCover

/-- A positive argument at most z² has at most one prime factor greater than z. -/
theorem atMostOneReserveDivisor {pool : Finset ℕ} {m z : ℕ}
    (hm : 0 < m) (hsize : m ≤ z ^ 2)
    (hp : ∀ p ∈ pool, p.Prime ∧ z < p) :
    (pool.filter (fun p => p ∣ m)).card ≤ 1 := by
  apply Finset.card_le_one_iff.mpr
  intro p q hp' hq'
  obtain ⟨hpin, hpm⟩ := Finset.mem_filter.mp hp'
  obtain ⟨hqin, hqm⟩ := Finset.mem_filter.mp hq'
  by_contra hne
  have hcop := (Nat.coprime_primes (hp p hpin).1 (hp q hqin).1).mpr hne
  have hle := Nat.le_of_dvd hm (hcop.mul_dvd_of_dvd_of_dvd hpm hqm)
  have hbig := Nat.mul_le_mul (Nat.succ_le_of_lt (hp p hpin).2)
    (Nat.succ_le_of_lt (hp q hqin).2)
  nlinarith

/-- Each missed argument receives its own prime, avoiding its possible forbidden divisor. -/
theorem assignReservePrimes (missed pool : Finset ℕ) (hroom : missed.card < pool.card)
    (hblocked : ∀ m ∈ missed, (pool.filter (fun p => p ∣ m)).card ≤ 1) :
    ∃ f : ↥missed → ℕ, Function.Injective f ∧
      ∀ m, f m ∈ pool ∧ ¬ f m ∣ (m : ℕ) := by
  classical
  let allowed (m : ↥missed) := pool.filter fun p => ¬ p ∣ (m : ℕ)
  have hall : ∀ s : Finset ↥missed, s.card ≤ (s.biUnion allowed).card := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨m, hm⟩
    · simp
    · have hbad := hblocked m m.property
      have hsum := pool.card_filter_add_card_filter_not fun p => p ∣ (m : ℕ)
      have hgood : missed.card ≤ (allowed m).card := by dsimp [allowed]; omega
      have hs : s.card ≤ missed.card := by simpa using s.card_le_univ
      exact hs.trans (hgood.trans (Finset.card_le_card (Finset.subset_biUnion_of_mem allowed hm)))
  obtain ⟨f, hf, hvalid⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' allowed).mp hall
  exact ⟨f, hf, fun m => Finset.mem_filter.mp (hvalid m)⟩

/-- A partial cover outside the pool extends to a cover at a residue smaller than
the full odd prime product. The previous coordinates outside the pool are preserved. -/
theorem completeAdditiveCover (primes pool missed : Finset ℕ) (old : ℕ → ℕ) (d U : ℕ)
    (hprimes : ∀ p ∈ primes, p.Prime ∧ p ≠ 2) (hpool : pool ⊆ primes)
    (hroom : missed.card < pool.card)
    (hblocked : ∀ m ∈ missed, (pool.filter (fun p => p ∣ m)).card ≤ 1)
    (hpartial : ∀ m, 1 ≤ m → m ≤ U → m ∉ missed →
      ∃ p ∈ primes, p ∉ pool ∧ p ∣ m ^ d + old p) :
    Odd (∏ p ∈ primes, p) ∧
      ∃ r < ∏ p ∈ primes, p,
        (∀ p ∈ primes, p ∉ pool → r ≡ old p [MOD p]) ∧
        ∀ m, 1 ≤ m → m ≤ U →
          ∃ p : ℕ, 2 ≤ p ∧ p ∣ (∏ t ∈ primes, t) ∧ p ∣ m ^ d + r := by
  classical
  obtain ⟨f, hf, hassigned⟩ := assignReservePrimes missed pool hroom hblocked
  let target (m : ↥missed) := (f m - 1) * (m : ℕ) ^ d
  let residue := Function.extend f target old
  have hnonzero : ∀ p ∈ primes, id p ≠ 0 := fun p hp => (hprimes p hp).1.ne_zero
  have hcop : Set.Pairwise (primes : Set ℕ) Nat.Coprime := by
    intro p hp q hq hne
    exact (Nat.coprime_primes (hprimes p hp).1 (hprimes q hq).1).2 hne
  let r := Nat.chineseRemainderOfFinset residue id primes hnonzero hcop
  have hres (p : ℕ) (hp : p ∈ primes) : (r : ℕ) ≡ residue p [MOD p] :=
    r.property p hp
  have hold (p : ℕ) (hp : p ∈ primes) (hfree : p ∉ pool) :
      (r : ℕ) ≡ old p [MOD p] := by
    have hout : ¬ ∃ m, f m = p := by
      rintro ⟨m, rfl⟩
      exact hfree (hassigned m).1
    simpa [residue, Function.extend_apply' target old p hout] using hres p hp
  have hodd : Odd (∏ p ∈ primes, p) := by
    apply Nat.coprime_two_left.mp
    exact Nat.coprime_prod_right_iff.mpr fun p hp =>
      (hprimes p hp).1.odd_of_ne_two (hprimes p hp).2 |>.coprime_two_left
  refine ⟨hodd, r, Nat.chineseRemainderOfFinset_lt_prod residue id hnonzero hcop, hold, ?_⟩
  intro m hm hU
  suffices h : ∃ p ∈ primes, p ∣ m ^ d + (r : ℕ) by
    obtain ⟨p, hp, hdiv⟩ := h
    exact ⟨p, (hprimes p hp).1.two_le, Finset.dvd_prod_of_mem id hp, hdiv⟩
  by_cases hmiss : m ∈ missed
  · let i : ↥missed := ⟨m, hmiss⟩
    let p := f i
    have hp : p ∈ primes := hpool (hassigned i).1
    have hz : p ≠ 0 := (hprimes p hp).1.ne_zero
    have hrt : (r : ℕ) ≡ (p - 1) * m ^ d [MOD p] := by
      simpa [residue, p, hf.extend_apply, target, i] using hres (f i) hp
    refine ⟨p, hp, ((hrt.add_left (m ^ d)).dvd_iff (dvd_refl p)).2 ?_⟩
    have heq : m ^ d + (p - 1) * m ^ d = p * m ^ d := by
      calc
        _ = ((p - 1) + 1) * m ^ d := by ring
        _ = p * m ^ d := by rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hz)]
    exact heq ▸ dvd_mul_right p (m ^ d)
  · obtain ⟨p, hp, hfree, hdiv⟩ := hpartial m hm hU hmiss
    exact ⟨p, hp, (((hold p hp hfree).add_left (m ^ d)).dvd_iff (dvd_refl p)).2 hdiv⟩

#print axioms atMostOneReserveDivisor
#print axioms assignReservePrimes
#print axioms completeAdditiveCover

end EvenPowerCover
