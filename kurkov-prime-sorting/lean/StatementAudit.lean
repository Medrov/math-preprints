import KurkovProof

/-! Reader-facing checks for the one-based indexing in Kurkov's conjecture. -/
namespace KurkovAudit

open OMA.S_oeis_a073818

/-- After stage m the value in one-based position m is constant. -/
theorem stabilized (m : ℕ) (hm : 0 < m) (t : ℕ) (ht : m ≤ t) :
    PS t (m - 1) = b m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction d with
  | zero => simp [b]
  | succ d ih =>
    change PS (m + d + 1) (m - 1) = b m
    rw [Kurkov.stage_of_pos (t := m + d + 1) (by omega), Nat.add_sub_cancel]
    simpa [applyP, show m - 1 < m + d + 1 by omega] using ih

/-- The arithmetic maximum and position used in the paper, unfolded. -/
theorem paper_theorem (n : ℕ) (hn : 2 ≤ n) (hfive : n ≠ 5) :
    b (Nat.nth Nat.Prime (n - 2) + 1) =
      (Finset.Icc 1 n).sup (fun i => Nat.nth Nat.Prime (i - 1) * (n + 1 - i)) := by
  simpa only [a, c, show n - 1 - 1 = n - 2 by omega] using
    (OMA.solution.2 n (by omega) hfive).symm

/-- Every legal position within a sorted block uses an existing list entry. -/
theorem valid_block_index (t k : ℕ) (s : ℕ → ℕ) (ht : 0 < t) :
    k % t < (Kurkov.ordered t s (k / t)).length := by
  simpa only [Kurkov.ordered_length] using Nat.mod_lt k ht

/-- The zero-based nth-prime operation selects the (n-1)st prime. -/
theorem endpoint_rank (n : ℕ) (hn : 2 ≤ n) :
    (Kurkov.endpoint n).Prime ∧ Nat.primeCounting (Kurkov.endpoint n) = n-1 := by
  constructor
  · exact Nat.prime_nth_prime _
  · unfold Kurkov.endpoint
    rw [KurkovGame.pi_nth]
    omega

/-- Exact exception values obtained from checked counts at thresholds 14 and 16. -/
theorem exception_values : a 5 = 15 ∧ b 8 = 16 := by
  have ha : a 5 = 15 := by
    rw [KurkovSmall.score_eq KurkovCert.certified_facts (by decide)]
    decide +kernel
  have h14 : 7 ≤ Kurkov.C 14 7 1 :=
    (show 7 ≤ (KurkovSmall.rows 14 6).entry 14 7 1 by decide +kernel).trans
      ((KurkovSmall.rows_sound KurkovCert.certified_facts 14 6 (by decide)).2 1 (by decide))
  have h16 : 14 ≤ Kurkov.C 16 7 2 :=
    (show 14 ≤ (KurkovSmall.rows 16 6).entry 16 7 2 by decide +kernel).trans
      ((KurkovSmall.rows_sound KurkovCert.certified_facts 16 6 (by decide)).2 2 (by decide))
  have hb : b 8 = PS 7 7 := by
    change PS 8 7 = PS 7 7
    rw [Kurkov.stage_of_pos (t:=8) (by decide)]
    simp [applyP]
  have hc : c 4 = b 8 := by simp [c, Nat.nth_prime_three_eq_seven]
  have hne := OMA.solution.1
  have hi := (Kurkov.full_iff 16 (PS 7) 14).mp h16 7 (by decide)
  have hlo : 15 ≤ PS 7 7 := by
    by_contra! h
    have first := (Kurkov.full_iff 14 (PS 7) 7).mp h14
    have all8 : 8 ≤ Kurkov.small 14 (PS 7) 8 := by
      apply (Kurkov.full_iff _ _ _).mpr
      intro j hj
      by_cases hj' : j < 7
      · exact first j hj'
      · have : j = 7 := by omega
        simpa [this] using (show PS 7 7 ≤ 14 by omega)
    have all14 := Kurkov.prime_full_block (B:=14) (t:=7) (q:=1)
      (by decide) (by decide) all8
    have hep : Kurkov.endpoint 5 = 7 := Nat.nth_prime_three_eq_seven
    have contradiction := Kurkov.sup_lower (n:=5) (B:=14) (by decide)
      (by simpa only [hep] using all14)
    omega
  exact ⟨ha, by omega⟩

/-- The first block is below the peak for every n in the induction ranges. -/
theorem first_cut {n : ℕ} (hn : 14 ≤ n) :
    Kurkov.endpoint n ≤ Kurkov.C (a n - 1) (Kurkov.endpoint n) 1 := by
  have hs : KurkovGame.stop n + 1 = Kurkov.endpoint n :=
    Nat.sub_add_cancel (Nat.prime_nth_prime _).pos
  by_cases h : n ≤ 1563
  · have good : RankSearch.Wide n := by
      by_cases ht : n ≤ 120
      · exact KurkovTiny.certified_wide hn ht
      · exact KurkovRanges.finite_wide KurkovCert.certified_facts (by omega) h
    simpa [hs] using RankSearch.finite_prefixes good (by omega) (d:=1)
      (by decide) (Kurkov.system (a n - 1))
  · simpa [hs] using KurkovGame.peak_prefixes KurkovGame.certified_density
      (KurkovGrid.certified_middle KurkovCert.certified_facts) (n:=n) (d:=1)
      (by omega) (by decide) (Kurkov.system (a n - 1))

theorem strict_record {n j : ℕ} (hn : 14 ≤ n) (hj : 0 < j) (hjp : j ≤ Kurkov.endpoint n) :
    b j < b (Kurkov.endpoint n + 1) := by
  let p := Kurkov.endpoint n
  have hp : p.Prime := Nat.prime_nth_prime _
  have bound : p ≤ Kurkov.small (a n - 1) (PS p) p := by
    simpa [p, Kurkov.C] using first_cut hn
  have h := (Kurkov.full_iff _ _ _).mp bound (j-1) (by dsimp [p]; omega)
  rw [stabilized j hj p hjp] at h
  have apos : 0 < a n := by
    have mem : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have top := Finset.le_sup (f:=fun i => Nat.nth Nat.Prime (i-1)*(n+1-i)) mem
    change 0 < (Finset.Icc 1 n).sup _
    simp only [Nat.sub_self, Nat.nth_prime_zero_eq_two, Nat.add_sub_cancel] at top
    omega
  have equal : b (p+1) = a n := by
    simpa [p, Kurkov.endpoint, a] using paper_theorem n (by omega) (by omega)
  change b j < b (p+1)
  omega

end KurkovAudit

#print axioms OMA.solution
#print axioms KurkovAudit.paper_theorem
#print axioms KurkovAudit.stabilized
#print axioms KurkovAudit.valid_block_index
#print axioms KurkovAudit.endpoint_rank
#print axioms KurkovAudit.exception_values
#print axioms KurkovAudit.strict_record
