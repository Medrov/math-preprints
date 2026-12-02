import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Congruences and a finite square certificate

Supporting file for *Long simultaneous runs of composite values for even powers*.
Checked with Lean 4.33.1 and mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474.
From a matching mathlib project, run
`lake env lean -DwarningAsError=true /path/to/EvenPowerCover.lean`.

The finite computations use kernel reduction. The code checks the given numerical
CRT class; the sieve estimates and asymptotic assertions are proved in the paper.
-/

namespace EvenPowerCover

/-- The intermediate residue kills both values at either neighboring root. -/
theorem evenPowerLocal {p d : ℕ} {q m : ZMod p} (hd : Even d)
    (hq : q = -1) (hm : m = 1 ∨ m = -1) :
    q + m ^ d = 0 ∧ q * m ^ d + 1 = 0 := by
  obtain ⟨k, rfl⟩ := hd
  have h : m ^ (k + k) = 1 := by
    rcases hm with rfl | rfl
    · simp
    · rw [← two_mul, pow_mul]
      simp
  simp [h, hq]

/-- Transfer any small covering divisor from the representative to its CRT class. -/
theorem coverTransfer {M R q x b : ℕ} (hc : q ≡ R [MOD M])
    (hx : 1 ≤ x) (hb : b < q)
    (ha : ∃ p, 2 ≤ p ∧ p ≤ b ∧ p ∣ M ∧ p ∣ R + x)
    (hm : ∃ p, 2 ≤ p ∧ p ≤ b ∧ p ∣ M ∧ p ∣ R * x + 1) :
    ¬ (q + x).Prime ∧ ¬ (q * x + 1).Prime := by
  obtain ⟨p, hp, hpb, hpM, hpR⟩ := ha
  obtain ⟨s, hs, hsb, hsM, hsR⟩ := hm
  constructor
  · exact Nat.not_prime_of_dvd_of_lt (((hc.add_right x).dvd_iff hpM).mpr hpR) hp (by omega)
  · have hqx : q ≤ q * x := by simpa using Nat.mul_le_mul_left q hx
    exact Nat.not_prime_of_dvd_of_lt
      ((((hc.mul_right x).add_right 1).dvd_iff hsM).mpr hsR) hs (by omega)

/-- The representative and modulus are the CRT integers from the square certificate. -/
def R : ℕ := 89078268402384498143472133134373451675524606168546310282914875577876111428432311994498170344047516131059064466102127452467053168981886880271515329688760581480702846727392924936903118236234299366633499322683128190564526627670099206645232509320829305355588687065651561885827838933164459676093910188833266345644231517874473145640454926085276419848353195781

def M : ℕ := 101883955946297451400519551502188095117579763228541393151572980069109149895178770426979702127639805442968987768662707776836601170343532419017187825088149566378575761868346503960753401635410884983563035846125192757066413778876462235919012073577748784785885139391268601357144992136582223206529548146630258328482143075105784421183243846171692127489633798470

def primes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
   53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113,
   127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197,
   199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281,
   283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379,
   383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463,
   467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571,
   577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
   661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761,
   769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853]

private def hasDivisor (v : ℕ) : Bool := decide (v.gcd M ≠ 1)

private def coveredIndex (i : ℕ) : Bool :=
  let x := (i + 1) ^ 2
  hasDivisor (R + x) && hasDivisor (R * x + 1)

set_option maxRecDepth 32000
set_option maxHeartbeats 0

theorem classData : R < M ∧ R.Coprime M ∧ M = primes.prod ∧ primes.length = 147 := by
  decide +kernel

private theorem primesData :
    primes.all (fun p => decide (p.Prime ∧ p ≤ 853)) = true := by
  decide +kernel

private theorem certificate : (List.range 4096).all coveredIndex = true := by
  decide +kernel

private theorem primeDividesEntry {p : ℕ} (hp : p.Prime) (ps : List ℕ)
    (h : p ∣ ps.prod) : ∃ a ∈ ps, p ∣ a := by
  induction ps with
  | nil => exact (hp.not_dvd_one h).elim
  | cons a tail ih =>
    rcases hp.dvd_mul.mp h with h | h
    · exact ⟨a, List.mem_cons_self, h⟩
    · obtain ⟨b, hb, hpb⟩ := ih h
      exact ⟨b, List.mem_cons_of_mem a hb, hpb⟩

private theorem witness {v : ℕ} (h : hasDivisor v = true) :
    ∃ p, 2 ≤ p ∧ p ≤ 853 ∧ p ∣ M ∧ p ∣ v := by
  obtain ⟨p, hp, hg⟩ := Nat.exists_prime_and_dvd (of_decide_eq_true h)
  have hpM := hg.trans (Nat.gcd_dvd_right v M)
  obtain ⟨a, ha, hpa⟩ := primeDividesEntry hp primes (classData.2.2.1 ▸ hpM)
  obtain ⟨haPrime, hab⟩ := of_decide_eq_true (List.all_eq_true.mp primesData a ha)
  exact ⟨p, hp.two_le, (Nat.le_of_dvd haPrime.pos hpa).trans hab,
    hpM, hg.trans (Nat.gcd_dvd_left v M)⟩

/-- Both polynomials are composite throughout the certified interval. -/
theorem squareWindow {q m : ℕ} (hq : 853 < q) (hc : q ≡ R [MOD M])
    (hm : 1 ≤ m) (hB : m ≤ 4096) :
    ¬ (q + m ^ 2).Prime ∧ ¬ (q * m ^ 2 + 1).Prime := by
  have hi : m - 1 ∈ List.range 4096 := List.mem_range.mpr (by omega)
  have hs := List.all_eq_true.mp certificate (m - 1) hi
  unfold coveredIndex at hs
  rw [Nat.sub_add_cancel hm] at hs
  obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hs
  exact coverTransfer hc (Nat.one_le_pow 2 m hm) hq (witness ha) (witness hb)

/-- The certified reduced class gives prime centers beyond every bound. -/
theorem primeSquareWindows (B : ℕ) :
    ∃ q > B, q.Prime ∧ ∀ m, 1 ≤ m → m ≤ 4096 →
      ¬ (q + m ^ 2).Prime ∧ ¬ (q * m ^ 2 + 1).Prime := by
  obtain ⟨q, hq, hp, hc⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max B 853) (show M ≠ 0 by decide +kernel)
      classData.2.1
  exact ⟨q, lt_of_le_of_lt (le_max_left ..) hq, hp,
    fun _ hm hB => squareWindow (lt_of_le_of_lt (le_max_right ..) hq) hc hm hB⟩

#print axioms evenPowerLocal
#print axioms coverTransfer
#print axioms classData
#print axioms squareWindow
#print axioms primeSquareWindows

end EvenPowerCover
