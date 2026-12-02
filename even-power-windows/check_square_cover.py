"""Reconstruct the residue class in section 9, then check the published diagnostics."""

from collections import Counter
from math import gcd, isqrt


def primes_up_to(limit):
    return [
        p for p in range(2, limit + 1)
        if all(p % j for j in range(2, isqrt(p) + 1))
    ]


def target(square, reciprocal, p):
    if square % p == 0:
        return None
    return -(pow(square, -1, p) if reciprocal else square) % p


def require(condition, description):
    if not condition:
        raise ValueError(description)


def main():
    limit = 4096
    primes = primes_up_to(1000)
    phases = {p: p - 1 for p in primes if 31 < p <= 499}
    squares = [n * n for n in range(1, limit + 1)]
    remaining = [
        (s, reciprocal) for s in squares
        if all((s - 1) % p for p in phases)
        for reciprocal in (False, True)
    ]
    after_middle = len(remaining)
    require(len(phases) == 84 and after_middle == 1976, "intermediate-prime counts")

    for p in primes:
        if p > 31 or not remaining:
            break
        hits = Counter(target(s, reciprocal, p) for s, reciprocal in remaining)
        hits.pop(None, None)
        if hits:
            phase = min(hits, key=lambda a: (-hits[a], a))
            phases[p] = phase
            remaining = [
                (s, reciprocal) for s, reciprocal in remaining
                if target(s, reciprocal, p) != phase
            ]
    after_small = len(remaining)
    small = [p for p in primes if p <= 31]
    expected_residues = [1, 2, 1, 3, 2, 9, 15, 8, 11, 7, 3]
    require([phases[p] for p in small] == expected_residues, "small-prime residues")
    require(Counter(t for _, t in remaining) == {False: 25, True: 27}, "remaining labels")
    shared = {isqrt(s) for s, _ in remaining if (s, False) in remaining and (s, True) in remaining}
    require(shared == {1050, 2694, 2730, 3324, 3696}, "arguments with two remaining labels")

    unused = [p for p in primes if p > 499]
    final_assignments = []
    for s, reciprocal in remaining:
        p = next(p for p in unused if s % p)
        unused.remove(p)
        phases[p] = target(s, reciprocal, p)
        final_assignments.append((isqrt(s), int(reciprocal), p, phases[p]))
    require(final_assignments[:3] == [(120, 0, 503, 187), (540, 0, 509, 57),
                                      (594, 1, 521, 359)], "initial assignments")
    require(final_assignments[-1] == (4026, 0, 853, 30), "final assignment")

    residue, modulus = 0, 1
    for p, phase in sorted(phases.items()):
        residue += modulus * ((phase - residue) * pow(modulus, -1, p) % p)
        modulus *= p
    require(sorted(phases) == primes_up_to(853), "prime list")
    require(len(phases) == 147 and gcd(residue, modulus) == 1, "reduced class")
    require(all(residue % p == a for p, a in phases.items()), "CRT coordinates")
    require(len(str(residue)) == 353 and len(str(modulus)) == 354, "CRT lengths")
    require(residue % 10**12 == 848353195781, "residue checksum")
    require(modulus % 10**12 == 489633798470, "modulus checksum")
    single = Counter()
    for s in squares:
        for t, value in enumerate((residue + s, residue * s + 1)):
            divisor = gcd(value, modulus)
            require(divisor > 1, f"uncovered label {(isqrt(s), t)}")
            # The modulus is squarefree, so a prime gcd means a unique witness.
            if divisor in phases:
                single[t] += 1
    require(single == {0: 219, 1: 232}, "unique-witness counts")
    print(f"n = 1..{limit}, forms = {2 * limit}")
    print(f"After middle primes: {after_middle}. After small primes: {after_small}.")
    print("Unique prime witnesses: 219 additive, 232 multiplicative.")
    print(f"Residue R = {residue}")
    print(f"Modulus M = {modulus}")
    print(f"Verified CRT with {len(phases)} primes, largest {max(phases)}.")


if __name__ == "__main__":
    main()
