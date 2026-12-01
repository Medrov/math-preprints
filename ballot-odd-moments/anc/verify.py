"""Exact examples and modular checks for normalized odd ballot moments."""

from math import comb


MOMENT_ROWS = (
    (3, 1, 3, 19, 163),
    (5, 1, 11, 415, 30_955),
    (7, 1, 43, 9_451, 6_031_627),
    (9, 1, 171, 221_527, 1_180_919_179),
    (11, 1, 683, 5_302_243, 231_414_089_611),
)

VALUATION_ROWS = (
    (3, 1, 3, 0, 2, 2),
    (3, 2, 5, 1, 2, 2),
    (3, 3, 3, 0, 5, 5),
    (5, 1, 3, 0, 3, 3),
    (5, 3, 9, 1, 3, 3),
    (5, 5, 3, 0, 6, 6),
    (7, 6, 11, 1, 3, 3),
)


def ballot_numbers(n):
    """Yield successive binomial differences from the left half of row 2n-1."""
    previous, current = 0, 1
    for k in range(n):
        yield current - previous
        previous, current = current, current * (2 * n - 1 - k) // (k + 1)


def valuation(value, prime):
    if value == 0:
        return float("inf")
    exponent = 0
    while value % prime == 0:
        exponent += 1
        value //= prime
    return exponent


def step_exponent(prime, n):
    return (2 if prime == 3 else 3) + 3 * valuation(n, prime)


def exact_moment(n, degree):
    divisor = comb(2 * n - 1, n - 1)
    total = sum(ballot ** degree for ballot in ballot_numbers(n))
    quotient, remainder = divmod(total, divisor)
    assert remainder == 0, (n, degree)
    return quotient


def moment_residue(n, degree, prime, precision):
    divisor = comb(2 * n - 1, n - 1)
    final_modulus = prime ** precision
    central_power = prime ** valuation(divisor, prime)
    total_modulus = final_modulus * central_power
    total = sum(pow(ballot, degree, total_modulus) for ballot in ballot_numbers(n))
    residue = total % total_modulus
    assert residue % central_power == 0
    unit_inverse = pow(divisor // central_power, -1, final_modulus)
    return (residue // central_power) * unit_inverse % final_modulus


def precision_level(n, prime, precision):
    """A sufficient power of p in the index for this precision."""
    return max(0, (precision - step_exponent(prime, n) + 2) // 3)


def check_tables():
    print("Initial values (d, A_d(1), A_d(2), A_d(3), A_d(4))")
    for degree, *expected in MOMENT_ROWS:
        actual = [exact_moment(n, degree) for n in range(1, 5)]
        assert actual == expected
        print(degree, *actual)
    print("Valuations (p, M, d, denominator, lower bound, exact)")
    for prime, n, degree, central, required, expected in VALUATION_ROWS:
        difference = exact_moment(prime * n, degree) - exact_moment(n, degree)
        assert valuation(comb(2 * n - 1, n - 1), prime) == central
        assert step_exponent(prime, n) == required
        assert valuation(difference, prime) == expected
        print(prime, n, degree, central, required, expected)

    assert exact_moment(3, 3) - exact_moment(1, 3) == 2 * 3**2
    assert exact_moment(5, 3) - exact_moment(1, 3) == 13 * 5**3
    assert exact_moment(2, 3) - exact_moment(1, 3) == 2

    numerator_change = sum(d ** 9 for d in ballot_numbers(15))
    numerator_change -= sum(d ** 9 for d in ballot_numbers(3))
    assert valuation(numerator_change, 5) == 4


def check_divisibility_lemmas():
    for m in range(17):
        previous = 0
        partial = 0
        for k in range(m + 1):
            current = comb(m, k)
            x_squared = (m + 1 - 2 * k) ** 2
            weight = 3 * x_squared ** 2 - x_squared + 2
            partial += weight * (current - previous) ** 5 * (current + previous) ** 2
            assert partial % current == 0, (m, k)
            previous = current

    for prime in (3, 5, 7, 11, 13):
        for upper in range(1, 19):
            for lower in range(1, upper):
                base = comb(upper, lower)
                scaled = comb(prime * upper, prime * lower)
                exponent = (2 if prime == 3 else 3)
                exponent += valuation(upper * lower * (upper - lower) * base, prime)
                assert (scaled - base) % prime ** exponent == 0, (prime, upper, lower)


def check_towers():
    degrees = (1, 3, 5, 7, 9, 11, 15, 21)
    count = 0
    for degree in degrees:
        for n in range(1, 23):
            exact = exact_moment(n, degree)
            assert moment_residue(n, degree, 3, 6) == exact % 3**6
            assert moment_residue(n, degree, 5, 7) == exact % 5**7

    for prime in (3, 5, 7, 11, 13):
        indices = sorted({1, 2, 3, 4, prime, 2 * prime, prime ** 2, prime + 2})
        for n in indices:
            exponent = step_exponent(prime, n)
            for degree in degrees:
                lower = moment_residue(n, degree, prime, exponent)
                upper = moment_residue(prime * n, degree, prime, exponent)
                assert lower == upper, (prime, n, degree, exponent)
                count += 1
    print(f"Verified {count} sample congruences at odd primes.")


def check_computation():
    prime, n, degree, precision = 5, 3, 9, 8
    cutoff = precision_level(n, prime, precision)
    assert cutoff == 2
    at_cutoff = moment_residue(n * prime ** cutoff, degree, prime, precision)
    at_next_level = moment_residue(n * prime ** (cutoff + 1), degree, prime, precision)
    assert at_cutoff == at_next_level == 183_777
    print(f"At levels {cutoff} and {cutoff + 1}, residue {at_cutoff} modulo {prime ** precision}.")


def main():
    check_tables()
    check_divisibility_lemmas()
    check_towers()
    check_computation()


if __name__ == "__main__":
    main()
