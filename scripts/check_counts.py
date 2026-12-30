"""Independent finite-field checks; numerical evidence, not modularity proof."""
from math import isqrt


def primes_through(limit):
    return [n for n in range(2, limit + 1)
            if all(n % d for d in range(2, isqrt(n) + 1))]


def quartic(x):
    return 3*x**4 - 8*x**3 - 10*x**2 - 8*x + 3


def projective_count(p):
    if p == 2:
        raise ValueError("quartic double-cover count requires odd characteristic")
    squares = {y*y % p for y in range(p)}
    affine = sum(1 if quartic(x) % p == 0 else
                 2 if quartic(x) % p in squares else 0 for x in range(p))
    infinity = 2 if 3 % p in squares else 0
    return affine + infinity


def jacobian_count(p):
    if p in (2, 3):
        raise ValueError("use an integral minimal model in these characteristics")
    squares = {y*y % p for y in range(p)}
    return 1 + sum(1 if (x**3 - 432*x + 556416) % p == 0 else
                   2 if (x**3 - 432*x + 556416) % p in squares else 0
                   for x in range(p))


def minimal_model_count(p):
    return 1 + sum((w*w + u*w + w - u**3 - u*u) % p == 0
                   for u in range(p) for w in range(p))


def eta_coefficients(limit):
    coeff = [0] * (limit + 1)
    coeff[1] = 1
    for d in (1, 3, 5, 15):
        for n in range(1, limit // d + 1):
            step = d*n
            for k in range(limit, step - 1, -1):
                coeff[k] -= coeff[k-step]
    return coeff


def main():
    coeff = eta_coefficients(199)
    for p, expected in ((2, -1), (3, -1), (5, 1)):
        observed = p + 1 - minimal_model_count(p)
        assert observed == expected == coeff[p]
        print(f"minimal model p={p}: a_p={observed}")
    rows = []
    for p in primes_through(199):
        if p <= 5:
            continue
        curve = p + 1 - projective_count(p)
        jacobian = p + 1 - jacobian_count(p)
        rows.append((p, curve, jacobian, coeff[p]))
        assert curve == jacobian == coeff[p], rows[-1]
    for row in rows:
        print(*row)
    print(f"matched {len(rows)} good primes through 199 (evidence only)")


if __name__ == "__main__":
    main()
