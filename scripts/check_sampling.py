"""Exact finite examples for the sampling and three-player price bounds."""
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import prod


def triangle(p, a, direction, signs):
    u = (1 - p) / (1 - a)
    rows = [
        sum(a ** ((direction * (j - i)) % 3) * signs[j] for j in range(3))
        / (1 + a + a * a)
        for i in range(3)
    ]
    anchor = (signs[3] + signs[4]) / 2
    return [u * row + (1 - u) * anchor for row in rows] + list(signs[3:])


def cell(rows, labels, answers):
    return sum(
        prod((1 + bit * y[i]) / 2 for bit, i in zip(answers, labels))
        for y in rows
    ) / len(rows)


def anchor_check(p):
    a = F(1, 2)
    u = (1 - p) / (1 - a)
    signs = list(product((F(-1), F(1)), repeat=5))
    forward, reverse = ([triangle(p, a, d, s) for s in signs] for d in (1, -1))
    max_gap = 0
    max_divergence = 0
    for labels in combinations_with_replacement(range(5), 4):
        if len(set(labels)) == 1:
            continue
        # Every proper sublist agrees, so the signed-product gap fixes all cell gaps.
        gap = sum(
            prod(b[i] for i in labels) - prod(c[i] for i in labels)
            for b, c in zip(forward, reverse)
        ) / (16 * len(signs))
        if not gap:
            continue
        assert max(labels) < 3 and max(labels.count(i) for i in labels) == 3
        masses = [cell(reverse, labels, x) for x in product((-1, 1), repeat=4)]
        assert min(masses) >= F(1, 512)
        max_gap = max(max_gap, abs(gap))
        max_divergence = max(max_divergence, sum(gap**2 / q for q in masses))
    assert max_gap == F(3, 1372) * u**4
    assert 0 < max_divergence < u**8 / 400


def price_check():
    # A positive circulant row has weights x and y in the two directions.
    for total in range(1, 25):
        s = F(total, 25)
        for split in range(total + 1):
            x = F(split, 25)
            y = s - x
            pair = (s - x * y) / (1 + s + s*s - 3*x*y)
            hit = (x + y*y) / (1 - x*y)
            benefit = pair * (1 + 2*hit)
            assert benefit <= s * (1 + 2*s) / (1 + s + s*s) < 2*s / (1+s)
            if y == 0:
                assert benefit == s * (1 + 2*s) / (1 + s + s*s)


def two_label_lower_bound(n):
    """Transport positive populations to either side of a fixed price."""
    atoms = 2 ** (n - 2)
    price, stop = F(1, 3), F(1, 2)

    def abscissas(hit, sign):
        own_stop = stop / (1 - hit)
        return [
            own_stop * sign + (1 - own_stop) * F(2 * rank - atoms + 1, atoms - 1)
            for rank in range(atoms)
        ]

    for direction in (-1, 1):
        hit = price + F(direction, 10**6)
        for target, outcome in product((-1, 1), repeat=2):
            original = abscissas(price, target)
            moved = abscissas(hit, target)
            # Each Lagrange basis polynomial integrates to the mass on its node.
            masses = [
                sum(prod((y - z) / (x - z) for z in moved if z != x) for y in original) / atoms
                for x in moved
            ]
            assert min(masses) > 0 and sum(masses) == 1
            intercept = stop * (outcome - target)
            for a in range(atoms):
                for b in range(atoms - a):
                    reference = sum(x**a * (x + intercept)**b for x in original) / atoms
                    assert sum(w * x**a * (x + intercept)**b for w, x in zip(masses, moved)) == reference
        assert direction * (hit - price) > 0


if __name__ == "__main__":
    for p in (F(3, 4), F(7, 8), F(15, 16), F(31, 32)):
        anchor_check(p)
    price_check()
    print("Sampling and price bounds: exact anchored cell gaps and circulant thresholds passed.")

    for n in (4, 5):
        two_label_lower_bound(n)
    print("Two observable labels: full-support interpolation and all subthreshold moments passed.")
