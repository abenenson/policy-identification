"""Exact three-label thresholds and minimal budgets. Run with Python 3."""
from fractions import Fraction as F
from itertools import permutations


def candidates(a, b, c, l, h):
    """Odds at the two possible left boundaries for the endpoint a."""
    if a != l * b:
        d = h * b * (1 + l) / (a - l * b)
        if d >= 0:
            yield max(d / (1 + h), l, l * (h + d) / (l + h))
    if c != h * b:
        s = l * b / (c - h * b)
        if s > 0:
            yield l + (1 + h) * s


def thresholds(means):
    a, b, c = sorted(map(F, means))
    if not -1 < a < b < c < 1:
        raise ValueError("Expected three distinct means in (-1, 1)")
    scale = (1 - b * b) * (c - a)
    l = (1 - a * a) * (c - b) / scale
    h = (1 - c * c) * (b - a) / scale
    first = min(l, h)
    second = min([*candidates(a, b, c, l, h), *candidates(c, b, a, h, l)])
    return first / (1 + first), second / (1 + second)


def minima(p, first, second):
    if p <= first:
        return [(2, 1)]
    if p <= second:
        return [(2, 2), (3, 1)]
    return [(2, 2)]


if __name__ == "__main__":
    means = (-F(1, 2), -F(1, 4), F(1, 2))
    first, second = thresholds(means)
    assert (first, second) == (F(1, 6), F(3, 10))
    assert all(thresholds(m) == (first, second) for m in permutations(means))
    print(f"p* = {first}, p** = {second}")
    for p, expected in [
        (first, [(2, 1)]),
        (F(1, 4), [(2, 2), (3, 1)]),
        (second, [(2, 2), (3, 1)]),
        (F(1, 3), [(2, 2)]),
    ]:
        result = minima(p, first, second)
        assert result == expected
        print(f"p = {p}: {result}")

    # A fair middle label makes the thresholds coincide.
    equal = thresholds((-F(2, 5), 0, F(1, 2)))
    assert equal == (F(1, 4), F(1, 4))
    assert minima(F(1, 4), *equal) == [(2, 1)]
    assert minima(F(1, 3), *equal) == [(2, 2)]
