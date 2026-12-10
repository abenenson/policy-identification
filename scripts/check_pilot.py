"""Exact checks for passive probes of copy programs. Run with Python 3.10+."""

from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import prod
from random import Random


def solve(matrix, rhs):
    """Solve a nonsingular square rational system with one or more RHS columns."""
    n = len(matrix)
    rows = [list(map(F, a + b)) for a, b in zip(matrix, rhs)]
    for i in range(n):
        pivot = next(k for k in range(i, n) if rows[k][i])
        rows[i], rows[pivot] = rows[pivot], rows[i]
        rows[i] = [v / rows[i][i] for v in rows[i]]
        for k in range(n):
            if k != i and rows[k][i]:
                multiplier = rows[k][i]
                rows[k] = [x - multiplier * y for x, y in zip(rows[k], rows[i])]
    return [row[n:] for row in rows]


def identity(n):
    return [[F(i == j) for j in range(n)] for i in range(n)]


def stop_law(q):
    """At i, stop locally with remaining mass or copy j with probability q[i][j]."""
    n = len(q)
    eye = identity(n)
    remaining = [1 - sum(row) for row in q]
    assert all(0 < v <= 1 for v in remaining)
    assert all(len(row) == n and min(row) >= 0 and row[i] == 0
               for i, row in enumerate(q))
    system = [[eye[i][j] - q[i][j] for j in range(n)] for i in range(n)]
    stops = [[remaining[i] * entry for entry in row] for i, row in enumerate(eye)]
    b = solve(system, stops)
    assert all(sum(row) == 1 and min(row) >= 0 for row in b)
    return b


def cycle(step):
    return [[F(1, 2) if j == (i + step) % 3 else F(0)
             for j in range(3)] for i in range(3)]


def prefix_check(q, b, start, depth):
    """Accumulate stopped mass by endpoint and keep the live frontier separate."""
    n = len(q)
    stopped = [F(0)] * n
    live = identity(n)[start]
    for _ in range(depth):
        stopped = [stopped[i] + live[i] * (1 - sum(q[i])) for i in range(n)]
        live = [sum(live[i] * q[i][j] for i in range(n)) for j in range(n)]
    assert sum(stopped) + sum(live) == 1
    assert sum(live) <= max(map(sum, q)) ** depth
    for j in range(n):
        assert stopped[j] + sum(live[i] * b[i][j] for i in range(n)) == b[start][j]


def installed_means(b):
    """One vector of conditional signed root means per equally likely installation."""
    return [tuple(sum(w * s for w, s in zip(row, signs)) for row in b)
            for signs in product((-1, 1), repeat=len(b))]


def moment(means, labels):
    return sum(prod(y[i] for i in labels) for y in means) / F(len(means))


def transcript_law(means, labels):
    law = {}
    for bits in product((-1, 1), repeat=len(labels)):
        law[bits] = sum(prod((1 + bit * y[i]) / 2 for i, bit in zip(labels, bits))
                        for y in means) / len(means)
    assert sum(law.values()) == 1
    return law


def triangle_thresholds(step):
    """Unroll until first visit to the replacement, integrating the baseline command."""
    causal = [F(0), F(0)]
    joint = [F(0), F(0)]
    command_law = [F(0), F(0)]
    for fallback in product((0, 1), repeat=3):
        # A baseline run returns within one circuit or starts afresh with mass 1/8.
        within_lap = sum(F(fallback[(k * step) % 3], 2 ** (k + 1)) for k in range(3))
        proposal = within_lap / (1 - F(1, 8))
        for command in (0, 1):
            prob_command = proposal if command else 1 - proposal
            node, live, positive = 1, F(1), F(0)
            while node != 0:
                positive += live * fallback[node] / 2
                live /= 2
                node = (node + step) % 3
            positive += live * command  # The installed constant returns immediately.
            causal[command] += positive / 8
            joint[command] += prob_command * positive / 8
            command_law[command] += prob_command / 8
    assert command_law == [F(1, 2), F(1, 2)]
    return causal[1] - causal[0], joint[1] / command_law[1] - joint[0] / command_law[0]


def check_triangles():
    forward, reverse = (installed_means(stop_law(cycle(step))) for step in (1, -1))
    for step in (1, -1):
        q = cycle(step)
        b = stop_law(q)
        for start in range(3):
            prefix_check(q, b, start, depth=7)

    # Every named multi-index with exponents <= 2, through total degree six.
    for powers in product(range(3), repeat=3):
        labels = tuple(i for i in range(3) for _ in range(powers[i]))
        assert moment(forward, labels) == moment(reverse, labels), powers
    # Includes third powers, which are outside the two-per-player cap.
    for degree in range(4):
        for labels in combinations_with_replacement(range(3), degree):
            assert moment(forward, labels) == moment(reverse, labels), labels
    differences = set()
    for labels in combinations_with_replacement(range(3), 4):
        if moment(forward, labels) != moment(reverse, labels):
            differences.add(tuple(labels.count(i) for i in range(3)))
    assert differences == {p for p in product(range(4), repeat=3) if sorted(p) == [0, 1, 3]}
    at_310 = [moment(means, (0, 0, 0, 1)) for means in (forward, reverse)]
    assert at_310 == [F(2, 7), F(86, 343)]
    assert transcript_law(forward, (0, 0, 1, 1, 2, 2)) == transcript_law(
        reverse, (0, 0, 1, 1, 2, 2))
    print("Triangle: all 27 capped moments, all 64 pool outcomes and all moments of order <= 3 agree.")
    print(f"First difference at order 4, pattern (3,1,0): {at_310[0]} vs {at_310[1]}.")

    for step, expected in [(1, (F(1, 4), F(3, 7))), (-1, (F(1, 2), F(4, 7)))]:
        h, edt = triangle_thresholds(step)
        assert (h, edt) == expected
        b = stop_law(cycle(step))
        means = installed_means(b)
        assert h == b[1][0] / b[0][0]
        assert edt == h + moment(means, (0, 1)) - h * moment(means, (0, 0))
        print(f"Direction {step:+d}: causal threshold {h}, evidential threshold {edt}.")


def random_routing(rng):
    q = []
    for i in range(4):
        counts = [rng.randrange(8) if i != j else 0 for j in range(4)]
        denominator = rng.randrange(1, 9) + sum(counts)
        q.append([F(w, denominator) for w in counts])
    return q


def complete_diagonals(gram, observed):
    """Input contains only cumulant entries accessible with at most three of a label."""
    n = len(gram)
    inverse = solve(gram, identity(n))
    missing = []
    for i in range(n):
        assert inverse[i][i] > 0
        known = sum(inverse[k][l] * observed[tuple(sorted((i, i, k, l)))]
                    for k, l in product(range(n), repeat=2) if (k, l) != (i, i))
        missing.append((gram[i][i] - known) / inverse[i][i])
    return missing


def check_completion(q):
    b = stop_law(q)
    n = len(b)
    means = installed_means(b)
    g = [[moment(means, (i, j)) for j in range(n)] for i in range(n)]
    observed = {}
    for labels in combinations_with_replacement(range(n), 4):
        i, j, k, l = labels
        if i == l:
            continue
        pairings = g[i][j] * g[k][l] + g[i][k] * g[j][l] + g[i][l] * g[j][k]
        observed[labels] = (pairings - moment(means, labels)) / 2
    missing = complete_diagonals(g, observed)
    # Unblind the hidden rows and unrestricted fourth moments for validation only.
    for labels, value in observed.items():
        assert value == sum(prod(b[i][h] for i in labels) for h in range(n))
    for i, value in enumerate(missing):
        assert value == sum(w ** 4 for w in b[i])
        assert 3 * g[i][i] ** 2 - 2 * value == moment(means, (i,) * 4)
        assert all(b[i][i] > b[j][i] for j in range(n) if j != i)
    inverse = solve(b, identity(n))
    for i in range(n):
        for j in range(n):
            assert F(i == j) - inverse[i][j] / inverse[i][i] == q[i][j]


def main():
    if not __debug__:
        raise SystemExit("Run without -O so every exact check is enabled.")
    check_triangles()
    seed = 93627
    rng = Random(seed)
    for _ in range(24):
        q = random_routing(rng)
        assert q != [list(col) for col in zip(*q)]
        check_completion(q)
    check_completion([[F(0)] * 4 for _ in range(4)])
    print(f"Fourth diagonals, labels and inverse routing checked on 24 asymmetric networks "
          f"(seed {seed}) and the empty four-player network.")


if __name__ == "__main__":
    main()
