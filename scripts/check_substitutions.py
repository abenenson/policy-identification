"""Exact answer-law checks for substitution designs. Use --full for the paper's grids."""

import argparse
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product

from check_pilot import stop_law


def row_options(n, label, denominator):
    for entries in product(range(denominator // 3 + 1), repeat=n - 1):
        if sum(entries) <= denominator // 3:
            weights = tuple(F(x, denominator) for x in entries)
            yield weights[:label] + (F(0),) + weights[label:]


def cross(channel, i, j, free):
    return sum(channel[i][k] * channel[j][k] for k in free)


def grid(n, denominator, design):
    labels = tuple(range(n))
    pairs = list(combinations(labels, 2))
    zero = (F(0),) * n
    choices = [list(row_options(n, i, denominator)) for i in labels]

    @lru_cache(maxsize=2048)
    def cut_statistics(cut_routing, forced):
        channel = stop_law(cut_routing)
        free = [i for i in labels if i not in forced]
        means = tuple(channel[i][k] for i in free for k in forced)
        covariances = tuple(cross(channel, i, j, free) for i, j in combinations(free, 2))
        return means, covariances

    seen_one = set()
    seen_two = set()
    count = 0
    for routing in product(*choices):
        count += 1
        channel = stop_law(routing)
        means = []
        covariances = [cross(channel, i, j, labels) for i, j in pairs]
        for forced in design:
            cut = tuple(zero if i in forced else routing[i] for i in labels)
            absorption, residual = cut_statistics(cut, forced)
            means.extend(absorption)
            covariances.extend(residual)
        seen_one.add(tuple(means))
        seen_two.add(tuple(means + covariances))

    print(f"{n} labels, weights in 1/{denominator}, row budget 1/3, sets {design}: "
          f"{count} routings, {count - len(seen_one)} duplicate one-run records, "
          f"{count - len(seen_two)} duplicate two-distinct-root records.")
    assert len(seen_one) < count and len(seen_two) == count
    return count, count - len(seen_one)


def witness_checks():
    for b in (F(17, 50), F(2, 5), F(1, 2)):
        alternate = (3 * b - 1) / (b * (1 + b))
        channels = [stop_law(((0, a), (b, 0))) for a in (0, alternate)]
        assert all(cross(channel, 0, 1, range(2)) == b for channel in channels)
        assert cross(channels[1], 0, 0, range(2)) < 1
        if b <= F(2, 5):
            assert 0 < alternate <= b
        else:
            assert alternate == F(2, 3)

    p = F(1, 4)
    moments = []
    for sigma in (F(3, 20), F(11, 60)):
        x = sigma / (2 * (1 - p + p * sigma))
        assert 2 * x <= p
        channel = stop_law(((0, p, 0), (x, 0, x), (0, p, 0)))
        moments.append([cross(channel, i, j, range(3)) for i, j in ((0, 1), (1, 2), (0, 2))])
    assert moments[0][:2] == moments[1][:2] and moments[0][2] != moments[1][2]
    print("Above-one-third witnesses and the covered-pair covariance checked.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="reproduce the larger rational grids")
    full = parser.parse_args().full
    witness_checks()
    count = grid(3, 24 if full else 6, ((0,), (0, 1)))
    if full:
        assert count == (91125, 89243)
    grid(4, 6 if full else 3, ((0,), (1,), (0, 1, 2)))
