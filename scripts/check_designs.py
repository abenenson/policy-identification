"""Count the four-player designs and verify the twelve exceptional labellings."""

from collections import Counter
from itertools import combinations


def peeling_reaches_all(design, missing):
    """Known rows start with covered callers. A cut can expose one further row."""
    unknown = {caller for caller, _ in missing}
    while unknown:
        for cut in (0, *design):
            free = {i for i in unknown if not cut & (1 << i)}
            if len(free) == 1:
                unknown -= free
                break
        else:
            return False
    return True


def classify(design):
    patterns = [frozenset(cut for cut in design if cut & (1 << i)) for i in range(4)]
    largest_class = max(Counter(patterns).values())
    if largest_class >= 3:
        return "three twins"
    if largest_class == 2:
        return "two twins"
    missing = [(i, j) for i in range(4) for j in range(4)
               if i != j and patterns[j] <= patterns[i]]
    if not missing:
        return "complete coverage"
    if len({target for _, target in missing}) == 1:
        return "common target"
    if len({caller for caller, _ in missing}) == 1:
        return "common caller"
    if peeling_reaches_all(design, missing):
        return "additional peeling"
    return "joint cut"


def main():
    # The empty and full cuts affect neither separation nor the peeling steps.
    cuts = range(1, 15)
    counts = Counter()
    residual = set()
    for size in range(15):
        for design in combinations(cuts, size):
            case = classify(design)
            counts[case] += 1
            if case == "joint cut":
                residual.add(frozenset(design))
    y_designs = {
        frozenset((1 << a, 1 << b, (1 << a) | (1 << b) | (1 << c)))
        for a, b in combinations(range(4), 2) for c in range(4) if c not in (a, b)
    }
    assert residual == y_designs and len(y_designs) == 12
    assert sum(counts.values()) == 16384
    assert [counts[k] for k in ("complete coverage", "common target",
                                "common caller", "additional peeling")] == [9510, 4632, 768, 1116]
    print("Four-player designs:", ", ".join(f"{k}: {v}" for k, v in sorted(counts.items())))


if __name__ == "__main__":
    main()
