"""Verify height-reserve certificates for the classical odd Collatz map."""

# Standard Library
import argparse
from dataclasses import dataclass

# Third Party
import numpy as np

MAX_LEVEL = 24
MAX_GAP = 42
SCALE_BITS = 29
SCALE = 1 << SCALE_BITS
INT_MAX = int(np.iinfo(np.int64).max)
UNITS = (1, 2, 4, 5, 7, 8)


@dataclass(frozen=True)
class Certificate:
    power: int
    denominator: int
    updates: int
    minimum: int
    margin: int
    budget: int


CASES = {
    9: Certificate(34, 41, 40, 4811723, 388, 1719192781),
    10: Certificate(5, 6, 24, 3670387, 19513, 1462630091),
    12: Certificate(6, 7, 29, 2029255, 6340, 1236533779),
    14: Certificate(7, 8, 33, 1344442, 4671, 1136863994),
}


@dataclass(frozen=True)
class Edge:
    coefficient: int
    children: np.ndarray
    first_level: int
    partial_levels: np.ndarray
    first_capped: int


def lower_coefficient(gap, case):
    """Compute floor(SCALE * (3 / 2**gap)**s) by integer inequalities."""
    power, denominator = case.power, case.denominator
    target = SCALE**denominator * 3**power
    lo, hi = 0, 2 * SCALE
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**denominator << (gap * power) <= target:
            lo = mid
        else:
            hi = mid
    assert lo**denominator << (gap * power) <= target
    assert target < (lo + 1)**denominator << (gap * power)
    return lo


def edge_tables(modulus, case):
    # The register products, row sums, lift products and child indices fit.
    assert 2 * SCALE**2 <= INT_MAX and MAX_GAP * 2 * SCALE <= INT_MAX
    assert (3 * modulus)**2 <= INT_MAX and modulus < np.iinfo(np.int32).max
    levels = np.arange(MAX_LEVEL + 1)
    tables = [[] for _ in UNITS]
    for gap in range(1, MAX_GAP + 1):
        power = 1 << gap
        # z-1 >= 2**(gap-7/4)*(x-1) for x-1 >= 10. Check at 10 and
        # compare slopes, clearing the fourth root and all denominators.
        assert 128 * (11 * power - 4)**4 >= (30 * power)**4
        assert 128 >= 3**4
        shift = 4 * gap - 7
        first = max(0, -shift)
        capped = max(0, min(MAX_LEVEL + 1, MAX_LEVEL - shift))
        partial = levels[first:capped] + shift
        coefficient = lower_coefficient(gap, case)
        for unit, edges in zip(UNITS, tables):
            if (power * unit - 1) % 9 not in (3, 6):
                continue
            # Reduction modulo 3Q preserves the child modulo Q after /3.
            # At this stride, the three parent lifts are Q/9 entries apart.
            lifts = np.arange(unit, 3 * modulus, 9, dtype=np.int64)
            numerators = (power % (3 * modulus)) * lifts - 1
            assert np.all(numerators % 3 == 0)
            children = (numerators // 3) % modulus
            assert np.all(children % 3 != 0)
            # Store just the units in increasing order, starting with 1, 2.
            indices = (children - children // 3 - 1).astype(np.int32)
            edges.append(Edge(coefficient, indices, first, partial, capped))
    return tables


def apply(weights, tables, budget=False):
    """Select one lift after summing all its valid inverse branches."""
    out = np.empty_like(weights)
    unit_count = weights.shape[1]
    for index, edges in enumerate(tables):
        rows = np.zeros((MAX_LEVEL + 1, unit_count // 2), dtype=np.int64)
        # Gaps >= 8 cap every level. Gather their children only once.
        capped_rows = np.zeros(unit_count // 2, dtype=np.int64)
        for edge in edges:
            end = edge.first_capped
            if end > edge.first_level:
                values = weights[edge.partial_levels[:, None], edge.children]
                if not budget:
                    values *= edge.coefficient
                    values >>= SCALE_BITS
                rows[edge.first_level:end] += values
            if end <= MAX_LEVEL:
                values = weights[MAX_LEVEL, edge.children]
                if not budget:
                    values *= edge.coefficient
                    values >>= SCALE_BITS
                if end == 0:
                    capped_rows += values
                else:
                    rows[end:] += values
        rows += capped_rows
        lifts = rows.reshape(MAX_LEVEL + 1, 3, unit_count // 6)
        out[:, index::6] = lifts.max(axis=1) if budget else lifts.min(axis=1)
    return out


def check(modulus_power, case):
    modulus = 3**modulus_power
    tables = edge_tables(modulus, case)
    unit_count = 2 * (modulus // 3)
    weights = np.full((MAX_LEVEL + 1, unit_count), SCALE, dtype=np.int64)
    for _ in range(case.updates):
        out = apply(weights, tables)
        largest = int(out.max())
        assert 0 < largest <= INT_MAX // SCALE
        out *= SCALE
        out //= largest
        weights = out
    out = apply(weights, tables)
    out -= weights
    margin = int(out.min())
    del out
    minimum, root_min = int(weights.min()), int(weights[0].min())
    budget = int(apply(weights, tables, budget=True).max())
    assert 0 < minimum == root_min == case.minimum
    assert 0 < margin == case.margin and 0 < budget == case.budget
    print(f's = {case.power}/{case.denominator}, Q = {modulus}, '
          f'{unit_count} odd-unit residues, {MAX_LEVEL + 1} levels')
    print(f'Updates {case.updates}, minimum {minimum}, root minimum {root_min}, '
          f'minimum weighted margin {margin}, maximum unweighted budget {budget}')
    print('Uniform root factor denominator',
          (budget + root_min - 1) // root_min)


def main():
    if not __debug__:
        raise SystemExit('Run without -O to enable the certificate checks.')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('-k', '--modulus-power', type=int, choices=sorted(CASES),
                        default=10, help='power k in Q = 3^k (default 10)')
    args = parser.parse_args()
    check(args.modulus_power, CASES[args.modulus_power])


if __name__ == '__main__':
    main()
