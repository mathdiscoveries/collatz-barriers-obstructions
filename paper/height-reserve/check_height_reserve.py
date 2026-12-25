"""Check the decimal inverse-tree certificate at exponent 1247/2500.

Run with Python 3 and NumPy. All certificate comparisons use integers.
Reserve h=0,...,8 records a lower bound of 2**(h/2) on the current
height relative to the root. The two endpoint types end in 1 and 7.
"""

# Standard Library
from functools import lru_cache
from typing import NamedTuple

# Third Party
import numpy as np


MODULUS = 5**4 * 7**3
STATES = MODULUS // 5
GROUPS = STATES // 35
MAX_RESERVE = 8
SCALE = 10**9
NUMERATOR = 1247
DENOMINATOR = 2500
EXPECTED = (46, 88520681, SCALE, 344)


class Edge(NamedTuple):
    parents: slice
    children: np.ndarray
    factor: int
    reserve_change: int


@lru_cache(maxsize=None)
def edge_factor(exponent, divisor):
    """Round SCALE * (divisor/2**exponent)**(1247/2500) down."""
    target = SCALE**DENOMINATOR * divisor**NUMERATOR
    shift = exponent * NUMERATOR
    low, high = 0, 2 * SCALE
    if high**DENOMINATOR << shift <= target:
        raise ArithmeticError('edge factor exceeds its search interval')
    while high - low > 1:
        middle = (low + high) // 2
        if middle**DENOMINATOR << shift <= target:
            low = middle
        else:
            high = middle
    return low


def native_edges(residue, base, first):
    """A digit-1 child is 2**v*x-1, with known residue modulo Q."""
    edges = []
    parent_values = residue + 5 * np.arange(STATES, dtype=np.int64)
    for v in range(first, 41, 4):
        power = 2**v
        # The ratio (power*x-1)/x increases with x. Check x=7.
        if 2 * (7 * power - 1)**2 <= (7 * power)**2:
            raise ArithmeticError('invalid native height reserve')
        numerators = power * parent_values - 2
        if np.any(numerators % 5):
            raise ArithmeticError('native child has incorrect type')
        children = (numerators // 5) % STATES
        edges.append(Edge(slice(base, base + STATES), children,
                          edge_factor(v, 1), 2 * v - 1))
    return edges


def mixed_edges(residue, base, first):
    """Decode digit 7 then digit 5 on the forward path to the parent."""
    edges = []
    for offset in range(35):
        # Increasing the representative x by 175k increases the child
        # index by 2**(v+w)*k modulo GROUPS. Its 35 lifts are unknown.
        x = residue + 5 * offset
        for v in range(first, 45, 4):
            if (2**v * x - 1) % 25:
                continue
            y = (2**v * x - 1) // 5
            for w in range(1, 33):
                if (2**w * y - 1) % 7:
                    continue
                z = (2**w * y - 1) // 7
                if z % 5 != 2:
                    raise ArithmeticError('mixed child has incorrect type')
                power = 2**(v + w)
                # Both y/x and z/x increase with x. Book a gain of
                # 2**(v+w-11/2) for z and check the intermediate y>x.
                lower_numerator = 7 * power - 2**w - 5
                if (7 * 2**v - 1 <= 35 or
                        2**11 * lower_numerator**2 <= (35 * 7 * power)**2):
                    raise ArithmeticError('invalid mixed height reserve')
                initial = ((z - 2) // 5) % GROUPS
                slope = power % GROUPS
                children = (initial + slope * np.arange(GROUPS)) % GROUPS
                edges.append(Edge(slice(base + offset, base + STATES, 35),
                                  children, edge_factor(v + w, 35),
                                  2 * (v + w) - 11))
    return edges


def weighted_rows(weights, native, mixed):
    """Compute lower integer bounds on every weighted row sum."""
    # A mixed child with index g modulo GROUPS has indices
    # g, g+GROUPS, ..., g+34*GROUPS in the second type.
    second_type = weights[:, STATES:].reshape(MAX_RESERVE + 1, 35, GROUPS)
    least_lifts = second_type.min(axis=1)
    out = np.zeros_like(weights)
    for edges, values in ((native, weights), (mixed, least_lifts)):
        for parents, children, factor, change in edges:
            for reserve in range(max(0, -change), MAX_RESERVE + 1):
                next_reserve = min(MAX_RESERVE, reserve + change)
                out[reserve, parents] += (
                    factor * values[next_reserve, children] // SCALE)
    return out


def verify():
    native, mixed = [], []
    # Indices in each type are j where x = residue+5*j modulo Q.
    for residue, base, first_native, first_mixed in (
            (1, 0, 1, 4), (2, STATES, 4, 3)):
        native.extend(native_edges(residue, base, first_native))
        mixed.extend(mixed_edges(residue, base, first_mixed))

    # Bounds for int64 arithmetic: W <= SCALE, factor < 2*SCALE.
    # Each row has at most 10 native terms and 11*32 mixed terms.
    limit = int(np.iinfo(np.int64).max)
    if max(2 * SCALE**2, 362 * 2 * SCALE, 2**40 * MODULUS) > limit:
        raise ArithmeticError('edge or sum can overflow int64')

    weights = np.full((MAX_RESERVE + 1, 2 * STATES), SCALE, dtype=np.int64)
    for iteration in range(EXPECTED[0] + 1):
        out = weighted_rows(weights, native, mixed)
        margin = int((out - weights).min())
        if margin >= 0:
            result = (iteration, int(weights.min()), int(weights.max()),
                      margin)
            if result != EXPECTED:
                raise ArithmeticError(f'unexpected certificate {result}')
            return result
        maximum = int(out.max())
        if maximum <= 0 or maximum > limit // SCALE:
            raise ArithmeticError('unsafe normalization')
        weights = SCALE * out // maximum
    raise ArithmeticError('certificate failed at exponent 1247/2500')


if __name__ == '__main__':
    iteration, smallest, largest, margin = verify()
    print(f'Passed {(MAX_RESERVE + 1) * 2 * STATES:,} inequalities '
          f'at exponent {NUMERATOR}/{DENOMINATOR}.')
    print(f'Normalization updates {iteration}, weights [{smallest}, '
          f'{largest}], minimum row surplus {margin}.')
