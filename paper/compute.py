"""Exact checks on short rows and rounded distances of the paper.

The checks on rows of up to five cells use rational arithmetic. The rounded
numbers come from the product formula and prove nothing.
"""
from fractions import Fraction as F
from itertools import permutations, product
import math

from ouropen_emit import Emitter


def rule(x, i, right=1):
    """Whether Rule 54 flips cell i (counted from 0, not the first cell)."""
    after = x[i + 1] if i + 1 < len(x) else right
    return x[i - 1] | after


def sweep(x, order, coin):
    """One sweep; coin(bit) says whether the free first cell flips."""
    x = list(x)
    for i in order:
        if i == 0:
            x[0] ^= 1 if x[1] else coin(x[0])
        else:
            x[i] ^= rule(x, i)
    return tuple(x)


def base(n):
    return (0, *range(n - 1, 0, -1))


def coordinates(x):
    """The word, the waiting time and the clock of a state."""
    n, letters, rho, t = len(x), [], None, 0
    while len(letters) < n - 1:
        if x[1] == 0:
            rho = t if rho is None else rho
            letters.append(x[0])
        x = sweep(x, base(n), lambda bit: 0)
        t += 1
    return tuple(letters), rho, rho + sum(letters[1:])


def step(law, order, a, b):
    """One random sweep applied to a law on states."""
    out = {}
    for x, weight in law.items():
        for y, chance in branches(x, order, a, b):
            if chance:
                out[y] = out.get(y, 0) + weight * chance
    return out


def branches(x, order, a, b):
    """The results of one sweep with their probabilities."""
    kept, flipped = [], []

    def coin(bit, flip):
        (flipped if flip else kept).append(b if bit else a)
        return flip

    y = sweep(x, order, lambda bit: coin(bit, 0))
    z = sweep(x, order, lambda bit: coin(bit, 1))
    if not kept:
        return [(y, F(1))]
    return [(y, 1 - kept[0]), (z, flipped[0])]


def power(kappa, stationary, r, u, w):
    """Entry (u, w) of the r-th power of the letter matrix."""
    return stationary[w] + kappa**r * ((u == w) - stationary[w])


def formula(x, y, t, a, b, code):
    """Base-order t-step probability for the sampled rates (a, b) != (1, 1)."""
    m, kappa = len(x) - 1, a + b - 1
    stationary = ((1 - b) / (1 - kappa), (1 - a) / (1 - kappa))
    (u, _, cx), (w, _, cy) = code[x], code[y]
    if (t - cx + cy) % 2 or t - cx + cy < 0:
        return F(0)
    j, value = (t - cx + cy) // 2, F(1)
    for i in range(m):
        value *= power(kappa, stationary, (j + i) // m, u[(j + i) % m], w[i])
    return value


def distance(law, x, t, a, b, code):
    """Exact distance to the equilibrium on the class occupied at time t."""
    kappa = a + b - 1
    stationary = ((1 - b) / (1 - kappa), (1 - a) / (1 - kappa))
    total = F(0)
    for y, (w, _, cy) in code.items():
        goal = F(0)
        if (cy - code[x][2] - t) % 2 == 0:
            goal = math.prod((stationary[i] for i in w), start=F(1))
        total += abs(law.get(y, 0) - goal)
    return total / 2


def choose(n, k):
    return math.lgamma(n + 1) - math.lgamma(k + 1) - math.lgamma(n - k + 1)


def far_start(m, q, t):
    """Floating-point distance at time t from w = 1...1 and rho = 1.

    Assumes m >= 2, 1/2 < p < 1 and q = 2p - 1.
    """
    total = 0.0
    for first, last in product((0, 1), repeat=2):
        for rho in range(2 - last + first):
            for ones in range(m - 1):
                twice = t - m + rho + ones + last
                if twice % 2:
                    continue
                j = twice // 2
                if j < 0:
                    total += math.exp(choose(m - 2, ones) - m*math.log(2))
                    continue
                total += word_gap(m, q, j, ones, first, last)
    return total


def word_gap(m, q, j, ones, first, last):
    """Missing mass of the words with given end letters and inner ones."""
    rounds, late = divmod(j, m)
    bias = (q**rounds, q**(rounds + 1))
    side = 1.0
    for place, bit in ((0, first), (m - 1, last)):
        side *= 1 + (1 if bit else -1) * bias[place >= m - late]
    fresh = min(max(late - 1, 0), m - 2)
    old, gap = m - 2 - fresh, 0.0
    spread = math.sqrt(22.5 * fresh) + 1
    low = max(0, ones - old, math.ceil(fresh/2 - spread))
    high = min(fresh, ones, math.floor(fresh/2 + spread))
    for k in range(low, high + 1):
        weight = choose(fresh, k) + choose(old, ones - k) - m*math.log(2)
        if weight < -45:
            continue
        zeros = old - ones + k
        if side == 0 or (bias[0] == 1 and zeros):
            ratio = 0.0
        else:
            ratio = side * math.exp(
                k*math.log1p(bias[1]) + (fresh - k)*math.log1p(-bias[1])
                + (ones - k)*math.log1p(bias[0])
                + (zeros*math.log1p(-bias[0]) if zeros else 0))
        if ratio < 1:
            gap += math.exp(weight) * (1 - ratio)
    return gap


def strength(q, y):
    """The function g of the profile."""
    whole = math.floor(y)
    return q**(2*whole) * (1 - (1 - q*q) * (y - whole))


def profile(m, q, t):
    return math.erf(math.sqrt(m * strength(q, t/(2*m) - 0.25) / 8))


def swing(q):
    """The constant H."""
    ell = -math.log(q)
    return (1 - q*q)/(2*ell) * math.exp(2*ell/(1 - q*q) - 1)


def short_rows(out):
    pairs = [(F(3, 4), F(3, 4)), (F(1), F(1, 2)), (F(1, 3), F(1, 5)),
             (F(1, 3), F(2, 3))]
    exact = spread = True
    for n in range(2, 6):
        states = list(product((0, 1), repeat=n))
        code = {x: coordinates(x) for x in states}
        pairs_seen = {(w, rho) for w, rho, _ in code.values()}
        exact &= len(pairs_seen) == 2**n and all(
            rho <= 1 - w[-1] + w[0] for w, rho in pairs_seen)
        exact &= {c for _, _, c in code.values()} == set(range(n))
        for a, b in pairs:
            gaps = {}
            for x in states:
                law = {x: F(1)}
                for t in range(3*n + 1):
                    exact &= all(law.get(y, 0) == formula(x, y, t, a, b, code)
                                 for y in states)
                    gaps[t] = max(gaps.get(t, 0),
                                  distance(law, x, t, a, b, code))
                    law = step(law, base(n), a, b)
            if a + b == 1:
                spread &= gaps[3*n - 4] == 0 < gaps[3*n - 5]
    out.check('product formula on rows of two to five cells', exact)
    out.check('equilibrium after 3n-4 sweeps and not before', spread)


def two_orders(out):
    """The two orders of a row of two cells from the start 00."""
    half, start = F(1, 2), (0, 0)
    after = step({start: F(1)}, (0, 1), half, half)
    other = step({start: F(1)}, (1, 0), half, half)
    out.check('laws after one sweep in the two orders',
              after == {(0, 1): half, (1, 1): half} and other == {(1, 1): 1})
    flips = all(
        {y[-1] for y in step({x: F(1)}, order, half, half)} == {1 - x[-1]}
        for order in permutations(range(4))
        for x in product((0, 1), repeat=4))
    out.check('one sweep flips the last cell, four cells, fair bits, '
              'every state and order', flips)


def period(s, bit):
    """One period of Prosen and Buca on n + 2 sites at the extreme rates.

    The sites 2, 4, ... are updated and the last site is set to 1. Then the
    sites 3, 5, ... are updated and the first site is set to the new bit.
    """
    s = list(s)
    for i in range(1, len(s) - 2, 2):
        s[i] ^= s[i - 1] | s[i + 1]
    s[-1] = 1
    for i in range(2, len(s) - 1, 2):
        s[i] ^= s[i - 1] | s[i + 1]
    s[0] = bit
    return tuple(s)


def virtual_cells(s, left, right):
    """One time step of Inoue and Takesue without emission or absorption.

    The values of the two cells beyond the ends are given. The cells
    2, 4, ... are updated first and then the cells 1, 3, ...
    """
    s = [left, *s, right]
    for first in (2, 1):
        for i in range(first, len(s) - 1, 2):
            a, b, c = s[i - 1:i + 2]
            s[i] = a ^ b ^ c ^ (a & c)
    return tuple(s[1:-1])


def traces(states, moves, count):
    """Traces of the first powers of an integer transition matrix."""
    out = [0] * count
    for x in states:
        law = {x: 1}
        for k in range(count):
            after = {}
            for s, weight in law.items():
                for y, chance in moves[s]:
                    after[y] = after.get(y, 0) + weight * chance
            law = after
            out[k] += law.get(x, 0)
    return out


def two_chains(out):
    """The driven chain of Prosen and Buca on n + 2 sites and ours on n."""
    same = True
    rows = (4, 6)
    for n in rows:
        order = (*range(0, n, 2), *range(1, n, 2))
        for s in product((0, 1), repeat=n + 2):
            inner = sweep(s[1:-1], order, lambda bit: s[0])
            same &= all(period(s, bit) == (bit, *inner, 1) for bit in (0, 1))
    out.check('one period on n+2 sites is one sweep of the n inner sites, '
              'n=4 and n=6, every state', same)
    out.check('one step with virtual cells at the ends is one sweep, '
              'n=4 and n=6, every state', all(
                  virtual_cells(x, bit, 1) == sweep(
                      x, (*range(1, n, 2), *range(0, n, 2)), lambda _: bit)
                  for n in rows for x in product((0, 1), repeat=n)
                  for bit in (0, 1)))
    # Weights 2 and 1 for the bits 0 and 1, that is p = 1/3 times three.
    n, chances = 4, ((0, 2), (1, 1))
    order = (0, 2, 1, 3)
    large = list(product((0, 1), repeat=n + 2))
    small = list(product((0, 1), repeat=n))
    wide = {s: [(period(s, bit), c) for bit, c in chances] for s in large}
    ours = {x: [(sweep(x, order, lambda _, left=bit: left), c)
                for bit, c in chances] for x in small}
    count = len(large)
    out.check('equal nonzero eigenvalues with multiplicities, n=4, p=1/3',
              traces(large, wide, count) == traces(small, ours, count))
    out.emit('pairRow', str(rows[-1]))
    out.emit('pairPowers', str(count))


def main():
    out = Emitter()
    short_rows(out)
    two_orders(out)
    two_chains(out)
    for name, x in zip('ABCDEFGH', product((0, 1), repeat=3)):
        w, rho, c = coordinates(x)
        out.emit(f'row{name}', '{} & {} & {} & {}'.format(
            ''.join(map(str, x)), ''.join(map(str, w)), rho, c))
    for name, q in (('Half', 0.5), ('Fifth', 0.2)):
        out.emit(f'swing{name}', f'{swing(q):.3f}')
    for name, m in (('A', 60), ('B', 240), ('C', 960)):
        for place, theta in (('Early', -1), ('Middle', 0), ('Late', 1)):
            t = math.floor(m*math.log(m)/math.log(2) + theta*m)
            out.emit(f'exact{place}{name}', f'{far_start(m, 0.5, t):.4f}')
            out.emit(f'limit{place}{name}', f'{profile(m, 0.5, t):.4f}')
    out.save()


if __name__ == '__main__':
    main()
