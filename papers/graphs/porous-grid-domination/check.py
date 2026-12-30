"""Integer-only replay for porous exponential domination. Python 3.9+.
Run with --write to regenerate the four CSV witnesses before reading them.
C. T. Terrapin
"""
import csv
import sys
from itertools import product
from pathlib import Path

# name, slope, modulus, radius, (side length, claimed denominator * 10^10)
cases = [('king', 5, 27, 17, [(198, 230000000000), (218, 233095033018)]),
         ('slant', 8, 21, 9, [(252, 190000000000), (415, 197344975348)])]


def require(test):
    if not test:
        raise ValueError('certificate failed')


def kernel(kind, r):
    for x, y in product(range(-r, r+1), repeat=2):
        d = max(abs(x), abs(y), abs(x-y) if kind == 'slant' else 0)
        if d <= r:
            yield x, y, 1 << (r+1-d)


def windows(kind, a, m, r):
    offsets = list(kernel(kind, r))
    minima = [None] * 3
    side = 2*r+1
    for u, v in product(range(side), repeat=2):
        base = [0]*m
        guard = [0]*3
        both = [[0]*3 for _ in range(m)]
        for dx, dy, weight in offsets:
            x, y = u+dx, v+dy
            if not (0 <= x < side and 0 <= y < side):
                continue
            b, c = (x+a*y) % m, (x+y) % 3
            base[b] += weight
            if (x == 0 and u < r or y == 0 and v < r or
                    x == 2*r and u > r or y == 2*r and v > r):
                guard[c] += weight
                both[b][c] += weight
        j = (u != r) + (v != r)
        for b, c in product(range(m), range(3)):
            total = base[b]+guard[c]-both[b][c]
            require(total >= 1 << r)
            candidate = total, u, v, b, c
            if minima[j] is None or candidate < minima[j]:
                minima[j] = candidate
    print(kind, 'windows', side**2*m*3, 'threshold', 1 << r)
    for j, result in enumerate(minima):
        print(' sides', j, 'minimum, u, v, b, c', *result)


def choose(n, a, m):
    square = set(product(range(n), repeat=2))
    edge = {(x,y) for x,y in square if min(x,y) == 0 or max(x,y) == n-1}
    c = min(range(3), key=lambda t: sum((x+y)%3 == t for x,y in edge))
    guard = {(x,y) for x,y in edge if (x+y)%3 == c}
    counts = [0]*m
    for x,y in square-guard:
        counts[(x+a*y)%m] += 1
    b = min(range(m), key=counts.__getitem__)
    sites = guard | {(x,y) for x,y in square if (x+a*y)%m == b}
    require(3*m*len(sites) <= 3*n*n+(m-1)*(4*n-4))
    return sorted(sites), b, c


def witness(kind, a, m, r, n, den):
    path = Path(f'{kind}-{n}.csv')
    sites, b, c = choose(n, a, m)
    if '--write' in sys.argv:
        with path.open('w', newline='') as stream:
            csv.writer(stream, lineterminator='\n').writerows([('x','y')]+sites)
    with path.open(newline='') as stream:
        reader = csv.reader(stream)
        require(next(reader) == ['x','y'])
        actual = [(int(x), int(y)) for x,y in reader]
    require(actual == sites)
    require(den*len(actual) < 10**10*n*n)
    # Direct sum from the listed sites. No use of periodicity, phases or windows.
    scores = [[0]*n for _ in range(n)]
    offsets = list(kernel(kind, r))
    for x,y in actual:
        for dx, dy, weight in offsets:
            if 0 <= x+dx < n and 0 <= y+dy < n:
                scores[x+dx][y+dy] += weight
    low = min(map(min, scores))
    require(low >= 1 << r)
    print(path, 'sites', len(actual), 'phases', b, c, 'min', low,
          'threshold', 1 << r, 'strict margin x 10^10', 10**10*n*n-den*len(actual))


if __name__ == '__main__':
    for graph, slope, modulus, radius, examples in cases:
        windows(graph, slope, modulus, radius)
        for size, denominator in examples:
            witness(graph, slope, modulus, radius, size, denominator)
