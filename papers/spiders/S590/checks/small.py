"""Direct expansion in the elementary basis for the two small survivors.
Run with Python 3.9 or later. No external libraries are required.
"""
from collections import defaultdict


def paths(limit):
    polynomials = [{(): 1}]
    for m in range(1, limit + 1):
        current = defaultdict(int)
        current[(m,)] = 1
        for d in range(2, m + 1):
            for parts, value in polynomials[m-d].items():
                current[tuple(sorted(parts + (d,)))] += (d-1) * value
        polynomials.append(current)
    return polynomials


def spider(a, b, c):
    n = a+b+c+1
    path = paths(n)
    result = defaultdict(int, path[n])
    for i in range(1, c+1):
        for cut, sign in [(i, 1), (b+i, -1)]:
            for left, x in path[cut].items():
                for right, y in path[n-cut].items():
                    result[tuple(sorted(left+right))] += sign*x*y
    if min(result.values()) < 0:
        raise ValueError("Unexpected negative coefficient")
    # Independent count of partitions, including those with zero coefficient.
    count = [1]+[0]*n
    for d in range(1, n+1):
        for j in range(d, n+1):
            count[j] += count[j-d]
    positive = sum(v > 0 for v in result.values())
    print(f"S({a},{b},{c}): {positive} positive, {count[n]-positive} zero, "
          f"{count[n]} total (all partitions).")


if __name__ == "__main__":
    spider(8, 5, 3)
    spider(14, 9, 5)
