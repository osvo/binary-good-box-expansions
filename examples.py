#!/usr/bin/env python3
"""Independent small exact checks of the definitions and local cut rule.

No inputs beyond the standard library. These examples are not proof inputs.
"""
from itertools import combinations, product


def require(ok, why):
    if not ok:
        raise RuntimeError(why)


def served(x, y):
    return any(abs(a-b) == 1 for a, b in zip(x, y))


def boundary(x, sides):
    return any(y in (1, 2*a) for y, a in zip(x, sides))


def verify(layers, sides):
    k = len(sides)
    rows = [x for layer in layers for x in layer]
    require(len(layers) >= 2 and len(layers) % 2 == 0, "input")
    require(all(len(L) == 2**(k-1) for L in layers), "multiplicity")
    require(all(len(x) == k and all(1 <= z <= 2*a for z, a in zip(x, sides))
                for x in rows), "range")
    require(len(set(rows)) == len(rows), "injectivity")
    require(all(boundary(x, sides) for x in layers[0] + layers[-1]), "endpoint")
    for X, Y in zip(layers, layers[1:]):
        require(all(served(x, y) for x, y in combinations(X+Y, 2)), "coverage")


def two(s):
    # Zhu, arXiv:2402.10025, Proposition 2.6.
    return [(s, 2*s), (s+2, 2*s-1)]


def check_examples():
    for m in range(1, 51):
        pair = [two(s) for s in range(1, 2*m+1)]
        verify(pair, [m+1, 2*m])
        triple = [[(u, v, y) for x, y in L for u, v in two(x)] for L in pair]
        verify(triple, [m+2, 2*m+2, 2*m])
        if m >= 2:
            require(min(m+2, 2*m+2, 2*m) == m+2, "composition")
    print("Checked 50 two-output expansions and 50 compositions.")


def check_windows(a):
    # Generate directly as unlabelled 4-subsets, without a prior parity ansatz.
    pts = list(product(range(1, 2*a+1), repeat=2))
    count = tests = 0
    for rows in combinations(pts, 4):
        if not all(served(x, y) for x, y in combinations(rows, 2)):
            continue
        count += 1
        require(len({(x % 2, y % 2) for x, y in rows}) == 4, "parity")
        tests_by_axis = []
        for col in zip(*rows):
            # Two forced bits, and both orientations of each regular cut.
            masks = [tuple(z % 2 == b for z in col) for b in (0, 1)]
            for v in [col, tuple(2*a+1-u for u in col)]:
                for c in range(2*a+2):
                    if c not in v:
                        masks.append(tuple((z % 2 == 1) == (z > c) for z in v))
            tests_by_axis.append(masks)
        for x, y in product(*tests_by_axis):
            tests += 1
            require(len(set(zip(x, y))) == 4, "truth pattern not bijective")
            require(sum(u and v for u, v in zip(x, y)) == 1, "cut match")
    print(f"[{2*a}]^2: {count} windows and {tests} labelled tests.")
    return count, tests



def odd_girth(n, edges):
    # First odd closed walk from each base point, using the two parity states.
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    best = float("inf")
    for x in range(n):
        seen, todo = {(x, 0)}, [(x, 0)]
        for u, d in todo:
            if u == x and d % 2:
                best = min(best, d)
                break
            for v in adj[u]:
                state = (v, (d+1) % 2)
                if state not in seen:
                    seen.add(state)
                    todo.append((v, d+1))
    return best


def cycle_tests():
    # Construct the graph from its parts. Colour by a cyclic neighbour.
    count = 0
    for m in range(2, 15):
        for k in (2, 3, 4):
            a = (m+1,) + (2*m,)*(k-1)
            nodes = [(0, (0,)*k)] + [
                (s, p+bits) for s in range(1, 2*m+1) for p in two(s)
                for bits in product((1, 2), repeat=k-2)]
            edges = [[] for _ in range(k)]
            for i, j in combinations(range(len(nodes)), 2):
                s, x = nodes[i]
                t, y = nodes[j]
                if t-s not in (0, 1, 2*m):
                    continue
                for u, (r, v) in enumerate(zip(x, y)):
                    if abs(r-v) in (1, 2*a[u]):
                        edges[u].append((i, j))
                        break
                else:
                    raise RuntimeError("uncovered edge")
            q = 2**(k-1)
            require(sum(map(len, edges)) == 2*q + (2*m-1)*q*q + m*q*(q-1), "edge count")
            girths = [odd_girth(len(nodes), e) for e in edges]
            require(girths[:2] == [2*m+3, 4*m+1] and
                    all(g == float("inf") for g in girths[2:]), "sharp examples")
            count += 1
    print(f"Verified all edge covers and colour girths on {count} graphs.")


def bounds():
    from math import comb, factorial
    b, r = [0], [2]
    for s in range(1, 41):
        c = [comb(s, j) * 2**(s-j) for j in range(s)]
        b.append(3 + 4*sum(t*u for t, u in zip(c, b)))
        r.append(4 + 5*(2*b[s] + sum(t*u for t, u in zip(c, r))))
        require(b[s] <= 16**s * factorial(s), "first count")
        require(r[s] <= 4 * 64**s * factorial(s), "second count")
    print("Checked both counting recurrences through index 40.")


if __name__ == "__main__":
    check_examples()
    summary = [check_windows(a) for a in (1, 2, 3)]
    require(summary == [(1, 36), (79, 5404), (499, 69196)], "unexpected counts")

    cycle_tests()
    bounds()
