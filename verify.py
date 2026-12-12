#!/usr/bin/env python3
"""Exact checks for total colorings. Python 3.9 or newer, standard library."""
import argparse
import ast
import itertools
import json
import os
from fractions import Fraction as Q
from math import comb, factorial, isqrt
from pathlib import Path

for variable in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS",
                 "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[variable] = "1"


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def graph(n, pairs):
    edges = tuple(sorted(tuple(sorted(e)) for e in pairs))
    require(type(n) is int and n >= 0, "order")
    require(all(type(u) is int and type(v) is int and 0 <= u < v < n
                for u, v in edges), "endpoint")
    require(len(set(edges)) == len(edges), "duplicate")
    return n, edges


def clique(n):
    return graph(n, itertools.combinations(range(n), 2))


def biclique(a, b):
    return graph(a+b, itertools.product(range(a), range(a, a+b)))


def cycle(n):
    return graph(n, ((u, (u+1) % n) for u in range(n)))


def union(g, h):
    n, e = g
    m, f = h
    return graph(n+m, e + tuple((u+n, v+n) for u, v in f))


def polygon(n, step):
    return graph(2*n, [(i, (i+1) % n) for i in range(n)]
                 + [(n+i, n+(i+step) % n) for i in range(n)]
                 + [(i, n+i) for i in range(n)])


def examples():
    for n in range(1, 9):
        yield "K"+str(n), clique(n)
        if n >= 3:
            yield "C"+str(n), cycle(n)
        for a in range(1, n//2+1):
            yield "K%d,%d" % (a, n-a), biclique(a, n-a)
        for m in range(1, 9-n):
            yield "K%d+%dI" % (n, m), graph(n+m, clique(n)[1])
    for n in (4, 5):
        yield "K%d-e" % n, graph(n, clique(n)[1][1:])
    yield "K4+K2", union(clique(4), clique(2))
    yield "K4+K4", union(clique(4), clique(4))
    yield "prism", polygon(3, 1)
    yield "cube", polygon(4, 1)
    yield "Petersen", polygon(5, 2)


def degrees(g):
    n, e = g
    d = [0]*n
    for u, v in e:
        d[u] += 1
        d[v] += 1
    return d


def total(g):
    n, e = g
    rows = [set() for _ in range(n+len(e))]
    stars = [[i] for i in range(n)]
    for i, (u, v) in enumerate(e, n):
        rows[u].add(v)
        rows[v].add(u)
        stars[u].append(i)
        stars[v].append(i)
    for star in stars:
        for u in star:
            rows[u].update(star)
            rows[u].discard(u)
    return tuple(tuple(sorted(row)) for row in rows)


def check(g, k, colors, equitable=True):
    n, edges = g
    require(type(k) is int and k >= 1+max(degrees(g), default=0), "palette")
    require(len(colors) == n+len(edges), "length")
    require(all(type(x) is int and 0 <= x < k for x in colors), "range")
    used = [set() for _ in range(n)]
    for i, (u, v) in enumerate(edges, n):
        c = colors[i]
        require(colors[u] != colors[v], "vertex conflict")
        require(c != colors[u] and c != colors[v], "incidence conflict")
        require(c not in used[u] and c not in used[v], "edge conflict")
        used[u].add(c)
        used[v].add(c)
    sizes = [0]*k
    for c in colors:
        sizes[c] += 1
    if equitable:
        require(max(sizes)-min(sizes) <= 1, "imbalance")
    return sizes


class ChangeSearch(Exception):
    """Switch exhaustive methods without treating a node limit as failure."""


def exact(g, k, equitable):
    """Exhaustive branching, with first-use symmetry and class quotas."""
    n, e = g
    d = degrees(g)
    if k <= max(d, default=0):
        return None
    rows = total(g)
    t = len(rows)
    if k >= t:
        return tuple(range(t))
    if k == n and n % 2 == 0 and len(e)*2 == n*(n-1):
        return None
    if len(e)*2 == n*(n-1) and k == n+1 and n % 2 == 0:
        return tuple([(2*u) % k for u in range(n)]+[(u+v) % k for u, v in e])
    q, r = divmod(t, k)
    cap = q+int(r != 0) if equitable else t
    masks = [0]*t
    sizes = [0]*k
    colors = [-1]*t
    count = [0]*t
    uncolored = list(range(t))
    keys = [len(row) for row in rows]
    uncolored.sort(key=lambda u: -keys[u])

    nodes = 0

    def extend(depth, used, high):
        nonlocal nodes
        nodes += 1
        if n == 8 and nodes > 1800:
            raise ChangeSearch()
        if depth == t:
            return True
        best = -1
        pivot = depth
        for j in range(depth, t):
            u = uncolored[j]
            if count[u] > best:
                best = count[u]
                pivot = j
        v = uncolored[pivot]
        uncolored[pivot], uncolored[depth] = uncolored[depth], v
        options = [a for a in range(min(k, used+1))
                   if not (masks[v] >> a) & 1 and sizes[a] < cap and
                   (not equitable or sizes[a] < q or high < r)]
        if equitable:
            options.sort(key=sizes.__getitem__)
        for a in options:
            colors[v] = a
            bit = 1 << a
            trail = []
            sizes[a] += 1
            good = True
            for u in rows[v]:
                if colors[u] < 0 and not masks[u] & bit:
                    trail.append(u)
                    masks[u] |= bit
                    count[u] += 1
                    if count[u] == k:
                        good = False
                        break
            if good and extend(depth+1, max(used, a+1),
                               high+int(sizes[a] == q+1)):
                return True
            for u in trail:
                masks[u] ^= bit
                count[u] -= 1
            sizes[a] -= 1
            colors[v] = -1
        uncolored[pivot], uncolored[depth] = v, uncolored[pivot]
        return False

    try:
        feasible = extend(0, 0, 0)
    except ChangeSearch:
        return cover8(g, k, equitable)
    if feasible:
        result = tuple(colors)
        check(g, k, result, equitable)
        return result
    return None


def cover8(g, k, equitable):
    """Independent exact-cover fallback for difficult eight-vertex instances."""
    n, e = g
    require(n == 8 and k >= 1+max(degrees(g)), "cover domain")
    if k == 8 and len(e) >= 26:
        missing = set(clique(n)[1])-set(e)
        # At most one repeated pair if there are fewer than four endpoints.
        if len({x for pair in missing for x in pair}) < 4:
            return None
    size = n+len(e)
    lo = size//k if equitable else 0
    hi = (size+k-1)//k if equitable else size
    rows = total(g)
    forbid = [sum(1 << w for w in row) for row in rows]
    full = (1 << size)-1
    stars = []
    for u, d in enumerate(degrees(g)):
        if d == k-1:
            stars.append((1 << u)+sum(1 << i for i, edge in enumerate(e, n)
                                     if u in edge))
    lists = [[] for _ in range(size)]

    def generate(mask, remaining, depth):
        options = remaining
        forced = False
        for star in stars:
            if not star & mask:
                options = star & remaining
                forced = True
                break
        if not forced and depth >= lo:
            bits = mask
            while bits:
                bit = bits & -bits
                lists[bit.bit_length()-1].append(mask)
                bits -= bit
        if depth < hi:
            while options:
                bit = options & -options
                options -= bit
                remaining ^= bit
                generate(mask | bit, remaining & ~forbid[bit.bit_length()-1], depth+1)

    generate(0, full, 0)
    order = sorted(range(size), key=lambda i: len(lists[i]))
    chosen = []

    def search(used, left):
        if used == full:
            return left == 0 or lo == 0
        if left == 0:
            return False
        free = size-bin(used).count("1")
        if free < lo*left or free > hi*left:
            return False
        u = next(z for z in order if not (used >> z) & 1)
        for take in lists[u]:
            if not take & used and search(used | take, left-1):
                chosen.append(take)
                return True
        return False

    if not search(0, k):
        return None
    result = tuple(next(i for i, mask in enumerate(chosen) if (mask >> j) & 1)
                   for j in range(size))
    check(g, k, result, equitable)
    return result


def eighth_order():
    counts = [0, 0]
    for g in atlas(8):
        if g[0] != 8:
            continue
        k = 1+max(degrees(g))
        c = exact(g, k, True)
        if c is None:
            require(cover8(g, k, False) is None, "order eight gap")
            counts[1] += 1
            k += 1
            c = exact(g, k, True)
        else:
            counts[0] += 1
        require(c is not None, "order eight upper")
        check(g, k, c)
    require(counts == [12279, 67], "order eight census")
    return counts


def minima(g):
    k = 1+max(degrees(g), default=0)
    while exact(g, k, False) is None:
        k += 1
    h = k
    while exact(g, h, True) is None:
        h += 1
    return k, h


def representative(n, pairs):
    neighbors = [set() for _ in range(n)]
    for u, v in pairs:
        neighbors[u].add(v)
        neighbors[v].add(u)
    groups = {}
    for i, row in enumerate(neighbors):
        key = tuple(sorted(len(neighbors[x]) for x in row))
        groups.setdefault(key, []).append(i)
    # Within each invariant block, minimize the next binary row first.
    # Interchangeable (twin) choices have identical subtrees.
    order = [groups[key] for key in sorted(groups) for _ in groups[key]]
    twins = [sum(1 << j for j in range(n)
                 if neighbors[i]-{j} == neighbors[j]-{i}) for i in range(n)]
    assigned = []
    best = None
    aut = 0

    def visit(used, mask, multiplicity):
        nonlocal best, aut
        i = len(assigned)
        if i == n:
            if best is None or mask < best:
                best, aut = mask, multiplicity
            elif mask == best:
                aut += multiplicity
            return
        minimum = 1 << i
        options = []
        skip = used
        for u in order[i]:
            if (skip >> u) & 1:
                continue
            same = twins[u] & ~used
            skip |= same
            row = 0
            for j in assigned:
                row = 2*row+int(j in neighbors[u])
            if row < minimum:
                options = []
                minimum = row
            if row == minimum:
                options.append((u, bin(same).count("1")))
        for u, mult in options:
            assigned.append(u)
            visit(used | (1 << u), (mask << i) | minimum, multiplicity*mult)
            assigned.pop()

    visit(0, 0, 1)
    return best, aut


def atlas(limit):
    base = [(0, ())]
    factorial = 1
    for n in range(1, limit+1):
        factorial *= n
        seen = set()
        current = []
        labeled = 0
        for g in base:
            deg = degrees(g)
            for mask in range(1 << (n-1)):
                add = tuple((u, n-1) for u in range(n-1) if (mask >> u) & 1)
                if any(d+((mask >> i) & 1) < len(add) for i, d in enumerate(deg)):
                    continue
                h = graph(n, g[1]+add)
                key, aut = representative(*h)
                if key not in seen:
                    seen.add(key)
                    require(factorial % aut == 0, "orbit size")
                    labeled += factorial//aut
                    current.append(h)
                    yield h
        require(labeled == (1 << (n*(n-1)//2)), "atlas completeness")
        base = current


def connected(g):
    n, edges = g
    reached = {0}
    for _ in range(n):
        for u, v in edges:
            if u in reached or v in reached:
                reached.update((u, v))
    return len(reached) == n


def parts(rows, colors, i, j, private=0):
    """Two-color components. Ignore adjacencies within [0,private)."""
    unseen = {u for u, c in enumerate(colors) if c == i or c == j}
    while unseen:
        source = min(unseen)
        unseen.remove(source)
        queue = [source]
        for u in queue:
            for v in rows[u]:
                if v in unseen and (u >= private or v >= private):
                    queue.append(v)
                    unseen.remove(v)
        yield tuple(queue)


def switch(g, k, colors, i, j, component, private=False):
    check(g, k, colors, False)
    require(0 <= i < k and 0 <= j < k and i != j, "swap colors")
    take = set(component)
    require(len(take) == len(component) and take, "swap size")
    require(any(take == set(a) for a in parts(total(g), colors, i, j,
                                               g[0] if private else 0)),
            "swap component")
    result = tuple(i+j-c if v in take else c for v, c in enumerate(colors))
    check(g, k, result, False)
    return result


def pair_audit(g, k, colors):
    sizes = check(g, k, colors, False)
    rows = total(g)
    n = g[0]
    count = [0, 0, 0]
    for i in range(k):
        for j in range(k):
            if sizes[i] <= sizes[j]:
                continue
            pure, mixed, diff = 0, 0, 0
            for piece in parts(rows, colors, i, j, n):
                dx = sum(1 if colors[u] == i else -1 for u in piece)
                require(-1 <= dx <= 1, "path excess")
                diff += dx
                if dx != 1:
                    continue
                leaves = [u for u in piece if u < n]
                require(len(leaves) <= 2 and all(colors[u] == i for u in leaves),
                        "private endpoints")
                pure += int(not leaves)
                mixed += int(bool(leaves))
                clash = any(v < n and colors[v] == j
                            for u in leaves for v in rows[u])
                candidate = list(colors)
                for u in piece:
                    candidate[u] = i+j-colors[u]
                legal = all(candidate[u] != candidate[v]
                            for u in piece for v in rows[u])
                require(legal != clash, "vertex obstruction")
                count[0 if not leaves else 1+int(clash)] += 1
            require(diff == sizes[i]-sizes[j], "decomposition")
            require(mixed <= colors[:n].count(i) and diff <= mixed+pure,
                    "endpoint charging")
    return count


def rebalance(g, k, start):
    """Monotone component exchanges followed, if needed, by exact search."""
    colors = tuple(start)
    rows = total(g)
    steps = 0
    while True:
        sizes = check(g, k, colors, False)
        if max(sizes)-min(sizes) <= 1:
            return colors, steps, 0
        order = sorted(range(k), key=sizes.__getitem__)
        found = False
        for i in reversed(order):
            for j in order:
                gap = sizes[i]-sizes[j]
                if gap < 2:
                    break
                for part in parts(rows, colors, i, j):
                    amount = sum(1 if colors[u] == i else -1 for u in part)
                    if 0 < amount < gap:
                        colors = switch(g, k, colors, i, j, part)
                        after = check(g, k, colors, False)
                        gain = sum(a*a for a in sizes)-sum(b*b for b in after)
                        require(gain == 2*amount*(gap-amount) and gain > 0,
                                "exchange gain")
                        found = True
                        steps += 1
                        break
                if found:
                    break
            if found or sizes[i]-sizes[order[0]] < 2:
                break
        if not found:
            return exact(g, k, True), steps, 1


def stalled_test():
    g = graph(5, [(0, 1), (0, 2), (0, 3), (1, 4), (2, 4)])
    c = (0, 1, 1, 1, 4, 2, 3, 4, 3, 2)
    require(check(g, 5, c, False) == [1, 3, 2, 2, 2], "stalled profile")
    k = 5
    probes = 0
    for i, j in itertools.combinations(range(k), 2):
        for piece in parts(total(g), c, i, j):
            final = switch(g, k, c, i, j, piece)
            sizes = check(g, k, final, False)
            require(sum(x*x for x in sizes) >= 22, "descent from stall")
            probes += 1
    a = switch(g, k, c, 4, 0, (4,))
    require(check(g, k, a, False) == [2, 3, 2, 2, 1], "neutral step")
    check(g, k, switch(g, k, a, 1, 4, (1,)))
    fallback, steps, restart = rebalance(g, k, c)
    require(steps == 0 and restart == 1, "restart path")
    check(g, k, fallback)
    return probes


def forcing(d, j):
    base = biclique(d-1, d)
    added = tuple((d-1+2*i, d+2*i) for i in range(j))
    g = graph(2*d-1, base[1]+added)
    colors = [d]*(d-1)+list(range(d))
    colors += [(u+1+v-(d-1)) % d if u < d-1 else d for u, v in g[1]]
    return g, tuple(colors)


def forcing_audit(limit):
    count = 0
    for d in range(2, limit+1):
        # For a color used a times on P the available T count is zero
        # for a>0 and at most one for a=0. Check all possible supports.
        for a in range(d):
            edges = d-1-a
            capacity = 0 if a else d-edges
            require(0 <= edges < d and capacity == int(a == 0), "shore bound")
        for support in range(1, d):
            require((d+1-support >= d) == (support == 1), "forcing")
        for j in range(d//2+1):
            g, c = forcing(d, j)
            sizes = check(g, d+1, c, False)
            require(sizes == [d]*d+[d-1+j], "profile")
            require((max(sizes)-min(sizes) <= 1) == (j <= 2), "matching gap")
            count += 1
    g, c = forcing(6, 3)
    witness = (0, 7, 0, 3, 4, 1, 2, 5, 6, 1, 2,
               3, 4, 6, 1, 5, 7, 5, 3, 2, 4, 6, 0,
               2, 6, 3, 5, 7, 4, 7, 5, 1, 0, 4, 6,
               6, 1, 0, 3, 2, 5, 0, 7, 3)
    require(check(g, 8, witness) == [6, 5, 5, 6, 5, 6, 6, 5], "eight colors")
    check(g, 8, rebalance(g, 8, c)[0])
    return count


def balance_edges(pairs, colors, k):
    """Equalize unrestrained edge classes, including artificial spokes."""
    colors = list(colors)
    at = {}
    for i, (u, v) in enumerate(pairs):
        at.setdefault(u, []).append(i)
        at.setdefault(v, []).append(i)
    rows = [at[u]+at[v] for u, v in pairs]
    while True:
        for indices in at.values():
            require(len({colors[i] for i in indices}) == len(indices), "matching")
        sizes = [colors.count(c) for c in range(k)]
        require(sum(sizes) == len(pairs), "edge palette")
        i, j = sizes.index(max(sizes)), sizes.index(min(sizes))
        gap = sizes[i]-sizes[j]
        if gap <= 1:
            return colors
        for piece in parts(rows, colors, i, j):
            diff = sum(1 if colors[u] == i else -1 for u in piece)
            require(-1 <= diff <= 1, "edge path")
            if diff == 1:
                for u in piece:
                    colors[u] = i+j-colors[u]
                require(2*(gap-1) > 0, "edge gain")
                break
        else:
            raise ValueError("missing excess")


def fan_edges(edges, k):
    """Simple graph, with one extra color. Execute the fan shifts of Section 2."""
    at = {x: {} for pair in edges for x in pair}
    colors = [-1]*len(edges)
    repeats = 0

    def missing(x):
        return next(i for i in range(k) if i not in at[x])

    def assign(changes):
        for index, name in changes:
            if colors[index] >= 0:
                for z in edges[index]:
                    del at[z][colors[index]]
        for index, name in changes:
            for z in edges[index]:
                require(name not in at[z], "fan conflict")
                at[z][name] = index
            colors[index] = name

    for start, (x, first) in enumerate(edges):
        fan = [first]
        indices = [start]
        wanted = []
        while True:
            beta = missing(fan[-1])
            if beta not in at[x]:
                assign(list(zip(indices, wanted+[beta])))
                break
            edge = at[x][beta]
            other = sum(edges[edge])-x
            if other not in fan:
                wanted.append(beta)
                fan.append(other)
                indices.append(edge)
                continue
            repeats += 1
            alpha = missing(x)
            for end in (wanted.index(beta), len(fan)-1):
                z, name = fan[end], alpha
                changes = []
                while name in at[z]:
                    pos = at[z][name]
                    name = alpha+beta-name
                    changes.append((pos, name))
                    z = sum(edges[pos])-z
                    require(len(changes) <= start, "fan termination")
                if z != x:
                    assign(changes)
                    assign(list(zip(indices[:end+1], wanted[:end]+[alpha])))
                    break
            else:
                raise ValueError("both paths reach center")
            break
    require(all(0 <= x < k for x in colors), "fan palette")
    return balance_edges(edges, colors, k), repeats


def segments():
    """Run Section 3.3 on a complete tripartite graph in the improved range."""
    groups = [[0], [1], list(range(2, 302))]
    g = graph(302, [(i, j) for a, b in itertools.combinations(groups, 2)
                    for i in a for j in b])
    n, edges = g
    d, m, h = max(degrees(g)), len(edges), n
    k = d+260+12*len(groups)
    require(k <= 2*d and h*d <= 256*m, "segment assumptions")

    def partition(numbers):
        sizes = [v.numerator//v.denominator for v in numbers]
        extra = sum(numbers)-sum(sizes)
        for j, v in enumerate(numbers):
            if v != sizes[j] and extra > 0:
                sizes[j] += 1
                extra -= 1
        require(extra == 0, "integer partition")
        return sizes

    sizes = partition([Q(k, 2*len(groups))+Q(k*len(group), 2*h) for group in groups])
    totals = partition([Q(p*(m+h), k) for p in sizes])
    q = d+1
    colors, repeats = fan_edges(edges, q)
    buckets = {}
    for c in range(q):
        batch = [edge for edge, name in zip(edges, colors) if name == c]
        buckets.setdefault(len(batch), []).append(batch)
    ordered = []
    for j in range(1, q+1):
        ordered.extend(buckets[j*m//q-len(ordered)].pop())
        require(len(ordered) == j*m//q, "cumulative floors")
    vertices = [-1]*h
    labels = {}
    cut = 0
    offset = 0
    for block, p, count in zip(groups, sizes, totals):
        length = count-len(block)
        require(p-1 >= Q(k*len(block), 2*h) and count >= len(block), "segment quota")
        require(1-Q(q*(m+h), k*m) >= Q(5, p), "segment margin")
        require(length*q <= (p-3)*m, "segment width")
        part = ordered[cut:cut+length]
        cut += length
        require(max(degrees(graph(n, part))) <= p-2, "segment degree")
        spokes = [(v, n+i//(p-1)) for i, v in enumerate(block)]
        aug = part+spokes
        require(max(degrees(graph(1+max(max(e) for e in aug), aug))) < p, "star degree")
        local, more = fan_edges(aug, p)
        repeats += more
        for e, c in zip(part, local):
            labels[e] = offset+c
        for v, c in zip(block, local[length:]):
            vertices[v] = offset+c
        offset += p
    require(offset == k and cut == m, "segment coverage")
    check(g, k, vertices+[labels[e] for e in edges])
    for n0 in range(3, 15):
        _, more = fan_edges(clique(n0)[1], n0)
        repeats += more
    require(repeats > 0, "fan repetitions")
    return {"degree": d, "palette": k, "group_sizes": sizes, "fan_repetitions": repeats}


def distinct_vertices():
    """Use an extra center of degree up to k with the final fan rooted there."""
    count = 0
    for n in range(2, 21):
        missing = {(i, i+1) for i in range(0, n-1, 2)}
        if n % 2:
            missing.add((0, n-1))
        for g in (clique(n), graph(n, set(clique(n)[1])-missing)):
            for k in range(max(n, max(degrees(g))+2), n+3):
                augmented = list(g[1])+[(n, v) for v in range(n)]
                colors, _ = fan_edges(augmented, k)
                vertices = colors[-n:]
                require(len(set(vertices)) == n, "center saturation")
                check(g, k, vertices+colors[:-n])
                count += 1
    return count


def regular_bipartite(u, shifts, k):
    """Section 6 with explicit cyclic one-factors."""
    d = len(shifts)
    require(d > 0 and k >= d+2, "regular range")
    edges = [(i, u+(i+t) % u) for t in shifts for i in range(u)]
    g = graph(2*u, edges)
    p = k//2
    q = k-p
    cut = p*u*(d+2)//k-u
    require(0 <= cut <= (p-1)*u and 0 <= d*u-cut <= (q-1)*u, "regular split")
    answer = [0]*(2*u)
    labels = {}
    for side, segment, size, offset in ((0, edges[:cut], p, 0),
                                        (1, edges[cut:], q, p)):
        pairs = segment+[(i+side*u, 2*u+i) for i in range(u)]
        names = sorted({(b-a) % u for a, b in segment})
        require(len(names) < size, "split matchings")
        initial = [names.index((b-a) % u) for a, b in segment]+[size-1]*u
        painted = balance_edges(pairs, initial, size)
        for pair, c in zip(segment, painted):
            labels[pair] = c+offset
        for i, c in enumerate(painted[len(segment):]):
            answer[i+side*u] = c+offset
    answer.extend(labels[edge] for edge in g[1])
    check(g, k, answer)
    return g, tuple(answer)


def zero_direction(equations, width):
    """One exact nonzero null vector of a matrix with fewer rows than columns."""
    require(len(equations) < width, "dimension")
    pivots = {}
    for row in equations:
        vec = [Q(a) for a in row]
        require(len(vec) == width, "row")
        for col, base in pivots.items():
            f = vec[col]
            if f:
                vec = [a-f*b for a, b in zip(vec, base)]
        if any(vec):
            j = next(j for j, a in enumerate(vec) if a)
            pivots[j] = [a*Q(1, vec[j]) for a in vec]
    free = next(j for j in range(width) if j not in pivots)
    diff = [Q(0)]*width
    diff[free] = Q(1)
    for col, row in reversed(list(pivots.items())):
        diff[col] = -sum(a*b for a, b in zip(row, diff))
    require(any(diff) and all(sum(a*b for a, b in zip(row, diff)) == 0
                              for row in equations), "null vector")
    return diff


def round_groups(edges, group, weights):
    """Lemma 4 with rational elimination and independently checked output."""
    require(len(edges) == len(group) == len(weights), "quota length")
    names = sorted(set(group))
    vertices = sorted({v for pair in edges for v in pair})
    require(all(0 <= a <= 1 for a in weights), "unit box")
    values = [Q(a) for a in weights]
    quotas = {c: sum(a for a, t in zip(values, group) if t == c) for c in names}
    require(all(a.denominator == 1 for a in quotas.values()), "quota integer")
    steps = 0
    while True:
        free = [i for i, a in enumerate(values) if 0 < a < 1]
        f = len(free)
        if not f:
            break
        rows = []
        for c in names:
            row = [int(group[i] == c) for i in free]
            if any(row):
                require(sum(row) >= 2, "lone fraction")
                rows.append(row)
        a = len(rows)
        for v in vertices:
            row = [int(v in edges[i]) for i in free]
            if sum(row) >= 5:
                rows.append(row)
        require(2*a <= f and 5*(len(rows)-a) <= 2*f, "incidence rank")
        diff = zero_direction(rows, f)
        distance = min(((1-values[i]) if b > 0 else -values[i])*Q(1, b)
                       for i, b in zip(free, diff) if b)
        for i, b in zip(free, diff):
            values[i] += distance*b
        require(all(0 <= a <= 1 for a in values), "pivot box")
        require(sum(0 < a < 1 for a in values) < f, "pivot progress")
        steps += 1
    for c, q in quotas.items():
        require(sum(a for t, a in zip(group, values) if t == c) == q, "final quota")
    for v in vertices:
        require(abs(sum(values[i]-weights[i] for i, e in enumerate(edges)
                        if v in e)) <= 4, "degree error")
    return steps


def rounding_tests(limit):
    steps = 0
    for u in range(3, limit+1):
        edges = [(i, u+(i+c) % u) for c in range(u) for i in range(u)]
        group = [c for c in range(u) for _ in range(u)]
        weights = [Q(1+c % (u-1), u) for c in group]
        steps += round_groups(edges, group, weights)
    return steps


def stress_quota():
    """A compressed matching instance in the square-root regime, with
    an actual set of shared endpoints, forced edges and nonuniform discounts.
    Colors with no vertices have no quota constraints and are omitted.
    """
    d, y, k = 65536, 256, 98304
    p = d+16*y
    r = k-p
    m = 16*p
    h = 12
    s = (m+h)//k
    forced = [(i, 32) for i in range(6)]
    load = [0]*64
    for u, v in forced:
        load[u] += 1
        load[v] += 1
    tau = Q(r, k)
    pairs, names, vector = [], [], []
    # Each of six old colors contains two vertices and one forced edge.
    # Its other 15 edges avoid both endpoints of that forced edge.
    for i in range(6):
        batch = [(j, 33+(j+i) % 16) for j in range(16) if j != i]
        require(len({u for edge in batch+[forced[i]] for u in edge}) == 32,
                "stress matching")
        old = [tau*(1-Q(load[u]+load[v], r)) for u, v in batch]
        target = len(batch)+2-s
        inc = target-sum(old)
        require(0 <= inc <= 2+2+Q(2*h, k), "stress increase")
        slack = sum(1-a for a in old)
        require(inc <= slack, "stress capacity")
        for edge, a in zip(batch, old):
            extra = (1-a)*inc*Q(1, slack)
            require(extra*2*len(batch) <= 3*inc, "stress spread")
            vector.append(a+extra)
            names.append(i)
            pairs.append(edge)
    return round_groups(pairs, names, vector)


def newton(function, degrees):
    """All coefficients in a multivariate binomial basis, via differences."""
    axes = [range(d+1) for d in degrees]
    table = {point: function(*point) for point in itertools.product(*axes)}
    require(all(type(v) is int for v in table.values()), "integer grid")
    for j, d in enumerate(degrees):
        for point in list(table):
            if point[j]:
                continue
            keys = [point[:j]+(i,)+point[j+1:] for i in range(d+1)]
            vals = [table[key] for key in keys]
            for key in keys:
                table[key] = vals[0]
                vals = [b-a for a, b in zip(vals, vals[1:])]
    require(min(table.values()) >= 0, "negative coefficient")
    return len(table)


def polynomials():
    # Integer polynomial slacks after clearing positive denominators.
    # A variable with a positive lower bound is shifted to start at zero.
    tests = [
        # Sections 2 and 3.1. Gap >=2, f>=1, y>=128 and D>=128y.
        (lambda j, b: (b+j+2)**2+b*b-(b+j+1)**2-(b+1)**2-2, (2, 2)),
        (lambda f: 10*(f+1)-5*(f+1)-4*(f+1)-1, (1,)),
        (lambda y: 2*((y+128)**4+1)-((y+129)**4+1), (4,)),
        (lambda y, a: 9*(128*(128+y)+a)-8*(144*(128+y)+a), (1, 1)),
        (lambda y: 8*(128+y)-4*256, (1,)),
        (lambda y: 112*(128+y)-256*12-1, (1,)),
        (lambda y: 8*112*(128+y)-9*256, (1,)),
        # (5)-(7). The x slack is linear, hence valid for real x>=12 too.
        (lambda y, r, v: 3*(112*(y+128)+r)*(128*(y+128)+v)
         - 8*5376*(y+128)**2, (2, 1, 1)),
        (lambda x: 160*(x+12)-45*(x+12)-360-72*(x+12), (1,)),
        (lambda r, a: 3*(r+a)-2*(2*r+a)+r, (1, 1)),
        # 5 h k - (2 I k + h k + 2 I h), I<=min(h,k).
        (lambda i, a, b: 5*(i+a)*(i+b)-2*i*(i+b)
         -(i+a)*(i+b)-2*i*(i+a), (2, 1, 1)),
        # Section 3.3 with D>=272, b>=1 and k=12b+v.
        (lambda d: 257*(d+272)-256*(d+273), (1,)),
        (lambda b, v: (12*(b+1)+v-2*(b+1))*(2+12*(b+1))
         - 10*(b+1)*(12*(b+1)+v), (2, 1)),
        # Section 4, r>=270, D>=272, delta>=1.
        (lambda d: 17*(d+272)-16*(d+274), (1,)),
        (lambda r: (r+270)*11-15*73, (1,)),
        (lambda d, b, r: 8*(d+272+r)*(b+1)-(8+b)*(d+272), (1, 1, 1)),
        (lambda d: 37*(d+272)-32*(d+272)-2*(2*(d+272)+16), (1,)),
        # Section 5.1: greedy capacity in the cut.
        (lambda q, v, w: (v+w+1)*q+v-(q+1)*v, (1, 1, 1)),
        # Section 6.1: d=1+a, q=D+b with a,b>=0 (possibly q=D). The
        # arguments are a,b. The slack q*d+2*(d-1)-((D+1)*d-1) is a+b+a*b.
        (lambda d, q: (1+d+q)*(1+d)+2*d-(1+d+1)*(1+d)+1, (2, 1)),
        # Section 6.2, z=2: Q=b+c+1 (possibly Q=D), u=Q*t+b,
        # s=u+1+w. Use M<=u, d-1<=Q-2 and s-M>=1. The arguments
        # are t,b,c and t,b,c,w, respectively, all nonnegative.
        (lambda t, b, c: (b+c+1)*t+b-(b+c-1)*t, (1, 1, 1)),
        (lambda t, b, c, s: (b+c+1)*t+b+2*(1+s)+c+1-(b+c-1)*(t+1),
         (1, 1, 1, 1)),
        # Lemma 5, (4), local lemma, target supply, and the residual
        # for (6) using m-pe>=-p and k*s_i>=m+h-k.
        (lambda d, t, z: 3*d*t+z-(2*d*t+z+d*t), (1, 1, 1)),
        (lambda y: (128+y)-1-(127+y), (1,)),
        (lambda a: 2*(a*a+2)-2*(a*a+1), (2,)),
        (lambda r, s, h: r*(s+1)-h-(r*s+r-h), (1, 1, 1)),
        (lambda p, r, h, f: 2*(p+r)-(p-p*f-h+(p+r)), (1, 1, 1, 1)),
        # Absolute gain under a general component transfer.
        (lambda b, c, d: (b+c+d)**2+b*b-(b+d)**2-(b+c)**2-2*c*d,
         (2, 2, 2)),
        # The reserve criterion for u<=3 and D>=3, using u=3-j.
        (lambda d, j, a: (d+3+2-3+j)*(1+a)-(d+3-1), (1, 1, 1)),
    ]
    return sum(newton(f, deg) for f, deg in tests)


def block_tests():
    cases = 0
    for d in range(1, 10):
        for add in (1, 2, 4):
            for weights in itertools.combinations_with_replacement(range(d+1), 6):
                available = list(reversed(weights))
                maxima = []
                lengths = []
                while available:
                    take = 1
                    while take < len(available) and take+1 <= available[take]+add:
                        take += 1
                    part = available[:take]
                    available = available[take:]
                    require(all(d-w+take-1 <= d+add-1 for w in part), "block degree")
                    if lengths:
                        require(lengths[-1] >= part[0], "next maximum")
                    lengths.append(take)
                    maxima.append(part[0])
                require(len(lengths)*add <= len(weights)+add-1, "block count")
                require(sum(maxima) <= d+len(weights), "block weight")
                cases += 1
    return cases


def quota_arithmetic():
    count = 0
    for d in (16384, 16641, 24001, 65536, 1000000):
        y = isqrt(d-1)+1
        p = d+16*y
        for k in sorted({d+128*y, 2*d}):
            r = k-p
            for density in (1, 2, 3, 4, 8, 12, 13, 40, 480):
                for m in (density*d, density*d+1, (density+1)*d-1):
                    x = Q(m, d)
                    for h in (1, 16*density, 256*m//d):
                        if m+h <= k:
                            continue
                        s, large = divmod(m+h, k)
                        cap = (h+8*y-1)//(8*y)
                        require(cap <= (m+4*d-1)//(4*d) <= s, "vertex capacity")
                        require(r*m >= p*h and m//p >= s, "old capacity")
                        require(min(p, m-p*s)+r >= large, "large targets")
                        for e in {m//p, (m+p-1)//p}:
                            for goal in range(s, min(e, s+1)+1):
                                for v in {1, cap}:
                                    for f in {0, v}:
                                        b = e-f+v-goal
                                        require(0 <= b <= e-f, "exact removal")
                                        if x > 12:
                                            require(5*(e-f) >= 2*x, "eligible edges")
                                            require(b*k-r*(e-f)+2*h <= (2+v)*k+2*h,
                                                    "restored mass")
                                        count += 1
    for d in (272, 284, 512, 16384, 65536):
        for k in {d+272, 2*d}:
            p, r = d+2, k-d-2
            for m in (d, 3*d+1, 5*d-1, d*(d//100)):
                h = min(16*m//d, (4*d-1)//15)
                a = Q(m, p)
                for l in (d+1-h, d, 2*d, 4*d):
                    if l*d <= 240*m or l <= 15*h:
                        continue
                    n = m+l+h
                    small, extra = divmod(n, k)
                    for target in {small, small+int(k-h < extra)}:
                        require(n-k <= target*k <= n+h, "high target")
                        for e in (m//p, (m+p-1)//p):
                            b = max(0, e+1-target)
                            require(b <= e and b <= e*(Q(r, k)+Q(4, a)), "star removal")
                            gap = max(0, target-e-1)
                            if gap:
                                require(l > gap*k+r*a-2*h >= gap*k+236*a, "low supply")
                                require(4*h+d+2*(a+1)+(gap-1)*Q(d, 8) < l, "greedy low")
                            count += 1
                    remain = l*(1-Q(h, k))
                    require(remain >= Q(7*d, 8) and remain > 176*Q(m, d), "low mass")
    return count


def arithmetic():
    # Endpoint checks of the monotone estimates. Q is a reduced exact ratio.
    require(2**128 >= 4*(128**4+1) and 129**4 < 2*128**4, "LLL induction")
    require(Q(3, 8) < Q(1, 2), "tail")
    require(112*128 >= 256*Q(9, 8) and 256 <= 2*128, "old supply")
    require(256*12 < 112*128, "few vertex colors")
    require(Q(8, 9)-Q(1, 4)-Q(2, 12) >= Q(2, 5), "matching lower bound")
    require(Q(3, 4)*112*128 >= 2*5376, "discount")
    require(Q(3, 2)*Q(5, 2)*5*256 == 4800 and 5376-4800 > 4, "capacity")
    require(Q(1, 2) <= Q(272, 273) and 256*273 <= 257*272, "edge index")
    require(16*274 <= 17*272 and 270-2*17 >= 236, "near star")
    require(16*15 == 240 and 16+240 == 256, "sparse split")
    require(32+2*(1+Q(16, 272)+1) <= 37, "forbidden mass")
    require(Q(3, 8)*Q(5, 4)+Q(1, 4)+Q(37, 240) < 1, "many low")
    require(4*17+2*(1+2) == 74 and 74 < 236, "short colors")
    require(Q(15, 16)**2 >= Q(7, 8) and 11*240 == 15*176, "low remainder")
    require(2*(4+Q(4, 15)+1) == Q(158, 15), "remaining edges")
    require(Q(3, 8)*(Q(15, 11)+Q(8, 7))+Q(2, 176)+Q(158*8, 15*7*272)
            == Q(78191, 78540) < 1, "few low")
    count = 0
    for j in range(1, 257):
        require(factorial(j)*3**j >= j**j and (j+1)**j <= 3*j**j, "factorial")
        for d in (j*j, (j-1)**2+1):
            if j >= 128 and 128*j <= d:
                require(1+isqrt(d-1) == j, "square ceiling")
                require(comb(d, j)*2**j <= (8*j)**j, "conditional probability")
                dep = d*d
                a = Q(1, 2*(dep+1))
                require(Q(1, 2**j) <= Q(1, 4*(dep+1)) <= a*(1-dep*a),
                        "local lemma")
                p = d+16*j
                for k in (d+128*j, 2*d):
                    r = k-p
                    require(8*p <= 9*d and r >= 112*j and 2*r <= k, "parameters")
                    for load in (0, 1, j, r//4):
                        start = load+Q(d*r, k)*(1-Q(load, r))
                        require(start == r-Q((r-load)*(k-d), k) <= r-5376,
                                "baseline")
                        count += 1
        for r in range(1, 10):
            t = Q(j, j+r+256)
            require(2*(1-t*Q(1, 2)) <= 3*(1-t), "capacity ratio")
            count += 1
    for k in range(2, 42):
        for t in range(k+1):
            for w in range(k+1):
                low, high = int(t+w > k), 1+int(t+w > k)
                # Opposite end placements on a line of k color names.
                require(max(0, t+w-k) == min(t, k)-min(t, k-w), "overlap")
                require(low*k <= t+w <= high*k, "reverse quotas")
                count += 1
    for d in range(1, 40):
        for k in range(d+2, 2*d+7):
            p = k//2
            q = k-p
            for u in (d, d+1, 3*d+2):
                m = u*d
                a = p*(m+2*u)//k
                require(u <= a <= p*u and u <= m+2*u-a <= q*u, "regular sizes")
                require((a//p) >= (m+2*u)//k and
                        (m+2*u-a+q-1)//q <= (m+2*u+k-1)//k, "regular rounding")
                count += 1
    for k in range(2, 17):
        for s in range(2, 19):
            for size in range(1, k*s):
                q, rem = divmod(size, s)
                p, other = divmod(k*s-size, s)
                require(rem+other in (0, s), "cut residues")
                require(size >= (q+1)*rem, "greedy length")
                if rem <= other and rem+other:
                    require(q+p == k-1 and q*(s-other)+rem >= (q+1)*rem,
                            "crossing reserve")
                for d in (q, q+1):
                    j = max(1, rem)
                    gain = s*j*(2*d-k+1)-j*(2*size-k*s)+j*j
                    require(gain == j*(2*s*d+s-2*size+j), "cut formula")
                    if d > q or rem*2 <= s:
                        require(2*(size-s*d)-s < 1, "degree cut")
                    if rem:
                        require(2*rem-s <= rem-1, "cut subset")
                count += 1
    return count


def bipartite_arithmetic():
    tested = [0, 0]
    for q in range(1, 12):
        k = q+2
        for u in range(1, 13):
            for v in range(u, 3*u+6):
                for m in range(1, u*min(q, v)+1):
                    s, extra = divmod(m+u+v, k)
                    if s > u:
                        # The two-reserve branch when d_P <= q-1.
                        if m <= (q-1)*u:
                            t, b = divmod(u, q)
                            bound = (m+u+q-1)//q
                            require(bound <= u < s, "old sizes")
                            require(bound+(q-2)*t <= 2*s, "first reserve")
                            require(bound+(q-2)*(t+1) <= 2*s+(q-b)*(s-bound),
                                    "second reserve")
                            tested[1] += 1
                        continue
                    a = s
                    b = s+int(extra == q+1)
                    require(a <= u and b <= v, "free classes")
                    require(q*(m+u+v) >= k*m, "mean comparison")
                    e, rem = divmod(m, q)
                    demands = [s+int(i < extra)-e-int(i < rem) for i in range(q)]
                    d = min(demands)
                    require(0 <= d and max(demands) <= d+1, "demands")
                    require(sum(demands) == u+v-a-b, "demand total")
                    j = demands.index(d)
                    matched = e+int(j < rem)
                    if d:
                        require(matched <= a <= b, "side supplies")
                        require(u+v-2*matched >= q*d+2*(d-1) >= (q+1)*d-1,
                                "replacement supply")
                    # Check all cut positions needed for either ordering.
                    demands.pop(j)
                    for order in (demands, demands[::-1]):
                        c = u-a
                        for t in order:
                            if t > c:
                                break
                            c -= t
                        require(0 <= c <= min(u-a, d) and d-c <= v-b,
                                "split residual")
                    tested[0] += 1
    return tested


def seeded_graphs(number):
    state = 97799

    def draw(mod):
        nonlocal state
        state = (1664525*state+1013904223) % (1 << 32)
        return (state >> 10) % mod

    for i in range(number):
        n = 8+i % 18
        threshold = (8, 16, 27, 35, 49, 62, 73, 85, 94)[(i+draw(9)) % 9]
        yield graph(n, [(u, v) for u, v in itertools.combinations(range(n), 2)
                        if draw(100) < threshold])


def greedy_start(g):
    rows = total(g)
    colors = [-1]*len(rows)
    for u in sorted(range(len(rows)), key=lambda t: -len(rows[t])):
        used = {colors[v] for v in rows[u]}
        c = 0
        while c in used:
            c += 1
        colors[u] = c
    return tuple(colors)


def negative_tests():
    count = 0

    def reject(why, routine, *params):
        nonlocal count
        try:
            routine(*params)
        except ValueError as exc:
            require(str(exc) == why, "wrong rejection "+str(exc))
            count += 1
        else:
            raise ValueError("accepted "+why)

    g = biclique(1, 3)
    c = (0, 1, 1, 1, 2, 3, 4)
    check(g, 5, c, False)
    reject("palette", check, g, 3, c)
    reject("length", check, g, 5, c[:-1])
    reject("range", check, g, 5, c[:-1]+(5,))
    reject("range", check, g, 5, (False,)+c[1:])
    reject("vertex conflict", check, g, 5, (1,)+c[1:])
    reject("edge conflict", check, g, 5, c[:-1]+(3,))
    reject("incidence conflict", check, g, 5, c[:-1]+(1,))
    reject("imbalance", check, g, 5, c)
    reject("swap colors", switch, g, 5, c, 1, 1, (1,))
    reject("swap component", switch, g, 5, c, 1, 0, (1,))
    reject("swap component", switch, g, 5, c, 2, 3, (4,))
    reject("vertex conflict", switch, g, 5, c, 1, 0, (1,), True)
    reject("swap size", switch, g, 5, c, 1, 0, (1, 1))
    reject("duplicate", graph, 2, [(1, 0), (0, 1)])
    reject("endpoint", graph, 3, [(1, 1)])
    reject("quota integer", round_groups, [(0, 1)], [0], [Q(1, 2)])
    reject("unit box", round_groups, [(0, 1)], [0], [2])
    reject("negative coefficient", newton, lambda x: x-1, (1,))
    reject("regular range", regular_bipartite, 5, [0, 1, 2], 4)
    reject("Hall obstruction", fill_copies, 0, 2, [1, 1], [{0}, {0}])
    reject("matching mass", fill_copies, 0, 1, [1, 1], [set(), set()])
    reject("shores", bipartite_total, clique(3), 1, 4)
    reject("bipartite range", bipartite_total, g, 1, 4)
    # At D+2 the criterion can fail even when other constructions work.
    uncovered = graph(14, [(i, 4+(i+j) % 10) for i in range(4) for j in range(4)])
    reject("small shore", bipartite_total, uncovered, 4, 6)
    check(uncovered, 6, exact(uncovered, 6, True))
    larger, forced = forcing(6, 3)
    reject("imbalance", check, larger, 7, forced)
    for h, k in [(g, 3), (clique(4), 4), (cycle(4), 3), (biclique(3, 3), 4)]:
        for equitable in (False, True):
            require(exact(h, k, equitable) is None, "false feasibility")
            count += 1
    return count


def syntax():
    tree = ast.parse(Path(__file__).read_text(encoding="utf8"))
    fields = {"assert": 0, "division": 0, "noninteger": 0, "dynamic": 0}
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            fields["assert"] += 1
        if isinstance(node, ast.Div):
            fields["division"] += 1
        if isinstance(node, ast.Constant) and type(node.value) in (float, complex):
            fields["noninteger"] += 1
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            if node.func.id in {"eval", "exec", "compile", "__import__"}:
                fields["dynamic"] += 1
        if isinstance(node, (ast.Import, ast.ImportFrom)):
            modules = [a.name for a in node.names] if isinstance(node, ast.Import) else [node.module]
            require(set(modules) <= {"argparse", "ast", "itertools", "json", "os",
                                     "fractions", "math", "pathlib"}, "imports")
    require(not any(fields.values()), "AST")
    return fields


def adversarial(full):
    graphs = 0
    imbalanced = 0
    steps = 0
    exact_finishes = 0
    largest = 0
    for g in seeded_graphs(240 if full else 45):
        n = g[0]
        largest = max(largest, n)
        colors = greedy_start(g)
        k = max(max(colors)+1, max(degrees(g))+2)
        if graphs % 4 == 0:
            k += 2
        sizes = check(g, k, colors, False)
        imbalanced += int(max(sizes)-min(sizes) > 1)
        final, moves, restart = rebalance(g, k, colors)
        require(final is not None, "random finish")
        check(g, k, final)
        steps += moves
        exact_finishes += restart
        graphs += 1
    require(largest == 25 and imbalanced > 0 and steps > 0, "random coverage")
    return {"graphs": graphs, "initial_gaps": imbalanced,
            "component_moves": steps, "exhaustive_finishes": exact_finishes,
            "max_order": largest}


def atlas_tests(full):
    histogram = [0]*8
    components = [0, 0]
    types = [0, 0]
    transfers = [0, 0, 0]
    tests = 0
    for g in atlas(7):
        d = max(degrees(g))
        histogram[g[0]] += 1
        components[int(connected(g))] += 1
        k, h = minima(g)
        require(k == h and k in (d+1, d+2), "atlas minima")
        types[k-d-1] += 1
        upper = max(d+2, 2*d+1) if full else d+2
        for z in range(d+2, upper+1):
            certificate = exact(g, z, True)
            require(certificate is not None, "atlas threshold")
            check(g, z, certificate)
            tests += 1
        c = greedy_start(g)
        z = max(d+2, max(c)+1)
        if full or g[0] <= 6:
            transfers = [a+b for a, b in zip(transfers, pair_audit(g, z, c))]
        result, _, _ = rebalance(g, z, c)
        require(result is not None, "atlas repair")
        check(g, z, result)
    require(histogram == [0, 1, 2, 4, 11, 34, 156, 1044], "orders")
    require(components == [256, 996], "connectivity")
    require(all(transfers), "pair types")
    return {"by_order": histogram[1:], "connected": components[1],
            "disconnected": components[0], "at_delta_plus_one": types[0],
            "at_delta_plus_two": types[1], "threshold_witnesses": tests,
            "pure_mixed_blocked": transfers}


def large_star():
    # Genuine k < 2D in Theorem 1(i). Build only the incidence lists.
    d = 65536
    k = d+128*256
    g = (d+1, tuple((0, v) for v in range(1, d+1)))
    leaves = list(range(d+1, k))+list(range(1, 2*d+2-k))
    colors = [0]+leaves+list(range(1, d+1))
    sizes = check(g, k, colors)
    require(k < 2*d and sizes.count(2) == 2*d+1-k, "large star")
    return d


def special_tests(full):
    count = 0
    for _, g in examples():
        k, h = minima(g)
        require(k == h, "named examples")
        check(g, k, exact(g, k, False), False)
        check(g, h, exact(g, h, True))
        count += 1
    # Shimizu, github.com/yygotm/equitable-total-cubic-16, first graph.
    cubic = graph(16, [(0, 7), (0, 8), (0, 9), (1, 8), (1, 9), (1, 10),
                       (2, 9), (2, 10), (2, 11), (3, 11), (3, 14), (3, 15),
                       (4, 11), (4, 14), (4, 15), (5, 12), (5, 13), (5, 14),
                       (6, 12), (6, 13), (6, 15), (7, 12), (7, 13), (8, 10)])
    require(degrees(cubic) == [3]*16 and minima(cubic) == (4, 5), "cubic gap")
    failed, _, restart = rebalance(cubic, 4, exact(cubic, 4, False))
    require(failed is None and restart == 1, "infeasible restart")
    check((0, ()), 1, ())
    regular = 0
    for u in range(1, 13 if full else 8):
        for d in range(1, u+1):
            for k in range(d+2, 2*d+4):
                regular_bipartite(u, list(range(d)), k)
                regular += 1
    for n in range(3, 13):
        for step in range(1, (n-1)//2+1):
            g = polygon(n, step)
            require(max(degrees(g)) == 3, "cubic")
            check(g, 5, exact(g, 5, True))
            count += 1
    return {"named_and_cubic": count, "regular_bipartite": regular,
            "forcing_instances": forcing_audit(32 if full else 12),
            "cubic_minima": [4, 5], "matching_example_minima": [7, 8]}


def equitable_bip_edges(edges, q):
    """One-edge induction of Section 2 followed by balancing."""
    at = {}
    colors = []
    for e, (u, v) in enumerate(edges):
        for z in (u, v):
            at.setdefault(z, {})
        a = next(j for j in range(q) if j not in at[u])
        b = next(j for j in range(q) if j not in at[v])
        if b in at[u]:
            path = []
            w = u
            name = b
            while name in at[w]:
                index = at[w][name]
                path.append(index)
                x, y = edges[index]
                w = x+y-w
                name = a+b-name
                require(w != v and len(path) <= e, "bipartite parity")
            for index in path:
                for z in edges[index]:
                    del at[z][colors[index]]
            for index in path:
                colors[index] = a+b-colors[index]
                for z in edges[index]:
                    require(colors[index] not in at[z], "bipartite path")
                    at[z][colors[index]] = index
        require(b not in at[u] and b not in at[v], "bipartite insertion")
        at[u][b] = at[v][b] = e
        colors.append(b)
    return balance_edges(edges, colors, q)


def fill_copies(left, right, needs, forbidden):
    """Augmenting paths for the last shore. Return colors in vertex order."""
    owner = {}
    copies = [i for i, t in enumerate(needs) for _ in range(t)]
    require(len(copies) == right-left, "matching mass")
    for start in range(len(copies)):
        seen = {}
        queue = [start]
        end = None
        for z in queue:
            for v in range(left, right):
                if v in seen or v in forbidden[copies[z]]:
                    continue
                seen[v] = z
                if v not in owner:
                    end = v
                    break
                queue.append(owner[v])
            if end is not None:
                break
        require(end is not None, "Hall obstruction")
        old = {item: v for v, item in owner.items()}
        while True:
            item = seen[end]
            owner[end] = item
            if item == start:
                break
            end = old[item]
    return [copies[owner[v]] for v in range(left, right)]


def small_shore_parameters(g, u, k):
    n, edges = g
    deg = degrees(g)
    d = max(deg[:u])
    s = (n+len(edges))//k
    for reserve in (2, 1):
        q = k-reserve
        if q < max(deg) or q <= d:
            continue
        t, b = divmod(u, q)
        bound = (len(edges)+u+q-1)//q
        require(bound <= u < s, "small assumptions")
        if bound+(d-1)*t > reserve*s:
            continue
        if b and bound+(d-1)*(t+1) > reserve*s+(q-b)*(s-bound):
            continue
        return reserve, q, t, b, bound, d
    return None


def bipartite_total(g, u, k):
    n, edges = g
    v = n-u
    d = max(degrees(g), default=0)
    require(u <= v and all(a < u <= b for a, b in edges), "shores")
    require(d > 0 and k >= d+2, "bipartite range")
    m = len(edges)
    q = k-2
    s, r = divmod(m+n, k)
    targets = [s+int(i < r) for i in range(k)]
    if u < s:
        data = small_shore_parameters(g, u, k)
        require(data is not None, "small shore")
        reserve, q, t, b, bound, local = data
        aux = [(i, n+i//q) for i in range(u)]
        cols = equitable_bip_edges(list(edges)+aux, q)
        w = [cols.count(i) for i in range(k)]
        pc = [cols[m:].count(i) for i in range(q)]
        require(max(w) <= bound and pc.count(t+1) == b and pc.count(t) == q-b,
                "star blocks")
        needs = [target-size for target, size in zip(targets, w)]
        forbidden = [set() for _ in range(k)]
        for z, (a, y) in enumerate(edges):
            forbidden[cols[z]].add(y)
            forbidden[cols[m+a]].add(y)
        for i in range(q):
            unavailable = bound+(local-1)*pc[i]
            require(len(forbidden[i]) <= w[i]+(local-1)*pc[i] <= unavailable, "union")
            limit = reserve*s+((q-b)*(s-bound) if pc[i] > t else 0)
            require(needs[i] >= s-bound >= 1 and unavailable <= limit, "Hall capacity")
        right = fill_copies(u, n, needs, forbidden)
        result = cols[m:]+right+cols[:m]
        check(g, k, result)
        return 4-reserve, 0
    cols = equitable_bip_edges(edges, q)
    order = sorted(range(q), key=lambda i: -cols.count(i))
    mapping = {color: j for j, color in enumerate(order)}
    cols = [mapping[c] for c in cols]
    needs = [targets[i]-cols.count(i) for i in range(q)]
    require(min(needs) >= 0 and max(needs)-min(needs) <= 1, "demand range")
    a, b = targets[-1], targets[-2]
    require(a <= u and b <= v, "shore targets")
    j = needs.index(min(needs))
    rest = [i for i in range(q) if i != j]
    c = u-a
    cut = 0
    while cut < len(rest) and needs[rest[cut]] <= c:
        c -= needs[rest[cut]]
        cut += 1
    rem = needs[j]-c
    require(0 <= c <= needs[j] and rem <= v-b, "split demand")
    names = (rest[:cut]+[q+1], rest[cut:]+[q])
    taken = {v0 for z, edge in enumerate(edges) if cols[z] == j for v0 in edge}
    candidates = [i for i in range(n) if i not in taken]
    require(len(candidates) >= (d+1)*needs[j]-1, "cross capacity")
    chosen = set([i for i in candidates if i < u][:c]+[i for i in candidates if i >= u][:rem])
    require(len(chosen) == needs[j], "cross quota")
    swaps = 0
    while True:
        clashes = [(x, y) for x, y in edges if x in chosen and y in chosen]
        if not clashes:
            break
        covered = set(chosen)
        for x, y in edges:
            if x in chosen or y in chosen:
                covered.update((x, y))
        require(len(covered) <= (d+1)*needs[j]-2, "overlap count")
        w = next(z for z in candidates if z not in covered)
        chosen.remove(clashes[0][int(w >= u)])
        chosen.add(w)
        swaps += 1
        require(swaps <= needs[j], "replacement termination")
    result = [j]*(m+n)
    for side in range(2):
        group = names[side]
        slots = [i for i in range(n) if int(i >= u) == side and i not in chosen]
        indices = [z for z, color in enumerate(cols) if color in group]
        pairs = [edges[z] for z in indices]+[(z, z+n) for z in slots]
        seed = [group.index(cols[z]) for z in indices]+[len(group)-1]*len(slots)
        require(len(pairs) == sum(targets[i] for i in group), "group total")
        final = balance_edges(pairs, seed, len(group))
        for loc, color in zip([n+z for z in indices]+slots, final):
            result[loc] = group[color]
    check(g, k, result)
    return int(0 < c < needs[j]), swaps


def bipartite_tests(full):
    counts = [0, 0, 0, 0]
    moves = 0

    def run(g, u):
        nonlocal moves
        d = max(degrees(g))
        if not d:
            return
        for k in range(d+2, d+(8 if full else 5)):
            if u < (g[0]+len(g[1]))//k and small_shore_parameters(g, u, k) is None:
                require(k == d+2 and u > 3 and max(degrees(g)[:u]) == d, "scope")
                continue
            case, swaps = bipartite_total(g, u, k)
            counts[case] += 1
            moves += swaps

    for d in range(1, 10 if full else 6):
        for u in (1, 2, 3, d+2, 2*d+1):
            run(graph(u*(d+1), [(i, u+i*d+j) for i in range(u)
                                 for j in range(d)]), u)
            run(graph(u+2*d+2*u+5, [(i, u+(i+j) % (u+d))
                                    for i in range(u) for j in range(d)]), u)
    for g in seeded_graphs(220 if full else 40):
        n, edges = g
        u = 1+len(edges) % (n//2)
        run(graph(n, [(i, j) for i, j in edges if i < u <= j]), u)
    require(all(counts), "bipartite branches")
    return {"one_shore_per_color": counts[0], "split": counts[1],
            "two_reserves": counts[2], "one_reserve": counts[3], "replacements": moves}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mode", choices=("fast", "full"), default="fast")
    mode = parser.parse_args().mode
    full = mode == "full"
    results = {"mode": mode, "ast": syntax(), "negative_controls": negative_tests(),
               "arithmetic": arithmetic(), "quota_cases": quota_arithmetic(),
               "vertex_blocks": block_tests(), "newton_coefficients": polynomials(),
               "rounding_steps": rounding_tests(8 if full else 6)+stress_quota(),
               "bipartite": bipartite_tests(full), "special": special_tests(full),
               "bipartite_counts": bipartite_arithmetic(),
               "segments": segments(), "distinct_vertices": distinct_vertices(),
               "atlas": atlas_tests(full),
               "stalled_switches": stalled_test(), "random": adversarial(full)}
    if full:
        results["star_degree"] = large_star()
        results["order_8_types"] = eighth_order()
    results["status"] = "PASS"
    print(json.dumps(results, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
