"""Exact finite checks for the Clebsch construction. Python 3.10+, no packages."""
from fractions import Fraction as F
from itertools import combinations

V = [v for v in range(32) if v.bit_count() % 2 == 0]
E = [(u, v) for u, v in combinations(V, 2) if (u ^ v).bit_count() == 4]
N = {u: {v for v in V if (u ^ v).bit_count() == 4} for u in V}
assert len(V) == 16 and len(E) == 40
assert all(len(N[u]) == 5 for u in V)
assert all(len(N[u] & N[v]) == (0 if v in N[u] else 2)
           for u, v in combinations(V, 2))
low = [100] * 17
independent5 = []
for m in range(1 << 16):
    U = {v for i, v in enumerate(V) if (m >> i) & 1}
    edges = sum(u in U and v in U for u, v in E)
    low[len(U)] = min(low[len(U)], edges)
    if len(U) == 5 and not edges:
        independent5.append(U)
assert len(independent5) == 16 and all(t in independent5 for t in N.values())
assert all(low[k] >= k - 4 for k in range(6, 17))
assert low[6:9] == [2, 3, 4]
print("Minima for all subset sizes 0..16:", low)
print("Independent 5-sets:", len(independent5))
M = {v for v in V if not v & 1}
assert len(M) == 8 and all(len(N[u] & M) == 1 for u in M)
# All rounded candidates in the blow-up with two copies per class, small side 13.
# One partial class, six full ones. Count internal edges in BOTH parts directly.
best = 10000
count = 0
for T in combinations(V, 6):
    for p in V:
        if p in T:
            continue
        x = {v: 2 * (v in T) + (v == p) for v in V}
        cost = sum(x[u]*x[v]+(2-x[u])*(2-x[v]) for u, v in E)
        best = min(best, cost)
        count += 1
assert count == 80080 and best == 50
alpha = F(19, 32)
target = max((2*alpha-1)/4, (1-alpha)**2/4)
assert target == F(48,1024) < F(49,1024) < F(best,1024) == (3*alpha-1)/16
print("Rounded candidates for 19+13:", count)
print("BCL target, intermediate threshold, exact minimum at n=32:", 48, 49, best)
assert 2*2*(13-4*2) + 10*(16-13) == best
print("PASS")
