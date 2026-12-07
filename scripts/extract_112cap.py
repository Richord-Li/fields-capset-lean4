# Extract explicit linear operator T (order 14) on F_3^6 and the 8 seed vectors for the 112-cap!
prim_poly = (2, 1, 0, 0, 0, 0, 1)  # x^6 + x + 2

def poly_mul(a, b):
    res = [0] * 11
    for i, ai in enumerate(a):
        for j, bj in enumerate(b):
            res[i + j] = (res[i + j] + ai * bj) % 3
    for d in range(10, 5, -1):
        if res[d] != 0:
            c = res[d]
            for k in range(7):
                res[d - 6 + k] = (res[d - 6 + k] - c * prim_poly[k]) % 3
    return tuple(res[:6])

pows = []
cur = (1, 0, 0, 0, 0, 0)
gen = (0, 1, 0, 0, 0, 0)
for k in range(728):
    pows.append(cur)
    cur = poly_mul(cur, gen)

g52 = pows[52]
print("g^52 =", g52)
# Compute images of standard basis e_0..e_5 under multiplication by g^52:
cols = []
for i in range(6):
    ei = tuple(1 if j == i else 0 for j in range(6))
    cols.append(poly_mul(ei, g52))
print("Columns of T (T(e_i)):")
for i, col in enumerate(cols):
    print(f"  e_{i} -> {col}")

seeds_idx = [0, 1, 11, 14, 24, 31, 39, 44]
seeds = [pows[idx] for idx in seeds_idx]
print("8 seed vectors:")
for idx, s in zip(seeds_idx, seeds):
    print(f"  g^{idx} = {s}")

# Double check: generating 14 powers of T on each of the 8 seeds gives 112 distinct vectors and is a cap set!
def apply_T(v):
    out = [0] * 6
    for i in range(6):
        for j in range(6):
            out[j] = (out[j] + v[i] * cols[i][j]) % 3
    return tuple(out)

orb_pts = []
for s in seeds:
    v = s
    for _ in range(14):
        orb_pts.append(v)
        v = apply_T(v)
    assert v == s, "T^14 != id!"

assert len(set(orb_pts)) == 112
pt_set = set(orb_pts)
for i in range(112):
    for j in range(i + 1, 112):
        u, v = orb_pts[i], orb_pts[j]
        w = tuple((-u[d] - v[d]) % 3 for d in range(6))
        assert w not in pt_set
print("100% VERIFIED: T has order 14, 8 orbits give 112 distinct vectors, and NO 3 distinct elements sum to 0!")

# Also find an explicit 9-cap in F_3^3!
import itertools
pts3 = list(itertools.product(range(3), repeat=3))
# Known 9-cap in F_3^3: e.g. {(0,0,0)} union ... wait: elliptic quadric in PG(3,3) intersected with affine space = AG(3,3) \ PG(2,3)!
# Wait: in PG(3,3), S_20 has 10 projective points! Pick a plane H tangent to Q^-(3,3) (meets Q^- in 1 projective point)!
# Then PG(3,3) \ H = AG(3,3) = F_3^3 contains 10 - 1 = 9 projective points!!
# Specifically, in v0^2 + v1^2 + v2*v3 = 0: set v3 = 1!! (Since v3=0 has ONLY (0,0,1,0), just 1 projective point!!)
cap9 = [(v0, v1, (-v0**2 - v1**2) % 3) for v0 in range(3) for v1 in range(3)]
print("Explicit algebraic 9-cap in F_3^3: {(x, y, -x^2 - y^2) : x, y in F_3} =", cap9)
assert len(set(cap9)) == 9
for i in range(9):
    for j in range(i + 1, 9):
        u, v = cap9[i], cap9[j]
        w = tuple((-u[d] - v[d]) % 3 for d in range(3))
        assert w not in set(cap9)
print("9-cap in F_3^3 VERIFIED! Formula: z = -x^2 - y^2 = 2*(x^2 + y^2) mod 3 !!")
