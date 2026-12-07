import itertools
import math
from fractions import Fraction

# 1. Exact Ellenberg-Gijswijt constant: inf_{x in (0,1)} (1 + x + x^2) / x^(2/3)
# Derivative: (-2/3 x^(-5/3))(1 + x + x^2) + x^(-2/3)(1 + 2x) = 0
# => -2(1 + x + x^2) + 3x(1 + 2x) = 0 => 4x^2 + x - 2 = 0 => x = (sqrt(33) - 1) / 8
x_opt = (math.sqrt(33) - 1) / 8
c_opt = (1 + x_opt + x_opt**2) / (x_opt ** (2 / 3))
y_opt = x_opt ** (1 / 3)
print(f"Exact x_opt = {x_opt:.15f}")
print(f"Exact y_opt = x_opt^(1/3) = {y_opt:.15f}")
print(f"Exact c_EG  = {c_opt:.15f}")

# Find small integer (p, q) near y_opt via Fraction.limit_denominator
for max_q in [25, 100, 500, 2000]:
    f = Fraction(y_opt).limit_denominator(max_q)
    p, q = f.numerator, f.denominator
    num = q**6 + (p**3) * (q**3) + p**6
    den = (p**2) * (q**4)
    ratio = num / den
    print(f"p={p}, q={q}: num={num}, den={den}, ratio={ratio:.15f}, diff={ratio - c_opt:.3e}")

# 2. Check our 1-line algebraic 20-cap in F_3^4:
# S_20 = { v in F_3^4 \ {0} : v0^2 + v1^2 + v2*v3 == 0 mod 3 }
def is_cap_set(pts):
    pt_set = set(pts)
    if len(pt_set) != len(pts):
        return False
    pts_list = list(pts)
    k = len(pts_list)
    for i in range(k):
        for j in range(i + 1, k):
            u, v = pts_list[i], pts_list[j]
            w = tuple((-u[d] - v[d]) % 3 for d in range(len(u)))
            if w in pt_set:
                return False
    return True

s20 = [
    v for v in itertools.product(range(3), repeat=4)
    if v != (0, 0, 0, 0) and (v[0]**2 + v[1]**2 + v[2]*v[3]) % 3 == 0
]
print(f"\nS_20 count = {len(s20)}, is_cap_set = {is_cap_set(s20)}, 20^(1/4) = {20**0.25:.6f}")

# 3. Construct Hill's 56-cap in PG(5, 3) -> 112-cap in AG(6, 3) = F_3^6!
# Recall: F_{3^6} viewed over F_{3^2} = F_9 has PG(2, 9) with 9^2 + 9 + 1 = 91 points,
# OR via quadratic/Hermitian forms, OR Calderbank-Fishburn / Hill 56-cap in PG(5,3)!
# Wait: How is Hill's 56-cap in PG(5, 3) defined algebraically?!
# Let's test quadratic/Galois/cyclotomic orbits in F_{3^6}^*!
# |F_{3^6}^*| = 728 = 2 * 364 = 2 * 4 * 7 * 13 = 8 * 91 = 16 * ... wait: 112 = 728 * 112 / 728:
# Wait: 56 projective points in PG(5, 3) (which has (3^6 - 1)/2 = 364 projective points)!
# Notice 56 = 8 * 7 or 56 = 4 * 14 or 2 * 28! And 364 = 4 * 91 = 4 * 7 * 13 = 28 * 13 = 52 * 7!
# Wait: Does a subgroup of order 56 or union of cosets of order 7 or 13 or 28 in F_{3^6}^* give 112?
# Wait: 728 = 13 * 56 !!
# HOLD EVERYTHING!! 728 / 13 = 56!! AND 728 / (something)? Wait: {x in F_{3^6}^* : x^56 in ...} or cosets of (F_{3^6}^*)^13 (size 56) -> union of 2 cosets {+-1} * H has size 112!!
# LET'S TEST ALL UNIONS OF 2 COSETS (OR +-1 COSETS) IN F_{3^6}^* RIGHT NOW!!

# Construct F_{3^6} = F_3[x] / (f(x)) using a primitive polynomial of degree 6 over F_3:
# Let's find an irreducible primitive polynomial of degree 6 over F_3: x^6 + x + 2?
def poly_mul(a, b, mod_poly):
    res = [0] * 11
    for i, ai in enumerate(a):
        for j, bj in enumerate(b):
            res[i + j] = (res[i + j] + ai * bj) % 3
    for d in range(10, 5, -1):
        if res[d] != 0:
            c = res[d]
            for k in range(7):
                res[d - 6 + k] = (res[d - 6 + k] - c * mod_poly[k]) % 3
    return tuple(res[:6])

for c1 in range(3):
    for c2 in range(3):
        for c0 in [1, 2]:
            mod_p = (c0, c1, c2, 0, 0, 0, 1)  # c0 + c1 x + c2 x^2 + x^6
            # check if x=(0,1,0,0,0,0) has order 728
            cur = (1, 0, 0, 0, 0, 0)
            gen = (0, 1, 0, 0, 0, 0)
            seen = {}
            ok = True
            for step in range(1, 729):
                cur = poly_mul(cur, gen, mod_p)
                if cur == (1, 0, 0, 0, 0, 0):
                    if step < 728:
                        ok = False
                    break
            if ok and cur == (1, 0, 0, 0, 0, 0):
                prim_poly = mod_p
                break
        if 'prim_poly' in locals():
            break
    if 'prim_poly' in locals():
        break

print(f"Primitive polynomial over F_3: {prim_poly}")
# Build table of powers g^k for k=0..727
pows = []
cur = (1, 0, 0, 0, 0, 0)
gen = (0, 1, 0, 0, 0, 0)
for k in range(728):
    pows.append(cur)
    cur = poly_mul(cur, gen, prim_poly)

# Note -1 = 2 = g^364!
assert pows[364] == (2, 0, 0, 0, 0, 0)

# Test subgroups of PG(5,3) (cyclic of order 364 = 4 * 7 * 13):
# Wait: Hill's 56-cap has PSL(3,4) / M_10 / L_2(7) symmetry! Notice 56 = 8 * 7:
# Let's check orbits of the subgroup H_14 of order 14 in F_{3^6}^* (since 728 = 52 * 14, so 52 cosets of size 14 -> 8 cosets = 112!),
# OR subgroup H_56 of order 56 (728 = 13 * 56 -> 2 cosets = 112!),
# OR subgroup H_28 of order 28 (728 = 26 * 28 -> 4 cosets = 112!)!

# Check 2 cosets of H_56 (note g^364 in H_56? 364 / 13 = 28, YES! Every coset of H_56 is ALREADY symmetric {+-v}!)
for r1 in range(13):
    for r2 in range(r1 + 1, 13):
        pts = [pows[k] for k in range(728) if k % 13 in (r1, r2)]
        if is_cap_set(pts):
            print(f"FOUND 112-CAP from two cosets of H_56: ({r1}, {r2})!!")

# Check 4 cosets of H_28 (note 364 % 26 == 0, so each coset of H_28 of index 26 has size 28 and is symmetric {+-v}!)
cosets_28 = [[pows[k] for k in range(728) if k % 26 == r] for r in range(26)]
valid_single = [r for r in range(26) if is_cap_set(cosets_28[r])]
print(f"Valid single cosets of H_28 (size 28): {len(valid_single)} / 26 -> {valid_single[:6]}")

# Find 4 compatible cosets of H_28 (exact clique / backtrack on 26 vertices - instant!)
# Wait: for C_a u C_b u C_c u C_d to be a cap set, we check triple sums across cosets!
# Because multiplication by H_28 is F_3-linear, u + v + w = 0 has a solution in C_a x C_b x C_c
# IFF for ONE representative u0 in C_a, -(u0 + C_b) intersects C_c !!
pt_to_coset = {pows[k]: k % 26 for k in range(728)}
bad_triples = set()
for a in range(26):
    u0 = cosets_28[a][0]
    for b in range(a, 26):
        for v in cosets_28[b]:
            w = tuple((-u0[d] - v[d]) % 3 for d in range(6))
            if w != (0, 0, 0, 0, 0, 0):
                c = pt_to_coset[w]
                # wait: exclude u0 == v? If a==b and v==u0, w = -2 u0 = u0, THAT'S ALLOWED (u=v=w)!
                if a == b and v == u0:
                    continue
                trip = tuple(sorted((a, b, c)))
                bad_triples.add(trip)

# Search for subset S of {0..25} of size 4 with no triple (with repetition) in bad_triples!
found_112 = None
for comb in itertools.combinations(range(26), 4):
    ok = True
    for a in comb:
        for b in comb:
            for c in comb:
                if tuple(sorted((a, b, c))) in bad_triples:
                    ok = False
                    break
            if not ok:
                break
        if not ok:
            break
    if ok:
        pts = [p for r in comb for p in cosets_28[r]]
        if is_cap_set(pts):
            found_112 = (comb, pts)
            print(f"FOUND 112-CAP from 4 cosets of H_28: {comb}!! Verified size={len(pts)}!!")
            break

if not found_112:
    # Try subgroup H_14 (52 cosets of size 14; pair +-cosets -> 26 symmetric pairs? Wait: 364 % 52 = 0, so each of the 52 cosets ALREADY contains -v!! Wait: 728/14 = 52, 364/52 = 7, YES! 52 symmetric cosets of size 14, need 8 of them = 112!)
    cosets_14 = [[pows[k] for k in range(728) if k % 52 == r] for r in range(52)]
    pt_to_c14 = {pows[k]: k % 52 for k in range(728)}
    bad14 = set()
    for a in range(52):
        u0 = cosets_14[a][0]
        for b in range(a, 52):
            for v in cosets_14[b]:
                if a == b and v == u0:
                    continue
                w = tuple((-u0[d] - v[d]) % 3 for d in range(6))
                if w != (0, 0, 0, 0, 0, 0):
                    c = pt_to_c14[w]
                    bad14.add(tuple(sorted((a, b, c))))
    valid14 = [a for a in range(52) if (a, a, a) not in bad14]
    print(f"H_14 valid single cosets: {len(valid14)} / 52")
    # Backtrack to find size 8 subset (starting with 0 if 0 in valid14)
    def search14(chosen, candidates):
        if len(chosen) == 8:
            return chosen
        if len(chosen) + len(candidates) < 8:
            return None
        for idx, c in enumerate(candidates):
            # check c with chosen
            ok = True
            if (c, c, c) in bad14:
                ok = False
            if ok:
                for a in chosen:
                    if tuple(sorted((a, c, c))) in bad14:
                        ok = False
                        break
            if ok:
                for i in range(len(chosen)):
                    for j in range(i, len(chosen)):
                        if tuple(sorted((chosen[i], chosen[j], c))) in bad14:
                            ok = False
                            break
                    if not ok:
                        break
            if ok:
                # filter remaining candidates
                nxt = []
                for d in candidates[idx + 1:]:
                    ok2 = True
                    for a in chosen + [c]:
                        if tuple(sorted((a, c, d))) in bad14:
                            ok2 = False
                            break
                    if ok2 and tuple(sorted((c, d, d))) not in bad14 and tuple(sorted((c, c, d))) not in bad14:
                        nxt.append(d)
                res = search14(chosen + [c], nxt)
                if res is not None:
                    return res
        return None
    if valid14:
        res8 = search14([valid14[0]], valid14[1:])
        if res8:
            pts = [p for r in res8 for p in cosets_14[r]]
            print(f"FOUND 112-CAP from 8 cosets of H_14: {res8}, verified={is_cap_set(pts)}, size={len(pts)}!!")
