#!/usr/bin/env python3
"""
Experiment 1: F2-Coset vs Formal Sigma-Pi-Sigma Rank & Direct-Product Multiplicativity.

Part 1A (n = 3, 256 Boolean functions):
  - Exact Boolean-coset Sigma-Pi-Sigma rank phi_bar(f) = min R such that f = sum_{r=1}^R 1_{A_r} (mod 2).
  - Exact AGL_3(F_2) orbit decomposition and orbit invariance verification.
  - Exact formal Sigma-Pi-Sigma rank phi_formal(P) (deg <= 3 and deg <= 4 checks) on canonical
    multilinear orbit representatives, WITHOUT reducing x_i^2 = x_i.
  - Explicit coset lift witness C(x) = P(x) + sum_i (x_i^2 + x_i) Q_i(x) and partial-derivative rank comparison.

Part 1B (n = 4, 65,536 Boolean functions):
  - Exact phi_bar(f) for ALL 65,536 Boolean functions on F_2^4 via full BFS from the 307 affine subspaces.
  - Exhaustive test of direct-product multiplicativity phi_bar(P * Q) vs phi_bar(P) * phi_bar(Q)
    across all 256 pairs of 2-variable functions (on disjoint variables (x1,x2) and (x3,x4)).
  - Exhaustive test of direct-sum additivity phi_bar(P + Q) vs phi_bar(P) + phi_bar(Q).
  - AGL_4(F_2) invariance checks on hardest n=4 targets.
"""

import itertools
import json
import os
import random
from collections import deque


# ---------------------------------------------------------------------------
# Helpers for affine subspace indicators on F_2^n
# ---------------------------------------------------------------------------

def subspace_indicators(n):
    """Return sorted list of all nonzero affine-subspace indicators on F_2^n as 2^n-bit ints."""
    # Represent each affine subspace by its set of points via distinct linear subspaces + cosets.
    # Use RREF basis for linear subspaces of each dimension k = 0..n.
    indicators = set()
    points = list(range(1 << n))

    # Enumerate all k-dimensional linear subspaces via basis tuples, deduplicate by point mask
    lin_masks = set()
    # Dim 0
    lin_masks.add(1)  # {0}
    frontier = [1]
    for _dim in range(1, n + 1):
        next_frontier = set()
        for mask in frontier:
            # Add any vector v not already in subspace
            for v in range(1, 1 << n):
                if not ((mask >> v) & 1):
                    new_mask = mask
                    # Subspace + (subspace ^ v)
                    for u in points:
                        if (mask >> u) & 1:
                            new_mask |= 1 << (u ^ v)
                    next_frontier.add(new_mask)
        lin_masks.update(next_frontier)
        frontier = list(next_frontier)

    # Generate all cosets of each linear subspace
    for lmask in lin_masks:
        pts_in_L = [u for u in points if (lmask >> u) & 1]
        for shift in points:
            cmask = 0
            for u in pts_in_L:
                cmask |= 1 << (u ^ shift)
            indicators.add(cmask)

    return sorted(indicators)


def eval_anf_to_tt(n, monomials):
    """Evaluate a multilinear ANF (set/list of bitmasks over 0..n-1) to a 2^n-bit truth table."""
    tt = 0
    for x in range(1 << n):
        val = 0
        for m in monomials:
            if (x & m) == m:
                val ^= 1
        if val:
            tt |= 1 << x
    return tt


def tt_to_anf(n, tt):
    """Mobius transform: return list of multilinear monomial bitmasks in ANF of tt."""
    a = [(tt >> x) & 1 for x in range(1 << n)]
    for i in range(n):
        step = 1 << i
        for x in range(1 << n):
            if x & step:
                a[x] ^= a[x ^ step]
    return [m for m, coeff in enumerate(a) if coeff]


def anf_to_str(n, monomials, var_prefix="x"):
    if not monomials:
        return "0"
    terms = []
    for m in sorted(monomials, key=lambda z: (z.bit_count(), z)):
        if m == 0:
            terms.append("1")
        else:
            vars_in = [f"{var_prefix}{i+1}" for i in range(n) if (m >> i) & 1]
            terms.append("*".join(vars_in))
    return " + ".join(terms)


# ---------------------------------------------------------------------------
# Part 1A: n = 3 exact coset rank, AGL_3 orbits, and formal Sigma-Pi-Sigma rank
# ---------------------------------------------------------------------------

def agl3_group():
    """Return list of all 1344 affine maps on F_2^3 as 8-element output-index tuples."""
    # Invertible 3x3 matrices over F_2: rows r0, r1, r2 in 1..7 linearly independent
    mats = []
    for r0 in range(1, 8):
        for r1 in range(1, 8):
            if r1 == r0:
                continue
            for r2 in range(1, 8):
                if r2 == 0 or r2 == r0 or r2 == r1 or r2 == (r0 ^ r1):
                    continue
                mats.append((r0, r1, r2))
    assert len(mats) == 168

    maps = []
    for r0, r1, r2 in mats:
        for b in range(8):
            perm = []
            for x in range(8):
                x0 = (x >> 0) & 1
                x1 = (x >> 1) & 1
                x2 = (x >> 2) & 1
                # Compute (A x ^ b)
                y0 = (bin(r0 & x).count("1") ^ ((b >> 0) & 1)) & 1
                y1 = (bin(r1 & x).count("1") ^ ((b >> 1) & 1)) & 1
                y2 = (bin(r2 & x).count("1") ^ ((b >> 2) & 1)) & 1
                perm.append(y0 | (y1 << 1) | (y2 << 2))
            maps.append(tuple(perm))
    return maps


def apply_perm_tt(n, tt, perm):
    out = 0
    for x in range(1 << n):
        if (tt >> perm[x]) & 1:
            out |= 1 << x
    return out


def formal_monomials(n, max_deg):
    """List exponent tuples (e_0, ..., e_{n-1}) of total degree <= max_deg."""
    mons = []
    for e in itertools.product(range(max_deg + 1), repeat=n):
        if sum(e) <= max_deg:
            mons.append(e)
    mons.sort(key=lambda e: (sum(e), e))
    return mons


def formal_poly_mul(p1_mask, p2_mask, mons, mon_idx):
    """Multiply two formal F_2 polynomials represented as bitmasks over mons."""
    res = 0
    a = p1_mask
    while a:
        lsb_a = a & -a
        ia = lsb_a.bit_length() - 1
        a ^= lsb_a
        ea = mons[ia]
        b = p2_mask
        while b:
            lsb_b = b & -b
            ib = lsb_b.bit_length() - 1
            b ^= lsb_b
            eb = mons[ib]
            ec = (ea[0] + eb[0], ea[1] + eb[1], ea[2] + eb[2])
            ic = mon_idx.get(ec)
            if ic is not None:
                res ^= 1 << ic
    return res


def formal_poly_str(mask, mons):
    if mask == 0:
        return "0"
    terms = []
    for idx, e in enumerate(mons):
        if (mask >> idx) & 1:
            if sum(e) == 0:
                terms.append("1")
            else:
                parts = []
                for v, p in enumerate(e):
                    if p == 1:
                        parts.append(f"x{v+1}")
                    elif p > 1:
                        parts.append(f"x{v+1}^{p}")
                terms.append("*".join(parts))
    return " + ".join(terms)


def formal_partial_deriv_dim(mask, mons, mon_idx):
    """Compute F_2 dimension of span of all formal partial derivatives d^alpha C / prod (alpha_i!).
    Note over F_2, characteristic is 2, so Hasse derivatives (or ordinary derivatives) are used.
    Here we compute BOTH ordinary formal partial derivatives and Hasse derivatives!"""
    # Ordinary partial derivative d/dx_v: coeff * e_v mod 2
    def deriv_ord(m, v):
        out = 0
        for idx, e in enumerate(mons):
            if (m >> idx) & 1 and (e[v] % 2 == 1):
                enew = list(e)
                enew[v] -= 1
                out ^= 1 << mon_idx[tuple(enew)]
        return out

    # Hasse derivative D_v^{(k)}: C(e_v, k) mod 2
    def hasse(m, v, k):
        out = 0
        for idx, e in enumerate(mons):
            if (m >> idx) & 1 and e[v] >= k:
                # Lucas' theorem: C(n, k) mod 2 == 1 iff (n & k) == k
                if (e[v] & k) == k:
                    enew = list(e)
                    enew[v] -= k
                    out ^= 1 << mon_idx[tuple(enew)]
        return out

    # Ordinary derivative span closure
    ord_span = []
    def add_basis(basis, vec):
        v = vec
        for b in basis:
            hb = b.bit_length()
            if (v >> (hb - 1)) & 1:
                v ^= b
        if v:
            basis.append(v)
            basis.sort(reverse=True)
            return True
        return False

    q = deque([mask])
    add_basis(ord_span, mask)
    seen = {mask}
    while q:
        cur = q.popleft()
        for v in range(3):
            d = deriv_ord(cur, v)
            if d not in seen:
                seen.add(d)
                q.append(d)
                add_basis(ord_span, d)

    # Hasse derivative span (all shift tuples k=(k0,k1,k2))
    hasse_span = []
    max_e = max(sum(e) for e in mons)
    for k0 in range(max_e + 1):
        for k1 in range(max_e + 1 - k0):
            for k2 in range(max_e + 1 - k0 - k1):
                cur = mask
                if k0: cur = hasse(cur, 0, k0)
                if k1: cur = hasse(cur, 1, k1)
                if k2: cur = hasse(cur, 2, k2)
                if cur:
                    add_basis(hasse_span, cur)

    return len(ord_span), len(hasse_span)


def reduce_formal_mod_boolean(mask, mons, mon_idx_3, tt_basis_check=True):
    """Reduce formal F_2[x1,x2,x3] polynomial modulo (x_i^2 + x_i) -> 8-bit truth table."""
    anf_mons = set()
    for idx, e in enumerate(mons):
        if (mask >> idx) & 1:
            m = ((1 if e[0] > 0 else 0) << 0) | ((1 if e[1] > 0 else 0) << 1) | ((1 if e[2] > 0 else 0) << 2)
            if m in anf_mons:
                anf_mons.remove(m)
            else:
                anf_mons.add(m)
    return eval_anf_to_tt(3, anf_mons), sorted(anf_mons)


def run_part_1a():
    print("=" * 72)
    print("PART 1A: Exact Formal vs Boolean-Coset Sigma-Pi-Sigma Rank on n = 3")
    print("=" * 72)

    S1_list = subspace_indicators(3)
    assert len(S1_list) == 51, f"Expected 51 affine subspaces in F_2^3, got {len(S1_list)}"
    print(f"Verified {len(S1_list)} nonzero affine-subspace indicators in F_2^3.")

    # Exact BFS for phi_bar on all 256 Boolean functions
    phi_bar = {0: 0}
    witness_bar = {0: []}
    q = deque([0])
    while q:
        u = q.popleft()
        d = phi_bar[u]
        for s in S1_list:
            v = u ^ s
            if v not in phi_bar:
                phi_bar[v] = d + 1
                witness_bar[v] = witness_bar[u] + [s]
                q.append(v)
    assert len(phi_bar) == 256
    # Verify every witness
    for tt, ws in witness_bar.items():
        acc = 0
        for s in ws:
            acc ^= s
        assert acc == tt
    bar_hist = {}
    for v in phi_bar.values():
        bar_hist[v] = bar_hist.get(v, 0) + 1
    print("Exact phi_bar distribution over all 256 functions:", sorted(bar_hist.items()))

    # AGL_3 orbits
    maps = agl3_group()
    visited = set()
    orbits = []
    for tt in range(256):
        if tt in visited:
            continue
        orb = set()
        for perm in maps:
            orb.add(apply_perm_tt(3, tt, perm))
        visited.update(orb)
        vals = {phi_bar[f] for f in orb}
        assert len(vals) == 1, f"phi_bar not invariant on orbit! {vals}"
        # Pick canonical representative: smallest ANF degree, then fewest monomials, then smallest tt
        def rep_key(f):
            anf = tt_to_anf(3, f)
            maxd = max((m.bit_count() for m in anf), default=0)
            return (maxd, len(anf), f)
        rep = min(orb, key=rep_key)
        orbits.append((rep, len(orb), next(iter(vals))))

    orbits.sort(key=lambda o: (o[2], o[0]))
    print(f"Found {len(orbits)} AGL_3(F_2) orbits; phi_bar is 100% invariant on every orbit.")

    # Formal Sigma-Pi-Sigma products up to degree 3 (and also degree 4!)
    def build_formal_products(max_deg):
        mons = formal_monomials(3, max_deg)
        mon_idx = {e: i for i, e in enumerate(mons)}
        # Nonzero affine forms: c + a1 x1 + a2 x2 + a3 x3, excluding 0 and 1
        # Wait: include 1 as degree-0 product
        aff_forms = []
        for mask in range(1, 16):
            p = 0
            if mask & 1: p ^= 1 << mon_idx[(0, 0, 0)]
            if mask & 2: p ^= 1 << mon_idx[(1, 0, 0)]
            if mask & 4: p ^= 1 << mon_idx[(0, 1, 0)]
            if mask & 8: p ^= 1 << mon_idx[(0, 0, 1)]
            if mask != 1:
                aff_forms.append(p)
        # All multisets of 0..max_deg affine forms
        prods = {1 << mon_idx[(0, 0, 0)]}  # empty product = 1
        # BFS by product degree
        layer = [1 << mon_idx[(0, 0, 0)]]
        for _d in range(1, max_deg + 1):
            next_layer = set()
            for poly in layer:
                for af in aff_forms:
                    prod = formal_poly_mul(poly, af, mons, mon_idx)
                    if prod not in prods:
                        prods.add(prod)
                        next_layer.add(prod)
            layer = list(next_layer)
        return mons, mon_idx, sorted(prods)

    mons3, mon_idx3, P1_deg3 = build_formal_products(3)
    print(f"Formal products of deg <= 3 (over {len(mons3)} monomials): {len(P1_deg3)} distinct products.")

    # Build S2_deg3 for exact formal rank up to 4
    S2_deg3 = {}  # formal_mask -> (p_a, p_b)
    for p in P1_deg3:
        S2_deg3[p] = (p,)
    for i, a in enumerate(P1_deg3):
        for b in P1_deg3[i+1:]:
            s = a ^ b
            if s not in S2_deg3:
                S2_deg3[s] = (a, b)
    S2_deg3[0] = ()
    print(f"S2_deg3 size (formal rank <= 2): {len(S2_deg3)}")

    # Also build P1_deg4 (deg <= 4 products) to test whether lifting formal degree to 4 ever reduces formal rank!
    mons4, mon_idx4, P1_deg4 = build_formal_products(4)
    print(f"Formal products of deg <= 4 (over {len(mons4)} monomials): {len(P1_deg4)} distinct products.")
    S2_deg4 = {0: (), **{p: (p,) for p in P1_deg4}}
    for i, a in enumerate(P1_deg4):
        for b in P1_deg4[i+1:]:
            s = a ^ b
            if s not in S2_deg4:
                S2_deg4[s] = (a, b)
    print(f"S2_deg4 size (formal rank <= 2): {len(S2_deg4)}")

    def find_formal_rank(target_mask, P1, S2):
        if target_mask == 0:
            return 0, []
        if target_mask in P1:
            return 1, [target_mask]
        if target_mask in S2:
            return 2, list(S2[target_mask])
        for a in P1:
            rem = target_mask ^ a
            if rem in S2:
                return 3, [a] + list(S2[rem])
        for s2, pair in S2.items():
            rem = target_mask ^ s2
            if rem in S2:
                return 4, list(pair) + list(S2[rem])
        return None, None

    # Helper to find the BEST coset representative C = P + sum (x_i^2+x_i) Q_i achieving phi_bar
    # Remember witness_bar[tt] gives affine subspaces A_1..A_R summing to tt mod 2.
    # Each affine subspace A in F_2^3 is a formal product of (3 - dim A) affine forms!
    # Wait: let's convert each 8-bit affine subspace indicator s into its canonical formal product of affine forms!
    subspace_to_formal_deg4 = {}
    for p in P1_deg4:
        tt, _ = reduce_formal_mod_boolean(p, mons4, mon_idx4)
        # Keep smallest-degree formal product representing each subspace
        if tt not in subspace_to_formal_deg4:
            subspace_to_formal_deg4[tt] = p
    for s in S1_list:
        assert s in subspace_to_formal_deg4, f"Missing subspace formal product for {bin(s)}"

    orbit_results = []
    print("\nOrbit summary (n = 3):")
    print(f"{'Rep ANF':<28} {'|Orb|':>5} {'phi_bar':>7} {'phi_f(<=3)':>10} {'phi_f(<=4)':>10} {'Drop?':>6}")
    print("-" * 72)

    for rep_tt, orb_sz, pbar in orbits:
        anf = tt_to_anf(3, rep_tt)
        anf_str = anf_to_str(3, anf)
        # Encode multilinear rep_tt as formal mask in mons3 and mons4
        fmask3 = 0
        fmask4 = 0
        for m in anf:
            e = ((m >> 0) & 1, (m >> 1) & 1, (m >> 2) & 1)
            fmask3 |= 1 << mon_idx3[e]
            fmask4 |= 1 << mon_idx4[e]

        rf3, _ = find_formal_rank(fmask3, set(P1_deg3), S2_deg3)
        rf4, _ = find_formal_rank(fmask4, set(P1_deg4), S2_deg4)
        drop = (rf4 is not None and pbar < rf4) or (rf4 is None and pbar <= 4)

        print(f"{anf_str:<28} {orb_sz:>5} {pbar:>7} {str(rf3):>10} {str(rf4):>10} {'YES' if drop else 'no':>6}")

        # Construct the coset representative C(x) from witness_bar[rep_tt]
        coset_C4 = 0
        for s in witness_bar[rep_tt]:
            coset_C4 ^= subspace_to_formal_deg4[s]
        # Verify C(x) reduces mod (x_i^2 + x_i) to rep_tt!
        check_tt, _ = reduce_formal_mod_boolean(coset_C4, mons4, mon_idx4)
        assert check_tt == rep_tt

        ord_P, hasse_P = formal_partial_deriv_dim(fmask4, mons4, mon_idx4)
        ord_C, hasse_C = formal_partial_deriv_dim(coset_C4, mons4, mon_idx4)

        orbit_results.append({
            "rep_tt": rep_tt,
            "rep_anf": anf_str,
            "orbit_size": orb_sz,
            "phi_bar": pbar,
            "phi_formal_deg3": rf3,
            "phi_formal_deg4": rf4,
            "strict_drop": drop,
            "coset_witness_C": formal_poly_str(coset_C4, mons4),
            "coset_diff_C_minus_P": formal_poly_str(coset_C4 ^ fmask4, mons4),
            "deriv_dim_P_ord": ord_P,
            "deriv_dim_P_hasse": hasse_P,
            "deriv_dim_C_ord": ord_C,
            "deriv_dim_C_hasse": hasse_C,
        })

    # Print detailed witnesses for strict drops!
    print("\nDetailed coset-rank drop witnesses:")
    for item in orbit_results:
        if item["strict_drop"]:
            print(f"  P(x) = {item['rep_anf']} | phi_bar={item['phi_bar']}, phi_formal={item['phi_formal_deg4']}")
            print(f"    C(x)        = {item['coset_witness_C']}")
            print(f"    C(x) - P(x) = {item['coset_diff_C_minus_P']}")
            print(f"    Partial deriv dim (ord / Hasse): P={item['deriv_dim_P_ord']}/{item['deriv_dim_P_hasse']} -> C={item['deriv_dim_C_ord']}/{item['deriv_dim_C_hasse']}")

    return {
        "num_subspaces_n3": len(S1_list),
        "phi_bar_histogram": bar_hist,
        "num_orbits": len(orbits),
        "orbits": orbit_results,
    }


# ---------------------------------------------------------------------------
# Part 1B: n = 4 exact phi_bar, Direct-Product Multiplicativity & Direct-Sum Additivity
# ---------------------------------------------------------------------------

def run_part_1b():
    print("\n" + "=" * 72)
    print("PART 1B: Exact Multiplicativity & Additivity on n = 4 (65,536 functions)")
    print("=" * 72)

    S1_4 = subspace_indicators(4)
    assert len(S1_4) == 307, f"Expected 307 affine subspaces in F_2^4, got {len(S1_4)}"
    print(f"Verified {len(S1_4)} nonzero affine-subspace indicators in F_2^4.")

    # Full exact BFS across all 65,536 Boolean functions on F_2^4
    phi_bar_4 = [-1] * 65536
    phi_bar_4[0] = 0
    parent_sub = [-1] * 65536
    frontier = [0]
    level = 0
    hist = {0: 1}
    while frontier:
        next_f = []
        level += 1
        for u in frontier:
            for s in S1_4:
                v = u ^ s
                if phi_bar_4[v] == -1:
                    phi_bar_4[v] = level
                    parent_sub[v] = s
                    next_f.append(v)
        if next_f:
            hist[level] = len(next_f)
        frontier = next_f

    assert min(phi_bar_4) == 0
    print("Exact phi_bar distribution over ALL 65,536 functions on F_2^4:", sorted(hist.items()))

    def reconstruct_4(tt):
        subs = []
        cur = tt
        while cur != 0:
            s = parent_sub[cur]
            subs.append(s)
            cur ^= s
        return subs

    # Compute exact phi_bar for all 16 functions on n = 2
    S1_2 = subspace_indicators(2)
    assert len(S1_2) == 11  # 1 + 6 + 4 = 11
    phi_bar_2 = [-1] * 16
    phi_bar_2[0] = 0
    q2 = deque([0])
    while q2:
        u = q2.popleft()
        for s in S1_2:
            v = u ^ s
            if phi_bar_2[v] == -1:
                phi_bar_2[v] = phi_bar_2[u] + 1
                q2.append(v)
    hist2 = {}
    for v in phi_bar_2:
        hist2[v] = hist2.get(v, 0) + 1
    print("Exact phi_bar distribution on n = 2 (16 functions):", sorted(hist2.items()))

    # Embed P(x1,x2) * Q(x3,x4) and P(x1,x2) ^ Q(x3,x4) into F_2^4
    def embed_product(p_tt, q_tt):
        res = 0
        for x in range(16):
            x_lo = x & 3        # (x1, x2)
            x_hi = (x >> 2) & 3 # (x3, x4)
            if ((p_tt >> x_lo) & 1) and ((q_tt >> x_hi) & 1):
                res |= 1 << x
        return res

    def embed_xor(p_tt, q_tt):
        res = 0
        for x in range(16):
            x_lo = x & 3
            x_hi = (x >> 2) & 3
            val = ((p_tt >> x_lo) & 1) ^ ((q_tt >> x_hi) & 1)
            if val:
                res |= 1 << x
        return res

    # Test ALL 256 direct products P(x1,x2) * Q(x3,x4)
    prod_violations = []
    prod_table = []
    for p in range(16):
        for q in range(16):
            pq = embed_product(p, q)
            rp = phi_bar_2[p]
            rq = phi_bar_2[q]
            rpq = phi_bar_4[pq]
            assert rpq <= rp * rq, f"Sub-multiplicativity violated?! {rpq} > {rp}*{rq}"
            prod_table.append((p, q, rp, rq, rpq))
            if rpq < rp * rq:
                subs = reconstruct_4(pq)
                # Verify witness
                acc = 0
                for s in subs:
                    acc ^= s
                assert acc == pq
                prod_violations.append({
                    "P_anf": anf_to_str(2, tt_to_anf(2, p), "x"),
                    "Q_anf": anf_to_str(2, tt_to_anf(2, q), "y"),
                    "phi_P": rp,
                    "phi_Q": rq,
                    "product_expected": rp * rq,
                    "phi_PQ": rpq,
                    "witness_subspaces_anf": [anf_to_str(4, tt_to_anf(4, s)) for s in subs],
                })

    print(f"\nDirect-product multiplicativity test (all 256 pairs of n=2 functions):")
    print(f"  Strict drops phi_bar(P*Q) < phi_bar(P)*phi_bar(Q): {len(prod_violations)} / 256 pairs!")
    for v in prod_violations[:8]:
        print(f"    ({v['P_anf']}) * ({v['Q_anf']}): {v['phi_P']} * {v['phi_Q']} = {v['product_expected']} -> dropped to {v['phi_PQ']}!")
        print(f"      Witness subspaces: {v['witness_subspaces_anf']}")

    # Test ALL 256 direct sums P(x1,x2) ^ Q(x3,x4)
    sum_drops = []
    for p in range(16):
        for q in range(16):
            pxq = embed_xor(p, q)
            rp = phi_bar_2[p]
            rq = phi_bar_2[q]
            rpxq = phi_bar_4[pxq]
            assert rpxq <= rp + rq
            if rpxq < rp + rq:
                sum_drops.append({
                    "P_anf": anf_to_str(2, tt_to_anf(2, p), "x"),
                    "Q_anf": anf_to_str(2, tt_to_anf(2, q), "y"),
                    "phi_P": rp,
                    "phi_Q": rq,
                    "sum_expected": rp + rq,
                    "phi_P_xor_Q": rpxq,
                    "const_free": ((p & 1) == 0 and (q & 1) == 0),
                })

    const_free_drops = [d for d in sum_drops if d["const_free"]]
    print(f"\nDirect-sum additivity test (all 256 pairs of n=2 functions):")
    print(f"  Strict drops phi_bar(P+Q) < phi_bar(P)+phi_bar(Q): {len(sum_drops)} / 256 (constant-free P(0)=Q(0)=0: {len(const_free_drops)})")
    for v in const_free_drops[:6]:
        print(f"    ({v['P_anf']}) + ({v['Q_anf']}): {v['phi_P']} + {v['phi_Q']} = {v['sum_expected']} -> dropped to {v['phi_P_xor_Q']}!")

    # Key n=4 benchmark functions
    benchmarks = {
        "Bent_4 (x1*x2 + x3*x4)": [0b0011, 0b1100],
        "AND_4 (x1*x2*x3*x4)": [0b1111],
        "OR_4 (1 + (1+x1)(1+x2)(1+x3)(1+x4))": tt_to_anf(4, (1 << 16) - 2),
        "MAJ_3(x1,x2,x3)*x4": [0b1011, 0b1101, 0b1110],
        "SYM_2^4 (sum_{i<j} x_i x_j)": [0b0011, 0b0101, 0b1001, 0b0110, 0b1010, 0b1100],
        "Full_4_deg4_hardest_sample": None,
    }
    bench_out = {}
    print("\nKey n=4 benchmarks:")
    for name, mons in benchmarks.items():
        if mons is None:
            # Find a function with maximum phi_bar_4
            max_r = max(phi_bar_4)
            tt = phi_bar_4.index(max_r)
            anf = tt_to_anf(4, tt)
            name = f"Max_phi_bar ({max_r}) example"
        else:
            tt = eval_anf_to_tt(4, mons)
            anf = mons
        rk = phi_bar_4[tt]
        subs = reconstruct_4(tt)
        bench_out[name] = {
            "tt": tt,
            "anf": anf_to_str(4, anf),
            "phi_bar": rk,
            "witness_subspaces_anf": [anf_to_str(4, tt_to_anf(4, s)) for s in subs],
        }
        print(f"  {name}: phi_bar = {rk} | ANF = {bench_out[name]['anf']}")

    # AGL_4(F_2) invariance sanity check on 20 random invertible affine transformations
    rng = random.Random(2026)
    def random_agl4():
        while True:
            rows = [rng.randrange(1, 16) for _ in range(4)]
            # Check linear independence over F_2
            basis = []
            ok = True
            for r in rows:
                v = r
                for b in basis:
                    if (v >> (b.bit_length() - 1)) & 1:
                        v ^= b
                if v == 0:
                    ok = False
                    break
                basis.append(v)
                basis.sort(reverse=True)
            if ok:
                bvec = rng.randrange(16)
                perm = []
                for x in range(16):
                    y = 0
                    for bit_i, r in enumerate(rows):
                        val = (bin(r & x).count("1") ^ ((bvec >> bit_i) & 1)) & 1
                        y |= val << bit_i
                    perm.append(y)
                return tuple(perm)

    target_tts = [v["tt"] for v in bench_out.values()]
    for _ in range(20):
        perm = random_agl4()
        for tt in target_tts:
            assert phi_bar_4[apply_perm_tt(4, tt, perm)] == phi_bar_4[tt]
    print("Verified AGL_4(F_2) invariance of phi_bar across 20 random invertible affine maps on all benchmarks.")

    return {
        "num_subspaces_n4": len(S1_4),
        "phi_bar_4_histogram": hist,
        "multiplicativity_strict_drops_count": len(prod_violations),
        "multiplicativity_strict_drops": prod_violations,
        "additivity_strict_drops_count": len(sum_drops),
        "additivity_const_free_drops_count": len(const_free_drops),
        "additivity_const_free_drops": const_free_drops,
        "benchmarks": bench_out,
    }


def main():
    os.makedirs("results", exist_ok=True)
    res_1a = run_part_1a()
    res_1b = run_part_1b()
    summary = {"part_1a": res_1a, "part_1b": res_1b}
    out_path = os.path.join("results", "exp1_summary.json")
    with open(out_path, "w") as f:
        json.dump(summary, f, indent=2)
    print(f"\nSaved Experiment 1 full results to {out_path}")


if __name__ == "__main__":
    main()
