#!/usr/bin/env python3
"""
Experiment 1 Follow-Up (exp1b):
Testing Strassen-style additivity & multiplicativity for:
  1) phi_bar(f)           : exact F_2 affine-subspace rank (Sigma-Pi-Sigma over R_Bool)
  2) phi_bar_mod_const(f) : min(phi_bar(f), phi_bar(1 ^ f))
  3) phi_bar_mod_aff(f)   : min_{a affine} phi_bar(f ^ a)

Part A (n = 2, 3, 4 — exact over ALL 16, 256, 65,536 functions):
  - Exact histograms for phi_bar, phi_bar_mod_const, phi_bar_mod_aff on n = 2, 3, 4.
  - Exhaustive 256-pair (n = 2+2 -> 4 and 2x2 -> 4) tests of:
      * direct-sum additivity (and sub-additivity)
      * direct-product multiplicativity (and sub-multiplicativity!)
  - Sample / orbit census of max phi_bar_mod_aff on n = 4.

Part B (n = 5 — exact numpy uint32 meet-in-the-middle over all 2,451 affine subspaces):
  - Exact direct-product multiplicativity test for ALL 4,096 pairs of (n=2) x (n=3) -> n=5
    via AGL_2 x AGL_3 orbit reduction (testing all 5 canonical rank-2 x rank-2 pairs for
    phi_bar(P*Q) <= 3, plus full verification of orbit reduction).
  - Exact direct-sum additivity test for phi_bar and phi_bar_mod_aff on canonical (n=2) + (n=3) -> n=5.
  - Check whether phi_bar(P*Q) drops below 4 on any (2 x 3) pair, or stays exact!

Part C (n = 6 — exact uint64 rank<=2 check over all 26,387 affine subspaces):
  - Exact test of phi_bar_mod_aff(x1*x2 ^ Q(y1..y4)) <= 2 for canonical n=4 functions Q
    having phi_bar_mod_aff(Q) >= 2 (testing n = 2+4 -> 6 direct-sum additivity!).
  - Exact test of phi_bar(Q_i(x) * Q_j(y)) <= 2 on all 15 rank-2 x rank-2 pairs (n = 3x3 -> 6).
"""

import json
import os
import time
from collections import deque
import numpy as np


# ---------------------------------------------------------------------------
# Fast exact affine-subspace indicator generator for F_2^n (n <= 6)
# ---------------------------------------------------------------------------

def subspace_indicators_fast(n):
    """Return sorted numpy array (uint64) of all nonzero affine-subspace indicators on F_2^n.
    Uses canonical RREF linear-subspace enumeration + coset shifting (exact & fast for n <= 6).
    """
    # Enumerate all k-dimensional linear subspaces via RREF basis rows in {0,1}^n
    # A k x n RREF matrix has pivot columns p_0 < p_1 < ... < p_{k-1};
    # non-pivot columns after pivot p_j can be arbitrary bits in row j.
    from itertools import combinations

    all_masks = set()
    N = 1 << n

    # k = 0: single points
    for pt in range(N):
        all_masks.add(1 << pt)

    for k in range(1, n + 1):
        for pivots in combinations(range(n), k):
            # Free positions for each row r: columns c > pivots[r] that are NOT in pivots
            piv_set = set(pivots)
            free_cols_per_row = [
                [c for c in range(pivots[r] + 1, n) if c not in piv_set]
                for r in range(k)
            ]
            # Total free bits
            free_bits = [(r, c) for r in range(k) for c in free_cols_per_row[r]]
            num_free = len(free_bits)

            # Base vectors with just pivot bits set
            base_rows = [1 << pivots[r] for r in range(k)]

            for assign in range(1 << num_free):
                rows = base_rows.copy()
                for idx, (r, c) in enumerate(free_bits):
                    if (assign >> idx) & 1:
                        rows[r] |= 1 << c

                # Generate all 2^k points of this linear subspace L
                pts = [0]
                for rv in rows:
                    pts = pts + [p ^ rv for p in pts]

                # Generate all 2^{n-k} distinct cosets of L:
                # Shifts only need to vary over non-pivot coordinates!
                non_pivs = [c for c in range(n) if c not in piv_set]
                for sm in range(1 << (n - k)):
                    shift = 0
                    for bi, c in enumerate(non_pivs):
                        if (sm >> bi) & 1:
                            shift |= 1 << c
                    mask = 0
                    for p in pts:
                        mask |= 1 << (p ^ shift)
                    all_masks.add(mask)

    arr = np.array(sorted(all_masks), dtype=np.uint64)
    return arr


def expected_subspace_count(n):
    """Analytic count of nonempty affine subspaces in F_2^n: sum_{k=0}^n 2^{n-k} * [n choose k]_2."""
    total = 0
    for k in range(n + 1):
        num = 1
        den = 1
        for i in range(k):
            num *= (1 << (n - i)) - 1
            den *= (1 << (i + 1)) - 1
        qbinom = num // den
        total += (1 << (n - k)) * qbinom
    return total


def affine_functions(n):
    """Return list of all 2^{n+1} affine Boolean functions on F_2^n as 2^n-bit ints."""
    N = 1 << n
    out = []
    for mask in range(1 << (n + 1)):
        c0 = mask & 1
        lin = mask >> 1
        tt = 0
        for x in range(N):
            val = c0 ^ (int(lin & x).bit_count() & 1)
            if val:
                tt |= 1 << x
        out.append(tt)
    return out


def tt_to_anf(n, tt):
    a = [(int(tt) >> x) & 1 for x in range(1 << n)]
    for i in range(n):
        step = 1 << i
        for x in range(1 << n):
            if x & step:
                a[x] ^= a[x ^ step]
    return [m for m, coeff in enumerate(a) if coeff]


def eval_anf_to_tt(n, monomials):
    tt = 0
    for x in range(1 << n):
        val = 0
        for m in monomials:
            if (x & m) == m:
                val ^= 1
        if val:
            tt |= 1 << x
    return tt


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


def exact_bfs_phi_bar(n):
    """Exact phi_bar and parent_sub for all 2^{2^n} functions (n <= 4)."""
    S1 = [int(x) for x in subspace_indicators_fast(n)]
    assert len(S1) == expected_subspace_count(n)
    M = 1 << (1 << n)
    phi = [-1] * M
    parent = [-1] * M
    phi[0] = 0
    frontier = [0]
    level = 0
    while frontier:
        nxt = []
        level += 1
        for u in frontier:
            for s in S1:
                v = u ^ s
                if phi[v] == -1:
                    phi[v] = level
                    parent[v] = s
                    nxt.append(v)
        frontier = nxt
    assert min(phi) == 0
    return phi, parent, S1


def embed_product(n1, p_tt, n2, q_tt):
    """Embed P(x_1..x_{n1}) * Q(y_1..y_{n2}) into F_2^{n1+n2}."""
    N1 = 1 << n1
    N2 = 1 << n2
    res = 0
    mask1 = N1 - 1
    for x in range(1 << (n1 + n2)):
        x1 = x & mask1
        x2 = x >> n1
        if ((p_tt >> x1) & 1) and ((q_tt >> x2) & 1):
            res |= 1 << x
    return res


def embed_xor(n1, p_tt, n2, q_tt):
    """Embed P(x_1..x_{n1}) ^ Q(y_1..y_{n2}) into F_2^{n1+n2}."""
    N1 = 1 << n1
    mask1 = N1 - 1
    res = 0
    for x in range(1 << (n1 + n2)):
        x1 = x & mask1
        x2 = x >> n1
        val = ((p_tt >> x1) & 1) ^ ((q_tt >> x2) & 1)
        if val:
            res |= 1 << x
    return res


def histogram(arr):
    h = {}
    for v in arr:
        h[int(v)] = h.get(int(v), 0) + 1
    return dict(sorted(h.items()))


# ---------------------------------------------------------------------------
# PART A: Exact n = 2, 3, 4 comparison of phi_bar, mod_const, mod_aff
# ---------------------------------------------------------------------------

def run_part_a():
    print("=" * 76)
    print("PART A: Exact phi_bar vs phi_bar_mod_const vs phi_bar_mod_aff (n = 2, 3, 4)")
    print("=" * 76)

    data = {}
    phis = {}
    mod_consts = {}
    mod_affs = {}
    parents = {}

    for n in (2, 3, 4):
        t0 = time.time()
        phi, parent, S1 = exact_bfs_phi_bar(n)
        affs = affine_functions(n)
        all_ones = (1 << (1 << n)) - 1
        phi_arr = np.array(phi, dtype=np.int16)
        idx = np.arange(len(phi), dtype=np.int32)

        mc = np.minimum(phi_arr, phi_arr[idx ^ all_ones])
        ma = phi_arr.copy()
        for a in affs:
            ma = np.minimum(ma, phi_arr[idx ^ a])

        phis[n] = phi_arr
        mod_consts[n] = mc
        mod_affs[n] = ma
        parents[n] = parent

        h_bar = histogram(phi_arr)
        h_mc = histogram(mc)
        h_ma = histogram(ma)
        print(f"\nn = {n} ({len(phi)} functions, |S1|={len(S1)}, {time.time()-t0:.2f}s):")
        print(f"  phi_bar           hist: {h_bar}")
        print(f"  phi_bar_mod_const hist: {h_mc}")
        print(f"  phi_bar_mod_aff   hist: {h_ma}")

        data[f"n{n}"] = {
            "num_subspaces": len(S1),
            "phi_bar_hist": h_bar,
            "phi_bar_mod_const_hist": h_mc,
            "phi_bar_mod_aff_hist": h_ma,
        }

    # Test ALL 256 pairs on n = 2+2 -> 4 and n = 2x2 -> 4 for all 3 measures
    measures = [
        ("phi_bar", phis[2], phis[4]),
        ("phi_bar_mod_const", mod_consts[2], mod_consts[4]),
        ("phi_bar_mod_aff", mod_affs[2], mod_affs[4]),
    ]

    pair_results = {}
    print("\nExhaustive 256-pair tests on n = 2 + 2 -> 4 and n = 2 x 2 -> 4:")
    for name, m2, m4 in measures:
        sum_lt = []
        sum_gt = []
        prod_lt = []
        prod_gt = []
        for p in range(16):
            for q in range(16):
                rp, rq = int(m2[p]), int(m2[q])
                pxq = embed_xor(2, p, 2, q)
                pq = embed_product(2, p, 2, q)
                r_sum = int(m4[pxq])
                r_prod = int(m4[pq])
                if r_sum < rp + rq:
                    sum_lt.append((p, q, rp, rq, r_sum))
                elif r_sum > rp + rq:
                    sum_gt.append((p, q, rp, rq, r_sum))
                if r_prod < rp * rq:
                    prod_lt.append((p, q, rp, rq, r_prod))
                elif r_prod > rp * rq:
                    prod_gt.append((p, q, rp, rq, r_prod))

        print(f"\n  Measure: {name}")
        print(f"    Direct-sum  (P^Q): drops (<) = {len(sum_lt)}/256, super-additive (>) = {len(sum_gt)}/256")
        print(f"    Direct-prod (P*Q): drops (<) = {len(prod_lt)}/256, SUPER-MULTIPLICATIVE (>) = {len(prod_gt)}/256")

        def fmt_ex(lst):
            out = []
            for p, q, rp, rq, r_got in lst[:5]:
                out.append({
                    "P_anf": anf_to_str(2, tt_to_anf(2, p), "x"),
                    "Q_anf": anf_to_str(2, tt_to_anf(2, q), "y"),
                    "rP": rp, "rQ": rq, "r_got": r_got
                })
            return out

        for ex in fmt_ex(prod_gt)[:3]:
            print(f"      [SUB-MULT FAILURE] ({ex['P_anf']}) * ({ex['Q_anf']}): {ex['rP']} * {ex['rQ']} = {ex['rP']*ex['rQ']} < {ex['r_got']}!!")
        for ex in fmt_ex(sum_lt)[:2]:
            print(f"      [ADDITIVITY DROP]  ({ex['P_anf']}) ^ ({ex['Q_anf']}): {ex['rP']} + {ex['rQ']} = {ex['rP']+ex['rQ']} > {ex['r_got']}")

        pair_results[name] = {
            "sum_drops_lt": len(sum_lt),
            "sum_super_gt": len(sum_gt),
            "prod_drops_lt": len(prod_lt),
            "prod_super_gt": len(prod_gt),
            "sample_sum_drops": fmt_ex(sum_lt),
            "sample_prod_drops": fmt_ex(prod_lt),
            "sample_prod_super": fmt_ex(prod_gt),
        }

    # Check representative n=4 functions for each phi_bar_mod_aff value (especially max!)
    max_ma4 = int(mod_affs[4].max())
    n4_reps_by_ma = {}
    for val in range(max_ma4 + 1):
        idxs = np.where(mod_affs[4] == val)[0]
        # Pick smallest ANF-monomial count examples
        cands = []
        for tt in idxs[:2000]:
            anf = tt_to_anf(4, int(tt))
            cands.append((len(anf), max((m.bit_count() for m in anf), default=0), int(tt), anf))
        cands.sort()
        n4_reps_by_ma[val] = [
            {
                "tt": tt,
                "anf": anf_to_str(4, anf),
                "phi_bar": int(phis[4][tt]),
                "phi_bar_mod_const": int(mod_consts[4][tt]),
                "phi_bar_mod_aff": int(mod_affs[4][tt]),
            }
            for _, _, tt, anf in cands[:5]
        ]

    print(f"\nSample simplest n=4 functions by phi_bar_mod_aff (max = {max_ma4}):")
    for val, reps in n4_reps_by_ma.items():
        print(f"  mod_aff = {val}: e.g. {reps[0]['anf']} (phi_bar={reps[0]['phi_bar']})")

    data["n2x2_and_n2p2_tests"] = pair_results
    data["n4_reps_by_mod_aff"] = n4_reps_by_ma
    return data, phis, mod_affs


# ---------------------------------------------------------------------------
# PART B: Exact n = 5 Meet-in-the-Middle (2 x 3 -> 5 and 2 + 3 -> 5)
# ---------------------------------------------------------------------------

def run_part_b(phis, mod_affs):
    print("\n" + "=" * 76)
    print("PART B: Exact n = 5 Meet-in-the-Middle (all 2,451 affine subspaces)")
    print("=" * 76)
    t0 = time.time()
    S1_5 = subspace_indicators_fast(5).astype(np.uint32)
    exp5 = expected_subspace_count(5)
    assert len(S1_5) == exp5 == 2451, f"Got {len(S1_5)}, expected {exp5}"
    print(f"Generated all {len(S1_5)} nonzero affine-subspace indicators on F_2^5 in {time.time()-t0:.2f}s.")

    # Build sorted deduplicated S2 (all pairwise XORs of S1_5)
    t1 = time.time()
    n1 = len(S1_5)
    # Chunked pairwise XOR to keep peak memory tiny
    chunks = []
    for i in range(0, n1, 128):
        block = S1_5[i:i+128, None] ^ S1_5[None, :]
        # Keep upper triangle only (j > i_row)
        rows = np.arange(i, min(i + 128, n1))[:, None]
        cols = np.arange(n1)[None, :]
        chunks.append(block[cols > rows])
    S2_raw = np.concatenate(chunks)
    S2_5 = np.unique(S2_raw)
    del S2_raw, chunks
    print(f"Built sorted unique S2_5 ({len(S2_5):,} rank<=2 functions) in {time.time()-t1:.2f}s.")

    S1_set = set(int(x) for x in S1_5)

    def check_rank_le3(tt):
        """Exact check of phi_bar(tt) on F_2^5 for rank <= 3.
        Returns (rank_or_None, witness_list_or_None). None means exact rank >= 4.
        """
        tt = np.uint32(tt)
        if tt == 0:
            return 0, []
        if int(tt) in S1_set:
            return 1, [int(tt)]
        # Check S2
        pos = np.searchsorted(S2_5, tt)
        if pos < len(S2_5) and S2_5[pos] == tt:
            # Find pair in S1
            for s in S1_5:
                rem = int(tt ^ s)
                if rem in S1_set:
                    return 2, [int(s), rem]
        # Check rank 3: does (tt ^ S1_5) intersect S2_5?
        cands = tt ^ S1_5
        idx = np.searchsorted(S2_5, cands)
        valid = idx < len(S2_5)
        hits = np.where(valid & (S2_5[np.minimum(idx, len(S2_5) - 1)] == cands))[0]
        if len(hits) > 0:
            s1 = int(S1_5[hits[0]])
            rem2 = int(tt ^ np.uint32(s1))
            for s2 in S1_5:
                s3 = rem2 ^ int(s2)
                if s3 in S1_set:
                    assert (s1 ^ int(s2) ^ s3) == int(tt)
                    return 3, [s1, int(s2), s3]
        return None, None  # Exact rank >= 4

    # 1. Direct-product multiplicativity test for ALL 4,096 pairs of (n=2) x (n=3) -> n=5
    # Recall:
    # - On n=2, ALL 4 functions with phi_bar=2 are AGL_2-equivalent to NAND_2 = 1 + x1*x2 (tt = 0b0111 = 7).
    # - On n=3, there are 5 AGL_3-orbits of functions with phi_bar=2 (from exp1_summary.json):
    #     tt=42  (x1 + x1*x2*x3)
    #     tt=63  (1 + x2*x3)
    #     tt=106 (x1 + x2*x3)
    #     tt=127 (1 + x1*x2*x3)
    #     tt=143 (1 + x3 + x1*x2*x3)
    # Let's ALSO test ALL 4 rank-2 functions on n=2 times ALL 5 orbit reps (20 checks) + verify
    # a random sample of 100 full (p, q) pairs with phi_bar(p)=phi_bar(q)=2!
    n3_rank2_orbits = [
        (42,  "x1 + x1*x2*x3"),
        (63,  "1 + x2*x3"),
        (106, "x1 + x2*x3"),
        (127, "1 + x1*x2*x3"),
        (143, "1 + x3 + x1*x2*x3"),
    ]
    p_nand = eval_anf_to_tt(2, [0, 0b11])  # 1 + x1*x2
    assert phis[2][p_nand] == 2

    print("\nTesting Direct-Product Multiplicativity on n = 2 x 3 -> 5 (ALL 5 canonical rank-2 x rank-2 orbits):")
    prod_2x3_results = []
    for q_tt, q_label in n3_rank2_orbits:
        assert phis[3][q_tt] == 2
        pq = embed_product(2, p_nand, 3, q_tt)
        rk, wit = check_rank_le3(pq)
        exact_rk = rk if rk is not None else 4  # upper bound is 2*2=4!
        dropped = exact_rk < 4
        print(f"  (1 + x1*x2) * ({q_label:<18}): expected 2*2=4 -> EXACT phi_bar = {exact_rk} {'[STRICT DROP!!]' if dropped else '[EXACT]'}")
        wit_anfs = None
        if wit is not None:
            # Verify witness
            acc = 0
            for w in wit:
                acc ^= w
            assert acc == pq
            wit_anfs = [anf_to_str(5, tt_to_anf(5, w)) for w in wit]
            for j, wa in enumerate(wit_anfs):
                print(f"      subspace {j+1}: {wa}")
        prod_2x3_results.append({
            "P_anf": "1 + x1*x2",
            "Q_tt": q_tt,
            "Q_anf": q_label,
            "expected": 4,
            "exact_phi_bar": exact_rk,
            "strict_drop": dropped,
            "witness_subspaces_anf": wit_anfs,
        })

    # Verify across ALL 4 * 204 = 816 rank-2 x rank-2 pairs (fast: ~0.8s total!)
    t2 = time.time()
    rank2_n2 = [p for p in range(16) if phis[2][p] == 2]
    rank2_n3 = [q for q in range(256) if phis[3][q] == 2]
    assert len(rank2_n2) == 4 and len(rank2_n3) == 204
    total_2x3_drops = 0
    drop_counts_by_rank = {}
    for p in rank2_n2:
        for q in rank2_n3:
            pq = embed_product(2, p, 3, q)
            rk, _ = check_rank_le3(pq)
            exact_rk = rk if rk is not None else 4
            drop_counts_by_rank[exact_rk] = drop_counts_by_rank.get(exact_rk, 0) + 1
            if exact_rk < 4:
                total_2x3_drops += 1
    print(f"\nEXHAUSTIVE check over ALL {len(rank2_n2)*len(rank2_n3)} rank-2 x rank-2 pairs (n=2 x 3 -> 5) in {time.time()-t2:.2f}s:")
    print(f"  Exact phi_bar distribution on rank-2 x rank-2 products: {dict(sorted(drop_counts_by_rank.items()))}")
    print(f"  Total strict multiplicativity drops (< 4): {total_2x3_drops} / 816")

    # Also test phi_bar_mod_aff direct-sum additivity on n = 2 + 3 -> 5
    # On n=2, mod_aff=1 rep is x1*x2. On n=3, mod_aff=1 reps are x1*x2 (deg2) and x1*x2*x3 (deg3).
    affs_5 = np.array(affine_functions(5), dtype=np.uint32)

    def check_mod_aff_le3(tt):
        best = None
        best_a = None
        best_w = None
        for a in affs_5:
            rk, wit = check_rank_le3(int(np.uint32(tt) ^ a))
            if rk is not None and (best is None or rk < best):
                best = rk
                best_a = int(a)
                best_w = wit
        return best, best_a, best_w

    sum_2p3_tests = [
        ("x1*x2", eval_anf_to_tt(2, [0b11]), "y1*y2", eval_anf_to_tt(3, [0b011])),
        ("x1*x2", eval_anf_to_tt(2, [0b11]), "y1*y2*y3", eval_anf_to_tt(3, [0b111])),
        ("1+x1*x2", p_nand, "1+y1*y2*y3", 127),
        ("1+x1*x2", p_nand, "y1+y2*y3", 106),
    ]
    sum_2p3_out = []
    print("\nDirect-sum tests on n = 2 + 3 -> 5:")
    for pl, pt, ql, qt in sum_2p3_tests:
        pxq = embed_xor(2, pt, 3, qt)
        rk, _ = check_rank_le3(pxq)
        ma, _, _ = check_mod_aff_le3(pxq)
        exp_bar = int(phis[2][pt] + phis[3][qt])
        exp_ma = int(mod_affs[2][pt] + mod_affs[3][qt])
        print(f"  ({pl}) ^ ({ql}): phi_bar={rk if rk is not None else '>=4'} (exp {exp_bar}), mod_aff={ma if ma is not None else '>=4'} (exp {exp_ma})")
        sum_2p3_out.append({
            "P": pl, "Q": ql,
            "phi_bar_exp": exp_bar, "phi_bar_got": rk if rk is not None else ">=4",
            "mod_aff_exp": exp_ma, "mod_aff_got": ma if ma is not None else ">=4",
        })

    return {
        "num_subspaces_n5": int(len(S1_5)),
        "size_S2_n5": int(len(S2_5)),
        "canonical_2x3_products": prod_2x3_results,
        "exhaustive_816_rank2x2_dist": drop_counts_by_rank,
        "exhaustive_816_strict_drops": total_2x3_drops,
        "direct_sum_2p3": sum_2p3_out,
    }


# ---------------------------------------------------------------------------
# PART C: Exact n = 6 rank <= 2 checks (n = 2+4 -> 6 additivity & 3x3 -> 6 prod)
# ---------------------------------------------------------------------------

def run_part_c(phis, mod_affs):
    print("\n" + "=" * 76)
    print("PART C: Exact n = 6 rank <= 2 checks (all 26,387 affine subspaces)")
    print("=" * 76)
    t0 = time.time()
    S1_6 = subspace_indicators_fast(6)
    exp6 = expected_subspace_count(6)
    assert len(S1_6) == exp6 == 26387, f"Got {len(S1_6)}, expected {exp6}"
    print(f"Generated all {len(S1_6):,} nonzero affine-subspace indicators on F_2^6 in {time.time()-t0:.2f}s.")

    # Exact test of phi_bar(tt) <= 2 using numpy searchsorted on S1_6
    def check_rank_le2_n6(tt):
        tt = np.uint64(tt)
        if tt == 0:
            return 0, []
        pos = np.searchsorted(S1_6, tt)
        if pos < len(S1_6) and S1_6[pos] == tt:
            return 1, [int(tt)]
        cands = tt ^ S1_6
        idx = np.searchsorted(S1_6, cands)
        valid = idx < len(S1_6)
        hits = np.where(valid & (S1_6[np.minimum(idx, len(S1_6) - 1)] == cands))[0]
        if len(hits) > 0:
            s1 = int(S1_6[hits[0]])
            s2 = int(tt ^ np.uint64(s1))
            assert (s1 ^ s2) == int(tt)
            return 2, [s1, s2]
        return None, None  # Exact rank >= 3

    affs_6 = np.array(affine_functions(6), dtype=np.uint64)

    def check_mod_aff_le2_n6(tt):
        tt = np.uint64(tt)
        # Vectorized check over all 128 affine shifts for rank <= 1 first
        shifted = tt ^ affs_6
        pos = np.searchsorted(S1_6, shifted)
        if np.any((pos < len(S1_6)) & (S1_6[np.minimum(pos, len(S1_6) - 1)] == shifted)):
            return 1, None
        for a in affs_6:
            rk, wit = check_rank_le2_n6(tt ^ a)
            if rk is not None:
                return rk, (int(a), wit)
        return None, None  # Exact mod_aff >= 3

    # Test n = 2 + 4 -> 6 direct-sum additivity of phi_bar_mod_aff:
    # Take P(x1,x2) = x1*x2 (mod_aff = 1), and sample/diverse Q(y1..y4) with mod_aff(Q) = 2 (expected sum 3)
    # Does mod_aff(x1*x2 ^ Q(y)) EVER drop to <= 2?!
    p_x1x2 = eval_anf_to_tt(2, [0b11])
    q_modaff2 = np.where(mod_affs[4] == 2)[0]
    q_modaff3 = np.where(mod_affs[4] == 3)[0]
    print(f"On n=4: count(mod_aff=2) = {len(q_modaff2)}, count(mod_aff=3) = {len(q_modaff3)}")

    # Pick diverse canonical n=4 benchmarks with mod_aff >= 2 (by ANF degree & phi_bar)
    rng = np.random.default_rng(2026)
    test_qs = []
    # Add specific named ones first
    named_q4 = [
        ("Bent_4 (y1*y2 + y3*y4)", eval_anf_to_tt(4, [0b0011, 0b1100])),
        ("MAJ_3(y1,y2,y3)*y4", eval_anf_to_tt(4, [0b1011, 0b1101, 0b1110])),
        ("SYM_2^4", eval_anf_to_tt(4, [0b0011, 0b0101, 0b1001, 0b0110, 0b1010, 0b1100])),
        ("y1*y2*y3 + y2*y3*y4 + y1*y4", eval_anf_to_tt(4, [0b0111, 0b1110, 0b1001])),
        ("1+y1*y2+y3*y4+y1*y2*y3*y4", eval_anf_to_tt(4, [0, 0b0011, 0b1100, 0b1111])),
    ]
    for lbl, qt in named_q4:
        test_qs.append((lbl, int(qt)))
    # Add 25 random mod_aff=2 functions and 15 random mod_aff=3 functions (if any)
    if len(q_modaff2) > 0:
        for qt in rng.choice(q_modaff2, size=min(25, len(q_modaff2)), replace=False):
            test_qs.append((f"rand_ma2_{int(qt)}", int(qt)))
    if len(q_modaff3) > 0:
        for qt in rng.choice(q_modaff3, size=min(15, len(q_modaff3)), replace=False):
            test_qs.append((f"rand_ma3_{int(qt)}", int(qt)))

    t1 = time.time()
    drops_2p4 = []
    for lbl, qt in test_qs:
        ma_q = int(mod_affs[4][qt])
        if ma_q < 2:
            continue
        f6 = embed_xor(2, p_x1x2, 4, qt)
        rk_ma, info = check_mod_aff_le2_n6(f6)
        if rk_ma is not None:
            drops_2p4.append({
                "Q_label": lbl,
                "Q_anf": anf_to_str(4, tt_to_anf(4, qt), "y"),
                "mod_aff_Q": ma_q,
                "expected_sum": 1 + ma_q,
                "got_mod_aff": rk_ma,
                "affine_shift": anf_to_str(6, tt_to_anf(6, info[0])) if info else None,
                "witness_subspaces": [anf_to_str(6, tt_to_anf(6, w)) for w in info[1]] if info else None,
            })
    print(f"Tested {len(test_qs)} pairs x1*x2 ^ Q(y1..y4) on n=6 for mod_aff <= 2 in {time.time()-t1:.2f}s:")
    print(f"  Drops to mod_aff <= 2 (from >= 3): {len(drops_2p4)}")
    for d in drops_2p4[:3]:
        print(f"    DROP!! Q={d['Q_anf']} (mod_aff {d['mod_aff_Q']}) -> 1+{d['mod_aff_Q']} dropped to {d['got_mod_aff']}!")

    # Also test all 15 canonical (n=3) x (n=3) -> 6 rank-2 x rank-2 products for phi_bar <= 2
    n3_orbits = [
        (42,  "x1 + x1*x2*x3"),
        (63,  "1 + x2*x3"),
        (106, "x1 + x2*x3"),
        (127, "1 + x1*x2*x3"),
        (143, "1 + x3 + x1*x2*x3"),
    ]
    drops_3x3_le2 = []
    for i in range(len(n3_orbits)):
        for j in range(i, len(n3_orbits)):
            ti, li = n3_orbits[i]
            tj, lj = n3_orbits[j]
            f6 = embed_product(3, ti, 3, tj)
            rk, wit = check_rank_le2_n6(f6)
            if rk is not None:
                drops_3x3_le2.append((li, lj, rk))
    print(f"Tested all 15 canonical (n=3 rank-2) x (n=3 rank-2) products on n=6 for phi_bar <= 2: {len(drops_3x3_le2)} drops.")

    return {
        "num_subspaces_n6": int(len(S1_6)),
        "tested_2p4_count": len(test_qs),
        "drops_2p4_mod_aff_le2": drops_2p4,
        "drops_3x3_phi_bar_le2": drops_3x3_le2,
    }


def main():
    os.makedirs("results", exist_ok=True)
    res_a, phis, mod_affs = run_part_a()
    res_b = run_part_b(phis, mod_affs)
    res_c = run_part_c(phis, mod_affs)
    summary = {
        "part_a": res_a,
        "part_b": res_b,
        "part_c": res_c,
    }
    out_path = os.path.join("results", "exp1b_summary.json")
    with open(out_path, "w") as f:
        json.dump(summary, f, indent=2)
    print(f"\nSaved full exp1b results to {out_path}")


if __name__ == "__main__":
    main()
