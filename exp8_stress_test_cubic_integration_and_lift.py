#!/usr/bin/env python3
"""
Experiment 8: Adversarial Stress-Testing of the Degree-3 (Cubic Variety) Engine!
  1. Test 8.1: Adversarial characteristic-2 cubic integration on n = 7, 8 (where C(n,3) = 35, 56 >> dim_prod!)
     Testing:
       - random symmetric alternating B_q
       - random arbitrary non-symmetric B_q
       - rank-1 B_q = u (x) v
       - cyclic rank-1 triples B_1 = e_1 (x) e_2, B_2 = e_2 (x) e_3, B_3 = e_3 (x) e_1
       - overlapping low-rank B_q
     CRITICAL QUESTION: Is `max_excess_over_prod == 0` ALWAYS, or can there be a non-zero excess?
     If excess > 0, what is its exact structure?
  2. Test 8.2: Verify our universal 4-tensor field-extension analytic-rank lift:
       AR_{F_4}(T_{F_4}) <= 4 * AR_{F_2}(T)   (from r^{d-2} = 2^2 = 4!)
     across random, sparse, and reducible cubic varieties on n = 4!
"""

import json
import math
import os
import random
import numpy as np

from exp6_verify_f4_lift_and_conjecture_q import gf2_rank, gf4_rank


def gf2_rank_int_rows(rows):
    basis = {}
    for v in rows:
        v = int(v)
        while v:
            msb = v.bit_length() - 1
            if msb in basis:
                v ^= basis[msb]
            else:
                basis[msb] = v
                break
    return len(basis)


def check_integration_instance(n, Bs):
    """Compare Space 1 (genuine products L(x)*Q(x) built from B_q, B_q^T) vs
       Space 2 (all symmetric alternating 3-tensors sum_q (A_q B_q + C_q B_q + D_q B_q))."""
    s = len(Bs)
    triples = [(i, j, k) for i in range(n) for j in range(i + 1, n) for k in range(j + 1, n)]

    # Space 1: products L(x) * Q_q(x), using upper-tri of B_q and B_q^T (and also symmetric part B_q + B_q^T)
    prod_vecs = []
    for q in range(s):
        B = Bs[q]
        for B_use in (B, B.T):
            for a in range(n):
                vec = 0
                for idx, (i, j, k) in enumerate(triples):
                    c = 0
                    if a == i:
                        c ^= int(B_use[j, k])
                    if a == j:
                        c ^= int(B_use[i, k])
                    if a == k:
                        c ^= int(B_use[i, j])
                    if c:
                        vec |= (1 << idx)
                prod_vecs.append(vec)
    dim_prod = gf2_rank_int_rows(prod_vecs)

    # Space 2: exact symmetric alternating 3-tensors
    n_vars = 3 * s * n
    def coeff_vec(i, j, k):
        v = 0
        for q in range(s):
            B = Bs[q]
            if B[j, k]:
                v |= (1 << (q * n + i))
            if B[i, k]:
                v |= (1 << (s * n + q * n + j))
            if B[i, j]:
                v |= (1 << (2 * s * n + q * n + k))
        return v

    pivots = {}
    for i in range(n):
        for j in range(n):
            for k in range(n):
                if i == j or i == k or j == k:
                    v = coeff_vec(i, j, k)
                else:
                    a, b, c = sorted((i, j, k))
                    if (i, j, k) != (a, b, c):
                        v = coeff_vec(i, j, k) ^ coeff_vec(a, b, c)
                    else:
                        v = 0
                while v:
                    msb = v.bit_length() - 1
                    if msb in pivots:
                        v ^= pivots[msb]
                    else:
                        pivots[msb] = v
                        break

    piv_cols = sorted(pivots.keys())
    for p in piv_cols:
        for q_p in piv_cols:
            if q_p > p and ((pivots[q_p] >> p) & 1):
                pivots[q_p] ^= pivots[p]
    free_cols = [c for c in range(n_vars) if c not in pivots]

    sym_vecs = []
    for fc in free_cols:
        sol = (1 << fc)
        for p, row in pivots.items():
            if (row >> fc) & 1:
                sol |= (1 << p)
        tvec = 0
        for idx, (i, j, k) in enumerate(triples):
            cv = coeff_vec(i, j, k)
            if (cv & sol).bit_count() & 1:
                tvec |= (1 << idx)
        sym_vecs.append(tvec)

    dim_sym = gf2_rank_int_rows(sym_vecs)
    dim_union = gf2_rank_int_rows(prod_vecs + sym_vecs)
    excess = dim_union - dim_prod
    return dim_prod, dim_sym, excess


def test_8_1_adversarial_integration():
    print("=== TEST 8.1: ADVERSARIAL CHAR-2 CUBIC INTEGRATION (n = 7, 8) ===")
    rng = random.Random(20261205)
    summary = []

    for n in [7, 8]:
        ntrip = math.comb(n, 3)
        families = []

        # 1. Random symmetric alternating (s=1, 2, 3)
        for s in [1, 2, 3]:
            for _ in range(5):
                Bs = []
                for _ in range(s):
                    B = np.zeros((n, n), dtype=np.uint8)
                    for i in range(n):
                        for j in range(i + 1, n):
                            B[i, j] = B[j, i] = rng.randrange(2)
                    Bs.append(B)
                families.append((f"rand_alt_s{s}", Bs))

        # 2. Random arbitrary non-symmetric (s=1, 2)
        for s in [1, 2]:
            for _ in range(5):
                Bs = [np.array([[rng.randrange(2) for _ in range(n)] for _ in range(n)], dtype=np.uint8) for _ in range(s)]
                families.append((f"rand_nonsym_s{s}", Bs))

        # 3. Adversarial rank-1 & cyclic rank-1!
        # Cycle: e0 (x) e1, e1 (x) e2, e2 (x) e0
        B_cyc = []
        for (a, b) in [(0, 1), (1, 2), (2, 0)]:
            B = np.zeros((n, n), dtype=np.uint8)
            B[a, b] = 1
            B_cyc.append(B)
        families.append(("rank1_cycle3", B_cyc))

        # Random rank-1 pairs/triples
        for s in [1, 2, 3]:
            for _ in range(5):
                Bs = []
                for _ in range(s):
                    u = np.array([rng.randrange(2) for _ in range(n)], dtype=np.uint8)
                    v = np.array([rng.randrange(2) for _ in range(n)], dtype=np.uint8)
                    Bs.append(np.outer(u, v) & 1)
                families.append((f"rand_rank1_s{s}", Bs))

        # 4. Adversarial diagonal + symmetric (non-zero diagonal!)
        for s in [1, 2]:
            for _ in range(5):
                Bs = []
                for _ in range(s):
                    B = np.zeros((n, n), dtype=np.uint8)
                    for i in range(n):
                        B[i, i] = rng.randrange(2)
                        for j in range(i + 1, n):
                            B[i, j] = B[j, i] = rng.randrange(2)
                    Bs.append(B)
                families.append((f"sym_with_diag_s{s}", Bs))

        by_fam = {}
        for fname, Bs in families:
            dp, ds, ex = check_integration_instance(n, Bs)
            rec = by_fam.setdefault(fname, {"max_ex": 0, "max_dp": 0, "max_ds": 0, "cnt": 0})
            rec["max_ex"] = max(rec["max_ex"], ex)
            rec["max_dp"] = max(rec["max_dp"], dp)
            rec["max_ds"] = max(rec["max_ds"], ds)
            rec["cnt"] += 1

        print(f"  --- n = {n} (C(n,3) = {ntrip}) ---")
        for fname, rec in by_fam.items():
            print(f"    {fname:18s}: trials={rec['cnt']:2d}, max_dim_prod={rec['max_dp']:2d}, max_dim_sym={rec['max_ds']:2d}, MAX_EXCESS={rec['max_ex']}")
            summary.append({"n": n, "family": fname, **rec})

    return summary


def test_8_2_4tensor_f4_lift():
    print("\n=== TEST 8.2: 4-TENSOR FIELD-EXTENSION LIFT AR_{F_4}(T) <= 4 * AR_{F_2}(T) ===")
    rng = random.Random(20261206)
    n = 4
    N = 1 << n
    triples = [(i, j, k) for i in range(n) for j in range(i + 1, n) for k in range(j + 1, n)]
    max_ratio = 0.0
    all_ok = True
    n_tests = 0

    for t in [1, 2]:
        for trial in range(30):
            mode = trial % 3
            tensors = []
            for _ in range(t):
                T3 = np.zeros((n, n, n), dtype=np.uint8)
                p_on = 0.5 if mode == 0 else (0.25 if mode == 1 else 0.75)
                for (i, j, k) in triples:
                    if rng.random() < p_on:
                        for a, b, d in [(i,j,k),(i,k,j),(j,i,k),(j,k,i),(k,i,j),(k,j,i)]:
                            T3[a, b, d] = 1
                tensors.append(T3)

            # Exact AR_{F_2}(T): E_{lam, h1}[2^{-rk(T(lam, h1, ., .))}]
            s2 = 0.0
            for lam in range(1 << t):
                Tl = np.zeros((n, n, n), dtype=np.uint8)
                for q in range(t):
                    if (lam >> q) & 1:
                        Tl ^= tensors[q]
                for h1 in range(N):
                    M = np.zeros((n, n), dtype=np.uint8)
                    for i in range(n):
                        if (h1 >> i) & 1:
                            M ^= Tl[i]
                    s2 += 2.0 ** (-gf2_rank(M))
            ar2 = -math.log2(s2 / float((1 << t) * N))

            # Exact AR_{F_4}(T): E_{lam in F_4^t, h1 in F_4^n}[4^{-rk_{F_4}(T(lam, h1, ., .))}]
            # F_4 multiplication table (0=0, 1=1, 2=w, 3=w+1)
            mul4 = [
                [0, 0, 0, 0],
                [0, 1, 2, 3],
                [0, 2, 3, 1],
                [0, 3, 1, 2],
            ]
            s4 = 0.0
            for lam4 in range(1 << (2 * t)):
                # Build Tl4[i][j][k] in {0,1,2,3}
                Tl4 = [[[0]*n for _ in range(n)] for _ in range(n)]
                tmp = lam4
                for q in range(t):
                    c4 = tmp & 3
                    tmp >>= 2
                    if c4:
                        Tq = tensors[q]
                        for i in range(n):
                            for j in range(n):
                                for k in range(n):
                                    if Tq[i, j, k]:
                                        Tl4[i][j][k] ^= c4
                for h1_4 in range(1 << (2 * n)):
                    M4 = [[0]*n for _ in range(n)]
                    tmp_h = h1_4
                    for i in range(n):
                        hi = tmp_h & 3
                        tmp_h >>= 2
                        if hi:
                            Ti = Tl4[i]
                            for j in range(n):
                                for k in range(n):
                                    if Ti[j][k]:
                                        M4[j][k] ^= mul4[hi][Ti[j][k]]
                    s4 += 4.0 ** (-gf4_rank(M4))
            ar4 = -math.log(s4 / float((4 ** t) * (4 ** n)), 4.0)
            if ar4 > 4.0 * ar2 + 1e-9:
                all_ok = False
                print(f"  VIOLATION: ar4={ar4} > 4*ar2={4*ar2}")
            if ar2 > 1e-9:
                max_ratio = max(max_ratio, ar4 / ar2)
            n_tests += 1

    print(f"  Verified {n_tests} 4-tensors (cubic systems): all_ok={all_ok}, max(AR_F4 / AR_F2) = {max_ratio:.4f} <= 4.0")
    return {"n_tests": n_tests, "all_ok": all_ok, "max_ratio": max_ratio}


if __name__ == "__main__":
    s1 = test_8_1_adversarial_integration()
    s2 = test_8_2_4tensor_f4_lift()
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "results", "exp8_cubic_stress.json"), "w") as f:
        json.dump({"test_8_1": s1, "test_8_2": s2}, f, indent=2)
    print("\nSaved results/exp8_cubic_stress.json")
