#!/usr/bin/env python3
"""
Experiment 7: Exploring the Frontier Beyond Conjecture Q!
  1. Test 7.1: Pure-Nat Gowers U^3 analytic-rank bound for cubic varieties V = {P_1 = ... = P_t = 0}
     over F_2:
       (|V| / 2^n)^8 <= E_{lam, h1, h2, h3}[(-1)^{T(lam, h1, h2, h3)}] = 2^{-AR_{F_2}(T)}.
  2. Test 7.2 (CRITICAL!): Characteristic-2 Cubic Integration Check!
     Suppose a symmetric alternating 3-tensor T(h1, h2, h3) over F_2 admits a 2-vs-1 decomposition
       T(h1, h2, h3) = sum_{q=1}^s (A_q(h1) B_q(h2, h3) + C_q(h2) B_q(h1, h3) + D_q(h3) B_q(h1, h2))
     for fixed bilinear forms B_1, ..., B_s on F_2^n.
     Does T ALWAYS come from a genuine product-of-lower-degree sum sum_q L_q(x) Q_q(x) (up to a tiny
     extra subspace)? We compute EXACT GF(2) dimensions of BOTH spaces for n = 5, 6, 7!
  3. Test 7.3: Empirical Hankel rank of cubic varieties (deg <= 3) vs. RM(d, n) on n = 8..12.
"""

import json
import math
import os
import random
import numpy as np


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


def gf2_rank_matrix(M):
    """Exact GF(2) rank of uint8 matrix M using Python big-int rows."""
    rows = []
    for r in range(M.shape[0]):
        val = 0
        row = M[r]
        for c in range(M.shape[1]):
            if row[c]:
                val |= (1 << c)
        if val:
            rows.append(val)
    return gf2_rank_int_rows(rows)


def gf2_nullspace_dim(M):
    return M.shape[1] - gf2_rank_matrix(M)


# =============================================================================
# TEST 7.1: Cubic Variety Gowers U^3 Analytic-Rank Bound over F_2
# =============================================================================
def test_7_1_cubic_gowers_u3():
    print("=== TEST 7.1: CUBIC VARIETY GOWERS U^3 BOUND OVER F_2 ===")
    rng = random.Random(20261129)
    max_ratio_8 = 0.0
    max_ratio_4 = 0.0
    n_tests = 0
    ok_8 = True
    ok_4 = True

    for n in [4, 5]:
        N = 1 << n
        xs = np.arange(N, dtype=np.uint32)
        bits = [((xs >> i) & 1).astype(np.uint8) for i in range(n)]
        triples = [(i, j, k) for i in range(n) for j in range(i + 1, n) for k in range(j + 1, n)]
        pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]

        for t in [1, 2, 3]:
            for trial in range(25):
                mode = trial % 3  # 0: random, 1: sparse, 2: reducible L*Q
                # Store cubic coeff tensors C_q[i, j, k] (symmetric alternating)
                cubic_tensors = []
                evals = np.zeros((t, N), dtype=np.uint8)

                # For mode == 2, pick 1 shared quadratic Q!
                shared_Q_pairs = [rng.randrange(2) for _ in pairs]

                for q_i in range(t):
                    val = np.full(N, rng.randrange(2), dtype=np.uint8)
                    for i in range(n):
                        if rng.randrange(2):
                            val ^= bits[i]
                    for idx_p, (i, j) in enumerate(pairs):
                        if rng.randrange(2):
                            val ^= (bits[i] & bits[j])

                    T3 = np.zeros((n, n, n), dtype=np.uint8)
                    if mode == 2:
                        L = [rng.randrange(2) for _ in range(n)]
                        L_eval = np.zeros(N, dtype=np.uint8)
                        for i in range(n):
                            if L[i]:
                                L_eval ^= bits[i]
                        Q_eval = np.zeros(N, dtype=np.uint8)
                        for idx_p, (i, j) in enumerate(pairs):
                            if shared_Q_pairs[idx_p]:
                                Q_eval ^= (bits[i] & bits[j])
                        val ^= (L_eval & Q_eval)
                        # Fill cubic tensor of L*Q: coeff of x_i x_j x_k is L[i]Q[j,k] ^ L[j]Q[i,k] ^ L[k]Q[i,j]
                        Qmat = np.zeros((n, n), dtype=np.uint8)
                        for idx_p, (i, j) in enumerate(pairs):
                            if shared_Q_pairs[idx_p]:
                                Qmat[i, j] = Qmat[j, i] = 1
                        for (i, j, k) in triples:
                            c = (L[i] & Qmat[j, k]) ^ (L[j] & Qmat[i, k]) ^ (L[k] & Qmat[i, j])
                            if c:
                                for a, b, d in [(i,j,k),(i,k,j),(j,i,k),(j,k,i),(k,i,j),(k,j,i)]:
                                    T3[a, b, d] = 1
                    else:
                        p_on = 0.5 if mode == 0 else 0.25
                        for (i, j, k) in triples:
                            if rng.random() < p_on:
                                val ^= (bits[i] & bits[j] & bits[k])
                                for a, b, d in [(i,j,k),(i,k,j),(j,i,k),(j,k,i),(k,i,j),(k,j,i)]:
                                    T3[a, b, d] = 1
                    cubic_tensors.append(T3)
                    evals[q_i] = val

                V_size = int((evals.sum(axis=0) == 0).sum())
                dens = V_size / float(N)

                # Compute exact E_{lam, h1, h2, h3}[(-1)^{T(lam, h1, h2, h3)}]
                # For fixed (lam, h1): B_{lam, h1}(h2, h3) is bilinear -> E_{h2, h3}[(-1)^B] = 2^{-rk(B)}!
                # Wait: E_{h2, h3}[(-1)^{h2^T M h3}] = |ker(M)| / 2^n = 2^{-rk(M)}!
                sum_bias_T = 0.0
                for lam in range(1 << t):
                    T_lam = np.zeros((n, n, n), dtype=np.uint8)
                    for q_i in range(t):
                        if (lam >> q_i) & 1:
                            T_lam ^= cubic_tensors[q_i]
                    for h1 in range(N):
                        M = np.zeros((n, n), dtype=np.uint8)
                        for i in range(n):
                            if (h1 >> i) & 1:
                                M ^= T_lam[i]
                        rk = gf2_rank_matrix(M)
                        sum_bias_T += 2.0 ** (-rk)
                bias_T = sum_bias_T / float((1 << t) * N)

                if bias_T > 0:
                    r8 = (dens ** 8) / bias_T
                    r4 = (dens ** 4) / bias_T
                    max_ratio_8 = max(max_ratio_8, r8)
                    max_ratio_4 = max(max_ratio_4, r4)
                    if r8 > 1.0 + 1e-9:
                        ok_8 = False
                    if r4 > 1.0 + 1e-9:
                        ok_4 = False
                n_tests += 1

    print(f"Tested {n_tests} cubic varieties:")
    print(f"  (|V|/2^n)^8 <= bias(T): ok={ok_8}, max_ratio={max_ratio_8:.6f}")
    print(f"  (|V|/2^n)^4 <= bias(T): ok={ok_4}, max_ratio={max_ratio_4:.6f}")
    return {"n_tests": n_tests, "ok_8": ok_8, "max_ratio_8": max_ratio_8, "ok_4": ok_4, "max_ratio_4": max_ratio_4}


# =============================================================================
# TEST 7.2: Characteristic-2 Cubic Integration Check!
# =============================================================================
def test_7_2_char2_cubic_integration():
    print("\n=== TEST 7.2: CHARACTERISTIC-2 CUBIC INTEGRATION CHECK ===")
    rng = random.Random(20261130)
    results = []

    for n in [5, 6]:
        triples = [(i, j, k) for i in range(n) for j in range(i + 1, n) for k in range(j + 1, n)]
        ntrip = len(triples)
        trip_idx = {tr: idx for idx, tr in enumerate(triples)}

        for s in [1, 2, 3]:
            for sym_B in [True, False]:
                gaps = []
                for trial in range(15):
                    # Generate s fixed bilinear forms B_1, ..., B_s on F_2^n x F_2^n
                    Bs = []
                    for _ in range(s):
                        B = np.zeros((n, n), dtype=np.uint8)
                        if sym_B:
                            # Alternating (skew-symmetric over F_2: zero diag, B[i,j]=B[j,i])
                            for i in range(n):
                                for j in range(i + 1, n):
                                    b = rng.randrange(2)
                                    B[i, j] = B[j, i] = b
                        else:
                            # Completely arbitrary non-symmetric bilinear form!
                            for i in range(n):
                                for j in range(n):
                                    B[i, j] = rng.randrange(2)
                        Bs.append(B)

                    # Space 1 (Naive product space): cubics of the form sum_{q=1}^s L_q(x) * Q_q(x)
                    # where Q_q has polarization B_q^alt(x, y) = B_q(x, y) + B_q(y, x) (or upper-tri of B_q)
                    # Wait: for arbitrary B_q, Q_q(x) = sum_{i<j} B_q[i,j] x_i x_j has polarization B_q[i,j] ^ B_q[j,i]!
                    # What if we allow Q_q(x) = sum_{i<j} B_q[i,j] x_i x_j AND Q'_q(x) = sum_{i<j} B_q[j,i] x_i x_j?
                    prod_vecs = []
                    for q in range(s):
                        B = Bs[q]
                        for B_use in ([B] if sym_B else [B, B.T]):
                            for a in range(n):
                                # L(x) = x_a, Q(x) = sum_{i<j} B_use[i,j] x_i x_j
                                # Coeff of x_i x_j x_k (i<j<k) is:
                                #   [a==i]*B_use[j,k] ^ [a==j]*B_use[i,k] ^ [a==k]*B_use[i,j]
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

                    # Space 2 (EXACT symmetric alternating 3-tensors of the form
                    #   T(h1,h2,h3) = sum_q (A_q(h1) B_q(h2,h3) + C_q(h2) B_q(h1,h3) + D_q(h3) B_q(h1,h2)))!
                    # Unknowns: A_q, C_q, D_q (3*s*n bits).
                    # Constraints: for all (i, j, k) in [n]^3:
                    #   (1) T(i, i, k) = 0, T(i, j, i) = 0, T(i, j, j) = 0  (alternating!)
                    #   (2) T(i, j, k) = T(j, i, k) = T(i, k, j)             (symmetric!)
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

                    eqs = []
                    for i in range(n):
                        for j in range(n):
                            for k in range(n):
                                if i == j or i == k or j == k:
                                    v = coeff_vec(i, j, k)
                                    if v:
                                        eqs.append(v)
                                else:
                                    # Enforce T(i,j,k) = T(min,mid,max)
                                    a, b, c = sorted((i, j, k))
                                    if (i, j, k) != (a, b, c):
                                        v = coeff_vec(i, j, k) ^ coeff_vec(a, b, c)
                                        if v:
                                            eqs.append(v)

                    # Solve nullspace of eqs (columns = n_vars)
                    # Build row-echelon basis of eqs
                    pivots = {}
                    for v in eqs:
                        while v:
                            msb = v.bit_length() - 1
                            if msb in pivots:
                                v ^= pivots[msb]
                            else:
                                pivots[msb] = v
                                break
                    # Back-substitute pivots to get RREF
                    piv_cols = sorted(pivots.keys())
                    for p in piv_cols:
                        for q_p in piv_cols:
                            if q_p > p and ((pivots[q_p] >> p) & 1):
                                pivots[q_p] ^= pivots[p]
                    free_cols = [c for c in range(n_vars) if c not in pivots]
                    # For each free var, construct solution vector and evaluate T on triples!
                    sym_tens_vecs = []
                    for fc in free_cols:
                        sol = (1 << fc)
                        for p, row in pivots.items():
                            if (row >> fc) & 1:
                                sol |= (1 << p)
                        # Extract T on triples
                        tvec = 0
                        for idx, (i, j, k) in enumerate(triples):
                            cv = coeff_vec(i, j, k)
                            if (cv & sol).bit_count() & 1:
                                tvec |= (1 << idx)
                        sym_tens_vecs.append(tvec)
                    dim_sym = gf2_rank_int_rows(sym_tens_vecs)
                    # Also check if prod_vecs is inside sym_tens_vecs and measure excess dim
                    dim_union = gf2_rank_int_rows(prod_vecs + sym_tens_vecs)
                    excess = dim_union - dim_prod
                    gaps.append((dim_prod, dim_sym, excess))

                max_excess = max(g[2] for g in gaps)
                min_prod = min(g[0] for g in gaps)
                max_prod = max(g[0] for g in gaps)
                print(f"  n={n}, s={s}, sym_B={str(sym_B):5s}: dim_prod in [{min_prod},{max_prod}], max_excess_over_prod = {max_excess}")
                results.append({"n": n, "s": s, "sym_B": sym_B, "max_excess": max_excess, "sample": gaps[:4]})
    return results


# =============================================================================
# TEST 7.3: Empirical Cubic Variety Hankel Rank on n = 8, 9, 10, 11
# =============================================================================
def precompute_rm_monomials(n, d):
    mons = []
    for mask in range(1 << n):
        if mask.bit_count() <= d:
            mons.append(mask)
    return mons


def hankel_rank_from_indicator(n, d, ind, mons):
    """Exact GF(2) rank of M_ind^(d) using bit-packed rows."""
    D = len(mons)
    # Build eval table: evals[idx] is bitmask of support of mon_idx restricted to supp(ind)
    supp_xs = [x for x in range(1 << n) if ind[x]]
    m_supp = len(supp_xs)
    if m_supp == 0:
        return 0
    # Compute M[a, b] = sum_{x in supp_xs} mon_a(x) * mon_b(x) mod 2
    # Pack each mon's evaluations on supp_xs into a Python int!
    mon_bits = []
    for mask in mons:
        v = 0
        for j, x in enumerate(supp_xs):
            if (x & mask) == mask:
                v |= (1 << j)
        mon_bits.append(v)
    # Wait: M = E E^T over F_2! Its rank <= rank(E) (over F_2, rank(E E^T) <= rank(E))
    # Compute exact M rows via popcount of (mon_bits[a] & mon_bits[b]) & 1
    rows = []
    for a in range(D):
        va = mon_bits[a]
        row = 0
        for b in range(D):
            if (va & mon_bits[b]).bit_count() & 1:
                row |= (1 << b)
        if row:
            rows.append(row)
    return gf2_rank_int_rows(rows)


def test_7_3_cubic_hankel_scaling():
    print("\n=== TEST 7.3: EMPIRICAL CUBIC VARIETY HANKEL RANK SCALING (n = 8..11) ===")
    rng = random.Random(20261201)
    out = {}
    for n, d in [(8, 2), (9, 3), (10, 3), (11, 3)]:
        N = 1 << n
        xs = np.arange(N, dtype=np.uint32)
        bits = [((xs >> i) & 1).astype(np.uint8) for i in range(n)]
        pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
        triples = [(i, j, k) for i in range(n) for j in range(i + 1, n) for k in range(j + 1, n)]
        mons = precompute_rm_monomials(n, d)
        D = len(mons)
        best_rk = 0
        best_info = ""

        # Sample random cubic varieties with t = 1..5 equations (dense + sparse)
        for t in [1, 2, 3, 4, 5]:
            for trial in range(12):
                p_on = 0.5 if (trial % 2 == 0) else 0.15
                ind = np.ones(N, dtype=np.uint8)
                for _ in range(t):
                    val = np.full(N, rng.randrange(2), dtype=np.uint8)
                    for i in range(n):
                        if rng.randrange(2):
                            val ^= bits[i]
                    for (i, j) in pairs:
                        if rng.random() < p_on:
                            val ^= (bits[i] & bits[j])
                    for (i, j, k) in triples:
                        if rng.random() < p_on:
                            val ^= (bits[i] & bits[j] & bits[k])
                    ind &= (1 ^ val)
                supp = int(ind.sum())
                if supp == 0 or supp > N // 2 + 200:
                    # still test even large supports!
                    pass
                rk = hankel_rank_from_indicator(n, d, ind, mons)
                if rk > best_rk:
                    best_rk = rk
                    best_info = f"t={t},p={p_on},supp={supp}"

        ratio = best_rk / D
        binom_nd = math.comb(n, d)
        print(f"  n={n:2d}, d={d}: dim_RM={D:3d}, C(n,d)={binom_nd:3d}, best_cubic_rank={best_rk:3d} ({ratio*100:.1f}% of RM, {best_rk/binom_nd*100:.1f}% of C(n,d)) [{best_info}]")
        out[f"n{n}_d{d}"] = {"n": n, "d": d, "D": D, "binom": binom_nd, "best_cubic_rank": best_rk, "ratio_RM": ratio, "best_info": best_info}
    return out


if __name__ == "__main__":
    r1 = test_7_1_cubic_gowers_u3()
    r2 = test_7_2_char2_cubic_integration()
    r3 = test_7_3_cubic_hankel_scaling()
    os.makedirs(os.path.join(os.path.dirname(os.path.abspath(__file__)), "results"), exist_ok=True)
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "results", "exp7_cubic_frontier.json"), "w") as f:
        json.dump({"test_7_1": r1, "test_7_2": r2, "test_7_3": r3}, f, indent=2)
    print("\nSaved results/exp7_cubic_frontier.json")
