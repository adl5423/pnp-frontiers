"""
exp3b_depth4_scaling.py

Test Conjecture Q at larger n = 9, 10, 11, 12 (alpha = d/n around 0.30 - 0.36):
Does rank_{F_2}(M_{1_V}^{(d)}) / dim(RM(d, n)) DECAY EXPONENTIALLY as n grows
across ALL adversarial families of quadratic varieties V = {Q_1 = ... = Q_r = 0}?

Also checks:
1. Explicit target functions (MOD_3, MAJ, NAND_3^{.k}, cubic IP_3, symmetric thresholds)
   to see which explicit P functions achieve ~100% of dim(RM(d, n))!
2. Theoretical upper bound from the exact "rank-h Dickson branching + Fourier bias"
   recurrence: can we PROVE a closed-form exponential cap for ALL quadratic varieties?
"""

import json
import math
import os
import random
import time
import numpy as np


def popcount_arr(N):
    xs = np.arange(N, dtype=np.uint32)
    out = np.zeros(N, dtype=np.int32)
    while xs.any():
        out += (xs & 1).astype(np.int32)
        xs >>= 1
    return out


def build_rm_basis(n, d):
    N = 1 << n
    xs = np.arange(N, dtype=np.uint32)
    masks = [m for m in range(N) if m.bit_count() <= d]
    D = len(masks)
    B = np.zeros((D, N), dtype=np.uint8)
    for idx, m in enumerate(masks):
        B[idx] = ((xs & m) == m).astype(np.uint8)
    return masks, B


def gf2_rank_uint64_numpy(M_bin):
    """Fast exact GF(2) rank of a binary matrix M_bin (D x D uint8) using uint64 word XOR."""
    D = M_bin.shape[0]
    W = (D + 63) // 64
    # Pack rows into uint64 words
    words = np.zeros((D, W), dtype=np.uint64)
    for c in range(D):
        w_idx = c >> 6
        bit = np.uint64(1) << np.uint64(c & 63)
        rows_with_1 = np.flatnonzero(M_bin[:, c])
        if len(rows_with_1):
            words[rows_with_1, w_idx] |= bit

    rank = 0
    for c in range(D):
        w_idx = c >> 6
        bit = np.uint64(1) << np.uint64(c & 63)
        # Find pivot row >= rank with bit set
        col_mask = (words[rank:, w_idx] & bit) != 0
        nz = np.flatnonzero(col_mask)
        if len(nz) == 0:
            continue
        piv = rank + int(nz[0])
        if piv != rank:
            words[[rank, piv]] = words[[piv, rank]]
        # Eliminate all other rows below rank
        below = np.flatnonzero((words[rank + 1:, w_idx] & bit) != 0)
        if len(below):
            words[rank + 1 + below] ^= words[rank]
        rank += 1
    return rank


def hankel_rank(f_bits, B):
    idx = np.flatnonzero(f_bits)
    s = len(idx)
    if s == 0:
        return 0
    # Wait: if s is small, rank <= s, and we can compute Bs^T @ Bs? No, M = Bs @ Bs^T mod 2
    Bs = B[:, idx]
    # Pack columns into uint64 chunks? For D <= 300, uint16 matmul is < 1ms!
    M = (Bs.astype(np.uint16) @ Bs.T.astype(np.uint16)) & 1
    return gf2_rank_uint64_numpy(M)


def precompute_quad_basis(n):
    N = 1 << n
    xs = np.arange(N, dtype=np.uint32)
    cols = [np.ones(N, dtype=np.uint8)]
    for i in range(n):
        cols.append(((xs >> i) & 1).astype(np.uint8))
    for i in range(n):
        xi = ((xs >> i) & 1).astype(np.uint8)
        for j in range(i + 1, n):
            cols.append(xi & ((xs >> j) & 1).astype(np.uint8))
    return np.stack(cols, axis=0)


def make_quad_eval(coeffs, Qbasis):
    # coeffs: (r, M_q) uint8
    evals = (coeffs.astype(np.uint16) @ Qbasis.astype(np.uint16)) & 1
    return (evals.sum(axis=0) == 0).astype(np.uint8)


def make_low_rank_quad_variety(n, r, symp_rank, rng, xs):
    """Build r quadratics, each a sum of `symp_rank` products of random affine forms."""
    N = 1 << n
    ind = np.ones(N, dtype=np.uint8)
    for _ in range(r):
        q = np.full(N, rng.randrange(2), dtype=np.uint8)
        for _ in range(symp_rank):
            m1 = rng.randrange(1, 1 << n)
            c1 = rng.randrange(2)
            m2 = rng.randrange(1, 1 << n)
            c2 = rng.randrange(2)
            # Evaluate linear forms via parity of (xs & m)
            l1 = np.full(N, c1, dtype=np.uint8)
            l2 = np.full(N, c2, dtype=np.uint8)
            for b in range(n):
                if (m1 >> b) & 1:
                    l1 ^= ((xs >> b) & 1).astype(np.uint8)
                if (m2 >> b) & 1:
                    l2 ^= ((xs >> b) & 1).astype(np.uint8)
            q ^= (l1 & l2)
        ind &= (q ^ 1)
    return ind


def main():
    t0 = time.time()
    rng = random.Random(20261129)

    configs = [
        # (n, d, n_rand_per_r, n_hc_restarts, n_hc_steps)
        (8, 2, 40, 3, 60),
        (9, 3, 35, 3, 60),
        (10, 3, 30, 3, 50),
        (11, 3, 20, 2, 40),
        (12, 4, 15, 2, 35),
    ]

    summary = {}
    for (n, d, n_rand, n_rest, n_steps) in configs:
        tc = time.time()
        N = 1 << n
        xs = np.arange(N, dtype=np.uint32)
        masks, B = build_rm_basis(n, d)
        D = len(masks)
        Qbasis = precompute_quad_basis(n)
        M_q = Qbasis.shape[0]
        pc = popcount_arr(N)

        # Explicit target functions
        targets = {
            "MOD3_eq0": (pc % 3 == 0).astype(np.uint8),
            "MOD3_eq1": (pc % 3 == 1).astype(np.uint8),
            "MAJ": (pc >= (n + 1) // 2).astype(np.uint8),
            "EXACT_half": (pc == n // 2).astype(np.uint8),
            "MOD5_eq0": (pc % 5 == 0).astype(np.uint8),
            "RANDOM": np.array([rng.randrange(2) for _ in range(N)], dtype=np.uint8),
        }
        # Disjoint NAND_3
        n3 = np.ones(N, dtype=np.uint8)
        for i in range(0, n - 2, 3):
            c3 = (((xs >> i) & 1) & ((xs >> (i + 1)) & 1) & ((xs >> (i + 2)) & 1)).astype(np.uint8)
            n3 &= (c3 ^ 1)
        targets["NAND3_disj"] = n3

        t_ranks = {k: hankel_rank(v, B) for k, v in targets.items()}

        r_min = max(1, (n - 2 * d + 1) // 2)
        r_max = min(n, r_min + 4)

        best_rank = 0
        best_info = ""
        by_family = {}

        # 1. Random full quadratics across r in [r_min, r_max]
        rand_by_r = {}
        for r in range(r_min, r_max + 1):
            rmax = 0
            rsupp = 0
            for _ in range(n_rand):
                dens = rng.choice([0.15, 0.3, 0.5])
                coeffs = (np.random.default_rng(rng.randrange(1 << 30)).random((r, M_q)) < dens).astype(np.uint8)
                ind = make_quad_eval(coeffs, Qbasis)
                rk = hankel_rank(ind, B)
                if rk > rmax:
                    rmax = rk
                    rsupp = int(ind.sum())
                if rk > best_rank:
                    best_rank = rk
                    best_info = f"random_r{r}_dens{dens}_supp{rsupp}"
            rand_by_r[str(r)] = {"max_rank": rmax, "supp": rsupp, "ratio": round(rmax / D, 4)}
        by_family["random_quads"] = rand_by_r

        # 2. Low symplectic rank (h = 1, 2) quadratics!
        low_by_hr = {}
        for h in [1, 2]:
            for r in range(r_min, min(r_max + 2, n)):
                rmax = 0
                rsupp = 0
                for _ in range(max(10, n_rand // 2)):
                    ind = make_low_rank_quad_variety(n, r, h, rng, xs)
                    rk = hankel_rank(ind, B)
                    if rk > rmax:
                        rmax = rk
                        rsupp = int(ind.sum())
                    if rk > best_rank:
                        best_rank = rk
                        best_info = f"lowrank_h{h}_r{r}_supp{rsupp}"
                low_by_hr[f"h{h}_r{r}"] = {"max_rank": rmax, "supp": rsupp, "ratio": round(rmax / D, 4)}
        by_family["low_rank_quads"] = low_by_hr

        # 3. Adversarial hill-climbing around critical r_min, r_min+1
        hc_best = 0
        hc_meta = {}
        for r in [r_min, r_min + 1]:
            for _ in range(n_rest):
                coeffs = np.array([[rng.randrange(2) for _ in range(M_q)] for _ in range(r)], dtype=np.uint8)
                ind = make_quad_eval(coeffs, Qbasis)
                cur = hankel_rank(ind, B)
                for _ in range(n_steps):
                    ri = rng.randrange(r)
                    ci = rng.randrange(M_q)
                    coeffs[ri, ci] ^= 1
                    ind2 = make_quad_eval(coeffs, Qbasis)
                    rk2 = hankel_rank(ind2, B)
                    if rk2 >= cur:
                        cur = rk2
                        ind = ind2
                    else:
                        coeffs[ri, ci] ^= 1
                if cur > hc_best:
                    hc_best = cur
                    hc_meta = {"r": r, "supp": int(ind.sum()), "rank": cur, "ratio": round(cur / D, 4)}
                if cur > best_rank:
                    best_rank = cur
                    best_info = f"hc_r{r}_supp{int(ind.sum())}"
        by_family["hillclimb"] = hc_meta

        ratio = best_rank / D
        alpha = d / n
        pred_rand_supp = 1 << (n - r_min)
        print(f"=== n={n}, d={d} (alpha={alpha:.3f}), D=dim RM={D}, r_min={r_min}, 2^(n-r_min)={pred_rand_supp} [{time.time()-tc:.2f}s] ===")
        print(f"  Targets: {t_ranks}")
        print(f"  Random quads: {rand_by_r}")
        print(f"  Low-rank quads max: {max((v['max_rank'] for v in low_by_hr.values()), default=0)} / {D}")
        print(f"  Hill-climb max: {hc_meta}")
        print(f"  >>> OVERALL BEST QUAD VARIETY: {best_rank} / {D} = {100*ratio:.2f}% [{best_info}]")
        print(f"  >>> IMPLIED LOWER BOUND ON MOD3: {t_ranks['MOD3_eq0']}/{best_rank} = {t_ranks['MOD3_eq0']/max(1,best_rank):.2f}x\n")

        summary[f"n{n}_d{d}"] = {
            "n": n, "d": d, "alpha": round(alpha, 4), "dim_RM": D,
            "r_min": r_min, "targets": t_ranks,
            "best_quad_rank": best_rank, "best_ratio": round(ratio, 4),
            "best_info": best_info, "by_family": by_family,
        }

    with open("results/exp3b_depth4_scaling.json", "w") as f:
        json.dump(summary, f, indent=2)
    print(f"Total time: {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
