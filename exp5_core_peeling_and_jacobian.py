"""
exp5_core_peeling_and_jacobian.py

Deep structural probe of Conjecture Q (Unrestricted Depth-4 Sigma-Pi-Sigma-Pi_2(F_2)):
Goal: Discover the EXACT structural mechanism that caps rank_{F_2}(M_{1_V}^{(d)})
for ALL quadratic varieties V = {Q_1 = ... = Q_t = 0} on F_2^n — specifically
investigating why dense quadratic varieties (|V| >> 2^{n-t}) ALWAYS have low Hankel rank!

We test on n = 8, 10, 12:
1. Build a rich zoo of adversarial dense quadratic varieties where |V| >> 2^{n-t}:
   - Bilinear varieties Q_i(y, z) = sum_{j<h} y_j L_{i,j}(z)
   - "Perturbed" bilinear varieties (bilinear + small random quad in z)
   - Low-rank spaces of alternating matrices (block-diagonal, 3x3 skew blocks, etc.)
   - Adversarial hill-climb maximizing:
       (a) |V| subject to min_{Q != 0} srank(Q) >= h_min!
       (b) rank_{F_2}(M_{1_V}^{(d)}) / 2^{n - t} (trying to beat the random-variety support 2^{n-t}!)
2. For each champion variety V, inspect:
   - Exact support |V| vs 2^{n-t}
   - Exact Hankel rank rank(M_{1_V}^{(d)}) vs dim RM(d, n) and vs 2^{n-t}
   - Minimum symplectic rank min_{lambda != 0} srank(lambda . Q)
   - Distribution of Jacobian rank r(x) = rank(L(x)) on x in V!
   - What happens when we split V by Jacobian rank: V_low = {x in V : r(x) <= k} vs V_high = {x in V : r(x) > k}!
"""

import json
import math
import os
import random
import time
import numpy as np


def build_rm_basis(n, d):
    N = 1 << n
    xs = np.arange(N, dtype=np.uint32)
    masks = [m for m in range(N) if m.bit_count() <= d]
    D = len(masks)
    B = np.zeros((D, N), dtype=np.uint8)
    for idx, m in enumerate(masks):
        B[idx] = ((xs & m) == m).astype(np.uint8)
    return masks, B


def gf2_rank_fast(M_bin):
    D = M_bin.shape[0]
    if D == 0:
        return 0
    C = M_bin.shape[1]
    pad = (-C) % 8
    M_pad = np.pad(M_bin, ((0, 0), (0, pad)), mode='constant') if pad else M_bin
    packed = np.packbits(M_pad, axis=1, bitorder='little')
    basis = {}
    for i in range(D):
        v = int.from_bytes(packed[i].tobytes(), 'little')
        while v:
            msb = v.bit_length() - 1
            b = basis.get(msb)
            if b is not None:
                v ^= b
            else:
                basis[msb] = v
                break
    return len(basis)


def hankel_rank(f_bits, B):
    idx = np.flatnonzero(f_bits)
    if len(idx) == 0:
        return 0
    Bs = B[:, idx]
    M = (np.rint(Bs.astype(np.float32) @ Bs.T.astype(np.float32)).astype(np.int32) & 1).astype(np.uint8)
    return gf2_rank_fast(M)


def precompute_quad_basis(n):
    N = 1 << n
    xs = np.arange(N, dtype=np.uint32)
    cols = [np.ones(N, dtype=np.uint8)]
    pairs = []
    for i in range(n):
        cols.append(((xs >> i) & 1).astype(np.uint8))
    for i in range(n):
        xi = ((xs >> i) & 1).astype(np.uint8)
        for j in range(i + 1, n):
            cols.append(xi & ((xs >> j) & 1).astype(np.uint8))
            pairs.append((i, j))
    return np.stack(cols, axis=0), pairs


def quad_to_alt_matrix(n, coeff_row, pairs):
    """Return n x n alternating matrix B_Q over F_2 for quadratic coeff_row."""
    A = np.zeros((n, n), dtype=np.uint8)
    offset = 1 + n
    for idx, (i, j) in enumerate(pairs):
        if coeff_row[offset + idx]:
            A[i, j] = 1
            A[j, i] = 1
    return A


def min_symp_rank(n, coeffs, pairs):
    """Exact minimum symplectic rank (= rank(B_Q)/2) over all nonzero linear combinations of rows."""
    t = coeffs.shape[0]
    mats = [quad_to_alt_matrix(n, coeffs[i], pairs) for i in range(t)]
    best = n
    for mask in range(1, 1 << t):
        A = np.zeros((n, n), dtype=np.uint8)
        for i in range(t):
            if (mask >> i) & 1:
                A ^= mats[i]
        rk = gf2_rank_fast(A) // 2
        if rk < best:
            best = rk
            if best == 0:
                return 0
    return best


def jacobian_ranks_on_V(n, coeffs, pairs, ind):
    """For each x in V, compute rank(L(x)) where row i of L(x) is B_{Q_i} @ x."""
    t = coeffs.shape[0]
    mats = np.stack([quad_to_alt_matrix(n, coeffs[i], pairs) for i in range(t)], axis=0)  # (t, n, n)
    idx = np.flatnonzero(ind)
    # Build bit vectors for x in V
    X = np.array([[(int(x) >> b) & 1 for b in range(n)] for x in idx], dtype=np.uint8)  # (|V|, n)
    # L(x)[i, :] = (mats[i] @ x) mod 2
    hist = {}
    ranks = np.zeros(len(idx), dtype=np.int32)
    for k_i, xv in enumerate(X):
        Lx = (mats @ xv) & 1  # (t, n)
        rk = gf2_rank_fast(Lx)
        ranks[k_i] = rk
        hist[rk] = hist.get(rk, 0) + 1
    return idx, ranks, hist


def eval_variety(coeffs, Qbasis):
    evals = (coeffs.astype(np.uint16) @ Qbasis.astype(np.uint16)) & 1
    return (evals.sum(axis=0) == 0).astype(np.uint8)


def run_probe(n, d, t_list, rng):
    t0 = time.time()
    N = 1 << n
    masks, B = build_rm_basis(n, d)
    D = len(masks)
    Qbasis, pairs = precompute_quad_basis(n)
    M_q = Qbasis.shape[0]

    print(f"\n================ n={n}, d={d} (D={D}, alpha={d/n:.3f}) ================")
    out = {"n": n, "d": d, "D": D, "by_t": {}}

    for t in t_list:
        expected_supp = N // (1 << t)
        best_rank = 0
        best_coeffs = None
        best_ind = None
        best_label = ""

        # Also track: highest-support variety with min_symp_rank >= 2!
        best_dense_h2 = (0, 0, None, None)  # (supp, hankel_rk, coeffs, ind)

        # 1. Random trials
        for _ in range(80):
            dens = rng.choice([0.1, 0.25, 0.5])
            coeffs = (np.random.default_rng(rng.randrange(1 << 30)).random((t, M_q)) < dens).astype(np.uint8)
            ind = eval_variety(coeffs, Qbasis)
            supp = int(ind.sum())
            rk = hankel_rank(ind, B)
            if rk > best_rank:
                best_rank = rk
                best_coeffs = coeffs.copy()
                best_ind = ind.copy()
                best_label = f"rand_dens{dens}"
            if supp > best_dense_h2[0] and min_symp_rank(n, coeffs, pairs) >= 2:
                best_dense_h2 = (supp, rk, coeffs.copy(), ind.copy())

        # 2. Hill-climb maximizing HANKEL RANK
        for restart in range(3):
            coeffs = np.array([[rng.randrange(2) for _ in range(M_q)] for _ in range(t)], dtype=np.uint8)
            ind = eval_variety(coeffs, Qbasis)
            cur = hankel_rank(ind, B)
            for _ in range(120):
                ri = rng.randrange(t)
                ci = rng.randrange(M_q)
                coeffs[ri, ci] ^= 1
                ind2 = eval_variety(coeffs, Qbasis)
                rk2 = hankel_rank(ind2, B)
                if rk2 >= cur:
                    cur = rk2
                    ind = ind2
                else:
                    coeffs[ri, ci] ^= 1
            if cur > best_rank:
                best_rank = cur
                best_coeffs = coeffs.copy()
                best_ind = ind.copy()
                best_label = "hc_hankel"

        # 3. Hill-climb maximizing SUPPORT |V| subject to min_symp_rank >= 2!
        for restart in range(4):
            # Start from a random bilinear variety with h = 2!
            coeffs = np.zeros((t, M_q), dtype=np.uint8)
            h_init = min(2, n // 2)
            offset = 1 + n
            for ri in range(t):
                for idx_p, (i, j) in enumerate(pairs):
                    if i < h_init and j >= h_init:
                        coeffs[ri, offset + idx_p] = rng.randrange(2)
            # Ensure min_symp_rank >= 2 by adding a tiny full-rank perturbation if needed
            if min_symp_rank(n, coeffs, pairs) < 2:
                coeffs = np.array([[rng.randrange(2) for _ in range(M_q)] for _ in range(t)], dtype=np.uint8)
            if min_symp_rank(n, coeffs, pairs) >= 2:
                ind = eval_variety(coeffs, Qbasis)
                cur_s = int(ind.sum())
                for _ in range(150):
                    ri = rng.randrange(t)
                    ci = rng.randrange(M_q)
                    coeffs[ri, ci] ^= 1
                    ind2 = eval_variety(coeffs, Qbasis)
                    s2 = int(ind2.sum())
                    if s2 >= cur_s and min_symp_rank(n, coeffs, pairs) >= 2:
                        cur_s = s2
                        ind = ind2
                    else:
                        coeffs[ri, ci] ^= 1
                if cur_s > best_dense_h2[0]:
                    rk_d = hankel_rank(ind, B)
                    best_dense_h2 = (cur_s, rk_d, coeffs.copy(), ind.copy())

        msr_champ = min_symp_rank(n, best_coeffs, pairs)
        _, _, jhist_champ = jacobian_ranks_on_V(n, best_coeffs, pairs, best_ind)
        supp_champ = int(best_ind.sum())

        print(f"  t={t} (E[supp]=2^(n-t)={expected_supp}):")
        print(f"    Hankel champion: rank={best_rank}/{D} ({100*best_rank/D:.1f}%), "
              f"supp={supp_champ} ({supp_champ/expected_supp:.2f}x E[supp]), "
              f"min_srank={msr_champ}, Jac_hist={dict(sorted(jhist_champ.items()))} [{best_label}]")

        if best_dense_h2[2] is not None:
            dsupp, drk, dcoeffs, dind = best_dense_h2
            didx, dranks, djhist = jacobian_ranks_on_V(n, dcoeffs, pairs, dind)
            # Check Hankel rank of low-Jacobian vs high-Jacobian slice!
            f_low = np.zeros(N, dtype=np.uint8)
            f_high = np.zeros(N, dtype=np.uint8)
            for xi, rk_j in zip(didx, dranks):
                if rk_j <= t - 1:
                    f_low[xi] = 1
                else:
                    f_high[xi] = 1
            rk_low = hankel_rank(f_low, B)
            rk_high = hankel_rank(f_high, B)
            print(f"    Densest (srank>=2) variety: supp={dsupp} ({dsupp/expected_supp:.2f}x E[supp]), "
                  f"HANKEL_RANK={drk}/{D} ({100*drk/D:.1f}%), "
                  f"Jac_hist={dict(sorted(djhist.items()))}")
            print(f"      Split by Jac rank (<t vs =t): low_supp={int(f_low.sum())} (rk={rk_low}), "
                  f"high_supp={int(f_high.sum())} (rk={rk_high})")
            out["by_t"][str(t)] = {
                "expected_supp": expected_supp,
                "champ_rank": best_rank, "champ_supp": supp_champ,
                "champ_min_srank": msr_champ, "champ_jac_hist": {str(k): v for k, v in sorted(jhist_champ.items())},
                "dense_h2_supp": dsupp, "dense_h2_rank": drk,
                "dense_h2_jac_hist": {str(k): v for k, v in sorted(djhist.items())},
                "dense_h2_low_supp": int(f_low.sum()), "dense_h2_low_rk": rk_low,
                "dense_h2_high_supp": int(f_high.sum()), "dense_h2_high_rk": rk_high,
            }
    print(f"  [Elapsed {time.time()-t0:.2f}s]")
    return out


def main():
    rng = random.Random(20261202)
    res = {}
    res["n8_d2"] = run_probe(8, 2, [2, 3, 4], rng)
    res["n10_d3"] = run_probe(10, 3, [2, 3, 4], rng)
    res["n12_d4"] = run_probe(12, 4, [3, 4], rng)
    os.makedirs("results", exist_ok=True)
    with open("results/exp5_core_peeling.json", "w") as f:
        json.dump(res, f, indent=2)


if __name__ == "__main__":
    main()
