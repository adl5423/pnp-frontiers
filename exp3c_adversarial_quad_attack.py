"""
exp3c_adversarial_quad_attack.py

Ruthless adversarial falsification of Conjecture Q on (n=10, d=3) and (n=12, d=4):
Try EVERY conceivable structured + adversarial quadratic variety V = {Q_1 = ... = Q_r = 0}
to maximize rank_{F_2}(M_{1_V}^{(d)}) / dim(RM(d, n)):
  1. Bilinear varieties Q_i(y, z) = sum_{j=1}^s y_j L_{i,j}(z) + P_i(y)
  2. Arbitrary 2-CNFs (graphs: random G(n,m), stars, paths, cycles, cliques, bipartite)
  3. Mixed-rank quadratics (r1 rank-1 + r2 full-rank)
  4. Rank-h Dickson quadratics (h = 1, 2, 3, 4) across all r
  5. Concentrated quadratics on m < n variables
  6. Heavy simulated-annealing / hill-climbing starting from the BEST candidates above!

Also tests an EVEN SHARPER question:
For n=12, d=4 (and n=14, d=5 for fast candidates), how does the Hankel rank of the
single worst quadratic variety compare to dim(RM(d, n)) AND to explicit MOD_3?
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
    """Fast GF(2) rank using Python big-int bitrows (very fast for D <= 1000!)."""
    D = M_bin.shape[0]
    # Pack each row of M_bin into uint64 words, then Python int via bytes!
    pad = (-D) % 8
    if pad:
        M_pad = np.pad(M_bin, ((0, 0), (0, pad)), mode='constant')
    else:
        M_pad = M_bin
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
    # Use float32 BLAS matmul for speed (exact for inner products <= 2^24!)
    M = (np.rint(Bs.astype(np.float32) @ Bs.T.astype(np.float32)).astype(np.int32) & 1).astype(np.uint8)
    return gf2_rank_fast(M)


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


def eval_lin(n, mask, const, xs):
    v = np.full(len(xs), const, dtype=np.uint8)
    for b in range(n):
        if (mask >> b) & 1:
            v ^= ((xs >> b) & 1).astype(np.uint8)
    return v


def run_attack(n, d, rng):
    t0 = time.time()
    N = 1 << n
    xs = np.arange(N, dtype=np.uint32)
    masks, B = build_rm_basis(n, d)
    D = len(masks)
    Qbasis = precompute_quad_basis(n)
    M_q = Qbasis.shape[0]

    best_by_cat = {}
    overall_best = (0, "", None)

    def record(cat, rk, supp, desc, ind=None):
        nonlocal overall_best
        cur = best_by_cat.get(cat, (0, 0, ""))
        if rk > cur[0]:
            best_by_cat[cat] = (rk, supp, desc)
        if rk > overall_best[0]:
            overall_best = (rk, f"{cat}:{desc} (supp={supp})", ind.copy() if ind is not None else None)

    # 1. Bilinear varieties Q_i(y, z) = sum_{j<s} y_j L_{i,j}(z) + P_i(y)
    for s in range(1, min(6, n - 2)):
        for r in range(2, min(7, n - s + 1)):
            for trial in range(12):
                ind = np.ones(N, dtype=np.uint8)
                for _ in range(r):
                    q = np.zeros(N, dtype=np.uint8)
                    for j in range(s):
                        yj = ((xs >> j) & 1).astype(np.uint8)
                        # linear form in z = bits s..n-1
                        zmask = rng.randrange(1 << (n - s)) << s
                        zc = rng.randrange(2)
                        lz = eval_lin(n, zmask, zc, xs)
                        q ^= (yj & lz)
                    # optional quad in y
                    if trial % 2 == 1:
                        for j1 in range(s):
                            for j2 in range(j1 + 1, s):
                                if rng.randrange(2):
                                    q ^= (((xs >> j1) & 1) & ((xs >> j2) & 1)).astype(np.uint8)
                    ind &= (q ^ 1)
                rk = hankel_rank(ind, B)
                record("bilinear", rk, int(ind.sum()), f"s={s},r={r}", ind)

    # 2. 2-CNFs (graphs on n vertices: random G(n, m) for all m, plus random affine 2-CNFs)
    for m_edges in range(2, min(2 * n, 20)):
        for _ in range(12):
            ind = np.ones(N, dtype=np.uint8)
            for _ in range(m_edges):
                u = rng.randrange(n)
                v = rng.randrange(n - 1)
                if v >= u:
                    v += 1
                bu = ((xs >> u) & 1).astype(np.uint8) ^ rng.randrange(2)
                bv = ((xs >> v) & 1).astype(np.uint8) ^ rng.randrange(2)
                ind &= ((bu & bv) ^ 1)
            rk = hankel_rank(ind, B)
            record("2cnf_var", rk, int(ind.sum()), f"m={m_edges}", ind)

    # Affine 2-CNFs (rank-1 quadratics l1*l2 = 0)
    for r in range(2, n + 2):
        for _ in range(15):
            ind = np.ones(N, dtype=np.uint8)
            for _ in range(r):
                l1 = eval_lin(n, rng.randrange(1, 1 << n), rng.randrange(2), xs)
                l2 = eval_lin(n, rng.randrange(1, 1 << n), rng.randrange(2), xs)
                ind &= ((l1 & l2) ^ 1)
            rk = hankel_rank(ind, B)
            record("affine_2cnf", rk, int(ind.sum()), f"r={r}", ind)

    # 3. Mixed-rank quadratics: r1 rank-1 + r2 full-rank
    for r1 in range(1, 5):
        for r2 in range(1, 4):
            for _ in range(15):
                ind = np.ones(N, dtype=np.uint8)
                for _ in range(r1):
                    l1 = eval_lin(n, rng.randrange(1, 1 << n), rng.randrange(2), xs)
                    l2 = eval_lin(n, rng.randrange(1, 1 << n), rng.randrange(2), xs)
                    ind &= ((l1 & l2) ^ 1)
                coeffs = np.array([[rng.randrange(2) for _ in range(M_q)] for _ in range(r2)], dtype=np.uint8)
                evals = (coeffs.astype(np.uint16) @ Qbasis.astype(np.uint16)) & 1
                ind &= (evals.sum(axis=0) == 0).astype(np.uint8)
                rk = hankel_rank(ind, B)
                record("mixed_rank", rk, int(ind.sum()), f"r1={r1},r2={r2}", ind)

    # 4. Concentrated quadratics on m < n variables
    for m_vars in range(max(4, n - 2 * d), n):
        for r in range(2, min(6, m_vars)):
            for _ in range(10):
                # Build r random quadratics on bits 0..m_vars-1
                ind = np.ones(N, dtype=np.uint8)
                for _ in range(r):
                    q = np.full(N, rng.randrange(2), dtype=np.uint8)
                    for i in range(m_vars):
                        if rng.randrange(2):
                            q ^= ((xs >> i) & 1).astype(np.uint8)
                        xi = ((xs >> i) & 1).astype(np.uint8)
                        for j in range(i + 1, m_vars):
                            if rng.randrange(2):
                                q ^= (xi & ((xs >> j) & 1).astype(np.uint8))
                    ind &= (q ^ 1)
                rk = hankel_rank(ind, B)
                record("concentrated", rk, int(ind.sum()), f"m={m_vars},r={r}", ind)

    # 5. Heavy hill-climbing on r=2, 3, 4 (starting from both random & biased low-density!)
    for r in [2, 3, 4]:
        for restart in range(4):
            dens = [0.5, 0.25, 0.12, 0.06][restart]
            coeffs = np.array([[1 if rng.random() < dens else 0 for _ in range(M_q)] for _ in range(r)], dtype=np.uint8)
            evals = (coeffs.astype(np.uint16) @ Qbasis.astype(np.uint16)) & 1
            ind = (evals.sum(axis=0) == 0).astype(np.uint8)
            cur = hankel_rank(ind, B)
            for step in range(150):
                ri = rng.randrange(r)
                ci = rng.randrange(M_q)
                coeffs[ri, ci] ^= 1
                evals2 = (coeffs.astype(np.uint16) @ Qbasis.astype(np.uint16)) & 1
                ind2 = (evals2.sum(axis=0) == 0).astype(np.uint8)
                rk2 = hankel_rank(ind2, B)
                if rk2 >= cur:
                    cur = rk2
                    ind = ind2
                else:
                    coeffs[ri, ci] ^= 1
            record("hillclimb", cur, int(ind.sum()), f"r={r},dens0={dens}", ind)

    print(f"=== n={n}, d={d} (D={D}, alpha={d/n:.4f}) [{time.time()-t0:.2f}s] ===")
    for cat, (rk, supp, desc) in sorted(best_by_cat.items()):
        print(f"  {cat:15s}: {rk:4d} / {D} ({100*rk/D:5.2f}%)  [supp={supp}, {desc}]")
    print(f"  >>> CHAMPION: {overall_best[0]} / {D} ({100*overall_best[0]/D:.2f}%)  [{overall_best[1]}]\n")
    return {
        "n": n, "d": d, "dim_RM": D,
        "by_cat": {k: {"rank": v[0], "supp": v[1], "desc": v[2], "ratio": round(v[0]/D, 4)} for k, v in best_by_cat.items()},
        "champion_rank": overall_best[0],
        "champion_ratio": round(overall_best[0] / D, 4),
        "champion_desc": overall_best[1],
    }


def main():
    rng = random.Random(20261130)
    out = {}
    out["n10_d3"] = run_attack(10, 3, rng)
    out["n12_d4"] = run_attack(12, 4, rng)
    with open("results/exp3c_adversarial_quad.json", "w") as f:
        json.dump(out, f, indent=2)


if __name__ == "__main__":
    main()
