"""
exp3d_n13_n14_scaling.py

Check the exact scaling of Conjecture Q at (n=13, d=4) [D=1093] and (n=14, d=5) [D=3473]
vs. explicit targets (MOD_3, MAJ), plus check the exact Hilbert-series prediction!
"""

import json
import math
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


def gf2_rank_fast(M_bin):
    D = M_bin.shape[0]
    pad = (-D) % 8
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
    for i in range(n):
        cols.append(((xs >> i) & 1).astype(np.uint8))
    for i in range(n):
        xi = ((xs >> i) & 1).astype(np.uint8)
        for j in range(i + 1, n):
            cols.append(xi & ((xs >> j) & 1).astype(np.uint8))
    return np.stack(cols, axis=0)


def hilbert_ci_bound(n, d, r):
    """Sum_{k=0}^d max(0, [t^k] (1+t)^n (1-t^2)^r)."""
    # Compute polynomial (1+t)^n (1-t^2)^r up to degree d
    coeffs = [math.comb(n, k) for k in range(d + 1)]
    for _ in range(r):
        new_c = coeffs[:]
        for k in range(2, d + 1):
            new_c[k] -= coeffs[k - 2]
        coeffs = new_c
    return sum(max(0, c) for c in coeffs), coeffs


def test_point(n, d, r_list, trials_per_r, rng):
    t0 = time.time()
    N = 1 << n
    masks, B = build_rm_basis(n, d)
    D = len(masks)
    Qbasis = precompute_quad_basis(n)
    M_q = Qbasis.shape[0]
    pc = popcount_arr(N)

    t_ranks = {}
    for name, f in [
        ("MOD3_eq0", (pc % 3 == 0).astype(np.uint8)),
        ("MOD3_eq1", (pc % 3 == 1).astype(np.uint8)),
        ("MOD3_eq2", (pc % 3 == 2).astype(np.uint8)),
        ("MAJ", (pc >= (n + 1) // 2).astype(np.uint8)),
    ]:
        t_ranks[name] = hankel_rank(f, B)

    by_r = {}
    best_all = 0
    for r in r_list:
        rmax = 0
        rsupp = 0
        for _ in range(trials_per_r):
            dens = rng.choice([0.2, 0.5])
            coeffs = (np.random.default_rng(rng.randrange(1 << 30)).random((r, M_q)) < dens).astype(np.uint8)
            evals = (coeffs.astype(np.uint16) @ Qbasis.astype(np.uint16)) & 1
            ind = (evals.sum(axis=0) == 0).astype(np.uint8)
            rk = hankel_rank(ind, B)
            if rk > rmax:
                rmax = rk
                rsupp = int(ind.sum())
        h_sum, h_vec = hilbert_ci_bound(n, d, r)
        by_r[str(r)] = {
            "max_rank": rmax, "supp": rsupp,
            "ratio": round(rmax / D, 4),
            "hilbert_ci_sum": h_sum,
            "expected_supp": N // (1 << r),
        }
        best_all = max(best_all, rmax)

    print(f"=== n={n}, d={d} (alpha={d/n:.4f}, D={D}) [{time.time()-t0:.2f}s] ===")
    print(f"  Targets: {t_ranks}")
    for r_str, info in by_r.items():
        print(f"  r={r_str}: max_rank={info['max_rank']:4d} ({100*info['ratio']:5.2f}%)  "
              f"supp={info['supp']:4d} (E[supp]={info['expected_supp']:4d})  "
              f"hilbert_CI={info['hilbert_ci_sum']:4d}")
    best_mod3 = max(t_ranks["MOD3_eq0"], t_ranks["MOD3_eq1"], t_ranks["MOD3_eq2"])
    print(f"  >>> CHAMPION RATIO: {best_all}/{D} = {100*best_all/D:.2f}%, "
          f"MOD3_best/CHAMP = {best_mod3}/{best_all} = {best_mod3/max(1,best_all):.2f}x\n")
    return {"n": n, "d": d, "D": D, "targets": t_ranks, "by_r": by_r,
            "best_quad": best_all, "best_ratio": round(best_all / D, 4)}


def main():
    rng = random.Random(20261201)
    out = {}
    out["n13_d4"] = test_point(13, 4, [2, 3, 4, 5], 12, rng)
    out["n14_d5"] = test_point(14, 5, [2, 3, 4], 4, rng)
    with open("results/exp3d_n13_n14.json", "w") as f:
        json.dump(out, f, indent=2)


if __name__ == "__main__":
    main()
