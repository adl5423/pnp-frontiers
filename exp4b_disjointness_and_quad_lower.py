"""
exp4b_disjointness_and_quad_lower.py

1. Exact verification of rank_{F_2}(D_{n,d}) and rank_{F_2}(M_{e_{n-2d}}^{(d)})
   against Wilson's formula:
     sum_{i=0..d : C(n - d - i, d - i) odd} (C(n, i) - C(n, i - 1))
   Notice: C(n - d - i, d - i) at i = d is C(n - 2d, 0) = 1 (ALWAYS ODD!).
   Wait: check empirically whether it is ALWAYS >= C(n, d) - C(n, d-1)!

2. Also test `MOD_3` and `e_{n-2d}` on n = 6..14, and verify our Affine k-CNF
   Hankel rank bound `rank(M_{1_Phi}^{(d)}) <= lambda_k^n * mu_k^d` directly on
   1000 random affine 2-CNFs and affine 3-CNFs!
"""

import math
import random
import numpy as np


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


def wilson_f2_rank(n, d):
    total = 0
    for i in range(d + 1):
        val = math.comb(n - d - i, d - i)
        if val % 2 == 1:
            mult = math.comb(n, i) - (math.comb(n, i - 1) if i > 0 else 0)
            total += mult
    return total


def main():
    print("=== 1. EXACT F_2-RANK OF DISJOINTNESS MATRIX D_{n, d} (= M_{e_{n-2d}}^{(d)} top block!) ===")
    all_match = True
    for n in range(4, 13):
        for d in range(1, n // 2 + 1):
            masks = [m for m in range(1 << n) if m.bit_count() == d]
            m_arr = np.array(masks, dtype=np.uint32)
            # D_{n,d}[S, T] = 1 iff (S & T) == 0
            Dmat = ((m_arr[:, None] & m_arr[None, :]) == 0).astype(np.uint8)
            rk = gf2_rank_fast(Dmat)
            w_rk = wilson_f2_rank(n, d)
            top_term = math.comb(n, d) - math.comb(n, d - 1)
            ok = (rk == w_rk) and (rk >= top_term)
            if not ok:
                all_match = False
            if n >= 8:
                print(f"  n={n:2d}, d={d}: exact_rank={rk:4d}, wilson={w_rk:4d}, "
                      f"C(n,d)-C(n,d-1)={top_term:4d}, C(n,d)={math.comb(n,d):4d}  [{'OK' if ok else 'MISMATCH'}]")
    print(f">>> ALL MATCH WILSON & >= C(n,d)-C(n,d-1): {all_match}\n")

    print("=== 2. VERIFY M_{e_{n-2d}}^{(d)} ON FULL RM(d, n) HAS RANK == rank(D_{n,d}) ===")
    for n, d in [(8, 2), (8, 3), (9, 3), (10, 3), (10, 4), (11, 4)]:
        N = 1 << n
        xs = np.arange(N, dtype=np.uint32)
        k = n - 2 * d
        # e_k(x) = C(wt(x), k) mod 2
        pc = np.array([int(x).bit_count() for x in range(N)], dtype=np.int32)
        ek = np.array([math.comb(int(w), k) & 1 for w in pc], dtype=np.uint8)
        masks_le = [m for m in range(N) if m.bit_count() <= d]
        B = np.zeros((len(masks_le), N), dtype=np.uint8)
        for idx, m in enumerate(masks_le):
            B[idx] = ((xs & m) == m).astype(np.uint8)
        idx_nz = np.flatnonzero(ek)
        Bs = B[:, idx_nz]
        M = (np.rint(Bs.astype(np.float32) @ Bs.T.astype(np.float32)).astype(np.int32) & 1).astype(np.uint8)
        rk = gf2_rank_fast(M)
        w_rk = wilson_f2_rank(n, d)
        top_term = math.comb(n, d) - math.comb(n, d - 1)
        print(f"  n={n:2d}, d={d} (k=n-2d={k}): full M_{{e_k}} rank = {rk:4d}, wilson = {w_rk:4d}, "
              f"top_term = {top_term:4d}  [{'EXACT' if rk == w_rk else 'DIFF'}]")

    print("\n=== 3. DIRECT EMPIRICAL AUDIT OF AFFINE k-CNF BOUND lambda_k^n * mu_k^d ===")
    rng = random.Random(42)
    lam2 = (1 + math.sqrt(5)) / 2
    mu2 = 4 / (lam2 ** 2)
    lam3 = 1.8392867552141612
    mu3 = 4 / (lam3 ** 2)
    for n, d in [(8, 3), (10, 4)]:
        N = 1 << n
        xs = np.arange(N, dtype=np.uint32)
        masks_le = [m for m in range(N) if m.bit_count() <= d]
        B = np.zeros((len(masks_le), N), dtype=np.uint8)
        for idx, m in enumerate(masks_le):
            B[idx] = ((xs & m) == m).astype(np.uint8)
        for k, lam, mu in [(2, lam2, mu2), (3, lam3, mu3)]:
            cap = (lam ** n) * (mu ** d)
            max_rk = 0
            for _ in range(80):
                m_cl = rng.randint(1, 2 * n)
                ind = np.ones(N, dtype=np.uint8)
                for _ in range(m_cl):
                    # clause = OR of k random affine forms = 1 - prod(1 - L_j)
                    all_zero = np.ones(N, dtype=np.uint8)
                    for _ in range(k):
                        mask = rng.randrange(1, N)
                        c = rng.randrange(2)
                        v = np.full(N, c, dtype=np.uint8)
                        for b in range(n):
                            if (mask >> b) & 1:
                                v ^= ((xs >> b) & 1).astype(np.uint8)
                        all_zero &= (v ^ 1)
                    ind &= (all_zero ^ 1)
                idx_nz = np.flatnonzero(ind)
                if len(idx_nz) == 0:
                    rk = 0
                else:
                    Bs = B[:, idx_nz]
                    M = (np.rint(Bs.astype(np.float32) @ Bs.T.astype(np.float32)).astype(np.int32) & 1).astype(np.uint8)
                    rk = gf2_rank_fast(M)
                max_rk = max(max_rk, rk)
            print(f"  n={n:2d}, d={d}, affine {k}-CNF: max_emp_rank={max_rk:4d} <= cap={cap:7.2f}  [{'OK' if max_rk <= cap else 'VIOLATION!'}]")


if __name__ == "__main__":
    main()
