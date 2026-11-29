"""
exp3_depth4_quadratic_hankel.py

Falsification-first probe of the Level-2 (Depth-4 Sigma-Pi-Sigma-Pi_2 over F_2) wall:
Does the degree-d F_2-Hankel rank M_{1_V}^{(d)} stay strictly exponentially below
dim(RM(d, n)) = sum_{j<=d} C(n, j) for EVERY quadratic variety
    V = {x in F_2^n : Q_1(x) = ... = Q_r(x) = 0}  (deg Q_i <= 2)?

We test:
1. Exact analytic exponent calculation for disjoint NAND_2^{.r} x free^{n-2r}
   across all (alpha = d/n, rho = r/n), compared against H(alpha).
2. Exact F_2 Gaussian elimination on n = 4, 5, 6, 7, 8 for:
   - Random quadratic systems Q_1,...,Q_r (all r = 1..n)
   - Low-rank / structured / coupled quadratic systems (Dickson canonical forms,
     shared variables, triangular quadratics, Reed-Muller codewords, etc.)
   - Adversarial local search (hill-climbing on quadratic equations Q_1..Q_r)
     specifically trying to MAXIMIZE rank_{F_2}(M_{1_V}^{(d)})!
3. Compare against explicit candidate hard functions F:
   MOD_3, MAJ_n, EXACT_{n/2}, NAND_3^{.k}, cubic IP_3, and random F.
"""

import json
import math
import os
import random
import time
import numpy as np


def popcount_arr(N):
    arr = np.arange(N, dtype=np.uint32)
    out = np.zeros(N, dtype=np.int32)
    while arr.any():
        out += (arr & 1).astype(np.int32)
        arr >>= 1
    return out


def build_rm_basis(n, d):
    """Return monomial evaluation matrix B of shape (D, 2^n) over uint8 (0/1) for RM(d, n)."""
    N = 1 << n
    xs = np.arange(N, dtype=np.uint32)
    # Enumerate masks of weight <= d
    masks = [m for m in range(N) if m.bit_count() <= d]
    D = len(masks)
    B = np.zeros((D, N), dtype=np.uint8)
    for idx, m in enumerate(masks):
        # evalMon(m, x) = 1 iff (x & m) == m
        B[idx] = ((xs & m) == m).astype(np.uint8)
    return masks, B


def gf2_rank_bitpacked(mat):
    """Fast exact GF(2) rank of a 2D uint8 (0/1) matrix using Python big-int bitrows."""
    rows = []
    m, n = mat.shape
    for i in range(m):
        # Pack row i into Python int
        v = 0
        row = mat[i]
        # Use numpy nonzero for speed
        nz = np.flatnonzero(row)
        for c in nz:
            v |= 1 << int(c)
        if v:
            rows.append(v)
    basis = {}
    for v in rows:
        while v:
            msb = v.bit_length() - 1
            if msb in basis:
                v ^= basis[msb]
            else:
                basis[msb] = v
                break
    return len(basis)


def hankel_rank(f_bits, B):
    """Exact GF(2) rank of M_f[p, q] = sum_x f(x) p(x) q(x) mod 2 = (B * f) @ B^T mod 2."""
    # Only keep columns where f_bits == 1!
    idx = np.flatnonzero(f_bits)
    if len(idx) == 0:
        return 0
    Bs = B[:, idx]  # shape (D, |supp(f)|)
    M = (Bs.astype(np.uint16) @ Bs.T.astype(np.uint16)) & 1
    return gf2_rank_bitpacked(M)


def eval_quad(n, quad_mask_pairs, lin_mask, const_bit, xs):
    """Evaluate a degree-<=2 polynomial over F_2^n on all xs = 0..2^n-1."""
    val = np.full(len(xs), const_bit, dtype=np.uint8)
    for i in range(n):
        if (lin_mask >> i) & 1:
            val ^= ((xs >> i) & 1).astype(np.uint8)
    for (i, j) in quad_mask_pairs:
        val ^= (((xs >> i) & 1) & ((xs >> j) & 1)).astype(np.uint8)
    return val


def random_quad(n, rng, density=0.5):
    pairs = []
    for i in range(n):
        for j in range(i + 1, n):
            if rng.random() < density:
                pairs.append((i, j))
    lin = rng.randrange(1 << n)
    c = rng.randrange(2)
    return pairs, lin, c


def quad_variety_ind(n, quads, xs):
    ind = np.ones(len(xs), dtype=np.uint8)
    for (pairs, lin, c) in quads:
        qval = eval_quad(n, pairs, lin, c, xs)
        ind &= (qval ^ 1)
    return ind


def precompute_quad_basis(n):
    """Return array of all C(n,2) + n + 1 quadratic monomial truth tables on F_2^n."""
    N = 1 << n
    xs = np.arange(N, dtype=np.uint32)
    cols = []
    # constant
    cols.append(np.ones(N, dtype=np.uint8))
    # linear
    for i in range(n):
        cols.append(((xs >> i) & 1).astype(np.uint8))
    # quadratic
    for i in range(n):
        xi = ((xs >> i) & 1).astype(np.uint8)
        for j in range(i + 1, n):
            cols.append(xi & ((xs >> j) & 1).astype(np.uint8))
    return np.stack(cols, axis=0)  # shape (M_quad, 2^n)


def bin_ent(p):
    if p <= 0 or p >= 1:
        return 0.0
    return -p * math.log2(p) - (1 - p) * math.log2(1 - p)


def analytic_disjoint_quad_exponent(alpha):
    """
    For f = prod_{i=1}^r (1 + x_{2i-1} x_{2i}) on n vars (rho = r/n in [0, 0.5]),
    compute max_{rho} log_2(rank M_f^{(alpha*n)}) / n in the asymptotic limit.
    Basis pairs on (free n-2r, paired r): (S, alpha_vec) paired with (comp(S), dual(alpha_vec)).
    Degrees: |S| + w <= d and (n - 2r - |S|) + w <= d, where w = wt(alpha_vec) <= r.
    Let s = |S|/n in [0, 1-2*rho], u = w/n in [0, rho].
    Constraints: s + u <= alpha, (1 - 2*rho - s) + u <= alpha.
    Count exponent: (1-2*rho)*H(s/(1-2*rho)) + rho*(H(u/rho) + u/rho).
    """
    best = 0.0
    best_params = None
    for ri in range(0, 501):
        rho = 0.5 * ri / 500.0
        free = 1.0 - 2.0 * rho
        # u <= min(rho, alpha - free/2)
        u_max = min(rho, alpha - free / 2.0)
        if u_max < -1e-12:
            continue
        u_max = max(0.0, u_max)
        for ui in range(0, 201):
            u = u_max * ui / 200.0
            # s in [free - alpha + u, alpha - u] intersect [0, free]
            s_lo = max(0.0, free - alpha + u)
            s_hi = min(free, alpha - u)
            if s_lo > s_hi + 1e-12:
                continue
            # H(s/free) is maximized as close to free/2 as possible!
            if free > 1e-12:
                s_opt = min(max(free / 2.0, s_lo), s_hi)
                ent_free = free * bin_ent(s_opt / free)
            else:
                ent_free = 0.0
            if rho > 1e-12:
                ent_pair = rho * (bin_ent(u / rho) + u / rho)
            else:
                ent_pair = 0.0
            val = ent_free + ent_pair
            if val > best:
                best = val
                best_params = (rho, u)
    return best, best_params


def main():
    t0 = time.time()
    rng = random.Random(20261128)

    print("=== 1. ASYMPTOTIC DISJOINT-QUAD HANKEL EXPONENT vs H(alpha) ===")
    asymp_table = []
    for alpha in [0.20, 0.25, 0.30, 0.333333, 0.35, 0.40, 0.45, 0.48, 0.50]:
        H_a = bin_ent(alpha)
        best, params = analytic_disjoint_quad_exponent(alpha)
        gap = H_a - best
        asymp_table.append({
            "alpha": round(alpha, 6),
            "H_alpha": round(H_a, 6),
            "disjoint_quad_max_exp": round(best, 6),
            "gap": round(gap, 6),
            "best_rho": round(params[0], 4) if params else None,
            "best_u": round(params[1], 4) if params else None,
        })
        print(f"alpha={alpha:.4f}: H(alpha)={H_a:.5f}, max_disjoint_quad={best:.5f} "
              f"(gap={gap:+.5f}, rho={params[0]:.3f}, u={params[1]:.3f})")

    print("\n=== 2. EXACT EMPIRICAL PROBE ON n = 6, 7, 8 (RANDOM + STRUCTURED + HILL-CLIMB) ===")
    results = {"asymptotic_disjoint_quad": asymp_table, "empirical": {}}

    configs = [
        (6, 2, 800, 120),   # n=6, d=2: D = 1+6+15 = 22
        (7, 2, 800, 120),   # n=7, d=2: D = 1+7+21 = 29
        (8, 2, 500, 80),    # n=8, d=2: D = 1+8+28 = 37
        (8, 3, 500, 100),   # n=8, d=3: D = 1+8+28+56 = 93
    ]

    for (n, d, n_rand, n_hc_steps) in configs:
        N = 1 << n
        xs = np.arange(N, dtype=np.uint32)
        masks, B = build_rm_basis(n, d)
        D = len(masks)
        Qbasis = precompute_quad_basis(n)
        M_q = Qbasis.shape[0]
        affine_cap = math.comb(2 * d, d)

        # Explicit target functions
        pc = popcount_arr(N)
        targets = {
            "MOD3_eq0": (pc % 3 == 0).astype(np.uint8),
            "MOD3_ne0": (pc % 3 != 0).astype(np.uint8),
            "MAJ": (pc >= (n + 1) // 2).astype(np.uint8),
            "EXACT_half": (pc == n // 2).astype(np.uint8),
            "NAND3_disj": np.ones(N, dtype=np.uint8),
            "IP3_cubic": np.zeros(N, dtype=np.uint8),
            "RANDOM_fn": np.array([rng.randrange(2) for _ in range(N)], dtype=np.uint8),
        }
        for i in range(0, n - 2, 3):
            c3 = (((xs >> i) & 1) & ((xs >> (i + 1)) & 1) & ((xs >> (i + 2)) & 1)).astype(np.uint8)
            targets["NAND3_disj"] &= (c3 ^ 1)
            targets["IP3_cubic"] ^= c3

        target_ranks = {name: hankel_rank(f, B) for name, f in targets.items()}

        # Structured quadratic varieties
        best_overall = 0
        best_desc = ""
        by_r_max = {}

        # A. Disjoint NAND_2^{.r}
        for r in range(1, n // 2 + 1):
            ind = np.ones(N, dtype=np.uint8)
            for i in range(r):
                q = (((xs >> (2 * i)) & 1) & ((xs >> (2 * i + 1)) & 1)).astype(np.uint8)
                ind &= (q ^ 1)
            rk = hankel_rank(ind, B)
            by_r_max[f"disj_r{r}"] = {"rank": rk, "supp": int(ind.sum())}
            if rk > best_overall:
                best_overall = rk
                best_desc = f"disjoint_NAND2_r={r} (supp={int(ind.sum())})"

        # B. Random quadratic varieties across r = 1..n and densities
        rand_max_by_r = {}
        for r in range(1, n + 1):
            rmax = 0
            rmax_supp = 0
            for trial in range(n_rand // n + 30):
                dens = rng.choice([0.15, 0.3, 0.5])
                coeffs = np.array([[1 if rng.random() < dens else 0 for _ in range(M_q)] for _ in range(r)], dtype=np.uint8)
                # Ensure constant/linear have 0.5 prob
                for row_i in range(r):
                    for col_i in range(n + 1):
                        coeffs[row_i, col_i] = rng.randrange(2)
                evals = (coeffs.astype(np.uint16) @ Qbasis.astype(np.uint16)) & 1
                ind = (evals.sum(axis=0) == 0).astype(np.uint8)
                rk = hankel_rank(ind, B)
                if rk > rmax:
                    rmax = rk
                    rmax_supp = int(ind.sum())
                if rk > best_overall:
                    best_overall = rk
                    best_desc = f"random_r={r}_dens={dens} (supp={int(ind.sum())})"
            rand_max_by_r[str(r)] = {"max_rank": rmax, "supp_at_max": rmax_supp}

        # C. Adversarial Hill-Climbing on quadratic systems (trying to BREAK the cap!)
        hc_best = 0
        hc_best_r = 0
        hc_best_supp = 0
        for r in range(max(1, (n - 2 * d) // 2), min(n, n - d + 2)):
            for restart in range(4):
                coeffs = np.array([[rng.randrange(2) for _ in range(M_q)] for _ in range(r)], dtype=np.uint8)
                evals = (coeffs.astype(np.uint16) @ Qbasis.astype(np.uint16)) & 1
                ind = (evals.sum(axis=0) == 0).astype(np.uint8)
                cur_rk = hankel_rank(ind, B)
                for step in range(n_hc_steps):
                    ri = rng.randrange(r)
                    ci = rng.randrange(M_q)
                    coeffs[ri, ci] ^= 1
                    evals_new = (coeffs.astype(np.uint16) @ Qbasis.astype(np.uint16)) & 1
                    ind_new = (evals_new.sum(axis=0) == 0).astype(np.uint8)
                    new_rk = hankel_rank(ind_new, B)
                    if new_rk >= cur_rk:
                        cur_rk = new_rk
                        ind = ind_new
                    else:
                        coeffs[ri, ci] ^= 1
                if cur_rk > hc_best:
                    hc_best = cur_rk
                    hc_best_r = r
                    hc_best_supp = int(ind.sum())
                if cur_rk > best_overall:
                    best_overall = cur_rk
                    best_desc = f"hillclimb_r={r} (supp={int(ind.sum())})"

        print(f"\nn={n}, d={d}: dim RM(d,n) = {D}, affine cap C(2d,d) = {affine_cap}")
        print(f"  Targets: {target_ranks}")
        print(f"  Disjoint NAND2: {by_r_max}")
        print(f"  Random quad max by r: {rand_max_by_r}")
        print(f"  Adversarial hill-climb max: {hc_best} (r={hc_best_r}, supp={hc_best_supp})")
        print(f"  >>> BEST QUAD VARIETY RANK: {best_overall} / {D} ({100.0*best_overall/D:.1f}%) [{best_desc}]")

        results["empirical"][f"n{n}_d{d}"] = {
            "n": n, "d": d, "dim_RM": D, "affine_cap": affine_cap,
            "targets": target_ranks,
            "disjoint_nand2": by_r_max,
            "random_max_by_r": rand_max_by_r,
            "hillclimb_max": {"rank": hc_best, "r": hc_best_r, "supp": hc_best_supp},
            "best_overall_quad_rank": best_overall,
            "best_overall_ratio": round(best_overall / D, 4),
            "best_desc": best_desc,
        }

    os.makedirs("results", exist_ok=True)
    with open("results/exp3_depth4_quad_hankel.json", "w") as f:
        json.dump(results, f, indent=2)
    print(f"\nDone in {time.time() - t0:.2f}s. Saved results/exp3_depth4_quad_hankel.json")


if __name__ == "__main__":
    main()
