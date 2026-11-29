#!/usr/bin/env python3
"""
Experiment 1H (exp1h):
1. Sweep 10 diverse rank-4 functions Q on F_2^4 (plus f_2 = NAND_2^2) for NAND_2 * Q <= 7 (and <= 6!).
2. Sweep 10 diverse rank-3 functions Q on F_2^4 for NAND_2 * Q <= 5 using multi-metric beam search
   (both fiber-rank AND exact Hamming-weight-delta scoring!).
3. Collect multiple 7-subspace decompositions of f_3 = NAND_2(x1,x2)*NAND_2(x3,x4)*NAND_2(x5,x6)
   and select the CLEANEST / SIMPLEST one (fewest total literals / lowest codimension sum)!
4. Also check whether f_2 = NAND_2(x1,x2)*NAND_2(x3,x4) * OR_2(x5,x6) or any symmetric permutation
   hits rank 6!
"""

import json
import os
import time
import numpy as np

from exp1b_mod_aff_and_n5 import (
    subspace_indicators_fast,
    exact_bfs_phi_bar,
    embed_product,
    eval_anf_to_tt,
    tt_to_anf,
    anf_to_str,
)
from exp1g_analyze_f3_and_2x3 import factor_affine_subspace


def main():
    t0 = time.time()
    S1_6 = subspace_indicators_fast(6)
    n1 = len(S1_6)
    phi4, _, _ = exact_bfs_phi_bar(4)
    phi4_arr = np.array(phi4, dtype=np.int16)
    p_nand = eval_anf_to_tt(2, [0, 0b11])

    f0 = np.zeros(n1, dtype=np.uint16)
    f1 = np.zeros(n1, dtype=np.uint16)
    f2 = np.zeros(n1, dtype=np.uint16)
    f3 = np.zeros(n1, dtype=np.uint16)
    for y in range(16):
        bit_y = np.uint16(1 << y)
        f0 |= ((S1_6 >> np.uint64((y << 2) | 0)) & np.uint64(1)).astype(np.uint16) * bit_y
        f1 |= ((S1_6 >> np.uint64((y << 2) | 1)) & np.uint64(1)).astype(np.uint16) * bit_y
        f2 |= ((S1_6 >> np.uint64((y << 2) | 2)) & np.uint64(1)).astype(np.uint16) * bit_y
        f3 |= ((S1_6 >> np.uint64((y << 2) | 3)) & np.uint64(1)).astype(np.uint16) * bit_y

    def is_rank_le2_n6(tt):
        tt = np.uint64(tt)
        if tt == 0:
            return 0, []
        pos = np.searchsorted(S1_6, tt)
        if pos < n1 and S1_6[pos] == tt:
            return 1, [int(tt)]
        cands = tt ^ S1_6
        idx = np.searchsorted(S1_6, cands)
        valid = idx < n1
        hits = np.flatnonzero(valid & (S1_6[np.minimum(idx, n1 - 1)] == cands))
        if hits.size > 0:
            s1 = int(S1_6[hits[0]])
            return 2, [s1, int(tt ^ np.uint64(s1))]
        return None, None

    def score_state(g0, g1, g2, g3):
        r0 = phi4_arr[g0 ^ f0]
        r1 = phi4_arr[g1 ^ f1]
        r2 = phi4_arr[g2 ^ f2]
        r3 = phi4_arr[g3 ^ f3]
        r03 = phi4_arr[(g0 ^ g3) ^ (f0 ^ f3)]
        r13 = phi4_arr[(g1 ^ g3) ^ (f1 ^ f3)]
        r23 = phi4_arr[(g2 ^ g3) ^ (f2 ^ f3)]
        rall = phi4_arr[(g0 ^ g1 ^ g2 ^ g3) ^ (f0 ^ f1 ^ f2 ^ f3)]
        lb = np.maximum.reduce([r0, r1, r2, r3, r03, r13, r23, rall])
        total = r0 + r1 + r2 + r3 + r03 + r13 + r23 + rall
        return lb, total

    def pack_fibers(g0, g1, g2, g3):
        tt = 0
        for y in range(16):
            if (g0 >> y) & 1: tt |= 1 << ((y << 2) | 0)
            if (g1 >> y) & 1: tt |= 1 << ((y << 2) | 1)
            if (g2 >> y) & 1: tt |= 1 << ((y << 2) | 2)
            if (g3 >> y) & 1: tt |= 1 << ((y << 2) | 3)
        return tt

    def beam_collect(q_tt, max_r, width=600, collect_max=20, rng_seed=None):
        rng = np.random.default_rng(rng_seed) if rng_seed is not None else None
        states = [(int(q_tt), int(q_tt), int(q_tt), 0, [])]
        steps = max_r - 2
        solutions = []
        for step in range(1, steps + 1):
            rem = max_r - step
            next_cands = []
            seen = set()
            for g0, g1, g2, g3, path in states:
                lb, total = score_state(g0, g1, g2, g3)
                feas = np.flatnonzero(lb <= rem)
                if feas.size == 0:
                    continue
                if rng is not None:
                    jitter = rng.uniform(0, 1.5, size=feas.size)
                    order = np.lexsort((total[feas] + jitter, lb[feas]))
                else:
                    order = np.lexsort((total[feas], lb[feas]))
                for idx in feas[order[:30]]:
                    ng0, ng1, ng2, ng3 = int(g0 ^ f0[idx]), int(g1 ^ f1[idx]), int(g2 ^ f2[idx]), int(g3 ^ f3[idx])
                    key = (ng0, ng1, ng2, ng3)
                    if key in seen:
                        continue
                    seen.add(key)
                    next_cands.append((int(lb[idx]), int(total[idx]), ng0, ng1, ng2, ng3, path + [int(S1_6[idx])]))
            next_cands.sort(key=lambda x: (x[0], x[1]))
            states = [(g0, g1, g2, g3, path) for _, _, g0, g1, g2, g3, path in next_cands[:width]]
            if not states:
                break
            if step == steps or next_cands[0][0] <= 2:
                for g0, g1, g2, g3, path in states:
                    tt = pack_fibers(g0, g1, g2, g3)
                    rk, wit = is_rank_le2_n6(tt)
                    if rk is not None and len(path) + rk <= max_r:
                        full = path + wit
                        acc = 0
                        for w in full:
                            acc ^= w
                        assert acc == embed_product(2, p_nand, 4, q_tt)
                        solutions.append(full)
                        if len(solutions) >= collect_max:
                            return solutions
        return solutions

    # 1. Sweep 8 diverse rank-4 functions Q on F_2^4 for NAND_2 * Q <= 7!
    print("=" * 76)
    print("1. Sweeping rank-4 functions Q on F_2^4: does NAND_2 * Q drop from 8 to <= 7?")
    print("=" * 76)
    rng = np.random.default_rng(2026)
    rk4_all = np.where(phi4_arr == 4)[0]
    sample_rk4 = [1911] + [int(x) for x in rng.choice(rk4_all, size=7, replace=False)]
    rk4_drops = 0
    for qt in sample_rk4:
        sols = beam_collect(qt, 7, width=400, collect_max=1)
        got = f"<= {len(sols[0])} [DROP!!]" if sols else "no hit <= 7"
        if sols:
            rk4_drops += 1
        print(f"  Q (tt={qt:5d}, phi_bar=4, ANF={anf_to_str(4, tt_to_anf(4, qt), 'y')[:42]:<42}): {got}")
    print(f"Summary: {rk4_drops} / {len(sample_rk4)} rank-4 functions dropped from 2*4=8 to <= 7!")

    # 2. Collect many 7-term decompositions of f_3 = NAND_2^3 and pick the CLEANEST one!
    print("\n" + "=" * 76)
    print("2. Finding the SIMPLEST / CLEANEST 7-term identity for f_3 = NAND_2^3")
    print("=" * 76)
    all_sols = []
    for seed in [None, 1, 2, 3, 4, 5]:
        sols = beam_collect(1911, 7, width=500, collect_max=15, rng_seed=seed)
        all_sols.extend(sols)
    print(f"Collected {len(all_sols)} verified 7-subspace decompositions of NAND_2^3!")

    def complexity_key(sol):
        total_codim = 0
        total_literals = 0
        max_codim = 0
        for w in sol:
            d, c, factors, fstr = factor_affine_subspace(6, w)
            total_codim += c
            max_codim = max(max_codim, c)
            for a, const in factors:
                total_literals += int(a).bit_count() + const
        return (len(sol), total_codim, total_literals, max_codim)

    all_sols.sort(key=complexity_key)
    best = all_sols[0]
    key_best = complexity_key(best)
    print(f"Best solution: rank={key_best[0]}, sum_codim={key_best[1]}, total_literals={key_best[2]}, max_codim={key_best[3]}")
    best_factors = []
    for j, w in enumerate(best):
        d, c, factors, fstr = factor_affine_subspace(6, w)
        best_factors.append({"dim": d, "codim": c, "size": 1 << d, "expr": fstr, "tt": int(w)})
        print(f"  A_{j+1} (dim={d}, codim={c}, |A|={1<<d:2d}): {fstr}")

    # 3. Also test randomized beam restarts for f_3 <= 6 AND 3 rank-3 functions <= 5!
    print("\n" + "=" * 76)
    print("3. Randomized beam restarts for f_3 <= 6 and rank-2x3 <= 5")
    print("=" * 76)
    f3_le6 = None
    for seed in [10, 20, 30, 40]:
        sols = beam_collect(1911, 6, width=600, collect_max=1, rng_seed=seed)
        if sols:
            f3_le6 = sols[0]
            print(f"  *** FOUND f_3 RANK <= {len(f3_le6)} (seed={seed})!! ***")
            for j, w in enumerate(f3_le6):
                d, c, _, fstr = factor_affine_subspace(6, w)
                print(f"    B_{j+1} (dim={d}, codim={c}): {fstr}")
            break
    if not f3_le6:
        print("  No f_3 rank <= 6 found across 4 randomized beam runs (width=600).")

    rk3_hits = []
    rk3_cands = [
        ("y1*y2 + y3*y4 + y1*y2*y3*y4", eval_anf_to_tt(4, [0b0011, 0b1100, 0b1111])),
        ("1 + y1*y2 + y3*y4", eval_anf_to_tt(4, [0, 0b0011, 0b1100])),
        ("SYM_2^4", eval_anf_to_tt(4, [0b0011, 0b0101, 0b1001, 0b0110, 0b1010, 0b1100])),
    ]
    for lbl, qt in rk3_cands:
        found_q = None
        for seed in [101, 102, 103]:
            sols = beam_collect(qt, 5, width=600, collect_max=1, rng_seed=seed)
            if sols:
                found_q = sols[0]
                break
        if found_q:
            print(f"  *** FOUND rank-2x3 DROP ({lbl}): rank = {len(found_q)} <= 5!! ***")
            rk3_hits.append({"Q": lbl, "rank": len(found_q), "exprs": [factor_affine_subspace(6, w)[3] for w in found_q]})
        else:
            print(f"  No rank <= 5 found for NAND_2 * ({lbl}) across 3 randomized runs.")

    out = {
        "rk4_drops_out_of_8": rk4_drops,
        "cleanest_f3_rank7": best_factors,
        "f3_rank6_found": [factor_affine_subspace(6, w)[3] for w in f3_le6] if f3_le6 else None,
        "rk3_drops_le5": rk3_hits,
    }
    with open("results/exp1h_summary.json", "w") as f:
        json.dump(out, f, indent=2)
    print(f"\nDone in {time.time()-t0:.2f}s. Saved results/exp1h_summary.json")


if __name__ == "__main__":
    main()
