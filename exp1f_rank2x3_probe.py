#!/usr/bin/env python3
"""
Experiment 1F (exp1f):
1. Test whether ANY rank-2 x rank-3 direct product NAND_2(x1,x2) * Q(y1,y2,y3,y4) on F_2^6
   can drop from 2*3 = 6 to <= 5 (or <= 4) via:
   (a) Exact test of phi_bar(NAND_2 * Q) <= 3 (just to be 100% sure),
   (b) Targeted search over COUPLED subspaces with rho = 2 (the ONLY class that broke
       the uniform Affine-Projection averaging bound!), testing whether removing 1 or 2
       coupled subspaces drops the remaining function into rank <= 3 (exact check!),
   (c) Fast heuristic / beam search on f_3 = (1+x1*x2)(1+x3*x4)(1+x5*x6) for rank <= 7!
2. Also check the exact maximum size of |V cap S1(4)| for 4-dim subspaces V containing a rank-3 P,
   and check whether ANY uncoupled rank-3 x rank-3 drop (R <= 8 < 9) exists on n=4 x 4 -> 8!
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


def check_n6_coupled_minus_1_rank3():
    """
    For P = NAND_2(x1,x2) and Q on F_2^4 with phi_bar(Q) = 3:
      expected phi_bar(P*Q) = 6.
    Can P*Q = A_1 ^ A_2 ^ A_3 ^ A_4 (rank 4)?
    Note: testing if P*Q ^ A_1 has rank <= 3 for ALL A_1 in S1_6 with rho = 2 (surjective onto F_2^2
    with 4 distinct parallel fibers)!
    Even better: how many A_1 in S1_6 have U_1 = F_2^2 and rho = 2?!
    Let's count them EXACTLY!
    """
    t0 = time.time()
    S1_6 = subspace_indicators_fast(6)
    n1 = len(S1_6)
    assert n1 == 26387

    # Split each 64-bit mask into its 4 16-bit fibers over x in {00, 01, 10, 11}!
    # Remember embed_product(2, p, 4, q) puts x1,x2 in bits 0,1 and y1..y4 in bits 2..5!
    # Wait: in embed_product(n1, p, n2, q): x1 = x & 3, x2 = x >> 2!
    # So bit (4*y + x1) is at index (y << 2) | x1!
    # Let's extract the 4 16-bit fiber masks (for x1 = 0, 1, 2, 3) for every s in S1_6!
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

    # Classify subspaces by U_r = {x in F_2^2 : fiber_x != 0} and rho = log2(#distinct nonempty fibers)
    full_plane = (f0 != 0) & (f1 != 0) & (f2 != 0) & (f3 != 0)
    rho2 = full_plane & (f0 != f1) & (f0 != f2) & (f0 != f3) & (f1 != f2) & (f1 != f3) & (f2 != f3)
    rho1 = full_plane & (~rho2) & ((f0 != f1) | (f0 != f2) | (f0 != f3))
    rho0 = full_plane & (f0 == f1) & (f0 == f2) & (f0 == f3)
    print(f"F_2^6 subspaces (26,387) with X-projection = full F_2^2: {int(full_plane.sum()):,}")
    print(f"  rho=0 (uncoupled): {int(rho0.sum()):,}")
    print(f"  rho=1 (1-bit coupled): {int(rho1.sum()):,}")
    print(f"  rho=2 (2-bit coupled, 4 distinct fibers): {int(rho2.sum()):,}")

    # Now check a SUPER CLEVER NECESSARY CONDITION for phi_bar(NAND_2 * Q) <= 5!!
    # Look! Earlier we noticed for ANY A_1..A_5 summing to NAND_2 * Q:
    #   Let F(x) = fiber over x in {00, 01, 10, 11}.
    #   We need F(00) = Q, F(01) = Q, F(10) = Q, F(11) = 0!
    #   Take the 7 odd-NAND affine subspaces W_1..W_7 of F_2^2:
    #     sum_{i=1}^7 N_i >= 7 * phi_bar(Q) = 21!
    #   And each A_r contributes:
    #     - at most 5 if A_r is NOT (full_plane & rho=2),
    #     - 7 if A_r IS (full_plane & rho=2)!
    #   Wait: 5 subspaces * 5 = 25 >= 21, so EVEN rho=1 subspaces could theoretically hit 25 >= 21!
    #   LET'S TEST DIRECTLY whether NAND_2 * Q (for several canonical rank-3 Q on F_2^4)
    #   can be written as XOR of 5 subspaces (by checking if 2 subspaces leave a rank-3 remainder,
    #   OR by checking if 1 subspace leaves a rank-4 remainder — wait: let's test BOTH)!

    # First, test the SIMPLEST possible question:
    # Can ANY rank-3 function Q on F_2^4 have phi_bar(Q ^ g) <= 2 where g is a SINGLE subspace?
    # Obviously yes (remove 1 of its 3 subspaces!).
    # Now suppose A_1..A_5 sum to (Q, Q, Q, 0) on the 4 fibers!
    # Notice: at x = 11, the sum of the fibers of A_1..A_5 is 0!
    # Let's check using a fast greedy/randomized/beam search over S1_6 for:
    #   1) NAND_2 * SYM_2^4 (rank 2 * 3 = 6)
    #   2) NAND_2 * (y1*y2 + y3*y4 + y1*y2*y3*y4) (rank 2 * 3 = 6)
    #   3) NAND_2 * (1 + y1*y2 + y3*y4) (rank 2 * 3 = 6)
    #   4) f_3 = NAND_2(x1,x2) * NAND_2(x3,x4) * NAND_2(x5,x6) (rank 2 * 4 = 8)
    phi4, _, S1_4 = exact_bfs_phi_bar(4)
    p_nand = eval_anf_to_tt(2, [0, 0b11])  # 1 + x1*x2

    # Wait: we can ALSO check EXACTLY if phi_bar(NAND_2 * Q) <= 4 by testing if
    # (NAND_2 * Q) ^ s1 has rank <= 3? Wait: testing 26,387 targets in 1 streaming pass would
    # have 26,387^2 = 7e8 keys (too big for bloom).
    # INSTEAD: check if ANY single subspace s1 in S1_6 drops the SUM OF FIBER RANKS
    # phi4[f0] + phi4[f1] + phi4[f2] + phi4[f3] sharply!
    # Wait: for target (Q, Q, Q, 0) with phi4[Q] = 3, initial fiber-rank sum is 3+3+3+0 = 9!
    # If target = s1 ^ s2 ^ s3 ^ s4 ^ s5, then after removing s1, the remaining 4 subspaces
    # cover at most 3+3+3+3? No, at EACH fiber x, rank(rem_x) <= #subspaces covering x!
    # Specifically, for target = s1^s2^s3^s4^s5:
    #   At least ONE of the 5 subspaces MUST reduce (or preserve) fiber ranks so that
    #   after 5 steps all 4 fibers hit 0!
    # Let's write an EXACT fiber-rank beam search + exact rank<=2 termination on F_2^6!
    # Wait: checking if a 4-fiber state (g0, g1, g2, g3) has rank <= 2 on F_2^6 takes 0.0005s!
    # So we only need to choose 3 subspaces (to reach rank <= 2 for total rank <= 5)!

    S1_6_sorted = S1_6  # already sorted

    def is_rank_le2_n6(tt):
        tt = np.uint64(tt)
        if tt == 0:
            return 0, []
        pos = np.searchsorted(S1_6_sorted, tt)
        if pos < n1 and S1_6_sorted[pos] == tt:
            return 1, [int(tt)]
        cands = tt ^ S1_6_sorted
        idx = np.searchsorted(S1_6_sorted, cands)
        valid = idx < n1
        hits = np.flatnonzero(valid & (S1_6_sorted[np.minimum(idx, n1 - 1)] == cands))
        if hits.size > 0:
            s1 = int(S1_6_sorted[hits[0]])
            return 2, [s1, int(tt ^ np.uint64(s1))]
        return None, None

    # Test beam search (width 200) on rank-2 x rank-3 targets (looking for rank <= 5!)
    # and on f_3 = NAND_2^3 (looking for rank <= 7!)
    phi4_arr = np.array(phi4, dtype=np.int16)

    def score_state_vectorized(g0, g1, g2, g3):
        # For ALL 26,387 subspaces s in S1_6, compute exact sum of 4 fiber ranks
        # PLUS parity-sum fiber ranks (f0^f3, f1^f3, f2^f3, f0^f1^f2^f3)!
        r0 = phi4_arr[g0 ^ f0]
        r1 = phi4_arr[g1 ^ f1]
        r2 = phi4_arr[g2 ^ f2]
        r3 = phi4_arr[g3 ^ f3]
        # Also exact 2-point & 4-point affine-projection lower bounds!
        r03 = phi4_arr[(g0 ^ g3) ^ (f0 ^ f3)]
        r13 = phi4_arr[(g1 ^ g3) ^ (f1 ^ f3)]
        r23 = phi4_arr[(g2 ^ g3) ^ (f2 ^ f3)]
        rall = phi4_arr[(g0 ^ g1 ^ g2 ^ g3) ^ (f0 ^ f1 ^ f2 ^ f3)]
        # Max single-projection rank is an EXACT lower bound on remaining rank!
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

    def beam_search_rank(name, q_tt, max_target_rank, beam_width=150):
        """Search for a decomposition of NAND_2(x) * Q(y) with rank <= max_target_rank."""
        # Start state: (q_tt, q_tt, q_tt, 0)
        states = [(int(q_tt), int(q_tt), int(q_tt), 0, [])]
        steps_before_le2 = max_target_rank - 2
        for step in range(1, steps_before_le2 + 1):
            rem_budget = max_target_rank - step
            next_cands = []
            seen = set()
            for g0, g1, g2, g3, path in states:
                lb, total = score_state_vectorized(g0, g1, g2, g3)
                # Keep only transitions where exact lower bound <= rem_budget!
                feasible = np.flatnonzero(lb <= rem_budget)
                if feasible.size == 0:
                    continue
                # Sort feasible by (lb, total)
                order = np.lexsort((total[feasible], lb[feasible]))
                for idx in feasible[order[:40]]:
                    ng0 = int(g0 ^ f0[idx])
                    ng1 = int(g1 ^ f1[idx])
                    ng2 = int(g2 ^ f2[idx])
                    ng3 = int(g3 ^ f3[idx])
                    key = (ng0, ng1, ng2, ng3)
                    if key in seen:
                        continue
                    seen.add(key)
                    next_cands.append((int(lb[idx]), int(total[idx]), ng0, ng1, ng2, ng3, path + [int(S1_6[idx])]))
            next_cands.sort(key=lambda x: (x[0], x[1]))
            states = [(g0, g1, g2, g3, path) for _, _, g0, g1, g2, g3, path in next_cands[:beam_width]]
            if not states:
                print(f"  [{name}] Pruned to 0 feasible states at step {step}/{steps_before_le2} (EXACT LB > {rem_budget}!)")
                return None
            # Check if any state already has rank <= 2!
            if step == steps_before_le2 or next_cands[0][0] <= 2:
                for g0, g1, g2, g3, path in states:
                    tt = pack_fibers(g0, g1, g2, g3)
                    rk, wit = is_rank_le2_n6(tt)
                    if rk is not None and len(path) + rk <= max_target_rank:
                        full_wit = path + wit
                        # Verify!
                        acc = 0
                        for w in full_wit:
                            acc ^= w
                        assert acc == embed_product(2, p_nand, 4, q_tt)
                        print(f"  *** [{name}] COUNTEREXAMPLE FOUND!! Rank = {len(full_wit)} <= {max_target_rank}!! ***")
                        return full_wit
        print(f"  [{name}] Beam search (width={beam_width}) found NO rank <= {max_target_rank} decomposition "
              f"(best final LB={next_cands[0][0]}, sum8={next_cands[0][1]}).")
        return None

    targets = [
        ("NAND_2 * SYM_2^4 (2x3=6)", eval_anf_to_tt(4, [0b0011, 0b0101, 0b1001, 0b0110, 0b1010, 0b1100]), 5),
        ("NAND_2 * (1+y1*y2+y3*y4) (2x3=6)", eval_anf_to_tt(4, [0, 0b0011, 0b1100]), 5),
        ("NAND_2 * (y1*y2+y3*y4+y1*y2*y3*y4) (2x3=6)", eval_anf_to_tt(4, [0b0011, 0b1100, 0b1111]), 5),
        ("NAND_2 * (y2*y3+y1*y4+y1*y2*y3*y4) (2x3=6)", 60096, 5),
        ("f_3 = NAND_2^3 (2x4=8)", 1911, 7),
    ]
    print("\nRunning fiber-rank-pruned beam search on n = 2 x 4 -> 6:")
    found_any = {}
    for name, qt, max_r in targets:
        assert phi4[qt] in (3, 4)
        wit = beam_search_rank(name, qt, max_r, beam_width=200)
        if wit is not None:
            found_any[name] = [anf_to_str(6, tt_to_anf(6, w)) for w in wit]
            for j, wa in enumerate(found_any[name]):
                print(f"      subspace {j+1}: {wa}")

    return found_any


if __name__ == "__main__":
    os.makedirs("results", exist_ok=True)
    res = check_n6_coupled_minus_1_rank3()
    with open("results/exp1f_summary.json", "w") as f:
        json.dump(res, f, indent=2)
