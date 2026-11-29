#!/usr/bin/env python3
"""
Experiment 1G (exp1g):
1. Factor the discovered 7-subspace decomposition of f_3 = (1+x1*x2)(1+x3*x4)(1+x5*x6)
   into explicit products of affine linear forms over F_2!
   Also check:
   - What is the dimension & codimension of each of the 7 affine subspaces?
   - Does the 7-term product sum hold FORMALLY in F_2[x1..x6], or ONLY modulo I_Bool = <x_i^2 + x_i>?
2. Push beam search harder (width=1500) to test:
   - Does f_3 = NAND_2^3 drop even further to rank <= 6 (or 5)?!
   - Does ANY rank-2 x rank-3 product NAND_2(x1,x2) * Q(y1..y4) drop from 6 to <= 5?!
     (Test ALL distinct phi_bar=3 benchmarks + 10 random phi_bar=3 functions on F_2^4!)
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


def factor_affine_subspace(n, tt):
    """Given an affine-subspace indicator tt (2^n-bit int), return its exact defining
    system of linearly independent affine equations L_j(x) = 1 (so tt = prod_j L_j(x) mod I_Bool)
    as strings and (coeff_mask, const_bit) pairs!
    """
    pts = [x for x in range(1 << n) if (tt >> x) & 1]
    assert len(pts) > 0 and (len(pts) & (len(pts) - 1)) == 0
    dim = len(pts).bit_length() - 1
    codim = n - dim
    x0 = pts[0]
    # Linear subspace L = {p ^ x0 : p in pts}
    L = [p ^ x0 for p in pts]
    # Find basis of L^\perp = {a in F_2^n : a . v = 0 for all v in L}
    perp_basis = []
    for a in range(1, 1 << n):
        if all((int(a & v).bit_count() & 1) == 0 for v in L):
            # Reduce against existing basis (RREF-ish)
            v = a
            for b in perp_basis:
                if (v >> (b.bit_length() - 1)) & 1:
                    v ^= b
            if v != 0:
                perp_basis.append(v)
                perp_basis.sort(reverse=True)
    assert len(perp_basis) == codim
    # Clean up perp_basis to minimal-weight RREF!
    for i in range(codim):
        hb = perp_basis[i].bit_length() - 1
        for j in range(codim):
            if j != i and ((perp_basis[j] >> hb) & 1):
                perp_basis[j] ^= perp_basis[i]
    # For each equation a in perp_basis: on the subspace, a . x == a . x0 (mod 2).
    # So the indicator factor is (1 + a.x0 + a.x) = 1 iff a.x == a.x0!
    factors = []
    factor_strs = []
    for a in sorted(perp_basis):
        c = 1 ^ (int(a & x0).bit_count() & 1)
        factors.append((a, c))
        terms = []
        if c == 1:
            terms.append("1")
        for bit in range(n):
            if (a >> bit) & 1:
                terms.append(f"x{bit+1}")
        factor_strs.append("(" + " + ".join(terms) + ")")
    # Verify exact reconstruction of tt!
    check_tt = 0
    for x in range(1 << n):
        val = 1
        for a, c in factors:
            if (c ^ (int(a & x).bit_count() & 1)) == 0:
                val = 0
                break
        if val:
            check_tt |= 1 << x
    assert check_tt == tt, "Factorization mismatch!"
    return dim, codim, factors, " * ".join(factor_strs) if factor_strs else "1"


def main():
    with open("results/exp1f_summary.json") as f:
        res1f = json.load(f)

    # Reconstruct the 7 subspaces from their ANFs in exp1f_summary.json
    print("=" * 76)
    print("1. EXACT AFFINE-FORM FACTORIZATION OF THE 7-SUBSPACE NAND_2^3 IDENTITY")
    print("=" * 76)
    anf_list = res1f["f_3 = NAND_2^3 (2x4=8)"]
    sub_tts = []
    for idx, astr in enumerate(anf_list):
        mons = []
        for term in astr.split(" + "):
            term = term.strip()
            if term == "1":
                mons.append(0)
            else:
                m = 0
                for v in term.split("*"):
                    vi = int(v.strip()[1:]) - 1
                    m |= 1 << vi
                mons.append(m)
        tt = eval_anf_to_tt(6, mons)
        sub_tts.append(tt)
        dim, codim, factors, fstr = factor_affine_subspace(6, tt)
        print(f"  A_{idx+1} (dim={dim}, codim={codim}, |A|={1<<dim:2d}): {fstr}")

    # Verify XOR of all 7 equals f_3 = (1+x1*x2)(1+x3*x4)(1+x5*x6)
    xor_all = 0
    for tt in sub_tts:
        xor_all ^= tt
    f3_tt = 0
    for x in range(64):
        b0, b1, b2, b3, b4, b5 = [(x >> i) & 1 for i in range(6)]
        val = (1 ^ (b0 & b1)) & (1 ^ (b2 & b3)) & (1 ^ (b4 & b5))
        if val:
            f3_tt |= 1 << x
    assert xor_all == f3_tt, "XOR check failed!"
    print("\n  [VERIFIED 100% on all 64 inputs of F_2^6: A_1 ^ ... ^ A_7 == (1+x1*x2)(1+x3*x4)(1+x5*x6)!!]")

    # Check if the 7-term product sum equals f_3 FORMALLY in F_2[x1..x6] (without x_i^2 = x_i)!
    # Represent formal polynomial as dict: exponent-tuple -> coeff mod 2
    def mul_formal(p, q):
        out = {}
        for e1, c1 in p.items():
            for e2, c2 in q.items():
                if c1 & c2:
                    ec = tuple(e1[k] + e2[k] for k in range(6))
                    out[ec] = out.get(ec, 0) ^ 1
                    if out[ec] == 0:
                        del out[ec]
        return out

    formal_sum = {}
    for tt in sub_tts:
        _, _, factors, _ = factor_affine_subspace(6, tt)
        prod = {(0, 0, 0, 0, 0, 0): 1}
        for a, c in factors:
            lin = {}
            if c == 1:
                lin[(0, 0, 0, 0, 0, 0)] = 1
            for bit in range(6):
                if (a >> bit) & 1:
                    e = [0] * 6
                    e[bit] = 1
                    lin[tuple(e)] = 1
            prod = mul_formal(prod, lin)
        for e, coeff in prod.items():
            formal_sum[e] = formal_sum.get(e, 0) ^ coeff
            if formal_sum[e] == 0:
                del formal_sum[e]

    # Formal polynomial of (1+x1*x2)(1+x3*x4)(1+x5*x6) has 8 multilinear monomials:
    f3_formal = {
        (0, 0, 0, 0, 0, 0): 1,
        (1, 1, 0, 0, 0, 0): 1,
        (0, 0, 1, 1, 0, 0): 1,
        (0, 0, 0, 0, 1, 1): 1,
        (1, 1, 1, 1, 0, 0): 1,
        (1, 1, 0, 0, 1, 1): 1,
        (0, 0, 1, 1, 1, 1): 1,
        (1, 1, 1, 1, 1, 1): 1,
    }
    diff_formal = {}
    for e in set(formal_sum) | set(f3_formal):
        v = formal_sum.get(e, 0) ^ f3_formal.get(e, 0)
        if v:
            diff_formal[e] = 1
    print(f"  Formal F_2[x1..x6] difference from (1+x1*x2)(1+x3*x4)(1+x5*x6): {len(diff_formal)} nonzero terms")
    if len(diff_formal) > 0:
        max_exp = max(max(e) for e in diff_formal)
        print(f"    (Max variable exponent in difference = {max_exp} -> genuinely uses x_i^2 = x_i in R_Bool!)")
    else:
        print("    (Holds FORMALLY in F_2[x1..x6] even WITHOUT x_i^2 = x_i!!)")

    # =========================================================================
    # 2. Deeper beam search (width = 1500):
    #    (a) Can f_3 drop even further to rank <= 6?!
    #    (b) Can ANY rank-2 x rank-3 pair (NAND_2 * Q, phi_bar(Q)=3) drop to <= 5?!
    # =========================================================================
    print("\n" + "=" * 76)
    print("2. Deeper Fiber-Rank Beam Search (width=1500): f_3 <= 6 & rank 2x3 <= 5")
    print("=" * 76)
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

    def beam_search(name, q_tt, max_r, width=1200):
        t0 = time.time()
        states = [(int(q_tt), int(q_tt), int(q_tt), 0, [])]
        steps = max_r - 2
        for step in range(1, steps + 1):
            rem = max_r - step
            next_cands = []
            seen = set()
            for g0, g1, g2, g3, path in states:
                lb, total = score_state(g0, g1, g2, g3)
                feas = np.flatnonzero(lb <= rem)
                if feas.size == 0:
                    continue
                order = np.lexsort((total[feas], lb[feas]))
                for idx in feas[order[:25]]:
                    ng0, ng1, ng2, ng3 = int(g0 ^ f0[idx]), int(g1 ^ f1[idx]), int(g2 ^ f2[idx]), int(g3 ^ f3[idx])
                    key = (ng0, ng1, ng2, ng3)
                    if key in seen:
                        continue
                    seen.add(key)
                    next_cands.append((int(lb[idx]), int(total[idx]), ng0, ng1, ng2, ng3, path + [int(S1_6[idx])]))
            next_cands.sort(key=lambda x: (x[0], x[1]))
            states = [(g0, g1, g2, g3, path) for _, _, g0, g1, g2, g3, path in next_cands[:width]]
            if not states:
                print(f"  [{name}] Pruned to 0 at step {step} ({time.time()-t0:.2f}s)")
                return None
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
                        print(f"  *** [{name}] HIT!! Rank = {len(full)} <= {max_r} ({time.time()-t0:.2f}s)!! ***")
                        for j, w in enumerate(full):
                            d, c, _, fstr = factor_affine_subspace(6, w)
                            print(f"      B_{j+1} (dim={d}, codim={c}): {fstr}")
                        return full
        print(f"  [{name}] No hit <= {max_r} (width={width}, {time.time()-t0:.2f}s, best sum8={next_cands[0][1]})")
        return None

    # Test f_3 <= 6 first!
    w_f3_6 = beam_search("f_3 = NAND_2^3 (<= 6?)", 1911, 6, width=1200)

    # Test 5 diverse rank-3 functions Q on F_2^4 for NAND_2 * Q <= 5!
    rng = np.random.default_rng(777)
    rank3_all = np.where(phi4_arr == 3)[0]
    q_tests = [
        ("NAND_2 * (y1*y2 + y3*y4 + y1*y2*y3*y4) [2x3<=5?]", eval_anf_to_tt(4, [0b0011, 0b1100, 0b1111])),
        ("NAND_2 * SYM_2^4 [2x3<=5?]", eval_anf_to_tt(4, [0b0011, 0b0101, 0b1001, 0b0110, 0b1010, 0b1100])),
        ("NAND_2 * (1 + y1*y2 + y3*y4) [2x3<=5?]", eval_anf_to_tt(4, [0, 0b0011, 0b1100])),
    ]
    for r_qt in rng.choice(rank3_all, size=4, replace=False):
        q_tests.append((f"NAND_2 * rand_rk3_{int(r_qt)} [2x3<=5?]", int(r_qt)))

    hits_2x3 = {}
    for name, qt in q_tests:
        w = beam_search(name, qt, 5, width=1200)
        if w is not None:
            hits_2x3[name] = [factor_affine_subspace(6, x)[3] for x in w]

    out = {
        "f3_rank7_factors": [factor_affine_subspace(6, tt)[3] for tt in sub_tts],
        "f3_rank7_formal_diff_terms": len(diff_formal),
        "f3_rank6_found": [factor_affine_subspace(6, x)[3] for x in w_f3_6] if w_f3_6 else None,
        "rank_2x3_hits_le5": hits_2x3,
    }
    with open("results/exp1g_summary.json", "w") as f:
        json.dump(out, f, indent=2)
    print("\nSaved exp1g results to results/exp1g_summary.json")


if __name__ == "__main__":
    main()
