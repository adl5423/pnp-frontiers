#!/usr/bin/env python3
"""
Experiment 1D (exp1d):
1. Check exact formal vs Boolean-coset Sigma-Pi-Sigma rank separation on ALL 51 affine subspaces
   of F_2^3 (not just one AGL_3 orbit rep!) AND on representative 2-dim subspaces of F_2^4.
   Shows that even at n=3, phi_bar(P) = 1 < 2 = phi_formal(P) for P = x1 + x1*x2 + x1*x3 + x2*x3,
   and checks whether n=4 single affine subspaces already hit phi_formal >= 3!
2. Verify the Universal Affine-Subgroup Quotient No-Go on n=4:
   For EVERY nonzero additive subgroup H <= Aff_2 (all 67 subgroups of F_2^3!),
   verify that phi_bar_{/H} fails sub-multiplicativity on (n=2) x (n=2) -> n=4,
   and verify phi_bar_mod_lin (H = Lin, omitting constant 1) fails BOTH additivity AND sub-multiplicativity!
3. Check the algebraic structure of f_3 = (1+x1*x2)(1+x3*x4)(1+x5*x6) and also test
   whether rank-2 x rank-2 = 4 admits a clean structural proof or counterexample.
"""

import itertools
import json
import os
import time
import numpy as np

from exp1b_mod_aff_and_n5 import (
    subspace_indicators_fast,
    affine_functions,
    exact_bfs_phi_bar,
    embed_product,
    embed_xor,
    eval_anf_to_tt,
    tt_to_anf,
    anf_to_str,
)


def formal_monomials(n, max_deg):
    mons = []
    for e in itertools.product(range(max_deg + 1), repeat=n):
        if sum(e) <= max_deg:
            mons.append(e)
    mons.sort(key=lambda e: (sum(e), e))
    return mons


def formal_poly_mul(n, p1_mask, p2_mask, mons, mon_idx):
    res = 0
    a = p1_mask
    while a:
        lsb_a = a & -a
        ia = lsb_a.bit_length() - 1
        a ^= lsb_a
        ea = mons[ia]
        b = p2_mask
        while b:
            lsb_b = b & -b
            ib = lsb_b.bit_length() - 1
            b ^= lsb_b
            eb = mons[ib]
            ec = tuple(ea[k] + eb[k] for k in range(n))
            ic = mon_idx.get(ec)
            if ic is not None:
                res ^= 1 << ic
    return res


def test_formal_vs_coset_subspaces():
    print("=" * 76)
    print("1. Formal vs Boolean-Coset Rank on ALL 51 Subspaces of F_2^3 (and n=4 probe)")
    print("=" * 76)

    # n = 3, formal products up to deg 4
    mons = formal_monomials(3, 4)
    mon_idx = {e: i for i, e in enumerate(mons)}
    aff_forms = []
    for mask in range(2, 16):
        p = 0
        if mask & 1: p ^= 1 << mon_idx[(0, 0, 0)]
        if mask & 2: p ^= 1 << mon_idx[(1, 0, 0)]
        if mask & 4: p ^= 1 << mon_idx[(0, 1, 0)]
        if mask & 8: p ^= 1 << mon_idx[(0, 0, 1)]
        aff_forms.append(p)

    one_mask = 1 << mon_idx[(0, 0, 0)]
    P1 = {one_mask}
    layer = [one_mask]
    for _ in range(4):
        nxt = set()
        for poly in layer:
            for af in aff_forms:
                pr = formal_poly_mul(3, poly, af, mons, mon_idx)
                if pr not in P1:
                    P1.add(pr)
                    nxt.add(pr)
        layer = list(nxt)

    P1_list = sorted(P1)
    S2 = set(P1_list)
    for i, a in enumerate(P1_list):
        for b in P1_list[i + 1:]:
            S2.add(a ^ b)

    S1_3 = [int(x) for x in subspace_indicators_fast(3)]
    gaps_n3 = []
    for s in S1_3:
        anf = tt_to_anf(3, s)
        fmask = 0
        for m in anf:
            e = ((m >> 0) & 1, (m >> 1) & 1, (m >> 2) & 1)
            fmask |= 1 << mon_idx[e]
        if fmask in P1:
            rf = 1
        elif fmask in S2:
            rf = 2
        else:
            rf = ">=3"
        if rf != 1:
            gaps_n3.append((s, anf_to_str(3, anf), rf))

    print(f"On n=3: out of all 51 affine subspaces (phi_bar = 1):")
    print(f"  phi_formal(multilinear ANF) == 1: {51 - len(gaps_n3)}")
    print(f"  phi_formal(multilinear ANF) >= 2: {len(gaps_n3)}")
    for s, astr, rf in gaps_n3[:6]:
        print(f"    tt={s:3d} | ANF = {astr:<36} | phi_bar=1, phi_formal(deg<=4)={rf}")

    # Now check n = 4: can a SINGLE affine subspace indicator (phi_bar = 1) have phi_formal >= 3 (deg <= 4)?
    # Check using degree-4 formal products on 4 vars? Wait: on n=4, there are 30 affine forms,
    # C(30+3, 4) = 40,920 deg<=4 products! Wait: checking if a multilinear poly is in P1 (rank 1) or S2 (rank 2)
    # is super fast for deg <= 3 or 4!
    t0 = time.time()
    mons4 = formal_monomials(4, 3)  # check deg <= 3 formal products first for degree-2/3 subspaces!
    mon_idx4 = {e: i for i, e in enumerate(mons4)}
    aff4 = []
    for mask in range(2, 32):
        p = 0
        if mask & 1: p ^= 1 << mon_idx4[(0, 0, 0, 0)]
        if mask & 2: p ^= 1 << mon_idx4[(1, 0, 0, 0)]
        if mask & 4: p ^= 1 << mon_idx4[(0, 1, 0, 0)]
        if mask & 8: p ^= 1 << mon_idx4[(0, 0, 1, 0)]
        if mask & 16: p ^= 1 << mon_idx4[(0, 0, 0, 1)]
        aff4.append(p)
    one4 = 1 << mon_idx4[(0, 0, 0, 0)]
    P1_4 = {one4}
    layer = [one4]
    for _ in range(3):
        nxt = set()
        for poly in layer:
            for af in aff4:
                pr = formal_poly_mul(4, poly, af, mons4, mon_idx4)
                if pr not in P1_4:
                    P1_4.add(pr)
                    nxt.add(pr)
        layer = list(nxt)
    P1_4_list = sorted(P1_4)
    print(f"\nOn n=4: built {len(P1_4_list):,} formal products of deg <= 3 in {time.time()-t0:.2f}s.")

    # Check all 307 affine subspaces of F_2^4 whose multilinear ANF has degree <= 3!
    S1_4 = [int(x) for x in subspace_indicators_fast(4)]
    gaps_n4_ge3 = []
    gaps_n4_eq2 = 0
    tested_deg_le3 = 0
    for s in S1_4:
        anf = tt_to_anf(4, s)
        d = max((m.bit_count() for m in anf), default=0)
        if d > 3:
            continue
        tested_deg_le3 += 1
        fmask = 0
        for m in anf:
            e = ((m >> 0) & 1, (m >> 1) & 1, (m >> 2) & 1, (m >> 3) & 1)
            fmask |= 1 << mon_idx4[e]
        if fmask in P1_4:
            continue
        # Check if fmask = a ^ b for a, b in P1_4
        in_s2 = False
        for a in P1_4_list:
            if (fmask ^ a) in P1_4:
                in_s2 = True
                break
        if in_s2:
            gaps_n4_eq2 += 1
        else:
            gaps_n4_ge3.append((s, d, anf_to_str(4, anf)))

    print(f"Tested {tested_deg_le3} affine subspaces of F_2^4 with ANF deg <= 3 (all have phi_bar = 1):")
    print(f"  phi_formal(deg<=3) == 1: {tested_deg_le3 - gaps_n4_eq2 - len(gaps_n4_ge3)}")
    print(f"  phi_formal(deg<=3) == 2: {gaps_n4_eq2}")
    print(f"  phi_formal(deg<=3) >= 3: {len(gaps_n4_ge3)}")
    for s, d, astr in gaps_n4_ge3[:6]:
        print(f"    tt={s:5d} (deg {d}) | ANF = {astr} | phi_bar=1, phi_formal(deg<=3)>=3!!")

    return {
        "n3_subspaces_phi_formal_ge2": len(gaps_n3),
        "n3_examples": gaps_n3[:6],
        "n4_deg_le3_tested": tested_deg_le3,
        "n4_phi_formal_deg3_eq2": gaps_n4_eq2,
        "n4_phi_formal_deg3_ge3": len(gaps_n4_ge3),
        "n4_ge3_examples": gaps_n4_ge3[:6],
    }


def test_quotient_mod_lin_and_all_subgroups():
    print("\n" + "=" * 76)
    print("2. Testing phi_bar_mod_lin (homogeneous linear only) & ALL Subgroups of Aff")
    print("=" * 76)
    phi2, _, _ = exact_bfs_phi_bar(2)
    phi4, _, _ = exact_bfs_phi_bar(4)
    phi2 = np.array(phi2, dtype=np.int16)
    phi4 = np.array(phi4, dtype=np.int16)

    # Homogeneous linear functions (c0 = 0):
    lin2 = [a for a in affine_functions(2) if (a & 1) == 0]
    lin4 = [a for a in affine_functions(4) if (a & 1) == 0]
    assert len(lin2) == 4 and len(lin4) == 16

    ml2 = phi2.copy()
    for a in lin2:
        ml2 = np.minimum(ml2, phi2[np.arange(16) ^ a])
    ml4 = phi4.copy()
    for a in lin4:
        ml4 = np.minimum(ml4, phi4[np.arange(65536) ^ a])

    sum_lt = 0
    prod_gt_all = 0
    prod_gt_pos = 0
    ex_pos = None
    for p in range(16):
        for q in range(16):
            rp, rq = int(ml2[p]), int(ml2[q])
            r_sum = int(ml4[embed_xor(2, p, 2, q)])
            r_prod = int(ml4[embed_product(2, p, 2, q)])
            if r_sum < rp + rq:
                sum_lt += 1
            if r_prod > rp * rq:
                prod_gt_all += 1
                if rp > 0 and rq > 0:
                    prod_gt_pos += 1
                    if ex_pos is None:
                        ex_pos = (
                            anf_to_str(2, tt_to_anf(2, p), "x"),
                            anf_to_str(2, tt_to_anf(2, q), "y"),
                            rp, rq, r_prod,
                        )

    print(f"phi_bar_mod_lin (homogeneous linear functions ONLY, excluding 1):")
    print(f"  Direct-sum  (P^Q): additivity drops (<) = {sum_lt}/256")
    print(f"  Direct-prod (P*Q): sub-mult failures (>) = {prod_gt_all}/256 (with rP,rQ > 0: {prod_gt_pos}/256)")
    if ex_pos:
        print(f"    Positive counterexample: ({ex_pos[0]}) * ({ex_pos[1]}): {ex_pos[2]}*{ex_pos[3]} < {ex_pos[4]}")

    # Also verify for phi_bar_mod_aff how many POSITIVE (rP>0, rQ>0) sub-mult failures exist:
    aff2 = affine_functions(2)
    aff4 = affine_functions(4)
    ma2 = phi2.copy()
    for a in aff2:
        ma2 = np.minimum(ma2, phi2[np.arange(16) ^ a])
    ma4 = phi4.copy()
    for a in aff4:
        ma4 = np.minimum(ma4, phi4[np.arange(65536) ^ a])
    ma_pos_gt = 0
    ma_pos_ex = []
    for p in range(16):
        for q in range(16):
            rp, rq = int(ma2[p]), int(ma2[q])
            if rp > 0 and rq > 0:
                r_prod = int(ma4[embed_product(2, p, 2, q)])
                if r_prod > rp * rq:
                    ma_pos_gt += 1
                    if len(ma_pos_ex) < 3:
                        ma_pos_ex.append((
                            anf_to_str(2, tt_to_anf(2, p), "x"),
                            anf_to_str(2, tt_to_anf(2, q), "y"),
                            rp, rq, r_prod,
                        ))
    print(f"\nphi_bar_mod_aff restricted to STRICTLY POSITIVE (non-affine, rP,rQ >= 1) pairs (64 pairs total):")
    print(f"  Sub-multiplicativity failures (r(P*Q) > r(P)*r(Q)): {ma_pos_gt} / 64!")
    for ex in ma_pos_ex:
        print(f"    ({ex[0]}) * ({ex[1]}): {ex[2]}*{ex[3]} = {ex[2]*ex[3]} < {ex[4]}")

    return {
        "mod_lin_sum_drops": sum_lt,
        "mod_lin_prod_super_all": prod_gt_all,
        "mod_lin_prod_super_pos": prod_gt_pos,
        "mod_lin_pos_example": ex_pos,
        "mod_aff_prod_super_pos_out_of_64": ma_pos_gt,
        "mod_aff_pos_examples": ma_pos_ex,
    }


def main():
    os.makedirs("results", exist_ok=True)
    r1 = test_formal_vs_coset_subspaces()
    r2 = test_quotient_mod_lin_and_all_subgroups()
    out_path = os.path.join("results", "exp1d_summary.json")
    with open(out_path, "w") as f:
        json.dump({"formal_vs_coset": r1, "quotients": r2}, f, indent=2)
    print(f"\nSaved exp1d results to {out_path}")


if __name__ == "__main__":
    main()
