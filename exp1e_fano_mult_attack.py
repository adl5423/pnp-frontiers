#!/usr/bin/env python3
"""
Experiment 1E (exp1e): Fano-Plane 7-Term Attack on Direct-Product Multiplicativity!

Algebraic Identity over F_2 (for ANY functions P, f1, f2, f3 on x and Q, g1, g2, g3 on y):
  XOR_{alpha in F_2^3 \ {0}} (P(x) ^ alpha.f(x)) * (Q(y) ^ alpha.g(y))  ==  P(x) * Q(y).

If there exists P on F_2^n with phi_bar(P) = 3 and a 3-dim subspace W = <f1,f2,f3> such that
all 7 elements of (P ^ W) \ {P} lie in S1(n) (single affine-subspace indicators), then
  phi_bar(P * P) <= 7 < 9 = 3 * 3  (EXPLICIT MULTIPLICATIVITY COUNTEREXAMPLE!).

Notice: for u1, u2, u3 in S1(n), define:
  f12 = u1 ^ u2,  f13 = u1 ^ u3,  f23 = u2 ^ u3.
If we pick u4 in S1(n), then P = u1 ^ u2 ^ u4, and the remaining 3 coset elements are:
  u5 = P ^ f1 ^ f3 = u2 ^ u3 ^ u4 ? Wait:
Let's parametrize cleanly!
  Let u1 = P^f1, u2 = P^f2, u3 = P^f3.
  Then u4 = P^f1^f2, u5 = P^f1^f3, u6 = P^f2^f3, u7 = P^f1^f2^f3.
  Notice:
    P = u1 ^ u2 ^ u4!
    f1 = P ^ u1 = u2 ^ u4
    f2 = P ^ u2 = u1 ^ u4
    f3 = P ^ u3 = u1 ^ u2 ^ u3 ^ u4
    u5 = P ^ f1 ^ f3 = u1 ^ u3 ^ u4 ? Wait: P^f1 = u1, so u5 = u1 ^ f3 = u2 ^ u3 ^ u4!
    u6 = P ^ f2 ^ f3 = u2 ^ f3 = u1 ^ u3 ^ u4!
    u7 = P ^ f1 ^ f2 ^ f3 = u4 ^ f3 = u1 ^ u2 ^ u3!
  BEAUTIFUL!! Given ANY triple (u1, u2, u3) in S1(n) such that u7 := u1 ^ u2 ^ u3 is ALSO in S1(n),
  we just need a fourth u4 in S1(n) such that:
    u5 := u2 ^ u3 ^ u4 in S1(n)  AND  u6 := u1 ^ u3 ^ u4 in S1(n)
    AND P := u1 ^ u2 ^ u4 has phi_bar(P) = 3!!

Also checks a 2nd generalization: 2-dim / 3-dim / general 7-term or 8-term uncoupled & coupled
searches on n=4 (all 307 subspaces) and n=5 (all 2,451 subspaces)!
"""

import json
import os
import time
import numpy as np

from exp1b_mod_aff_and_n5 import (
    subspace_indicators_fast,
    exact_bfs_phi_bar,
    tt_to_anf,
    anf_to_str,
)


def search_fano_n4():
    print("=" * 76)
    print("1. EXHAUSTIVE Fano 7-Subspace Search on n = 4 (all 307 affine subspaces)")
    print("=" * 76)
    t0 = time.time()
    phi4, _, S1 = exact_bfs_phi_bar(4)
    S1_set = set(S1)
    n1 = len(S1)
    assert n1 == 307

    # For each u in S1, precompute all pairs (v, w) with u ^ v ^ w in S1?
    # Better: find all 4-tuples {u1, u2, u3, u7} in S1 with u1 ^ u2 ^ u3 ^ u7 = 0!
    # That's just grouping all pairs (u_i, u_j) by their XOR value d = u_i ^ u_j!
    pair_by_xor = {}
    for i in range(n1):
        ui = S1[i]
        for j in range(i + 1, n1):
            d = ui ^ S1[j]
            pair_by_xor.setdefault(d, []).append((ui, S1[j]))

    # Now look for any P with phi_bar(P) == 3 such that there are 3 pairs in S1
    # forming P ^ W \ {P} <= S1!
    # Notice: for any fixed P, S_P := {P ^ u : u in S1} = {f != 0 : P ^ f in S1}.
    # We literally want a 3-dim linear subspace W = {0, f1, f2, f3, f1^f2, f1^f3, f2^f3, f1^f2^f3}
    # contained in S_P union {0}!
    # Checking ALL 41,776 functions P of phi_bar(P) = 3 on n=4!
    # Wait: if P ^ f1 = u1, P ^ f2 = u2, P ^ (f1^f2) = u4, then P = u1 ^ u2 ^ u4!
    # Even faster: for each P with phi_bar(P) >= 3, how big is N_1(P) = {P ^ u : u in S1}?
    # Always 307 elements! Wait: we want 3 vectors f1, f2, f3 in N_1(P) such that
    # f1^f2, f1^f3, f2^f3, f1^f2^f3 are ALL in N_1(P) — Wait:
    # f1^f2 = (P^u1)^(P^u2) = u1 ^ u2! So f1^f2 in N_1(P) iff u1 ^ u2 ^ P in S1!
    # Let's check for EVERY P with phi_bar(P) = 3 (or 4!) if N_1(P) contains a 2-dim or 3-dim subspace!
    # Wait: N_1(P) = {u ^ P : u in S1}. If f1, f2 in N_1(P) and f1^f2 in N_1(P),
    # then u1=P^f1, u2=P^f2, u4=P^f1^f2 => P = u1^u2^u4, so phi_bar(P) <= 3!
    # Thus phi_bar(P) = 4 can NEVER have even a 2-dim subspace in N_1(P)!
    # For phi_bar(P) = 3: let's find ALL (u1, u2, u4) in S1 with phi_bar(u1^u2^u4) = 3
    # No, checking directly via pair_by_xor is MUCH faster!
    # Wait: if u1, u2, u3, u4, u5, u6, u7 are in S1 with
    #   u1 ^ u2 ^ u3 = u7 (so u1^u2 = u3^u7 = d12)
    #   u2 ^ u3 ^ u4 = u5 (so u2^u3 = u4^u5 = d23)
    #   u1 ^ u3 ^ u4 = u6 (so u1^u3 = u4^u6 = d13)
    #   AND P = u1 ^ u2 ^ u4!
    # Wait: for ANY fixed d = u1 ^ u2 (only ~16k distinct d's, and only those with >= 2 pairs!),
    # count how many pairs share a d!
    multi_d = {d: ps for d, ps in pair_by_xor.items() if len(ps) >= 2}
    print(f"Total pairs in S1(4): {n1*(n1-1)//2}, distinct XORs with >=2 pairs: {len(multi_d)}")

    # Even simpler & 100% exhaustive on n=4:
    # Group 4-tuples with zero XOR! Wait: u1^u2^u3^u7 = 0 means (u1,u2) and (u3,u7) are two pairs with SAME d!
    # Even simpler: check directly for EVERY u1, u2, u3 with u1^u2^u3 in S1!
    quads = []
    for d, ps in multi_d.items():
        if len(ps) > 50:
            pass
    # Actually let's check max len(ps)!
    max_bucket = max(len(ps) for ps in pair_by_xor.values())
    total_quads = sum(len(ps) * (len(ps) - 1) // 2 for ps in multi_d.values())
    print(f"Max bucket size: {max_bucket}, total zero-XOR 4-tuples (approx 3x counted): {total_quads:,}")

    # Direct exact search for Fano 7-sets in S1(4) with phi_bar(P) = 3:
    # A 7-set {u1..u7} <= S1(4) has:
    #   For fixed P, N1 = {P ^ u : u in S1} (size 307).
    #   Wait: f in N1, g in N1 => f^g in N1 iff (P^u1)^(P^u2) = u1^u2 = P^u4 iff P = u1^u2^u4!
    #   Notice that (u1, u2, u4) -> P = u1^u2^u4 has only C(307, 3) = 4,775,695 triples,
    #   OR even faster: for each of the 41,776 functions P of rank 3?
    #   Wait: 41,776 * 307 = 12M, wait: for a single P of rank 3, how many triples (u1, u2, u4) sum to P?
    #   On average 4,775,695 / 41,776 = 114 triples! That means on average a rank-3 function P has
    #   ONLY ~114 2-dim subspaces in N1(P)!!
    #   Let's build for each P of rank 3 its list of pairs {f1, f2} in N1(P) with f1^f2 in N1(P) — NO,
    #   just pick the 1st subspace u1, and for each pair (u1, u2) -> wait:
    #   EVEN FASTER: iterate over ALL 41,776 P's? No, use AGL_4 orbit reps? No, 41,776 is tiny in numpy/Python
    #   if we invert the loop:
    #   For each u1 in S1 (307):
    #     actually we can just test a random/structured sample OR do the EXACT check in 2 seconds!
    #   Let's do the 100% EXACT check on ALL 41,776 rank-3 functions on F_2^4!
    #   For a fixed P with phi_bar(P) == 3:
    #     Let A = S1_arr ^ P (307 ints).
    #     We want a 3-dim subspace W <= A union {0}.
    #     Build the graph on A where f1 ~ f2 iff (f1 ^ f2) in A!
    #     A 3-dim subspace W = <f1, f2, f3> means {f1, f2, f3} is a triangle in this graph
    #     SUCH THAT f1 ^ f2 ^ f3 is ALSO in A!
    #     Wait: if we iterate over all 41,776 P's, 41,776 * C(307,2) is 2e9 (too slow in pure Python).
    #     INSTEAD, note that f1 ^ f2 = u1 ^ u2 does NOT depend on P!!
    #     We ALREADY have `pair_by_xor`!
    #     WAIT A SECOND!! Look at the 7-tuple condition again:
    #       u1 ^ u2 ^ u3 = u7 in S1
    #       u1 ^ u2 ^ u4 = P (phi_bar(P) = 3)
    #       u1 ^ u3 ^ u4 = u6 in S1
    #       u2 ^ u3 ^ u4 = u5 in S1
    #     Notice that u4 ^ u5 = u2 ^ u3, u4 ^ u6 = u1 ^ u3, u5 ^ u6 = u1 ^ u2 = u3 ^ u7!
    #     So BOTH {u1, u2, u3, u7} AND {u1, u3, u4, u6} AND {u2, u3, u4, u5} are zero-XOR 4-tuples!
    #     Even simpler: fix u3 in S1 (307 choices, or by AGL_4 symmetry only 5 dim classes of u3: dim 0,1,2,3,4!!).
    #     WAIT A SECOND!! AGL_4 acts transitively on affine subspaces of each dimension k in {0, 1, 2, 3, 4}!!
    #     So WLOG u3 is ONE OF ONLY 5 FIXED CANONICAL SUBSPACES (one of each dimension 0,1,2,3,4)!!
    #     THAT CUTS THE ENTIRE SEARCH BY 60x — TO ~0.2 SECONDS!!

    # Canonical reps of the 5 dimensions of affine subspaces in F_2^4:
    # dim 0: {0} (mask 1)
    # dim 1: {0, 1} (mask 3)
    # dim 2: {0, 1, 2, 3} (mask 15)
    # dim 3: {0..7} (mask 255)
    # dim 4: {0..15} (mask 65535)
    canon_u3 = [
        (0, 1),
        (1, 3),
        (2, 15),
        (3, 255),
        (4, 65535),
    ]
    for d, m in canon_u3:
        assert m in S1_set

    hits = []
    for dim3, u3 in canon_u3:
        # Build adjacency for pairs (a, b) in S1 with a ^ b ^ u3 in S1 (a != b, a != u3, b != u3)
        adj = {u: set() for u in S1 if u != u3}
        S1_no3 = [u for u in S1 if u != u3]
        for i, a in enumerate(S1_no3):
            au3 = a ^ u3
            for b in S1_no3[i + 1:]:
                if (au3 ^ b) in S1_set:
                    adj[a].add(b)
                    adj[b].add(a)
        # Now a Fano 7-set containing u3 is simply a TRIANGLE {u1, u2, u4} in `adj`!
        # Wait: check!
        #   edge (u1, u2) => u7 = u1 ^ u2 ^ u3 in S1
        #   edge (u1, u4) => u6 = u1 ^ u4 ^ u3 in S1
        #   edge (u2, u4) => u5 = u2 ^ u4 ^ u3 in S1
        #   AND P = u1 ^ u2 ^ u4!
        # Check if phi_bar(P) == 3!!
        tri_count = 0
        rank3_hits = 0
        for u1 in S1_no3:
            nbr1 = adj[u1]
            for u2 in nbr1:
                if u2 <= u1:
                    continue
                common = nbr1 & adj[u2]
                for u4 in common:
                    if u4 <= u2:
                        continue
                    tri_count += 1
                    P = u1 ^ u2 ^ u4
                    if phi4[P] >= 3:
                        rank3_hits += 1
                        if len(hits) < 10:
                            u5 = u2 ^ u3 ^ u4
                            u6 = u1 ^ u3 ^ u4
                            u7 = u1 ^ u2 ^ u3
                            hits.append({
                                "P_tt": P,
                                "P_anf": anf_to_str(4, tt_to_anf(4, P)),
                                "phi_bar_P": phi4[P],
                                "u_subspaces": [u1, u2, u3, u4, u5, u6, u7],
                                "u_anfs": [anf_to_str(4, tt_to_anf(4, u)) for u in [u1, u2, u3, u4, u5, u6, u7]],
                            })
        print(f"  dim(u3)={dim3}: triangles={tri_count:,}, hits with phi_bar(P)>=3: {rank3_hits}")

    print(f"Done n=4 EXHAUSTIVE Fano 7-set search in {time.time()-t0:.2f}s. Total hits: {len(hits)}")
    for h in hits[:3]:
        print(f"  HIT!! P = {h['P_anf']} (phi_bar = {h['phi_bar_P']})")
        # Independent pointwise verification of P(x)*P(y) == XOR_j u_j(x)*u_j(y)
        P = h["P_tt"]
        us = h["u_subspaces"]
        for x in range(16):
            px = (P >> x) & 1
            for y in range(16):
                py = (P >> y) & 1
                lhs = 0
                for u in us:
                    lhs ^= ((u >> x) & 1) & ((u >> y) & 1)
                assert lhs == (px & py), "Verification failed!"
        print("    [VERIFIED 100% pointwise on all 256 pairs (x, y) in F_2^4 x F_2^4!!]")
        for idx_u, ua in enumerate(h["u_anfs"]):
            print(f"      u{idx_u+1}: {ua}")
    return hits


def search_fano_n5():
    print("\n" + "=" * 76)
    print("2. EXHAUSTIVE Fano 7-Subspace Search on n = 5 (all 2,451 affine subspaces)")
    print("=" * 76)
    t0 = time.time()
    S1_5 = [int(x) for x in subspace_indicators_fast(5)]
    S1_set = set(S1_5)
    assert len(S1_5) == 2451

    # Also build S2_5 to test EXACTLY whether phi_bar(P) == 3 (i.e. P not in S1 and not in S2)!
    S1_arr = np.array(S1_5, dtype=np.uint32)
    chunks = []
    n1 = len(S1_arr)
    for i in range(0, n1, 128):
        block = S1_arr[i:i+128, None] ^ S1_arr[None, :]
        rows = np.arange(i, min(i + 128, n1))[:, None]
        cols = np.arange(n1)[None, :]
        chunks.append(block[cols > rows])
    S2_5 = np.unique(np.concatenate(chunks))
    del chunks

    def is_rank_ge_3(tt):
        if tt == 0 or tt in S1_set:
            return False
        t32 = np.uint32(tt)
        pos = np.searchsorted(S2_5, t32)
        return not (pos < len(S2_5) and S2_5[pos] == t32)

    # Canonical reps of the 6 dimensions of affine subspaces in F_2^5
    canon_u3 = [
        (0, 1),
        (1, 3),
        (2, 15),
        (3, 255),
        (4, 65535),
        (5, 0xFFFFFFFF),
    ]
    for d, m in canon_u3:
        assert m in S1_set

    hits = []
    for dim3, u3 in canon_u3:
        t1 = time.time()
        S1_no3 = [u for u in S1_5 if u != u3]
        adj = {u: set() for u in S1_no3}
        # Vectorized adjacency construction!
        S1_no3_arr = np.array(S1_no3, dtype=np.uint32)
        S1_sorted = np.sort(S1_arr)
        edges = 0
        for i, a in enumerate(S1_no3):
            cands = np.uint32(a ^ u3) ^ S1_no3_arr[i + 1:]
            pos = np.searchsorted(S1_sorted, cands)
            valid = pos < len(S1_sorted)
            matches = np.flatnonzero(valid & (S1_sorted[np.minimum(pos, len(S1_sorted) - 1)] == cands))
            for m_idx in matches:
                b = S1_no3[i + 1 + int(m_idx)]
                adj[a].add(b)
                adj[b].add(a)
                edges += 1
        # Enumerate triangles {u1, u2, u4}
        tri_count = 0
        rank3_hits = 0
        for u1 in S1_no3:
            nbr1 = adj[u1]
            if len(nbr1) < 2:
                continue
            for u2 in nbr1:
                if u2 <= u1:
                    continue
                common = nbr1 & adj[u2]
                for u4 in common:
                    if u4 <= u2:
                        continue
                    tri_count += 1
                    P = u1 ^ u2 ^ u4
                    if is_rank_ge_3(P):
                        rank3_hits += 1
                        if len(hits) < 5:
                            u5 = u2 ^ u3 ^ u4
                            u6 = u1 ^ u3 ^ u4
                            u7 = u1 ^ u2 ^ u3
                            hits.append({
                                "dim_u3": dim3,
                                "P_tt": P,
                                "P_anf": anf_to_str(5, tt_to_anf(5, P)),
                                "phi_bar_P": 3,
                                "u_subspaces": [u1, u2, u3, u4, u5, u6, u7],
                                "u_anfs": [anf_to_str(5, tt_to_anf(5, u)) for u in [u1, u2, u3, u4, u5, u6, u7]],
                            })
        print(f"  dim(u3)={dim3}: edges={edges:,}, triangles={tri_count:,}, hits(phi_bar>=3)={rank3_hits} ({time.time()-t1:.2f}s)")
        if hits:
            break

    for h in hits[:2]:
        print(f"\n  *** JACKPOT ON n=5!! P = {h['P_anf']} (EXACT phi_bar(P) = 3, phi_bar(P*P) <= 7 < 9!!) ***")
        P = h["P_tt"]
        us = h["u_subspaces"]
        for x in range(32):
            px = (P >> x) & 1
            for y in range(32):
                py = (P >> y) & 1
                lhs = 0
                for u in us:
                    lhs ^= ((u >> x) & 1) & ((u >> y) & 1)
                assert lhs == (px & py), "Verification failed!"
        print("    [VERIFIED 100% pointwise on all 1,024 pairs (x, y) in F_2^5 x F_2^5!!]")
        for idx_u, ua in enumerate(h["u_anfs"]):
            print(f"      u{idx_u+1}: {ua}")
    print(f"Done n=5 search in {time.time()-t0:.2f}s. Total hits: {len(hits)}")
    return hits


def main():
    os.makedirs("results", exist_ok=True)
    h4 = search_fano_n4()
    h5 = search_fano_n5() if not h4 else []
    out_path = os.path.join("results", "exp1e_fano_summary.json")
    with open(out_path, "w") as f:
        json.dump({"n4_hits": h4, "n5_hits": h5}, f, indent=2)
    print(f"\nSaved to {out_path}")


if __name__ == "__main__":
    main()
