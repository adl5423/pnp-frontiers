#!/usr/bin/env python3
"""
Experiment 1C (exp1c): EXACT n = 6 rank <= 3 verification via streaming Meet-in-the-Middle.

Uses all 26,387 nonzero affine-subspace indicators S1_6 (uint64) and a streaming pairwise
XOR scan over all C(26387, 2) = 348,123,691 pairs (s2, s3) with a fast bit-filter precheck
+ exact sorted-array verification.

Tests:
  Test 1 (EXHAUSTIVE over all 65,536 pairs of (n=3) x (n=3) -> n=6 via AGL_3 x AGL_3 orbits):
    All 15 canonical rank-2 x rank-2 direct products Q_i(x1,x2,x3) * Q_j(y1,y2,y3).
    Checks EXACTLY whether ANY of them drops from phi_bar = 4 to <= 3!

  Test 2 (n = 2 + 4 -> 6 direct-sum additivity of phi_bar_mod_aff for 1 + 3 = 4):
    First classifies sample/distinct AGL_4-orbits (or degree profiles) of n=4 functions with
    phi_bar_mod_aff(Q) = 3, then checks EXACTLY whether x1*x2 ^ Q(y1..y4) drops to
    phi_bar_mod_aff <= 3 (from expected 1 + 3 = 4)!
"""

import json
import os
import time
import numpy as np

from exp1b_mod_aff_and_n5 import (
    subspace_indicators_fast,
    expected_subspace_count,
    affine_functions,
    exact_bfs_phi_bar,
    embed_product,
    embed_xor,
    eval_anf_to_tt,
    tt_to_anf,
    anf_to_str,
)


def make_bloom_and_lookup(targets_u64, log2_bits=27):
    """Build a bit-packed Bloom filter (2^log2_bits bits) + sorted unique targets array."""
    targets_sorted = np.unique(np.asarray(targets_u64, dtype=np.uint64))
    n_bits = 1 << log2_bits
    mask = np.uint64(n_bits - 1)
    # 64-bit splitmix/Fibonacci multiplicative hash
    MULT = np.uint64(0x9E3779B97F4A7C15)
    SHIFT = np.uint64(64 - log2_bits)

    h = (targets_sorted * MULT) >> SHIFT
    # Pack into uint8 array of n_bits // 8 bytes
    bloom = np.zeros(n_bits >> 3, dtype=np.uint8)
    byte_idx = h >> np.uint64(3)
    bit_mask = (np.uint8(1) << (h & np.uint64(7)).astype(np.uint8))
    np.bitwise_or.at(bloom, byte_idx, bit_mask)
    return targets_sorted, bloom, MULT, SHIFT


def exact_streaming_rank3_batch(S1_6, target_tts, labels, log2_bits=27, row_chunk=64):
    """
    Given a list of target truth tables `target_tts` on F_2^6 (none of rank <= 2),
    test EXACTLY whether ANY target has phi_bar(tt) <= 3!
    Returns dict: target_tt -> (s1, s2, s3) witness if rank 3 found, else None.
    """
    t0 = time.time()
    n1 = len(S1_6)
    target_tts = [int(t) for t in target_tts]
    # Build table of all T = {tt ^ s1 : tt in target_tts, s1 in S1_6}
    # Remember which target each entry came from (we can recover on hit!)
    all_cands = np.empty(len(target_tts) * n1, dtype=np.uint64)
    for k, tt in enumerate(target_tts):
        all_cands[k * n1:(k + 1) * n1] = np.uint64(tt) ^ S1_6

    targets_sorted, bloom, MULT, SHIFT = make_bloom_and_lookup(all_cands, log2_bits=log2_bits)
    # Map target_cand -> list of (target_idx, s1) lazily on hit using set of targets
    cand_set_size = len(targets_sorted)
    fp_rate = cand_set_size / float(1 << log2_bits)
    print(f"  Prepared {len(target_tts)} targets -> {cand_set_size:,} (tt ^ s1) keys "
          f"(2^{log2_bits} bit bloom, est FP={fp_rate*100:.2f}%, prep {time.time()-t0:.2f}s).")
    del all_cands

    found = {}  # target_tt -> (s1, s2, s3)
    S1_set = set(int(x) for x in S1_6)
    remaining = set(target_tts)

    t_scan = time.time()
    total_pairs = 0
    total_bloom_hits = 0
    total_exact_hits = 0

    for i0 in range(0, n1, row_chunk):
        i1 = min(i0 + row_chunk, n1)
        # Only need j > i, so slice S1_6[i0+1:]
        if i0 + 1 >= n1:
            break
        rows = S1_6[i0:i1, None]          # (R, 1)
        cols = S1_6[None, i0 + 1:]        # (1, C)
        xor_mat = rows ^ cols             # (R, C) uint64

        # Mask out lower triangle in the first (i1 - i0 - 1) columns by checking flat upper triangle
        # Actually, checking a few extra duplicate pairs on the tiny (R x R) triangle is harmless & faster!
        flat = xor_mat.ravel()
        total_pairs += flat.size

        h = (flat * MULT) >> SHIFT
        in_bloom = (bloom[h >> np.uint64(3)] >> (h & np.uint64(7)).astype(np.uint8)) & np.uint8(1)
        hit_pos = np.flatnonzero(in_bloom)
        total_bloom_hits += hit_pos.size

        if hit_pos.size > 0:
            vals = flat[hit_pos]
            pos = np.searchsorted(targets_sorted, vals)
            valid = pos < targets_sorted.size
            exact_mask = valid & (targets_sorted[np.minimum(pos, targets_sorted.size - 1)] == vals)
            exact_idx = hit_pos[exact_mask]
            if exact_idx.size > 0:
                total_exact_hits += exact_idx.size
                C = cols.shape[1]
                for idx_flat in exact_idx:
                    r = int(idx_flat // C)
                    c = int(idx_flat % C)
                    s2 = int(S1_6[i0 + r])
                    s3 = int(S1_6[i0 + 1 + c])
                    if s2 == s3:
                        continue
                    v = s2 ^ s3
                    # Match against remaining targets
                    newly_found = []
                    for tt in remaining:
                        s1 = tt ^ v
                        if s1 in S1_set:
                            assert (s1 ^ s2 ^ s3) == tt
                            found[tt] = (s1, s2, s3)
                            newly_found.append(tt)
                    for tt in newly_found:
                        remaining.remove(tt)
                if not remaining:
                    break

    dt = time.time() - t_scan
    print(f"  Scan done in {dt:.2f}s ({total_pairs:,} pairs checked, "
          f"{total_bloom_hits:,} bloom hits, {total_exact_hits:,} exact hits, "
          f"{len(found)}/{len(target_tts)} targets dropped to rank 3).")
    return found


def main():
    os.makedirs("results", exist_ok=True)
    t0 = time.time()
    S1_6 = subspace_indicators_fast(6)
    assert len(S1_6) == expected_subspace_count(6) == 26387
    print(f"Loaded all {len(S1_6):,} affine subspaces on F_2^6 in {time.time()-t0:.2f}s.")

    # =========================================================================
    # TEST 1: EXHAUSTIVE 3 x 3 -> 6 Direct-Product Multiplicativity (all 15 orbits)
    # =========================================================================
    print("\n" + "=" * 76)
    print("TEST 1: EXHAUSTIVE n = 3 x 3 -> 6 Direct-Product Multiplicativity (rank 2 x 2)")
    print("=" * 76)
    n3_orbits = [
        (42,  "x1 + x1*x2*x3"),
        (63,  "1 + x2*x3"),
        (106, "x1 + x2*x3"),
        (127, "1 + x1*x2*x3"),
        (143, "1 + x3 + x1*x2*x3"),
    ]
    prod_targets = []
    prod_meta = []
    for i in range(len(n3_orbits)):
        for j in range(i, len(n3_orbits)):
            ti, li = n3_orbits[i]
            tj, lj = n3_orbits[j]
            f6 = embed_product(3, ti, 3, tj)
            prod_targets.append(f6)
            prod_meta.append((li, lj, f6))

    found_3x3 = exact_streaming_rank3_batch(S1_6, prod_targets, [f"({a})*({b})" for a, b, _ in prod_meta], log2_bits=27)

    res_3x3 = []
    for li, lj, f6 in prod_meta:
        wit = found_3x3.get(f6)
        exact_rk = 3 if wit is not None else 4
        status = "STRICT DROP (4 -> 3)!!" if wit is not None else "EXACT (4)"
        print(f"  ({li:<18}) * ({lj:<18}) -> phi_bar = {exact_rk} [{status}]")
        wit_anfs = None
        if wit is not None:
            wit_anfs = [anf_to_str(6, tt_to_anf(6, w)) for w in wit]
            for idx_w, wa in enumerate(wit_anfs):
                print(f"      subspace {idx_w+1}: {wa}")
        res_3x3.append({
            "P_anf": li,
            "Q_anf": lj,
            "exact_phi_bar": exact_rk,
            "strict_drop": wit is not None,
            "witness_subspaces_anf": wit_anfs,
        })

    # =========================================================================
    # TEST 2: n = 2 + 4 -> 6 Direct-Sum Additivity of phi_bar_mod_aff (1 + 3 = 4)
    # =========================================================================
    print("\n" + "=" * 76)
    print("TEST 2: n = 2 + 4 -> 6 Direct-Sum Additivity of phi_bar_mod_aff (1 + 3 = 4?)")
    print("=" * 76)
    phi4, _, _ = exact_bfs_phi_bar(4)
    aff4 = affine_functions(4)
    phi4_arr = np.array(phi4, dtype=np.int16)
    idx4 = np.arange(65536, dtype=np.int32)
    ma4 = phi4_arr.copy()
    for a in aff4:
        ma4 = np.minimum(ma4, phi4_arr[idx4 ^ a])

    # Inspect structural diversity of mod_aff = 3 on n = 4 (by ANF degree and phi_bar)
    ma3_idxs = np.where(ma4 == 3)[0]
    deg_counts = {}
    reps_by_deg = {}
    for tt in ma3_idxs:
        anf = tt_to_anf(4, int(tt))
        d = max((m.bit_count() for m in anf), default=0)
        deg_counts[d] = deg_counts.get(d, 0) + 1
        key = (d, int(phi4_arr[tt]))
        if key not in reps_by_deg or len(anf) < reps_by_deg[key][0]:
            reps_by_deg[key] = (len(anf), int(tt), anf_to_str(4, anf, "y"))
    print(f"On n=4: all {len(ma3_idxs)} functions with mod_aff=3 have ANF degree distribution: {deg_counts}")
    for key, (nterms, tt, astr) in sorted(reps_by_deg.items()):
        print(f"  (deg={key[0]}, phi_bar={key[1]}): simplest rep = {astr} (tt={tt})")

    # Test x1*x2 ^ Q(y1..y4) for the simplest rep of EACH (deg, phi_bar) class!
    p_x1x2 = eval_anf_to_tt(2, [0b11])
    aff6 = affine_functions(6)

    res_2p4_ma3 = []
    for key, (nterms, q_tt, q_str) in sorted(reps_by_deg.items()):
        f6 = embed_xor(2, p_x1x2, 4, q_tt)
        shifted_targets = [f6 ^ a for a in aff6]
        print(f"\nTesting x1*x2 ^ ({q_str}) [deg={key[0]}, phi_bar={key[1]}, mod_aff=3] across all 128 affine shifts:")
        found_shifts = exact_streaming_rank3_batch(
            S1_6, shifted_targets, [f"shift_{k}" for k in range(128)], log2_bits=28, row_chunk=64
        )
        dropped = len(found_shifts) > 0
        exact_ma = 3 if dropped else 4
        print(f"  Result: mod_aff(x1*x2 ^ Q) = {exact_ma} (expected 1 + 3 = 4) -> {'DROP!!' if dropped else 'EXACT!'}")
        wit_info = None
        if dropped:
            hit_tt, wit = next(iter(found_shifts.items()))
            a_hit = hit_tt ^ f6
            wit_info = {
                "affine_shift": anf_to_str(6, tt_to_anf(6, a_hit)),
                "witness_subspaces_anf": [anf_to_str(6, tt_to_anf(6, w)) for w in wit],
            }
            print(f"    Affine shift: {wit_info['affine_shift']}")
            for j, wa in enumerate(wit_info["witness_subspaces_anf"]):
                print(f"    subspace {j+1}: {wa}")
        res_2p4_ma3.append({
            "Q_deg": key[0],
            "Q_phi_bar": key[1],
            "Q_tt": q_tt,
            "Q_anf": q_str,
            "expected_mod_aff": 4,
            "exact_mod_aff": exact_ma,
            "strict_drop": dropped,
            "witness": wit_info,
        })

    out = {
        "num_subspaces_n6": int(len(S1_6)),
        "test1_exhaustive_3x3_products": res_3x3,
        "test1_drops_count": sum(1 for r in res_3x3 if r["strict_drop"]),
        "test2_n4_mod_aff3_deg_dist": deg_counts,
        "test2_2p4_mod_aff3_direct_sums": res_2p4_ma3,
        "test2_drops_count": sum(1 for r in res_2p4_ma3 if r["strict_drop"]),
    }
    out_path = os.path.join("results", "exp1c_summary.json")
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)
    print(f"\nSaved full exp1c results to {out_path}")


if __name__ == "__main__":
    main()
