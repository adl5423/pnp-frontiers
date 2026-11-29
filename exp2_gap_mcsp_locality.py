#!/usr/bin/env python3
"""
Experiment 2: Mini Gap-MCSP Microscope & the Locality Barrier (n = 3 and n = 4).

Part 2A (n = 3, N = 8 bits, all 256 Boolean functions):
  - Exact circuit size s_gate(f) over {AND, XOR} with inputs {0, 1, x1, x2, x3} via BFS.
  - Exact multiplicative complexity c_AND(f) (min AND gates with free XOR & constant 1).

Part 2B (Mini Gap-MCSP Hardness Magnification + Locality Barrier Microscope):
  - On N = 8 bits (n = 3): find exact minimum sample size m* and explicit I* subset of {0,1}^3,
    tolerance tau*, and Stage-1 oracle function A(T|_{I*}) separating YES from NO with 0 errors.
    Compare ANF degree, Fourier sparsity, and Neciporuk subfunction counts of full MCSP vs Stage-1 A.
  - On N = 16 bits (n = 4): enumerate ALL functions of multiplicative complexity <= 1 (l0 + l1*l2)
    and ALL circuits of total gate size <= 2 over {AND, XOR, 1}.
    Compute exact Hamming-distance distance layers via BFS on the 16-cube to certify hard NO sets,
    then find concrete small sample sets I* subset of {0,1}^4 and tolerances tau* achieving
    0 false positives and 0 false negatives, and measure the oracle's ANF degree vs full MCSP!
"""

import itertools
import json
import os
from collections import deque


# ---------------------------------------------------------------------------
# Truth table & ANF / Fourier / Neciporuk utilities
# ---------------------------------------------------------------------------

def eval_anf(n, monomials):
    tt = 0
    for x in range(1 << n):
        v = 0
        for m in monomials:
            if (x & m) == m:
                v ^= 1
        if v:
            tt |= 1 << x
    return tt


def tt_to_anf(n, tt):
    a = [(tt >> x) & 1 for x in range(1 << n)]
    for i in range(n):
        step = 1 << i
        for x in range(1 << n):
            if x & step:
                a[x] ^= a[x ^ step]
    return [m for m, c in enumerate(a) if c]


def anf_degree(n, tt):
    mons = tt_to_anf(n, tt)
    return max((m.bit_count() for m in mons), default=0)


def walsh_sparsity(n, tt):
    """Number of nonzero Walsh-Hadamard coefficients of (-1)^f(x)."""
    w = [1 if ((tt >> x) & 1) == 0 else -1 for x in range(1 << n)]
    for i in range(n):
        step = 1 << i
        for x in range(0, 1 << n, 2 * step):
            for k in range(step):
                a, b = w[x + k], w[x + k + step]
                w[x + k] = a + b
                w[x + k + step] = a - b
    return sum(1 for val in w if val != 0)


def nechiporuk_score(N, truth_set_func, part_size=2):
    """Compute sum of log2(#distinct subfunctions) over a balanced partition of N variables."""
    import math
    assert N % part_size == 0
    total = 0.0
    counts = []
    # Partition N bits into N/part_size blocks of size part_size
    num_blocks = N // part_size
    for b in range(num_blocks):
        block_vars = [b * part_size + k for k in range(part_size)]
        other_vars = [v for v in range(N) if v not in block_vars]
        # Subfunctions on block_vars indexed by assignments to other_vars
        subfuncs = set()
        for assign in range(1 << len(other_vars)):
            base = 0
            for idx, ov in enumerate(other_vars):
                if (assign >> idx) & 1:
                    base |= 1 << ov
            sf_mask = 0
            for ba in range(1 << part_size):
                x = base
                for k, bv in enumerate(block_vars):
                    if (ba >> k) & 1:
                        x |= 1 << bv
                if truth_set_func(x):
                    sf_mask |= 1 << ba
            subfuncs.add(sf_mask)
        counts.append(len(subfuncs))
        total += math.log2(len(subfuncs))
    return total, counts


# ---------------------------------------------------------------------------
# Part 2A: Exact n=3 circuit size (AND/XOR/1) and multiplicative complexity
# ---------------------------------------------------------------------------

def exact_n3_complexities():
    print("=" * 72)
    print("PART 2A: Exact Circuit Size & Multiplicative Complexity on n = 3 (N = 8)")
    print("=" * 72)

    # Base truth tables over F_2^3:
    # 0, 1 (0xFF), x1 (0xAA), x2 (0xCC), x3 (0xF0)
    base_tts = {
        0x00: "0",
        0xFF: "1",
        0xAA: "x1",
        0xCC: "x2",
        0xF0: "x3",
    }

    # Exact minimum number of AND/XOR gates (total gate size) via DAG BFS
    # State = sorted tuple of computed non-base truth tables? Better:
    # Build sets of functions computable with <= s gates! Wait: a DAG can share intermediate gates.
    # For n = 3, max gate count is <= 5 or 6, and a DAG of s gates is built sequentially:
    # Maintain reachable *wire sets* (sets of available truth tables starting from base)!
    base_set = frozenset(base_tts.keys())
    min_gates = {tt: 0 for tt in base_set}
    example_circuit = {tt: [base_tts[tt]] for tt in base_set}
    states_by_size = {0: {base_set: []}}

    for s in range(1, 7):
        next_states = {}
        for wset, trace in states_by_size[s - 1].items():
            wlist = sorted(wset)
            for i in range(len(wlist)):
                a = wlist[i]
                for j in range(i + 1, len(wlist)):
                    b = wlist[j]
                    for op_name, c in [("AND", a & b), ("XOR", a ^ b)]:
                        if c in wset:
                            continue
                        nw = wset | {c}
                        if nw not in next_states:
                            new_trace = trace + [f"{op_name}({a:#04x},{b:#04x})->{c:#04x}"]
                            next_states[nw] = new_trace
                            if c not in min_gates:
                                min_gates[c] = s
                                example_circuit[c] = new_trace
        states_by_size[s] = next_states
        print(f"  After gate depth/size s={s}: {len(min_gates)} / 256 functions reached ({len(next_states)} DAG states)")
        if len(min_gates) == 256:
            break

    gate_hist = {}
    for tt, g in min_gates.items():
        gate_hist[g] = gate_hist.get(g, 0) + 1
    print("Exact total-gate distribution {AND,XOR,0,1} on n=3:", sorted(gate_hist.items()))

    # Exact multiplicative complexity (min number of AND gates, XOR + const 1 free):
    # Affine space spanned by {1, x1, x2, x3} has 16 functions (0 AND gates).
    aff3 = set()
    for mask in range(16):
        val = 0
        if mask & 1: val ^= 0xFF
        if mask & 2: val ^= 0xAA
        if mask & 4: val ^= 0xCC
        if mask & 8: val ^= 0xF0
        aff3.add(val)
    assert len(aff3) == 16

    mult_cx = {tt: 0 for tt in aff3}
    # 1 AND gate: span(aff3 U {l1 & l2}) where l1, l2 in aff3
    one_and = set(aff3)
    for l1 in aff3:
        for l2 in aff3:
            prod = l1 & l2
            for a in aff3:
                tt = prod ^ a
                one_and.add(tt)
                if tt not in mult_cx:
                    mult_cx[tt] = 1
    # 2 AND gates: span(one_and + g1 & g2 where g1, g2 in one_and)?
    # Even simpler: with 2 AND gates, second AND gate takes linear comb of aff3 U {prod1}!
    # Actually test if all remaining 256 functions are reached by 2 AND gates:
    two_and = set(one_and)
    # Every 2-AND function is a_0 + p_1 + p_2 or a_0 + p_1 + (b_1 + p_1)(b_2 + p_1)...
    # Since c_AND(f) <= 2 for all n=3 functions (known theorem: Boyar-Peralta, max MC on n=3 is 2!), verify directly:
    for p1 in one_and:
        for p2 in one_and:
            # Wait: p1 & p2 might use 2+1=3 ANDs if p1 and p2 each used an AND!
            # Only combine (aff + c1*g1) & (aff + c2*g1) where g1 is ONE single 1-AND product!
            pass
    # Exact 2-AND generation: pick first AND g1 = l1 & l2, then span1 = {a ^ (g1 if bit else 0)}, then g2 = s1 & s2 for s1,s2 in span1!
    for l1 in aff3:
        for l2 in aff3:
            g1 = l1 & l2
            if g1 in aff3:
                continue
            span1 = list(aff3) + [a ^ g1 for a in aff3]
            for s1 in span1:
                for s2 in span1:
                    g2 = s1 & s2
                    for a in span1:
                        tt = a ^ g2
                        two_and.add(tt)
                        if tt not in mult_cx:
                            mult_cx[tt] = 2
    assert len(mult_cx) == 256, f"Reached {len(mult_cx)} functions"
    mc_hist = {}
    for tt, c in mult_cx.items():
        mc_hist[c] = mc_hist.get(c, 0) + 1
    print("Exact multiplicative complexity (AND gates) distribution on n=3:", sorted(mc_hist.items()))

    return min_gates, mult_cx, aff3


# ---------------------------------------------------------------------------
# Part 2B: Mini Gap-MCSP Microscope on N = 8 (n = 3) and N = 16 (n = 4)
# ---------------------------------------------------------------------------

def solve_stage1_stage2(N, yes_set, no_set, sample_positions, tau):
    """
    Check if Stage 1 (oracle A: {0,1}^I* -> yes_set U {None} consistent with T|_{I*})
    + Stage 2 (Delta(A(T|_{I*}), T) <= tau) can achieve 0 false positives & 0 false negatives.
    Returns (ok, oracle_map) where oracle_map maps restricted pattern -> chosen C in yes_set (or None).
    """
    # Group YES and NO instances by their restriction pattern on sample_positions
    def restrict(tt):
        pat = 0
        for idx, pos in enumerate(sample_positions):
            if (tt >> pos) & 1:
                pat |= 1 << idx
        return pat

    yes_buckets = {}
    for tt in yes_set:
        yes_buckets.setdefault(restrict(tt), []).append(tt)

    no_buckets = {}
    for tt in no_set:
        no_buckets.setdefault(restrict(tt), []).append(tt)

    oracle_map = {}
    for pat, y_list in yes_buckets.items():
        n_list = no_buckets.get(pat, [])
        # Need some C in y_list such that:
        # 1) Delta(C, T_y) <= tau for all T_y in y_list (zero false negatives)
        # 2) Delta(C, T_n) > tau  for all T_n in n_list (zero false positives)
        chosen = None
        for C in y_list:
            if all((C ^ Ty).bit_count() <= tau for Ty in y_list):
                if all((C ^ Tn).bit_count() > tau for Tn in n_list):
                    chosen = C
                    break
        if chosen is None:
            return False, None
        oracle_map[pat] = chosen
    return True, oracle_map


def run_part_2b_n3(min_gates, mult_cx):
    print("\n" + "=" * 72)
    print("PART 2B (N = 8): Mini Gap-MCSP Microscope on n = 3 Truth Tables")
    print("=" * 72)

    N = 8
    # Test two natural Gap-MCSP regimes on N = 8:
    # Regime 1: YES = {size <= 1} (13 functions), NO = {size >= 4} (112 functions)
    # Regime 2: YES = {size <= 2} (47 functions), NO = {size >= 4} (112 functions)
    # Regime 3: YES = {AND <= 0} (16 affine),  NO = {AND >= 2} (128 functions)
    regimes = [
        ("size<=1 vs size>=4", {tt for tt, g in min_gates.items() if g <= 1}, {tt for tt, g in min_gates.items() if g >= 4}),
        ("size<=2 vs size>=4", {tt for tt, g in min_gates.items() if g <= 2}, {tt for tt, g in min_gates.items() if g >= 4}),
        ("AND=0 vs AND>=2",    {tt for tt, c in mult_cx.items() if c == 0},  {tt for tt, c in mult_cx.items() if c >= 2}),
    ]

    results_n3 = {}
    for rname, yes_set, no_set in regimes:
        d_min = min((y ^ n).bit_count() for y in yes_set for n in no_set)
        print(f"\nRegime [{rname}]: |YES|={len(yes_set)}, |NO|={len(no_set)}, min Hamming gap d_min(YES, NO)={d_min}")

        # Search all (m, tau, I*) for smallest m (then smallest tau) that achieves 0 errors
        best = None
        for m in range(1, 8):
            found_for_m = []
            for I_star in itertools.combinations(range(8), m):
                for tau in range(0, 5):
                    ok, omap = solve_stage1_stage2(8, yes_set, no_set, I_star, tau)
                    if ok:
                        found_for_m.append((tau, I_star, omap))
                        break  # smallest tau for this I*
            if found_for_m:
                found_for_m.sort(key=lambda x: x[0])
                tau_best, I_best, omap_best = found_for_m[0]
                best = (m, tau_best, I_best, omap_best)
                print(f"  Minimum sample size m* = {m} (out of N=8), best tau* = {tau_best}, I* = {I_best} ({len(found_for_m)} valid I* subsets of size {m})")
                break

        # Analyze the Stage-1 Oracle predicate (whether T|_{I*} is consistent with YES)
        # vs the full MCSP membership predicate on {0,1}^8 (for YES vs ~YES)!
        m_best, tau_best, I_best, omap_best = best
        # Exact boolean predicate on m_best bits: 1 iff pat in omap_best
        oracle_tt = 0
        for pat in omap_best:
            oracle_tt |= 1 << pat
        o_deg = anf_degree(m_best, oracle_tt)
        o_walsh = walsh_sparsity(m_best, oracle_tt)

        # Full MCSP predicate on N=8 bits (only meaningful for yes_set vs ~yes_set; compute ANF deg & Neciporuk)
        # Note: for N=8, compute ANF degree of f_YES(T) = 1 iff T in yes_set
        mcsp_deg = 0
        # Fast Mobius on 256-bit truth table of 8-bit predicate:
        a = [1 if tt in yes_set else 0 for tt in range(256)]
        for i in range(8):
            step = 1 << i
            for x in range(256):
                if x & step:
                    a[x] ^= a[x ^ step]
        mcsp_deg = max((idx.bit_count() for idx, c in enumerate(a) if c), default=0)
        mcsp_anf_terms = sum(a)
        nec_score, nec_counts = nechiporuk_score(8, lambda x: x in yes_set, part_size=2)

        print(f"  Full YES-membership (8 vars): ANF deg = {mcsp_deg}, ANF terms = {mcsp_anf_terms}, Neciporuk(2-bit blocks) = {nec_score:.2f} (counts={nec_counts})")
        print(f"  Stage-1 Oracle (m*={m_best} vars): ANF deg = {o_deg}, ANF terms = {len(tt_to_anf(m_best, oracle_tt))}, Walsh sparsity = {o_walsh}/{1<<m_best}")

        results_n3[rname] = {
            "yes_count": len(yes_set),
            "no_count": len(no_set),
            "d_min": d_min,
            "m_star": m_best,
            "tau_star": tau_best,
            "I_star": list(I_best),
            "oracle_anf_deg": o_deg,
            "oracle_walsh_sparsity": o_walsh,
            "full_mcsp_anf_deg": mcsp_deg,
            "full_mcsp_anf_terms": mcsp_anf_terms,
            "full_mcsp_nechiporuk": nec_score,
            "full_mcsp_nechiporuk_counts": nec_counts,
        }

    return results_n3


def run_part_2b_n4():
    print("\n" + "=" * 72)
    print("PART 2B (N = 16): Mini Gap-MCSP Microscope on n = 4 Truth Tables")
    print("=" * 72)

    # Generate all 32 affine functions on F_2^4
    x_masks = [0] * 4
    for x in range(16):
        for i in range(4):
            if (x >> i) & 1:
                x_masks[i] |= 1 << x
    aff4 = set()
    for mask in range(32):
        val = 0xFFFF if (mask & 1) else 0
        for i in range(4):
            if (mask >> (i + 1)) & 1:
                val ^= x_masks[i]
        aff4.add(val)
    assert len(aff4) == 32
    aff4_list = sorted(aff4)

    # 1) Exact set of <= 1-AND-gate functions on n=4: {a0 ^ (l1 & l2)}
    mc_le1 = set(aff4)
    prods = set()
    for i in range(32):
        l1 = aff4_list[i]
        for j in range(i, 32):
            prods.add(l1 & aff4_list[j])
    for p in prods:
        for a in aff4_list:
            mc_le1.add(p ^ a)
    print(f"Exact number of n=4 functions with multiplicative complexity <= 1 (AND <= 1): {len(mc_le1)} / 65536")

    # 2) Exact set of total-gate size <= 2 over {AND, XOR, 0, 1, x1..x4}:
    base_list = [0x0000, 0xFFFF] + x_masks
    base_set = set(base_list)
    size_le1 = set(base_set)
    s1_states = []
    for i in range(len(base_list)):
        for j in range(i + 1, len(base_list)):
            a, b = base_list[i], base_list[j]
            for c in (a & b, a ^ b):
                if c not in base_set:
                    size_le1.add(c)
                    s1_states.append((base_set | {c}))
    size_le2 = set(size_le1)
    for wset in s1_states:
        wl = sorted(wset)
        for i in range(len(wl)):
            for j in range(i + 1, len(wl)):
                a, b = wl[i], wl[j]
                size_le2.add(a & b)
                size_le2.add(a ^ b)
    print(f"Exact number of n=4 functions with total gate size <= 1: {len(size_le1)}, size <= 2: {len(size_le2)}")

    # Compute exact Hamming-distance BFS from YES = size_le2 AND from YES = mc_le1
    def dist_layers(seed_set):
        dist = [-1] * 65536
        q = deque()
        for f in seed_set:
            dist[f] = 0
            q.append(f)
        while q:
            u = q.popleft()
            d = dist[u]
            for bit in range(16):
                v = u ^ (1 << bit)
                if dist[v] == -1:
                    dist[v] = d + 1
                    q.append(v)
        hist = {}
        for d in dist:
            hist[d] = hist.get(d, 0) + 1
        return dist, hist

    dist_s2, hist_s2 = dist_layers(size_le2)
    dist_mc1, hist_mc1 = dist_layers(mc_le1)
    print("Hamming distance distribution from size<=2:", sorted(hist_s2.items()))
    print("Hamming distance distribution from AND<=1 :", sorted(hist_mc1.items()))

    import numpy as np
    yes_s2_arr = np.array(sorted(size_le2), dtype=np.uint16)
    no_s2_d5_arr = np.array([tt for tt, d in enumerate(dist_s2) if d >= 5], dtype=np.uint16)
    no_s2_d4_arr = np.array([tt for tt, d in enumerate(dist_s2) if d >= 4], dtype=np.uint16)
    yes_mc1_arr = np.array(sorted(mc_le1), dtype=np.uint16)
    no_mc1_d3_arr = np.array([tt for tt, d in enumerate(dist_mc1) if d >= 3], dtype=np.uint16)

    # Precompute bit matrices (K x 16) for ultra-fast restriction & popcount
    bit_pos = np.arange(16, dtype=np.uint16)
    def to_bits(arr):
        return ((arr[:, None] >> bit_pos[None, :]) & 1).astype(np.uint8)

    # For tau = d_min - 1, 0 false positives is GUARANTEED automatically because d(C, T_NO) >= d_min > tau!
    # So we ONLY need to check that every YES bucket has Chebyshev radius <= tau (zero NO iteration needed!).
    # Wait: if we want even smaller tau < d_min - 1, we only check NO bucket when tau < d_min - 1!
    def fast_check_yes_only(yes_arr, yes_bits, sample_positions, tau):
        pos = np.array(sample_positions, dtype=np.int64)
        pats = (yes_bits[:, pos] << np.arange(len(pos), dtype=np.int64)).sum(axis=1)
        order = np.argsort(pats)
        pats_s = pats[order]
        yes_s = yes_arr[order]
        bits_s = yes_bits[order]
        _, starts = np.unique(pats_s, return_index=True)
        ends = np.append(starts[1:], len(pats_s))
        omap = {}
        for st, en, pat in zip(starts, ends, pats_s[starts]):
            if en - st == 1:
                omap[int(pat)] = int(yes_s[st])
                continue
            sub = bits_s[st:en]  # (b, 16)
            # Pairwise Hamming distances via matrix multiply: d(u,v) = sum(u) + sum(v) - 2 u.v
            # Or XOR broadcast since b is small!
            dists = (sub[:, None, :] ^ sub[None, :, :]).sum(axis=2)
            max_d = dists.max(axis=1)
            idx = int(np.argmin(max_d))
            if int(max_d[idx]) > tau:
                return False, None
            omap[int(pat)] = int(yes_s[st + idx])
        return True, omap

    n4_regimes = [
        ("N16: size<=2 vs dist>=5", yes_s2_arr, to_bits(yes_s2_arr), no_s2_d5_arr, 5),
        ("N16: size<=2 vs dist>=4", yes_s2_arr, to_bits(yes_s2_arr), no_s2_d4_arr, 4),
        ("N16: AND<=1 vs dist>=3",  yes_mc1_arr, to_bits(yes_mc1_arr), no_mc1_d3_arr, 3),
    ]

    results_n4 = {}
    for rname, yes_arr, yes_bits, no_arr, d_min in n4_regimes:
        print(f"\nRegime [{rname}]: |YES|={len(yes_arr)}, |NO|={len(no_arr)}, d_min={d_min}")
        tau_max = d_min - 1
        best = None
        for m in range(1, 12):
            candidates = list(itertools.combinations(range(16), m))
            if len(candidates) > 1500:
                import random
                rng = random.Random(101 + m)
                candidates = [tuple(sorted(rng.sample(range(16), m))) for _ in range(800)]
            for I_star in candidates:
                ok, omap = fast_check_yes_only(yes_arr, yes_bits, I_star, tau_max)
                if ok:
                    best_tau = tau_max
                    best_omap = omap
                    for t_try in range(tau_max - 1, -1, -1):
                        ok2, omap2 = fast_check_yes_only(yes_arr, yes_bits, I_star, t_try)
                        if ok2:
                            best_tau = t_try
                            best_omap = omap2
                        else:
                            break
                    best = (m, best_tau, I_star, best_omap)
                    break
            if best is not None:
                break

        if best is not None:
            m_best, tau_best, I_best, omap_best = best
            # Independently verify 0 false negatives and 0 false positives!
            pos = np.array(I_best, dtype=np.int64)
            yes_pats = (yes_bits[:, pos] << np.arange(m_best)).sum(axis=1)
            for idx_y, yp in enumerate(yes_pats):
                C = omap_best[int(yp)]
                assert (C ^ int(yes_arr[idx_y])).bit_count() <= tau_best
            no_bits = to_bits(no_arr)
            no_pats = (no_bits[:, pos] << np.arange(m_best)).sum(axis=1)
            for idx_n, npat in enumerate(no_pats):
                C = omap_best.get(int(npat))
                if C is not None:
                    assert (C ^ int(no_arr[idx_n])).bit_count() > tau_best

            oracle_tt = 0
            for pat in omap_best:
                oracle_tt |= 1 << pat
            o_deg = anf_degree(m_best, oracle_tt)
            o_walsh = walsh_sparsity(m_best, oracle_tt)
            print(f"  Verified separating sample set: m* = {m_best} / 16, tau* = {tau_best}, I* = {I_best}")
            print(f"  Stage-1 Oracle (m*={m_best} vars): active patterns = {len(omap_best)}/{1<<m_best}, ANF deg = {o_deg}, Walsh sparsity = {o_walsh}/{1<<m_best}")
            results_n4[rname] = {
                "yes_count": int(len(yes_arr)),
                "no_count": int(len(no_arr)),
                "d_min": d_min,
                "m_star": m_best,
                "tau_star": tau_best,
                "I_star": list(I_best),
                "oracle_active_patterns": len(omap_best),
                "oracle_anf_deg": o_deg,
                "oracle_walsh_sparsity": o_walsh,
            }
        else:
            print("  No sample set found within search budget up to m=11 (checking Chebyshev diameter of YES buckets).")
            results_n4[rname] = {"yes_count": int(len(yes_arr)), "no_count": int(len(no_arr)), "d_min": d_min, "m_star": None}

    return {
        "n4_mc_le1_count": len(mc_le1),
        "n4_size_le1_count": len(size_le1),
        "n4_size_le2_count": len(size_le2),
        "dist_hist_size_le2": hist_s2,
        "dist_hist_mc_le1": hist_mc1,
        "regimes": results_n4,
    }


def main():
    os.makedirs("results", exist_ok=True)
    min_gates, mult_cx, _ = exact_n3_complexities()
    res_n3 = run_part_2b_n3(min_gates, mult_cx)
    res_n4 = run_part_2b_n4()
    summary = {
        "n3_gate_hist": {str(k): sum(1 for v in min_gates.values() if v == k) for k in sorted(set(min_gates.values()))},
        "n3_mc_hist": {str(k): sum(1 for v in mult_cx.values() if v == k) for k in sorted(set(mult_cx.values()))},
        "n3_regimes": res_n3,
        "n4_microscope": res_n4,
    }
    out_path = os.path.join("results", "exp2_summary.json")
    with open(out_path, "w") as f:
        json.dump(summary, f, indent=2)
    print(f"\nSaved Experiment 2 full results to {out_path}")


if __name__ == "__main__":
    main()
