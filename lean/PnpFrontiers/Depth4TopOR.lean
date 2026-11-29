/-
  Depth4TopOR.lean

  Machine-checked formalization (zero Mathlib, zero sorry, zero custom axioms)
  upgrading our truly exponential 2^{\Omega(n)} depth-4 circuit lower bounds from
  top `MOD_2` gates to TOP `OR` and TOP `AND` gates — genuine depth-4 AC^0[2]
  circuits with ZERO parity gate at the top!

  Specifically, we prove:
    1. `or_to_xor_half_exactWt`:
       Pure-Nat averaging / pigeonhole over all 2^S subsets R <= [S]:
       If `OR_{i=1}^S f_i(x) = EXACT_d(x)` for all x in F_2^n, then there exists a
       sublist `sub` of `fs` (`sub.length <= fs.length`) whose XOR `H(x)` vanishes on
       all `wt(x) != d` and equals `true` on AT LEAST `(1/2) * choose n d` weight-d inputs!
    2. `subExactWt_feature_map_lower_bound`:
       Any Boolean function `h` supported inside `{wt(x) = d}` has Hankel rank at least
       `|{x : wt(x) = d, h(x) = true}|` (diagonal identity submatrix of `M_h^(d)`!).
    3. `depth4_or_affine_kcnf_lower_bound` & `depth4_or_affine_2cnf_exponential_lower_bound`:
       100% UNCONDITIONAL (zero external theorems!) truly exponential lower bound for
       depth-4 `OR o AND o OR_k o MOD_2` (DNF of arbitrary affine k-CNFs, a genuine
       depth-4 AC^0 o MOD_2 class!) computing `EXACT_d`:
         3125^m <= 2 * (5*m + 1) * 2808^m * S    for k = 2!
    4. `depth4_or_quad_variety_end_to_end` & `depth4_and_or_quad_variety_end_to_end`:
       Truly exponential 2^{\Omega(n)} lower bound for UNRESTRICTED depth-4
         `OR o AND o MOD_2 o AND_2`   (unbounded union of arbitrary quadratic varieties)
       computing `EXACT_d`, and its De Morgan dual `AND o OR o MOD_2 o AND_2`
       computing `!EXACT_d` (modulo the exact same Cohen-Moshkovitz [2022] hypothesis `hCM`)!
-/

import PnpFrontiers.ConjectureQBridge

namespace PnpFrontiers.Depth4TopOR

open PnpFrontiers.HankelExponentialLowerBound
open PnpFrontiers.Depth4AffineKCNF
open PnpFrontiers.Depth4QuadraticVarieties
open PnpFrontiers.ConjectureQBridge

/-! ## 1. Subset-XOR Filtering & Exact Pure-Nat Averaging for Top `OR` Gates -/

/-- Disjunction (top `OR` gate) of a list of Boolean functions on `F_2^n`. -/
def orFuns {n : Nat} (fs : List (BitVecN n → Bool)) (x : BitVecN n) : Bool :=
  fs.any (fun f => f x)

/-- Filter any list `xs` by a bitmask `mask : BitVecN xs.length`. -/
def filterByMask {α : Type} : (xs : List α) → BitVecN xs.length → List α
  | [], _ => []
  | a :: rest, mask =>
    let tl := filterByMask rest (tailB mask)
    if mask ⟨0, Nat.zero_lt_succ rest.length⟩ then a :: tl else tl

theorem filterByMask_length_le {α : Type} (xs : List α) (mask : BitVecN xs.length) :
    (filterByMask xs mask).length ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons a rest ih =>
    unfold filterByMask
    cases (mask ⟨0, Nat.zero_lt_succ rest.length⟩) with
    | false => exact Nat.le_trans (ih (tailB mask)) (Nat.le_succ _)
    | true => exact Nat.succ_le_succ (ih (tailB mask))

theorem filterByMask_mem {α : Type} (xs : List α) (mask : BitVecN xs.length) (a : α) :
    a ∈ filterByMask xs mask → a ∈ xs := by
  induction xs with
  | nil => intro h; cases h
  | cons b rest ih =>
    unfold filterByMask
    cases (mask ⟨0, Nat.zero_lt_succ rest.length⟩) with
    | false => intro h; exact List.Mem.tail _ (ih (tailB mask) h)
    | true =>
      intro h
      cases h with
      | head => exact List.Mem.head _
      | tail _ htl => exact List.Mem.tail _ (ih (tailB mask) htl)

/-- XOR of the sublist selected by `mask` matches `linCombList`. -/
theorem xorFuns_filterByMask {n : Nat} (fs : List (BitVecN n → Bool)) (mask : BitVecN fs.length)
    (x : BitVecN n) :
    xorFuns (filterByMask fs mask) x = linCombList fs mask (fun f y => f y) x := by
  induction fs with
  | nil => rfl
  | cons f rest ih =>
    have hR : linCombList (f :: rest) mask (fun g y => g y) x =
        xor (mask ⟨0, Nat.zero_lt_succ rest.length⟩ && f x)
            (linCombList rest (tailB mask) (fun g y => g y) x) := rfl
    rw [hR]; unfold filterByMask
    cases (mask ⟨0, Nat.zero_lt_succ rest.length⟩) with
    | false =>
      simp only [Bool.false_and, Bool.false_xor]
      exact ih (tailB mask)
    | true =>
      simp only [Bool.true_and]
      change xor (f x) (xorFuns (filterByMask rest (tailB mask)) x) = _
      rw [ih (tailB mask)]

/-- If `orFuns fs x = false`, then EVERY subset XOR of `fs` evaluates to `false` at `x`. -/
theorem subsetXor_false_of_orFuns_false {n : Nat} (fs : List (BitVecN n → Bool))
    (mask : BitVecN fs.length) (x : BitVecN n) (hor : orFuns fs x = false) :
    xorFuns (filterByMask fs mask) x = false := by
  induction fs with
  | nil => rfl
  | cons f rest ih =>
    unfold orFuns at hor
    simp only [List.any_cons, Bool.or_eq_false_iff] at hor
    unfold filterByMask
    cases (mask ⟨0, Nat.zero_lt_succ rest.length⟩) with
    | false => exact ih (tailB mask) hor.2
    | true =>
      change xor (f x) (xorFuns (filterByMask rest (tailB mask)) x) = false
      rw [hor.1, ih (tailB mask) hor.2]; rfl

theorem countBool_add_not (k : Nat) (g : BitVecN k → Bool) :
    countBool k g + countBool k (fun x => !g x) = 2 ^ k := by
  induction k with
  | zero =>
    unfold countBool; dsimp only
    cases (g (fun i => Fin.elim0 i)) <;> decide
  | succ m ih =>
    have h1 := ih (fun x => g (consB false x))
    have h2 := ih (fun x => g (consB true x))
    change (countBool m (fun x => g (consB false x)) + countBool m (fun x => g (consB true x))) +
           (countBool m (fun x => !g (consB false x)) + countBool m (fun x => !g (consB true x))) =
           2 ^ (m + 1)
    rw [Nat.pow_succ]; omega

/-- Exact 50/50 Balance Lemma: if `orFuns fs x = true`, then EXACTLY HALF of all `2^fs.length`
    subset masks make `xorFuns (filterByMask fs mask) x = true`! -/
theorem countBool_subsetXor_of_orFuns_true {n : Nat} (fs : List (BitVecN n → Bool)) (x : BitVecN n)
    (hor : orFuns fs x = true) :
    2 * countBool fs.length (fun mask => xorFuns (filterByMask fs mask) x) = 2 ^ fs.length := by
  have hlin : (fun mask => xorFuns (filterByMask fs mask) x) =
              (fun mask => linCombList fs mask (fun f y => f y) x) := by
    funext mask; exact xorFuns_filterByMask fs mask x
  rw [hlin]; clear hlin
  induction fs with
  | nil => unfold orFuns at hor; cases hor
  | cons f rest ih =>
    have hsplit : countBool (f :: rest).length (fun mask => linCombList (f :: rest) mask (fun g y => g y) x) =
        countBool rest.length (fun m => linCombList (f :: rest) (consB false m) (fun g y => g y) x) +
        countBool rest.length (fun m => linCombList (f :: rest) (consB true m) (fun g y => g y) x) := rfl
    have hf0 : (fun m => linCombList (f :: rest) (consB false m) (fun g y => g y) x) =
               (fun m => linCombList rest m (fun g y => g y) x) := by
      funext m
      have h : linCombList (f :: rest) (consB false m) (fun g y => g y) x =
               xor (false && f x) (linCombList rest m (fun g y => g y) x) := rfl
      rw [h, Bool.false_and, Bool.false_xor]
    have hf1 : (fun m => linCombList (f :: rest) (consB true m) (fun g y => g y) x) =
               (fun m => xor (f x) (linCombList rest m (fun g y => g y) x)) := by
      funext m
      have h : linCombList (f :: rest) (consB true m) (fun g y => g y) x =
               xor (true && f x) (linCombList rest m (fun g y => g y) x) := rfl
      rw [h, Bool.true_and]
    rw [hsplit, hf0, hf1]
    cases hfx : f x with
    | true =>
      have hnot : (fun m => xor true (linCombList rest m (fun g y => g y) x)) =
                  (fun m => !(linCombList rest m (fun g y => g y) x)) := by
        funext m; cases (linCombList rest m (fun g y => g y) x) <;> rfl
      rw [hnot, countBool_add_not rest.length]
      change 2 * 2 ^ rest.length = 2 ^ (rest.length + 1)
      rw [Nat.pow_succ, Nat.mul_comm]
    | false =>
      unfold orFuns at hor
      simp only [List.any_cons, hfx, Bool.false_or] at hor
      have hsame : (fun m => xor false (linCombList rest m (fun g y => g y) x)) =
                   (fun m => linCombList rest m (fun g y => g y) x) := by
        funext m; exact Bool.false_xor _
      rw [hsame]
      have hih := ih hor
      have h2 : 2 ^ (f :: rest).length = 2 ^ rest.length * 2 := Nat.pow_succ 2 rest.length
      have hdup : 2 * (countBool rest.length (fun m => linCombList rest m (fun g y => g y) x) +
                       countBool rest.length (fun m => linCombList rest m (fun g y => g y) x)) =
                  2 * (2 * countBool rest.length (fun m => linCombList rest m (fun g y => g y) x)) :=
        congrArg (2 * ·) (Nat.two_mul _).symm
      rw [hdup, hih, h2, Nat.mul_comm]

/-- Pure-Nat averaging / pigeonhole over `BitVecN k`:
    if `2^k * A <= 2 * sumNatBV k g`, then there exists `m : BitVecN k` with `A <= 2 * g m`! -/
theorem exists_ge_of_sumNatBV_ge (k A : Nat) (g : BitVecN k → Nat)
    (h : 2 ^ k * A ≤ 2 * sumNatBV k g) :
    ∃ m : BitVecN k, A ≤ 2 * g m := by
  induction k with
  | zero =>
    refine ⟨fun i => Fin.elim0 i, ?_⟩
    simpa [sumNatBV] using h
  | succ r ih =>
    have hsplit : sumNatBV (r + 1) g =
        sumNatBV r (fun x => g (consB false x)) + sumNatBV r (fun x => g (consB true x)) := rfl
    rw [hsplit, Nat.pow_succ] at h
    -- Either `2^r * A <= 2 * sum0` or `2^r * A <= 2 * sum1`!
    by_cases h0 : 2 ^ r * A ≤ 2 * sumNatBV r (fun x => g (consB false x))
    · obtain ⟨m, hm⟩ := ih (fun x => g (consB false x)) h0
      exact ⟨consB false m, hm⟩
    · have h1 : 2 ^ r * A ≤ 2 * sumNatBV r (fun x => g (consB true x)) := by
        have hmul : 2 ^ r * 2 * A = 2 ^ r * A + 2 ^ r * A := by
          rw [Nat.mul_assoc, Nat.mul_comm 2 A, ← Nat.mul_assoc, Nat.mul_two]
        omega
      obtain ⟨m, hm⟩ := ih (fun x => g (consB true x)) h1
      exact ⟨consB true m, hm⟩

theorem sumNatBV_add (k : Nat) (f g : BitVecN k → Nat) :
    sumNatBV k (fun x => f x + g x) = sumNatBV k f + sumNatBV k g := by
  induction k with
  | zero => rfl
  | succ r ih =>
    change sumNatBV r (fun x => f (consB false x) + g (consB false x)) +
           sumNatBV r (fun x => f (consB true x) + g (consB true x)) =
           (sumNatBV r (fun x => f (consB false x)) + sumNatBV r (fun x => f (consB true x))) +
           (sumNatBV r (fun x => g (consB false x)) + sumNatBV r (fun x => g (consB true x)))
    rw [ih, ih]; omega

theorem sumNatBV_indicator (k : Nat) (p : BitVecN k → Bool) :
    sumNatBV k (fun x => if p x then 1 else 0) = countBool k p := by
  induction k with
  | zero => rfl
  | succ r ih =>
    change sumNatBV r _ + sumNatBV r _ = countBool r _ + countBool r _
    rw [ih, ih]

/-- Double-counting swap between a list `L` and `sumNatBV k`. -/
theorem sumNatBV_filter_length {α : Type} (k : Nat) (L : List α) (p : BitVecN k → α → Bool) :
    sumNatBV k (fun m => (L.filter (p m)).length) =
      L.foldr (fun a acc => countBool k (fun m => p m a) + acc) 0 := by
  induction L with
  | nil =>
    have hz : ∀ m, sumNatBV m (fun _ => 0) = 0 := by
      intro m
      induction m with
      | zero => rfl
      | succ r ihr => change sumNatBV r (fun _ => 0) + sumNatBV r (fun _ => 0) = 0; rw [ihr]
    exact hz k
  | cons a rest ih =>
    have hstep : (fun m => ((a :: rest).filter (p m)).length) =
                 (fun m => (if p m a then 1 else 0) + (rest.filter (p m)).length) := by
      funext m
      simp only [List.filter_cons]
      cases (p m a) <;> simp [Nat.add_comm]
    rw [hstep, sumNatBV_add, sumNatBV_indicator, ih]; rfl

/-- MASTER TOP-`OR` TO SUBSET-`XOR` AVERAGING THEOREM:
    If `OR(fs) = EXACT_d` on `F_2^n`, then there exists a bitmask `mask : BitVecN fs.length`
    such that `H := xorFuns (filterByMask fs mask)` satisfies:
      1. `∀ x, exactWt n d x = false → H x = false`, and
      2. `choose n d <= 2 * ((vecsOfWt n d).filter H).length`! -/
theorem or_to_xor_half_exactWt (n d : Nat) (fs : List (BitVecN n → Bool))
    (hcomp : ∀ x : BitVecN n, exactWt n d x = orFuns fs x) :
    ∃ mask : BitVecN fs.length,
      (∀ x : BitVecN n, exactWt n d x = false → xorFuns (filterByMask fs mask) x = false) ∧
      choose n d ≤ 2 * ((vecsOfWt n d).filter (xorFuns (filterByMask fs mask))).length := by
  let g : BitVecN fs.length → Nat := fun mask =>
    ((vecsOfWt n d).filter (xorFuns (filterByMask fs mask))).length
  have hsum : 2 * sumNatBV fs.length g = 2 ^ fs.length * choose n d := by
    change 2 * sumNatBV fs.length (fun mask => ((vecsOfWt n d).filter (fun x => xorFuns (filterByMask fs mask) x)).length) = _
    rw [sumNatBV_filter_length]
    have hfold : ∀ (L : List (BitVecN n)),
        (∀ x ∈ L, wt n x = d) →
        2 * L.foldr (fun x acc => countBool fs.length (fun mask => xorFuns (filterByMask fs mask) x) + acc) 0 =
          2 ^ fs.length * L.length := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons x rest ih =>
        intro hwt
        have hwx : wt n x = d := hwt x (List.Mem.head _)
        have horx : orFuns fs x = true := by
          rw [← hcomp x]; unfold exactWt; exact decide_eq_true hwx
        have hcnt := countBool_subsetXor_of_orFuns_true fs x horx
        have hih := ih (fun y hy => hwt y (List.Mem.tail _ hy))
        simp only [List.foldr, List.length_cons, Nat.mul_add, hcnt, hih, Nat.mul_one]
        rw [Nat.add_comm]
    rw [hfold (vecsOfWt n d) (vecsOfWt_wt n d), vecsOfWt_length n d]
  obtain ⟨mask, hmask⟩ := exists_ge_of_sumNatBV_ge fs.length (choose n d) g (Nat.le_of_eq hsum.symm)
  refine ⟨mask, ?_, hmask⟩
  intro x hx
  apply subsetXor_false_of_orFuns_false fs mask x
  rw [← hcomp x, hx]

/-! ## 2. Diagonal Identity Hankel Submatrix Lower Bound for Sub-Exact-Weight Functions -/

/-- Filtering preserves `List.Nodup`. -/
theorem nodup_filter {α : Type} (p : α → Bool) (L : List α) (h : L.Nodup) :
    (L.filter p).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    have ⟨hna, hrest⟩ := List.nodup_cons.mp h
    simp only [List.filter_cons]
    cases (p a) with
    | false => exact ih hrest
    | true =>
      exact List.nodup_cons.mpr ⟨fun hmem => hna (List.mem_filter.mp hmem).1, ih hrest⟩

/-- Diagonal Identity Matrix Lemma:
    If `h : BitVecN n -> Bool` vanishes whenever `wt(x) != d`, then for any `v, w in F_2^n`
    of weight `d`:
      `sumF2 n (fun x => h x && evalMon n v x && evalMon n w x) = if v = w then h v else false`! -/
theorem subExactWt_hankel_diagonal (n d : Nat) (h : BitVecN n → Bool)
    (hsupp : ∀ x : BitVecN n, exactWt n d x = false → h x = false)
    (v w : BitVecN n) (hv : wt n v = d) (hw : wt n w = d) :
    sumF2 n (fun x => h x && evalMon n v x && evalMon n w x) =
      (h v && beqBitVecN n v w) := by
  have hpoint : ∀ x : BitVecN n,
      (h x && evalMon n v x && evalMon n w x) =
        (h v && (exactWt n d x && evalMon n v x && evalMon n w x)) := by
    intro x
    cases hex : exactWt n d x with
    | false =>
      rw [hsupp x hex]; simp
    | true =>
      have hwx : wt n x = d := of_decide_eq_true hex
      cases hev : evalMon n v x with
      | false => simp
      | true =>
        have himp := (evalMon_eq_true_iff n v x).mp hev
        have hxv : x = v := (eq_of_imp_and_wt_eq n v x himp (by rw [hv, hwx])).symm
        subst hxv
        cases (h x) <;> cases (evalMon n w x) <;> rfl
  have hfun : (fun x => h x && evalMon n v x && evalMon n w x) =
              (fun x => h v && (exactWt n d x && evalMon n v x && evalMon n w x)) := by
    funext x; exact hpoint x
  rw [hfun, sumF2_const_and, exactWt_hankel_identity n d v w hv hw]

/-- Linear combination extraction on `W := (vecsOfWt n d).filter h`! -/
theorem linCombList_subExactWt_extract (n d : Nat) (h : BitVecN n → Bool)
    (hsupp : ∀ x : BitVecN n, exactWt n d x = false → h x = false)
    (M : List (BitVecN n)) (hwt : ∀ v ∈ M, wt n v = d) (hnd : M.Nodup)
    (hM_true : ∀ v ∈ M, h v = true)
    (c : BitVecN M.length) (idx : Fin M.length) :
    sumF2 n (fun x => h x && linCombList M c (evalMon n) x && evalMon n (M.get idx) x) = c idx := by
  induction M with
  | nil => exact Fin.elim0 idx
  | cons a rest ih =>
    have ⟨hna, hnd_rest⟩ := List.nodup_cons.mp hnd
    have hwa : wt n a = d := hwt a (List.Mem.head _)
    have hha : h a = true := hM_true a (List.Mem.head _)
    have hwt_r : ∀ v ∈ rest, wt n v = d := fun v hv => hwt v (List.Mem.tail _ hv)
    have hh_r : ∀ v ∈ rest, h v = true := fun v hv => hM_true v (List.Mem.tail _ hv)
    have hdist : ∀ x, (h x && linCombList (a :: rest) c (evalMon n) x && evalMon n ((a :: rest).get idx) x) =
        xor ((c ⟨0, Nat.zero_lt_succ rest.length⟩) && (h x && evalMon n a x && evalMon n ((a :: rest).get idx) x))
            (h x && linCombList rest (tailB c) (evalMon n) x && evalMon n ((a :: rest).get idx) x) := by
      intro x
      change (h x && xor (c ⟨0, Nat.zero_lt_succ rest.length⟩ && evalMon n a x)
                         (linCombList rest (tailB c) (evalMon n) x) && evalMon n ((a :: rest).get idx) x) = _
      cases (h x) <;> cases (c ⟨0, Nat.zero_lt_succ rest.length⟩) <;>
        cases (evalMon n a x) <;> cases (linCombList rest (tailB c) (evalMon n) x) <;>
        cases (evalMon n ((a :: rest).get idx) x) <;> rfl
    have hfun : (fun x => h x && linCombList (a :: rest) c (evalMon n) x && evalMon n ((a :: rest).get idx) x) =
        (fun x => xor ((c ⟨0, Nat.zero_lt_succ rest.length⟩) && (h x && evalMon n a x && evalMon n ((a :: rest).get idx) x))
                      (h x && linCombList rest (tailB c) (evalMon n) x && evalMon n ((a :: rest).get idx) x)) := by
      funext x; exact hdist x
    rw [hfun, sumF2_xor, sumF2_const_and]
    refine Fin.cases ?_ ?_ idx
    · have hdiag := subExactWt_hankel_diagonal n d h hsupp a a hwa hwa
      rw [hha, (beqBitVecN_eq_true_iff n a a).mpr rfl] at hdiag
      change xor (c ⟨0, Nat.zero_lt_succ rest.length⟩ && sumF2 n (fun x => h x && evalMon n a x && evalMon n a x))
                 (sumF2 n (fun x => h x && linCombList rest (tailB c) (evalMon n) x && evalMon n a x)) =
             c ⟨0, Nat.zero_lt_succ rest.length⟩
      rw [hdiag, Bool.and_true, Bool.and_true]
      have hzero_rest : ∀ (L : List (BitVecN n)) (cL : BitVecN L.length),
          (∀ v ∈ L, wt n v = d) → a ∉ L →
          sumF2 n (fun x => h x && linCombList L cL (evalMon n) x && evalMon n a x) = false := by
        intro L
        induction L with
        | nil =>
          intro cL _ _
          have hfn1 : (fun x => h x && linCombList [] cL (evalMon n) x && evalMon n a x) =
                      (fun _ => false) := by funext x; simp [linCombList]
          rw [hfn1]; exact sumF2_false n
        | cons b bs ihL =>
          intro cL hwtL hnaL
          have hwb := hwtL b (List.Mem.head _)
          have hba : beqBitVecN n b a = false := by
            cases hbq : beqBitVecN n b a with
            | false => rfl
            | true =>
              have heq := (beqBitVecN_eq_true_iff n b a).mp hbq
              subst heq; exact False.elim (hnaL (List.Mem.head _))
          have hsp : (fun x => h x && linCombList (b :: bs) cL (evalMon n) x && evalMon n a x) =
              (fun x => xor (cL ⟨0, Nat.zero_lt_succ bs.length⟩ && (h x && evalMon n b x && evalMon n a x))
                            (h x && linCombList bs (tailB cL) (evalMon n) x && evalMon n a x)) := by
            funext x
            change (h x && xor (cL ⟨0, Nat.zero_lt_succ bs.length⟩ && evalMon n b x)
                               (linCombList bs (tailB cL) (evalMon n) x) && evalMon n a x) = _
            cases (h x) <;> cases (cL ⟨0, Nat.zero_lt_succ bs.length⟩) <;>
              cases (evalMon n b x) <;> cases (linCombList bs (tailB cL) (evalMon n) x) <;>
              cases (evalMon n a x) <;> rfl
          rw [hsp, sumF2_xor, sumF2_const_and, subExactWt_hankel_diagonal n d h hsupp b a hwb hwa,
              hba, Bool.and_false, Bool.and_false, Bool.false_xor]
          exact ihL (tailB cL) (fun v hv => hwtL v (List.Mem.tail _ hv)) (fun hmem => hnaL (List.Mem.tail _ hmem))
      rw [hzero_rest rest (tailB c) hwt_r hna, Bool.xor_false]
    · intro idx'
      have hwj : wt n (rest.get idx') = d := hwt_r (rest.get idx') (List.get_mem rest idx' idx'.isLt)
      have hab : beqBitVecN n a (rest.get idx') = false := by
        cases hbq : beqBitVecN n a (rest.get idx') with
        | false => rfl
        | true =>
          have heq := (beqBitVecN_eq_true_iff n a (rest.get idx')).mp hbq
          rw [heq] at hna
          exact False.elim (hna (List.get_mem rest idx' idx'.isLt))
      change xor (c ⟨0, Nat.zero_lt_succ rest.length⟩ && sumF2 n (fun x => h x && evalMon n a x && evalMon n (rest.get idx') x))
                 (sumF2 n (fun x => h x && linCombList rest (tailB c) (evalMon n) x && evalMon n (rest.get idx') x)) =
             c idx'.succ
      rw [subExactWt_hankel_diagonal n d h hsupp a (rest.get idx') hwa hwj, hab, Bool.and_false,
          Bool.and_false, Bool.false_xor]
      exact ih hwt_r hnd_rest hh_r (tailB c) idx'

/-- Any Boolean function `h` supported inside `{wt(x) = d}` requires Hankel feature budget
    AT LEAST `|((vecsOfWt n d).filter h)|`! -/
theorem subExactWt_feature_map_lower_bound (n d : Nat) (h : BitVecN n → Bool)
    (hsupp : ∀ x : BitVecN n, exactWt n d x = false → h x = false)
    (F : HankelFeatureMap n d h) :
    ((vecsOfWt n d).filter h).length ≤ F.bits := by
  let M := (vecsOfWt n d).filter h
  have hM_wt : ∀ v ∈ M, wt n v = d := fun v hv => vecsOfWt_wt n d v (List.mem_filter.mp hv).1
  have hM_nd : M.Nodup := nodup_filter h (vecsOfWt n d) (vecsOfWt_nodup n d)
  have hM_true : ∀ v ∈ M, h v = true := fun v hv => (List.mem_filter.mp hv).2
  let Φ : BitVecN M.length → BitVecN F.bits := fun c => F.feat (linCombList M c (evalMon n))
  apply bitVecN_inj_le Φ
  intro c1 c2 hsame
  let c : BitVecN M.length := fun i => xor (c1 i) (c2 i)
  have hp_xor : linCombList M c (evalMon n) =
      fun x => xor (linCombList M c1 (evalMon n) x) (linCombList M c2 (evalMon n) x) := by
    funext x; exact linCombList_xor M c1 c2 (evalMon n) x
  have hzero : F.feat (linCombList M c (evalMon n)) = fun _ => false := by
    rw [hp_xor, F.xor_eq]
    funext idx
    have hidx := congrFun hsame idx
    change xor (Φ c1 idx) (Φ c2 idx) = false
    rw [hidx, Bool.xor_self]
  funext idx
  have hci : c idx = false := by
    rw [← linCombList_subExactWt_extract n d h hsupp M hM_wt hM_nd hM_true c idx]
    apply F.vanish _ _ _ _ hzero
    · have hid : ∀ x : BitVecN n, (fullSubspace n).param.eval x = x := by
        intro x; funext i; unfold fullSubspace AffMap.eval
        rw [Bool.false_xor, dotBool_unit_vec n i x]
      have h1 := linCombList_evalMon_pullback_deg n d n M hM_wt c (fullSubspace n).param
      have hfn : (fun u => linCombList M c (evalMon n) ((fullSubspace n).param.eval u)) =
                 linCombList M c (evalMon n) := by funext u; rw [hid u]
      rw [← hfn]; exact h1
    · have hid : ∀ x : BitVecN n, (fullSubspace n).param.eval x = x := by
        intro x; funext i; unfold fullSubspace AffMap.eval
        rw [Bool.false_xor, dotBool_unit_vec n i x]
      have h1 := evalMon_pullback_deg n n (M.get idx) (fullSubspace n).param
      rw [hM_wt (M.get idx) (List.get_mem M idx idx.isLt)] at h1
      have hfn : (fun u => evalMon n (M.get idx) ((fullSubspace n).param.eval u)) =
                 evalMon n (M.get idx) := by funext u; rw [hid u]
      rw [← hfn]; exact h1
  change xor (c1 idx) (c2 idx) = false at hci
  cases h1 : c1 idx <;> cases h2 : c2 idx <;> rw [h1, h2] at hci <;> first | rfl | cases hci

/-- Universal Top-`OR` Feature-Map Lower Bound:
    If `OR(fs) = EXACT_d` and EVERY `f in fs` admits a `HankelFeatureMap n d f` of budget `<= B`,
    then `choose n d <= 2 * fs.length * B`! -/
theorem orFuns_exactWt_lower_bound (n d B : Nat) (fs : List (BitVecN n → Bool))
    (hcomp : ∀ x : BitVecN n, exactWt n d x = orFuns fs x)
    (hfeat : ∀ f ∈ fs, ∃ F : HankelFeatureMap n d f, F.bits ≤ B) :
    choose n d ≤ 2 * fs.length * B := by
  obtain ⟨mask, hsupp, hhalf⟩ := or_to_xor_half_exactWt n d fs hcomp
  let sub := filterByMask fs mask
  have hbuild : ∀ (gs : List (BitVecN n → Bool)),
      (∀ g ∈ gs, ∃ F : HankelFeatureMap n d g, F.bits ≤ B) →
      ∃ F : HankelFeatureMap n d (xorFuns gs), F.bits ≤ gs.length * B := by
    intro gs
    induction gs with
    | nil =>
      intro _
      refine ⟨castFeatureMap (fun _ => rfl) (zeroFeatureMap n d), Nat.zero_le _⟩
    | cons g rest ih =>
      intro hgs
      obtain ⟨Fg, hg_bd⟩ := hgs g (List.Mem.head _)
      obtain ⟨Frest, hrest_bd⟩ := ih (fun h hh => hgs h (List.Mem.tail _ hh))
      refine ⟨castFeatureMap (fun _ => rfl) (xorFeatureMap Fg Frest), ?_⟩
      change Fg.bits + Frest.bits ≤ (rest.length + 1) * B
      rw [Nat.add_mul, Nat.one_mul]; omega
  obtain ⟨Fsub, hsub_bd⟩ := hbuild sub (fun g hg => hfeat g (filterByMask_mem fs mask g hg))
  have hlb := subExactWt_feature_map_lower_bound n d (xorFuns sub) hsupp Fsub
  have hsub_len := filterByMask_length_le fs mask
  have hle1 : ((vecsOfWt n d).filter (xorFuns sub)).length ≤ fs.length * B :=
    Nat.le_trans hlb (Nat.le_trans hsub_bd (Nat.mul_le_mul_right B hsub_len))
  calc choose n d
    _ ≤ 2 * ((vecsOfWt n d).filter (xorFuns sub)).length := hhalf
    _ ≤ 2 * (fs.length * B) := Nat.mul_le_mul_left 2 hle1
    _ = 2 * fs.length * B := (Nat.mul_assoc 2 fs.length B).symm

/-! ## 3. Flagship Top-`OR` Depth-4 AC^0[2] Exponential Lower Bounds! -/

/-- Helper: convert an `affine_kcnf_decomp_aux` subspace list into a `HankelFeatureMap`. -/
theorem subspace_list_feature_map (n d : Nat) (subs : List (AffineSubspace n)) :
    ∃ F : HankelFeatureMap n d (xorFuns (subs.map AffineSubspace.ind)),
      F.bits ≤ listFeatDim d subs := by
  induction subs with
  | nil =>
    refine ⟨castFeatureMap (fun _ => rfl) (zeroFeatureMap n d), Nat.le_refl 0⟩
  | cons A rest ih =>
    obtain ⟨Frest, hbd⟩ := ih
    -- Build `HankelFeatureMap n d A.ind` of budget `subFeatDim A.dim d`!
    let FA : HankelFeatureMap n d A.ind := {
      bits := subFeatDim A.dim d
      feat := evalSubFeatures d A
      xor_eq := fun p1 p2 => evalSubFeatures_xor d A p1 p2
      vanish := fun p q hp hq hz =>
        evalSubFeatures_vanish d A p q (hasDegLe_pullback p hp A.param) (hasDegLe_pullback q hq A.param) hz
    }
    refine ⟨castFeatureMap (fun _ => rfl) (xorFeatureMap FA Frest), ?_⟩
    change subFeatDim A.dim d + Frest.bits ≤ subFeatDim A.dim d + listFeatDim d rest
    omega

/-- FLAGSHIP THEOREM 1 (100% UNCONDITIONAL — ZERO EXTERNAL THEOREMS!):
    Depth-4 `OR o AND o OR_k o MOD_2` (DNF of arbitrary affine k-CNFs — pure depth-4 AC^0 o MOD_2
    with NO top parity gate!) computing `EXACT_d` satisfies for ALL `n, k, d, L, Q`:
      `Q^n * L^(2*d) * choose n d <= 2 * S * L^n * (2*Q)^(2*d)`! -/
theorem depth4_or_affine_kcnf_lower_bound (n k d L Q : Nat)
    (hQL : Q ≤ L) (hL2Q : L ≤ 2 * Q) (hQpos : Q > 0)
    (hbranch : branchSum L Q k ≤ L ^ k)
    (cnfs : List (List (List (AffForm n))))
    (hlen : ∀ Φ ∈ cnfs, ∀ C ∈ Φ, C.length ≤ k)
    (hcomp : ∀ x : BitVecN n, exactWt n d x = orFuns (cnfs.map evalCNF) x) :
    Q ^ n * L ^ (2 * d) * choose n d ≤ 2 * cnfs.length * L ^ n * (2 * Q) ^ (2 * d) := by
  obtain ⟨mask, hsupp, hhalf⟩ := or_to_xor_half_exactWt n d (cnfs.map evalCNF) hcomp
  let sub := filterByMask (cnfs.map evalCNF) mask
  -- Build a combined `HankelFeatureMap` for `xorFuns sub` with weighted budget!
  have hbuild : ∀ (gs : List (BitVecN n → Bool)),
      (∀ g ∈ gs, ∃ Φ : List (List (AffForm n)), (∀ C ∈ Φ, C.length ≤ k) ∧ g = evalCNF Φ) →
      ∃ F : HankelFeatureMap n d (xorFuns gs),
        Q ^ n * L ^ (2 * d) * F.bits ≤ gs.length * L ^ n * (2 * Q) ^ (2 * d) := by
    intro gs
    induction gs with
    | nil =>
      intro _
      refine ⟨castFeatureMap (fun _ => rfl) (zeroFeatureMap n d), ?_⟩
      change Q ^ n * L ^ (2 * d) * 0 ≤ 0 * L ^ n * (2 * Q) ^ (2 * d)
      simp
    | cons g rest ih =>
      intro hgs
      obtain ⟨Φ, hΦ_len, hΦ_eq⟩ := hgs g (List.Mem.head _)
      obtain ⟨Frest, hrest_bd⟩ := ih (fun h hh => hgs h (List.Mem.tail _ hh))
      obtain ⟨subs, hsubs_eq, hsubs_bd⟩ :=
        affine_kcnf_decomp_aux n k d L Q hQL hL2Q hQpos hbranch n (fullSubspace n) rfl Φ hΦ_len
      obtain ⟨FΦ0, hFΦ0_bd⟩ := subspace_list_feature_map n d subs
      have heq_g : ∀ x, xorFuns (subs.map AffineSubspace.ind) x = g x := by
        intro x; rw [hΦ_eq, ← hsubs_eq x]; rfl
      let Fg := castFeatureMap heq_g FΦ0
      refine ⟨castFeatureMap (fun _ => rfl) (xorFeatureMap Fg Frest), ?_⟩
      change Q ^ n * L ^ (2 * d) * (FΦ0.bits + Frest.bits) ≤ (rest.length + 1) * L ^ n * (2 * Q) ^ (2 * d)
      have h1 : Q ^ n * L ^ (2 * d) * FΦ0.bits ≤ L ^ n * (2 * Q) ^ (2 * d) :=
        Nat.le_trans (Nat.mul_le_mul_left _ hFΦ0_bd) hsubs_bd
      rw [Nat.mul_add, Nat.add_mul rest.length 1, Nat.one_mul, Nat.add_mul]
      omega
  have hsub_mem : ∀ g ∈ sub, ∃ Φ : List (List (AffForm n)), (∀ C ∈ Φ, C.length ≤ k) ∧ g = evalCNF Φ := by
    intro g hg
    have hg_in := filterByMask_mem (cnfs.map evalCNF) mask g hg
    obtain ⟨Φ, hΦ_mem, hΦ_eq⟩ := List.mem_map.mp hg_in
    exact ⟨Φ, hlen Φ hΦ_mem, hΦ_eq.symm⟩
  obtain ⟨Fsub, hsub_bd⟩ := hbuild sub hsub_mem
  have hlb := subExactWt_feature_map_lower_bound n d (xorFuns sub) hsupp Fsub
  have hsub_len : sub.length ≤ cnfs.length := by
    have := filterByMask_length_le (cnfs.map evalCNF) mask
    rw [List.length_map] at this; exact this
  calc Q ^ n * L ^ (2 * d) * choose n d
    _ ≤ Q ^ n * L ^ (2 * d) * (2 * ((vecsOfWt n d).filter (xorFuns sub)).length) :=
          Nat.mul_le_mul_left _ hhalf
    _ = 2 * (Q ^ n * L ^ (2 * d) * ((vecsOfWt n d).filter (xorFuns sub)).length) := by ac_rfl
    _ ≤ 2 * (Q ^ n * L ^ (2 * d) * Fsub.bits) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hlb)
    _ ≤ 2 * (sub.length * L ^ n * (2 * Q) ^ (2 * d)) := Nat.mul_le_mul_left 2 hsub_bd
    _ ≤ 2 * (cnfs.length * L ^ n * (2 * Q) ^ (2 * d)) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsub_len))
    _ = 2 * cnfs.length * L ^ n * (2 * Q) ^ (2 * d) := by ac_rfl

/-- UNCONDITIONAL EXPLICIT EXPONENTIAL COROLLARY FOR DEPTH-4 `OR o AND o OR_2 o MOD_2`:
    For EVERY `m : Nat` (`n = 5m, d = 2m`) and EVERY depth-4 DNF of arbitrary affine 2-CNFs
    computing `EXACT_{2m}`:
      `3125^m <= 2 * (5*m + 1) * 2808^m * S`   (i.e. `S >= (1 / (2*(n+1))) * 2^{0.03089 n}`)! -/
theorem depth4_or_affine_2cnf_exponential_lower_bound (m : Nat)
    (cnfs : List (List (List (AffForm (5 * m)))))
    (hlen : ∀ Φ ∈ cnfs, ∀ C ∈ Φ, C.length ≤ 2)
    (hcomp : ∀ x : BitVecN (5 * m), exactWt (5 * m) (2 * m) x = orFuns (cnfs.map evalCNF) x) :
    3125 ^ m ≤ 2 * (5 * m + 1) * 2808 ^ m * cnfs.length := by
  have hmain := depth4_or_affine_kcnf_lower_bound (5 * m) 2 (2 * m) 13 8
    (by decide) (by decide) (by decide) (by decide) cnfs hlen hcomp
  have hbin := binom_5m_2m_lower m
  have h1 : 8 ^ (5 * m) * 13 ^ (4 * m) * 3125 ^ m ≤
            8 ^ (5 * m) * 13 ^ (4 * m) * ((5 * m + 1) * 108 ^ m * choose (5 * m) (2 * m)) :=
    Nat.mul_le_mul_left _ hbin
  have h2 : 8 ^ (5 * m) * 13 ^ (4 * m) * ((5 * m + 1) * 108 ^ m * choose (5 * m) (2 * m)) =
            (5 * m + 1) * 108 ^ m * (8 ^ (5 * m) * 13 ^ (2 * (2 * m)) * choose (5 * m) (2 * m)) := by
    have h4 : 2 * (2 * m) = 4 * m := by omega
    rw [h4]; ac_rfl
  have h3 : (5 * m + 1) * 108 ^ m * (8 ^ (5 * m) * 13 ^ (2 * (2 * m)) * choose (5 * m) (2 * m)) ≤
            (5 * m + 1) * 108 ^ m * (2 * cnfs.length * 13 ^ (5 * m) * (2 * 8) ^ (2 * (2 * m))) :=
    Nat.mul_le_mul_left _ hmain
  have hcomb := Nat.le_trans h1 (by rw [h2]; exact h3)
  -- Cancel `8^(5m) * 13^(4m) > 0`!
  have hpos : 8 ^ (5 * m) * 13 ^ (4 * m) > 0 :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have h2808 : 108 ^ m * (2 * cnfs.length * 13 ^ (5 * m) * (2 * 8) ^ (2 * (2 * m))) =
               8 ^ (5 * m) * 13 ^ (4 * m) * (2 * 2808 ^ m * cnfs.length) := by
    have h8_5 : 8 ^ (5 * m) = 32768 ^ m := by rw [Nat.pow_mul]
    have h16_4 : (2 * 8) ^ (2 * (2 * m)) = 65536 ^ m := by
      have h4 : 2 * (2 * m) = 4 * m := by omega
      rw [h4, Nat.pow_mul]
    have h13_5 : 13 ^ (5 * m) = 13 ^ (4 * m) * 13 ^ m := by
      rw [← Nat.pow_add]; congr 1; omega
    have h65 : 65536 ^ m = 32768 ^ m * 2 ^ m := by rw [← Nat.mul_pow]
    have hmul2808 : 108 ^ m * 13 ^ m * 2 ^ m = 2808 ^ m := by
      rw [← Nat.mul_pow, ← Nat.mul_pow]
    rw [h13_5, h16_4, h65, h8_5]
    calc 108 ^ m * (2 * cnfs.length * (13 ^ (4 * m) * 13 ^ m) * (32768 ^ m * 2 ^ m))
      _ = 32768 ^ m * 13 ^ (4 * m) * (2 * (108 ^ m * 13 ^ m * 2 ^ m) * cnfs.length) := by ac_rfl
      _ = 32768 ^ m * 13 ^ (4 * m) * (2 * 2808 ^ m * cnfs.length) := by rw [hmul2808]
  have hR : (5 * m + 1) * 108 ^ m * (2 * cnfs.length * 13 ^ (5 * m) * (2 * 8) ^ (2 * (2 * m))) =
            8 ^ (5 * m) * 13 ^ (4 * m) * (2 * (5 * m + 1) * 2808 ^ m * cnfs.length) := by
    calc (5 * m + 1) * 108 ^ m * (2 * cnfs.length * 13 ^ (5 * m) * (2 * 8) ^ (2 * (2 * m)))
      _ = (5 * m + 1) * (108 ^ m * (2 * cnfs.length * 13 ^ (5 * m) * (2 * 8) ^ (2 * (2 * m)))) := by ac_rfl
      _ = (5 * m + 1) * (8 ^ (5 * m) * 13 ^ (4 * m) * (2 * 2808 ^ m * cnfs.length)) := by rw [h2808]
      _ = 8 ^ (5 * m) * 13 ^ (4 * m) * (2 * (5 * m + 1) * 2808 ^ m * cnfs.length) := by ac_rfl
  rw [hR] at hcomb
  exact Nat.le_of_mul_le_mul_left hcomb hpos

/-- FLAGSHIP THEOREM 2 (UNRESTRICTED DEPTH-4 TOP-`OR` QUADRATIC VARIETIES — `OR o AND o MOD_2 o AND_2`!):
    Under the EXACT same Cohen-Moshkovitz [2022, Thm 1] hypothesis `hCM` over `F_4` (`C_CM = 33`),
    EVERY unrestricted depth-4 `OR o AND o MOD_2 o AND_2` circuit (unbounded union of arbitrary
    quadratic varieties, ZERO top parity gate!) computing `EXACT_{a*m}` satisfies:
      `(a + b)^((a + b)*m) <= 2 * ((a + b)*m + 1) * (a^a * b^b * 2^(a + b - 1))^m * vars.length`,
    yielding `vars.length >= Omega(n^{-1/2} * 2^{n / 51800}) = 2^{\Omega(n)}`! -/
theorem depth4_or_quad_variety_end_to_end (C_CM a b m : Nat)
    (ha : a > 0) (hb : b > 0) (hgap : a + 4 * C_CM + 1 ≤ b)
    (vars : List (List (QuadPoly ((a + b) * m))))
    (hcomp : ∀ x : BitVecN ((a + b) * m),
      exactWt ((a + b) * m) (a * m) x = orFuns (vars.map evalQuadSystem) x)
    (hCM : ∀ Qs ∈ vars,
      4 ^ (Qs.length + (a + b) * m) ≤ 4 ^ (4 * m) * K_rad_F4 Qs →
      ∃ D : F4SliceDecomp Qs,
        D.fSlices.length + D.uSlices.length + D.vSlices.length ≤ C_CM * m) :
    (a + b) ^ ((a + b) * m) ≤
      2 * ((a + b) * m + 1) * (a ^ a * b ^ b * 2 ^ (a + b - 1)) ^ m * vars.length := by
  let n := (a + b) * m
  let d := a * m
  let B := max (2 ^ (n - m)) (2 ^ (2 * d + 4 * C_CM * m))
  have hfeat : ∀ f ∈ vars.map evalQuadSystem, ∃ F : HankelFeatureMap n d f, F.bits ≤ B := by
    intro f hf
    obtain ⟨Qs, hQs, hfeq⟩ := List.mem_map.mp hf
    subst hfeq
    by_cases hsparse : (suppList n (evalQuadSystem Qs)).length ≤ 2 ^ (n - m)
    · exact ⟨supportFeatureMap n d (evalQuadSystem Qs), Nat.le_trans hsparse (Nat.le_max_left _ _)⟩
    · have hdense_gt : 2 ^ (n - m) < (suppList n (evalQuadSystem Qs)).length := Nat.lt_of_not_le hsparse
      have hm_le : m ≤ n := by
        change m ≤ (a + b) * m
        have h1 : 1 * m ≤ (a + b) * m := Nat.mul_le_mul_right m (by omega)
        simpa using h1
      have hdense : 2 ^ n ≤ (suppList n (evalQuadSystem Qs)).length * 2 ^ m := by
        have hpow : 2 ^ n = 2 ^ (n - m) * 2 ^ m := by rw [← Nat.pow_add, Nat.sub_add_cancel hm_le]
        rw [hpow]; exact Nat.mul_le_mul_right (2 ^ m) (Nat.le_of_lt hdense_gt)
      have hAR := dense_variety_f4_analytic_rank Qs hdense
      obtain ⟨D, hD_rk⟩ := hCM Qs hQs hAR
      obtain ⟨C, _, _, hC_bd⟩ := f4_slice_decomp_to_quad_compression Qs D
      obtain ⟨FC, hFC⟩ := compressed_quad_feature_map (d := d) C
      have hC_bd' : C.cosets.length * 2 ^ (2 * C.remQs.length) ≤ 2 ^ (4 * C_CM * m) := by
        apply Nat.le_trans hC_bd
        apply Nat.pow_le_pow_right (by decide)
        calc 4 * (D.fSlices.length + D.uSlices.length + D.vSlices.length)
          _ ≤ 4 * (C_CM * m) := Nat.mul_le_mul_left 4 hD_rk
          _ = 4 * C_CM * m := by ac_rfl
      have hpow : C.cosets.length * 2 ^ (2 * d + 2 * C.remQs.length) ≤ 2 ^ (2 * d + 4 * C_CM * m) := by
        rw [Nat.pow_add 2 (2 * d) (2 * C.remQs.length), Nat.pow_add 2 (2 * d) (4 * C_CM * m)]
        calc C.cosets.length * (2 ^ (2 * d) * 2 ^ (2 * C.remQs.length))
          _ = 2 ^ (2 * d) * (C.cosets.length * 2 ^ (2 * C.remQs.length)) := by ac_rfl
          _ ≤ 2 ^ (2 * d) * 2 ^ (4 * C_CM * m) := Nat.mul_le_mul_left _ hC_bd'
      exact ⟨FC, Nat.le_trans (Nat.le_trans hFC hpow) (Nat.le_max_right _ _)⟩
  have hlb0 := orFuns_exactWt_lower_bound n d B (vars.map evalQuadSystem) hcomp hfeat
  rw [List.length_map] at hlb0
  have hB_le : B ≤ 2 ^ ((a + b - 1) * m) := by
    have h1 : n - m = (a + b - 1) * m := by
      have hge1 : a + b ≥ 1 := by omega
      have hsub : (a + b - 1) + 1 = a + b := Nat.sub_add_cancel hge1
      have hmul : (a + b) * m = (a + b - 1) * m + m := by
        calc (a + b) * m = ((a + b - 1) + 1) * m := by rw [hsub]
          _ = (a + b - 1) * m + m := by rw [Nat.add_mul, Nat.one_mul]
      change (a + b) * m - m = (a + b - 1) * m; omega
    have h2 : 2 * d + 4 * C_CM * m ≤ (a + b - 1) * m := by
      have : 2 * (a * m) + 4 * C_CM * m = (2 * a + 4 * C_CM) * m := by
        rw [← Nat.mul_assoc, ← Nat.add_mul]
      change 2 * (a * m) + 4 * C_CM * m ≤ (a + b - 1) * m
      rw [this]; exact Nat.mul_le_mul_right m (by omega)
    unfold B; rw [h1]
    exact Nat.max_le.mpr ⟨Nat.le_refl _, Nat.pow_le_pow_right (by decide) h2⟩
  have hlb' : choose n d ≤ 2 * vars.length * 2 ^ ((a + b - 1) * m) :=
    Nat.le_trans hlb0 (Nat.mul_le_mul_left _ hB_le)
  have hpeak := binom_peak_general a b m ha hb
  have hpow : a ^ (a * m) * b ^ (b * m) * 2 ^ ((a + b - 1) * m) =
              (a ^ a * b ^ b * 2 ^ (a + b - 1)) ^ m := by
    rw [Nat.pow_mul a a m, Nat.pow_mul b b m, Nat.pow_mul 2 (a + b - 1) m,
        ← Nat.mul_pow, ← Nat.mul_pow]
  calc (a + b) ^ ((a + b) * m)
    _ ≤ ((a + b) * m + 1) * a ^ (a * m) * b ^ (b * m) * choose ((a + b) * m) (a * m) := hpeak
    _ ≤ ((a + b) * m + 1) * a ^ (a * m) * b ^ (b * m) * (2 * vars.length * 2 ^ ((a + b - 1) * m)) :=
          Nat.mul_le_mul_left _ hlb'
    _ = 2 * ((a + b) * m + 1) * (a ^ (a * m) * b ^ (b * m) * 2 ^ ((a + b - 1) * m)) * vars.length := by ac_rfl
    _ = 2 * ((a + b) * m + 1) * (a ^ a * b ^ b * 2 ^ (a + b - 1)) ^ m * vars.length := by rw [hpow]

/-- De Morgan Dual Corollary (`AND o OR o MOD_2 o AND_2` computing `!EXACT_{a*m}`):
    If `AND_{i=1}^S (OR_{Q in Qs_i} Q(x)) = !EXACT_{a*m}(x)`, then the exact same
    `2^{\Omega(n)}` lower bound holds! -/
theorem depth4_and_or_quad_variety_end_to_end (C_CM a b m : Nat)
    (ha : a > 0) (hb : b > 0) (hgap : a + 4 * C_CM + 1 ≤ b)
    (clauses : List (List (QuadPoly ((a + b) * m))))
    (hcomp : ∀ x : BitVecN ((a + b) * m),
      (!exactWt ((a + b) * m) (a * m) x) = clauses.all (fun Qs => Qs.any (fun Q => Q.eval x)))
    (hCM : ∀ Qs ∈ clauses,
      4 ^ (Qs.length + (a + b) * m) ≤ 4 ^ (4 * m) * K_rad_F4 Qs →
      ∃ D : F4SliceDecomp Qs,
        D.fSlices.length + D.uSlices.length + D.vSlices.length ≤ C_CM * m) :
    (a + b) ^ ((a + b) * m) ≤
      2 * ((a + b) * m + 1) * (a ^ a * b ^ b * 2 ^ (a + b - 1)) ^ m * clauses.length := by
  apply depth4_or_quad_variety_end_to_end C_CM a b m ha hb hgap clauses _ hCM
  intro x
  have h1 := congrArg Bool.not (hcomp x)
  rw [Bool.not_not] at h1
  rw [h1]
  -- De Morgan: `!(ls.all (fun Qs => Qs.any Q.eval)) = orFuns (ls.map evalQuadSystem) x`!
  have hdm : ∀ (ls : List (List (QuadPoly ((a + b) * m)))),
      (!ls.all (fun Qs => Qs.any (fun Q => Q.eval x))) = orFuns (ls.map evalQuadSystem) x := by
    intro ls
    induction ls with
    | nil => rfl
    | cons Qs rest ih =>
      unfold orFuns at ih ⊢
      simp only [List.all_cons, List.map_cons, List.any_cons, Bool.not_and, ih]
      congr 1
      have hdmQ : ∀ (qs : List (QuadPoly ((a + b) * m))),
          (!qs.any (fun Q => Q.eval x)) = evalQuadSystem qs x := by
        intro qs
        induction qs with
        | nil => rfl
        | cons Q tl ihQ =>
          unfold evalQuadSystem at ihQ ⊢
          simp only [List.any_cons, List.all_cons, Bool.not_or, ihQ]
      exact hdmQ Qs
  exact hdm clauses

end PnpFrontiers.Depth4TopOR
