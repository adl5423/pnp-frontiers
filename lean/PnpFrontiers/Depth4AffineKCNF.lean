/-
  Depth4AffineKCNF.lean

  Machine-checked formalization (zero Mathlib, zero sorry, standard Lean 4 axioms only)
  of a TRULY EXPONENTIAL 2^{\Omega(n / 4^k)} lower bound for DEPTH-4 Boolean circuits
  of the form:
      MOD_2 o AND o OR_k o MOD_2   (XOR of arbitrary affine k-CNFs over F_2^n)
  computing the explicit symmetric function EXACT_d(x_1, ..., x_n) = [wt(x) = d].

  Notice that this exponentially beats the Razborov-Smolensky 2^{\Omega(\sqrt{n}/k)}
  bound for this depth-4 class for every constant k >= 1 (and remains super-polynomial
  up to k = 0.49 log_2 n).

  Main Theorems proved for ALL k, n, d, m, L, Q : Nat:
  1. `exactWt_hankel_identity`:
     The degree-d F_2-Hankel form of EXACT_d restricted to the C(n, d) weight-d
     monomials is literally the IDENTITY MATRIX I_{C(n, d)}.
  2. `subspace_deg_vanish` & `subspace_eval_feature_vanish`:
     For any affine subspace A of F_2^n of dimension s:
       - if s > 2*d, M_{1_A}^{(d)} is identically zero (0 feature bits);
       - if s <= 2*d, M_{1_A}^{(d)} factors through the 2^s evaluation bits on A.
  3. `affine_kcnf_branch_decomp`:
     For ANY affine k-CNF Phi (AND of arbitrarily many OR_k-clauses of F_2-affine forms)
     and ANY pure-Nat branching base (L, Q) satisfying Q <= L <= 2*Q and
       sum_{j=1}^k Q^j * L^(k - j) <= L^k:
     Phi decomposes as a mod-2 sum of affine subspaces whose total Hankel feature-bit
     count B satisfies:
       Q^n * L^(2*d) * B <= L^n * (2*Q)^(2*d).
  4. `depth4_affine_kcnf_lower_bound`:
     For EVERY k, n, d, L, Q as above and EVERY list `cnfs` of affine k-CNFs summing
     mod 2 to EXACT_d on F_2^n:
       Q^n * L^(2*d) * choose n d <= L^n * (2*Q)^(2*d) * cnfs.length.
  5. `depth4_affine_2cnf_exponential_lower_bound`:
     Instantiating k = 2, (L, Q) = (13, 8), n = 5*m, d = 2*m, for ALL m : Nat:
       3125^m <= (5*m + 1) * 2808^m * cnfs.length
     (i.e. S >= (1 / (5m+1)) * (3125/2808)^m ~ 2^{0.03089 n} / (n + 1)!).
-/

import PnpFrontiers.HankelExponentialLowerBound

namespace PnpFrontiers.Depth4AffineKCNF

open PnpFrontiers.HankelExponentialLowerBound

/-! ## 1. Explicit Symmetric Target `EXACT_d` and Identity-Matrix Hankel Orthogonality -/

/-- Exact Hamming-weight-d symmetric Boolean function `EXACT_d : F_2^n -> Bool`. -/
def exactWt (n d : Nat) (x : BitVecN n) : Bool :=
  decide (wt n x = d)

theorem evalMon_eq_true_iff (n : Nat) (m x : BitVecN n) :
    evalMon n m x = true ↔ ∀ i : Fin n, m i = true → x i = true := by
  induction n with
  | zero =>
    constructor
    · intro _ i; exact Fin.elim0 i
    · intro _; rfl
  | succ k ih =>
    unfold evalMon
    cases hm0 : m ⟨0, Nat.zero_lt_succ k⟩ with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_and]
      rw [ih (tailB m) (tailB x)]
      constructor
      · intro h i hi
        refine Fin.cases ?_ ?_ i hi
        · intro h0; change m (0 : Fin (k + 1)) = false at hm0; rw [hm0] at h0; cases h0
        · intro j hj; exact h j hj
      · intro h j hj
        exact h j.succ hj
    | true =>
      simp only [↓reduceIte, Bool.and_eq_true]
      rw [ih (tailB m) (tailB x)]
      constructor
      · intro ⟨hx0, htl⟩ i hi
        refine Fin.cases ?_ ?_ i hi
        · intro _; exact hx0
        · intro j hj; exact htl j hj
      · intro h
        exact ⟨h ⟨0, Nat.zero_lt_succ k⟩ hm0, fun j hj => h j.succ hj⟩

theorem wt_le_of_imp (n : Nat) (s x : BitVecN n) (h : ∀ i : Fin n, s i = true → x i = true) :
    wt n s ≤ wt n x := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    unfold wt
    have htl := ih (tailB s) (tailB x) (fun j hj => h j.succ hj)
    cases hs0 : s ⟨0, Nat.zero_lt_succ k⟩ with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      cases (x ⟨0, Nat.zero_lt_succ k⟩) <;> simp <;> omega
    | true =>
      have hx0 : x ⟨0, Nat.zero_lt_succ k⟩ = true := h ⟨0, Nat.zero_lt_succ k⟩ hs0
      simp only [hx0, ↓reduceIte]
      omega

theorem eq_of_imp_and_wt_eq (n : Nat) (s x : BitVecN n)
    (h : ∀ i : Fin n, s i = true → x i = true) (hwt : wt n s = wt n x) :
    s = x := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ k ih =>
    have htl_imp : ∀ j : Fin k, tailB s j = true → tailB x j = true := fun j hj => h j.succ hj
    have htl_le := wt_le_of_imp k (tailB s) (tailB x) htl_imp
    cases hs0 : s ⟨0, Nat.zero_lt_succ k⟩ with
    | false =>
      cases hx0 : x ⟨0, Nat.zero_lt_succ k⟩ with
      | false =>
        have hwt_tl : wt k (tailB s) = wt k (tailB x) := by
          unfold wt at hwt; rw [hs0, hx0] at hwt; simp at hwt; exact hwt
        rw [← consB_eta s, ← consB_eta x, hs0, hx0, ih (tailB s) (tailB x) htl_imp hwt_tl]
      | true =>
        unfold wt at hwt; rw [hs0, hx0] at hwt; simp at hwt; omega
    | true =>
      have hx0 : x ⟨0, Nat.zero_lt_succ k⟩ = true := h ⟨0, Nat.zero_lt_succ k⟩ hs0
      have hwt_tl : wt k (tailB s) = wt k (tailB x) := by
        unfold wt at hwt; rw [hs0, hx0] at hwt; simp at hwt; omega
      rw [← consB_eta s, ← consB_eta x, hs0, hx0, ih (tailB s) (tailB x) htl_imp hwt_tl]

theorem sumF2_indicator_point (n : Nat) (s : BitVecN n) :
    sumF2 n (fun x => beqBitVecN n x s) = true := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold sumF2
    cases hs0 : s ⟨0, Nat.zero_lt_succ k⟩ with
    | false =>
      have hf : (fun x => beqBitVecN (k + 1) (consB false x) s) = (fun x => beqBitVecN k x (tailB s)) := by
        funext x
        have hstep : beqBitVecN (k + 1) (consB false x) s =
            ((consB false x ⟨0, Nat.zero_lt_succ k⟩ == s ⟨0, Nat.zero_lt_succ k⟩) &&
             beqBitVecN k (tailB (consB false x)) (tailB s)) := rfl
        rw [hstep, consB_zero, hs0]; rfl
      have ht : (fun x => beqBitVecN (k + 1) (consB true x) s) = (fun _ => false) := by
        funext x
        have hstep : beqBitVecN (k + 1) (consB true x) s =
            ((consB true x ⟨0, Nat.zero_lt_succ k⟩ == s ⟨0, Nat.zero_lt_succ k⟩) &&
             beqBitVecN k (tailB (consB true x)) (tailB s)) := rfl
        rw [hstep, consB_zero, hs0]; rfl
      rw [hf, ht, ih (tailB s), sumF2_false]; rfl
    | true =>
      have hf : (fun x => beqBitVecN (k + 1) (consB false x) s) = (fun _ => false) := by
        funext x
        have hstep : beqBitVecN (k + 1) (consB false x) s =
            ((consB false x ⟨0, Nat.zero_lt_succ k⟩ == s ⟨0, Nat.zero_lt_succ k⟩) &&
             beqBitVecN k (tailB (consB false x)) (tailB s)) := rfl
        rw [hstep, consB_zero, hs0]; rfl
      have ht : (fun x => beqBitVecN (k + 1) (consB true x) s) = (fun x => beqBitVecN k x (tailB s)) := by
        funext x
        have hstep : beqBitVecN (k + 1) (consB true x) s =
            ((consB true x ⟨0, Nat.zero_lt_succ k⟩ == s ⟨0, Nat.zero_lt_succ k⟩) &&
             beqBitVecN k (tailB (consB true x)) (tailB s)) := rfl
        rw [hstep, consB_zero, hs0]; rfl
      rw [hf, ht, sumF2_false, ih (tailB s)]; rfl

/-- IDENTITY-MATRIX HANKEL ORTHOGONALITY OF `EXACT_d` (ALL n, d : Nat):
    For any two weight-d monomials `s, t`,
      M_{EXACT_d}(x^s, x^t) = (s == t). -/
theorem exactWt_hankel_identity (n d : Nat) (s t : BitVecN n)
    (hs : wt n s = d) (ht : wt n t = d) :
    sumF2 n (fun x => exactWt n d x && evalMon n s x && evalMon n t x) = beqBitVecN n s t := by
  cases hst : beqBitVecN n s t with
  | true =>
    have heq : s = t := (beqBitVecN_eq_true_iff n s t).mp hst
    subst heq
    have hfn : (fun x => exactWt n d x && evalMon n s x && evalMon n s x) =
               (fun x => beqBitVecN n x s) := by
      funext x
      cases hx : beqBitVecN n x s with
      | true =>
        have hxs : x = s := (beqBitVecN_eq_true_iff n x s).mp hx
        subst hxs
        have he1 : exactWt n d x = true := by unfold exactWt; simp [hs]
        have he2 : evalMon n x x = true := (evalMon_eq_true_iff n x x).mpr (fun _ h => h)
        rw [he1, he2]; rfl
      | false =>
        cases hterm : (exactWt n d x && evalMon n s x && evalMon n s x) with
        | false => rfl
        | true =>
          simp only [Bool.and_eq_true] at hterm
          have hwx : wt n x = d := by
            have := hterm.1.1; unfold exactWt at this; exact of_decide_eq_true this
          have himp := (evalMon_eq_true_iff n s x).mp hterm.2
          have hseq := eq_of_imp_and_wt_eq n s x himp (by omega)
          have := (beqBitVecN_eq_true_iff n x s).mpr hseq.symm
          rw [this] at hx; cases hx
    rw [hfn, sumF2_indicator_point]
  | false =>
    have hfn : (fun x => exactWt n d x && evalMon n s x && evalMon n t x) = (fun _ => false) := by
      funext x
      cases hterm : (exactWt n d x && evalMon n s x && evalMon n t x) with
      | false => rfl
      | true =>
        simp only [Bool.and_eq_true] at hterm
        have hwx : wt n x = d := by
          have := hterm.1.1; unfold exactWt at this; exact of_decide_eq_true this
        have himp_s := (evalMon_eq_true_iff n s x).mp hterm.1.2
        have himp_t := (evalMon_eq_true_iff n t x).mp hterm.2
        have hsx := eq_of_imp_and_wt_eq n s x himp_s (by omega)
        have htx := eq_of_imp_and_wt_eq n t x himp_t (by omega)
        have heq : s = t := hsx.trans htx.symm
        have := (beqBitVecN_eq_true_iff n s t).mpr heq
        rw [this] at hst; cases hst
    rw [hfn, sumF2_false]

/-! ## 2. Affine Forms, Hyperplane Restriction (Pivot Insertion), and Affine k-CNFs -/

/-- An F_2-affine form `L(x) = shift xor <lin, x>` on `F_2^n`. -/
structure AffForm (n : Nat) where
  shift : Bool
  lin   : BitVecN n

def AffForm.eval {n : Nat} (L : AffForm n) (x : BitVecN n) : Bool :=
  xor L.shift (dotBool n L.lin x)

/-- Composition of an affine form `L : AffForm n` with an affine map `φ : AffMap s n`
    is an affine form on `F_2^s`! -/
def dotBool_xor_left (n : Nat) (a b u : BitVecN n) :
    dotBool n (fun i => xor (a i) (b i)) u = xor (dotBool n a u) (dotBool n b u) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold dotBool
    have htl : tailB (fun i : Fin (k + 1) => xor (a i) (b i)) =
               fun j : Fin k => xor (tailB a j) (tailB b j) := rfl
    rw [htl, ih (tailB a) (tailB b) (tailB u)]
    dsimp only
    cases (a ⟨0, Nat.zero_lt_succ k⟩) <;> cases (b ⟨0, Nat.zero_lt_succ k⟩) <;>
      cases (u ⟨0, Nat.zero_lt_succ k⟩) <;>
      cases (dotBool k (tailB a) (tailB u)) <;> cases (dotBool k (tailB b) (tailB u)) <;> rfl

def dotBool_xor_right (n : Nat) (a u v : BitVecN n) :
    dotBool n a (fun i => xor (u i) (v i)) = xor (dotBool n a u) (dotBool n a v) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold dotBool
    have htl : tailB (fun i : Fin (k + 1) => xor (u i) (v i)) =
               fun j : Fin k => xor (tailB u j) (tailB v j) := rfl
    rw [htl, ih (tailB a) (tailB u) (tailB v)]
    dsimp only
    cases (a ⟨0, Nat.zero_lt_succ k⟩) <;> cases (u ⟨0, Nat.zero_lt_succ k⟩) <;>
      cases (v ⟨0, Nat.zero_lt_succ k⟩) <;>
      cases (dotBool k (tailB a) (tailB u)) <;> cases (dotBool k (tailB a) (tailB v)) <;> rfl

def dotBool_const_and (n : Nat) (c : Bool) (a u : BitVecN n) :
    dotBool n (fun i => c && a i) u = (c && dotBool n a u) := by
  cases c with
  | false =>
    induction n with
    | zero => rfl
    | succ k ih =>
      unfold dotBool
      have htl : tailB (fun i : Fin (k + 1) => false && a i) = fun j : Fin k => false && tailB a j := rfl
      rw [htl, ih (tailB a) (tailB u)]; rfl
  | true =>
    have : (fun i => true && a i) = a := by funext i; rfl
    rw [this]; rfl

/-- Pullback of an affine form `L : AffForm n` along `φ : AffMap s n`. -/
def AffForm.pullback {s n : Nat} (L : AffForm n) (φ : AffMap s n) : AffForm s where
  shift := xor L.shift (dotBool n L.lin φ.shift)
  lin   := fun j => dotBool n L.lin (fun i => φ.lin i j)

theorem dotBool_zero_left (s : Nat) (u : BitVecN s) :
    dotBool s (fun _ => false) u = false := by
  induction s with
  | zero => rfl
  | succ k ih =>
    have hstep : dotBool (k + 1) (fun _ => false) u =
        (false && u ⟨0, Nat.zero_lt_succ k⟩ ^^ dotBool k (fun _ => false) (tailB u)) := rfl
    rw [hstep, ih (tailB u)]; rfl

theorem dotBool_swap (n s : Nat) (a : BitVecN n) (M : Fin n → BitVecN s) (u : BitVecN s) :
    dotBool n a (fun i => dotBool s (M i) u) = dotBool s (fun j => dotBool n a (fun i => M i j)) u := by
  induction n with
  | zero =>
    exact (dotBool_zero_left s u).symm
  | succ m ihm =>
    have hL : dotBool (m + 1) a (fun i => dotBool s (M i) u) =
        xor (a ⟨0, Nat.zero_lt_succ m⟩ && dotBool s (M ⟨0, Nat.zero_lt_succ m⟩) u)
            (dotBool m (tailB a) (fun i => dotBool s (M i.succ) u)) := rfl
    have hR : (fun j : Fin s => dotBool (m + 1) a (fun i => M i j)) =
              (fun j : Fin s => xor (a ⟨0, Nat.zero_lt_succ m⟩ && M ⟨0, Nat.zero_lt_succ m⟩ j)
                                    (dotBool m (tailB a) (fun i => M i.succ j))) := rfl
    rw [hL, hR, dotBool_xor_left, dotBool_const_and, ihm (tailB a) (fun i => M i.succ)]

theorem AffForm.eval_pullback {s n : Nat} (L : AffForm n) (φ : AffMap s n) (u : BitVecN s) :
    (L.pullback φ).eval u = L.eval (φ.eval u) := by
  unfold AffForm.eval AffForm.pullback AffMap.eval
  rw [dotBool_xor_right, dotBool_swap]
  cases L.shift <;> cases (dotBool n L.lin φ.shift) <;>
    cases (dotBool s (fun j => dotBool n L.lin fun i => φ.lin i j) u) <;> rfl

/-- Composition of affine maps `φ : AffMap s n` and `ψ : AffMap r s`. -/
def compAffMap {r s n : Nat} (φ : AffMap s n) (ψ : AffMap r s) : AffMap r n where
  shift := φ.eval ψ.shift
  lin   := fun i j => dotBool s (φ.lin i) (fun k => ψ.lin k j)

theorem compAffMap_eval {r s n : Nat} (φ : AffMap s n) (ψ : AffMap r s) (v : BitVecN r) :
    (compAffMap φ ψ).eval v = φ.eval (ψ.eval v) := by
  funext i
  change xor (xor (φ.shift i) (dotBool s (φ.lin i) ψ.shift))
             (dotBool r (fun j => dotBool s (φ.lin i) (fun k => ψ.lin k j)) v) =
         xor (φ.shift i) (dotBool s (φ.lin i) (fun k => xor (ψ.shift k) (dotBool r (ψ.lin k) v)))
  rw [dotBool_xor_right, dotBool_swap]
  cases (φ.shift i) <;> cases (dotBool s (φ.lin i) ψ.shift) <;>
    cases (dotBool r (fun j => dotBool s (φ.lin i) fun k => ψ.lin k j) v) <;> rfl

/-- Find the first coordinate where `a : BitVecN s` is `true`, if any. -/
def findTrue : (s : Nat) → BitVecN s → Option (Fin s)
  | 0, _ => none
  | s + 1, a =>
    if a ⟨0, Nat.zero_lt_succ s⟩ then some ⟨0, Nat.zero_lt_succ s⟩
    else (findTrue s (tailB a)).map Fin.succ

theorem findTrue_some {s : Nat} {a : BitVecN s} {p : Fin s} (h : findTrue s a = some p) :
    a p = true := by
  induction s with
  | zero => cases h
  | succ k ih =>
    unfold findTrue at h
    cases ha0 : a ⟨0, Nat.zero_lt_succ k⟩ with
    | true =>
      simp only [ha0, ↓reduceIte, Option.some.injEq] at h
      subst h; exact ha0
    | false =>
      simp only [ha0, Bool.false_eq_true, ↓reduceIte] at h
      cases hft : findTrue k (tailB a) with
      | none => rw [hft] at h; cases h
      | some q =>
        rw [hft] at h; simp only [Option.map_some', Option.some.injEq] at h
        subst h; exact ih hft

theorem findTrue_none {s : Nat} {a : BitVecN s} (h : findTrue s a = none) :
    ∀ i : Fin s, a i = false := by
  induction s with
  | zero => intro i; exact Fin.elim0 i
  | succ k ih =>
    unfold findTrue at h
    cases ha0 : a ⟨0, Nat.zero_lt_succ k⟩ with
    | true =>
      change a (0 : Fin (k + 1)) = true at ha0
      simp [ha0] at h
    | false =>
      simp only [ha0, Bool.false_eq_true, ↓reduceIte] at h
      have htl : findTrue k (tailB a) = none := by
        cases hft : findTrue k (tailB a) with
        | none => rfl
        | some q => rw [hft] at h; cases h
      intro i
      refine Fin.cases ?_ ?_ i
      · exact ha0
      · intro j; exact ih htl j

theorem dotBool_zero_of_all_false {s : Nat} {a : BitVecN s} (ha : ∀ i, a i = false) (u : BitVecN s) :
    dotBool s a u = false := by
  induction s with
  | zero => rfl
  | succ k ih =>
    unfold dotBool
    rw [ha ⟨0, Nat.zero_lt_succ k⟩, Bool.false_and, Bool.false_xor]
    exact ih (fun j => ha j.succ) (tailB u)

/-- Insert a bit `bit` at position `p : Fin (k + 1)` into `v : BitVecN k`. -/
def insertBit {k : Nat} (p : Fin (k + 1)) (bit : Bool) (v : BitVecN k) : BitVecN (k + 1) :=
  fun i =>
    if hlt : i.val < p.val then v ⟨i.val, by omega⟩
    else if heq : i.val = p.val then bit
    else v ⟨i.val - 1, by omega⟩

/-- Delete position `p : Fin (k + 1)` from `u : BitVecN (k + 1)`. -/
def deleteBit {k : Nat} (p : Fin (k + 1)) (u : BitVecN (k + 1)) : BitVecN k :=
  fun j =>
    if hlt : j.val < p.val then u ⟨j.val, by omega⟩
    else u ⟨j.val + 1, by omega⟩

/-- Hyperplane parameterization of `{u : BitVecN (k + 1) | L.eval u = b}` when `L.lin p = true`!
    Constructive, explicit affine map `AffMap k (k + 1)` via pivot insertion at `p`! -/
def hyperplaneMap {k : Nat} (L : AffForm (k + 1)) (p : Fin (k + 1)) (b : Bool) : AffMap k (k + 1) where
  shift := insertBit p (xor b L.shift) (fun _ => false)
  lin   := fun i =>
    if i.val < p.val then fun j => decide (j.val = i.val)
    else if i.val = p.val then deleteBit p L.lin
    else fun j => decide (j.val + 1 = i.val)

theorem dotBool_unit_vec (k : Nat) (idx : Fin k) (v : BitVecN k) :
    dotBool k (fun j => decide (j.val = idx.val)) v = v idx := by
  induction k with
  | zero => exact Fin.elim0 idx
  | succ m ih =>
    unfold dotBool
    refine Fin.cases ?_ ?_ idx
    · simp only [Fin.val_zero, decide_eq_true rfl, Bool.true_and]
      have hz : ∀ j : Fin m, (tailB fun i : Fin (m + 1) => decide (i.val = 0)) j = false := by
        intro j; simp [tailB]
      rw [dotBool_zero_of_all_false hz, Bool.xor_false]; rfl
    · intro idx'
      simp only [Fin.val_succ]
      have h0 : decide (0 = idx'.val + 1) = false := by simp
      have htl : (tailB fun i : Fin (m + 1) => decide (i.val = idx'.val + 1)) =
                 fun j : Fin m => decide (j.val = idx'.val) := by
        funext j; simp [tailB]
      rw [h0, htl, Bool.false_and, Bool.false_xor, ih idx' (tailB v)]; rfl

theorem hyperplaneMap_eval_eq {k : Nat} (L : AffForm (k + 1)) (p : Fin (k + 1)) (b : Bool) (v : BitVecN k) :
    (hyperplaneMap L p b).eval v =
      insertBit p (xor (xor b L.shift) (dotBool k (deleteBit p L.lin) v)) v := by
  funext i
  unfold AffMap.eval hyperplaneMap insertBit
  by_cases hlt : i.val < p.val
  · simp only [hlt, ↓reduceDIte, ↓reduceIte, Bool.false_xor]
    exact dotBool_unit_vec k ⟨i.val, by omega⟩ v
  · by_cases heq : i.val = p.val
    · simp only [hlt, heq, Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte]
    · simp only [hlt, heq, ↓reduceDIte, ↓reduceIte, Bool.false_xor]
      have hsub : (fun j : Fin k => decide (j.val + 1 = i.val)) =
                  (fun j : Fin k => decide (j.val = (⟨i.val - 1, by omega⟩ : Fin k).val)) := by
        funext j; simp only [Fin.val_mk]
        by_cases hj : j.val + 1 = i.val
        · have hj2 : j.val = i.val - 1 := by omega
          rw [decide_eq_true hj, decide_eq_true hj2]
        · have hj2 : ¬ (j.val = i.val - 1) := by omega
          rw [decide_eq_false hj, decide_eq_false hj2]
      rw [hsub]
      exact dotBool_unit_vec k ⟨i.val - 1, by omega⟩ v

theorem dotBool_insertBit (k : Nat) (p : Fin (k + 1)) (a : BitVecN (k + 1)) (bit : Bool) (v : BitVecN k) :
    dotBool (k + 1) a (insertBit p bit v) = xor (a p && bit) (dotBool k (deleteBit p a) v) := by
  induction k with
  | zero =>
    have hp0 : p = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
    subst hp0
    unfold dotBool insertBit; simp [dotBool]
  | succ m ih =>
    refine Fin.cases ?_ ?_ p
    · have hL : dotBool (m + 2) a (insertBit (0 : Fin (m + 2)) bit v) =
          xor (a ⟨0, Nat.zero_lt_succ (m + 1)⟩ && insertBit (0 : Fin (m + 2)) bit v ⟨0, Nat.zero_lt_succ (m + 1)⟩)
              (dotBool (m + 1) (tailB a) (tailB (insertBit (0 : Fin (m + 2)) bit v))) := rfl
      have h0 : insertBit (0 : Fin (m + 2)) bit v ⟨0, Nat.zero_lt_succ (m + 1)⟩ = bit := by
        simp [insertBit]
      have htl_i : tailB (insertBit (0 : Fin (m + 2)) bit v) = v := by
        funext j; simp [tailB, insertBit]
      have hdel : deleteBit (0 : Fin (m + 2)) a = tailB a := by
        funext j; simp [deleteBit, tailB]; rfl
      rw [hL, h0, htl_i, hdel]; rfl
    · intro p'
      have hL : dotBool (m + 2) a (insertBit p'.succ bit v) =
          xor (a ⟨0, Nat.zero_lt_succ (m + 1)⟩ && insertBit p'.succ bit v ⟨0, Nat.zero_lt_succ (m + 1)⟩)
              (dotBool (m + 1) (tailB a) (tailB (insertBit p'.succ bit v))) := rfl
      have h0 : insertBit p'.succ bit v ⟨0, Nat.zero_lt_succ (m + 1)⟩ = v ⟨0, Nat.zero_lt_succ m⟩ := by
        simp [insertBit]
      have htl_i : tailB (insertBit p'.succ bit v) = insertBit p' bit (tailB v) := by
        funext j
        simp only [tailB, insertBit, Fin.val_succ]
        by_cases h1 : j.val < p'.val
        · have h1' : j.val + 1 < p'.val + 1 := by omega
          simp only [h1, h1', ↓reduceDIte]; rfl
        · by_cases h2 : j.val = p'.val
          · have h1' : ¬ (j.val + 1 < p'.val + 1) := by omega
            have h2' : j.val + 1 = p'.val + 1 := by omega
            simp only [h1, h2, h1', h2', Nat.lt_irrefl, ↓reduceDIte]
          · have h1' : ¬ (j.val + 1 < p'.val + 1) := by omega
            have h2' : ¬ (j.val + 1 = p'.val + 1) := by omega
            simp only [h1, h2, h1', h2', ↓reduceDIte]
            congr 1; apply Fin.ext; simp; omega
      have hR : dotBool (m + 1) (deleteBit p'.succ a) v =
          xor (deleteBit p'.succ a ⟨0, Nat.zero_lt_succ m⟩ && v ⟨0, Nat.zero_lt_succ m⟩)
              (dotBool m (tailB (deleteBit p'.succ a)) (tailB v)) := rfl
      have hdel0 : deleteBit p'.succ a ⟨0, Nat.zero_lt_succ m⟩ = a ⟨0, Nat.zero_lt_succ (m + 1)⟩ := by
        simp [deleteBit]
      have hdel_tl : tailB (deleteBit p'.succ a) = deleteBit p' (tailB a) := by
        funext j
        simp only [tailB, deleteBit, Fin.val_succ]
        by_cases h1 : j.val < p'.val
        · have h1' : j.val + 1 < p'.val + 1 := by omega
          simp only [h1, h1', ↓reduceDIte]; rfl
        · have h1' : ¬ (j.val + 1 < p'.val + 1) := by omega
          simp only [h1, h1', ↓reduceDIte]; rfl
      rw [hL, h0, htl_i, ih p' (tailB a) (tailB v), hR, hdel0, hdel_tl]
      change xor (a ⟨0, Nat.zero_lt_succ (m + 1)⟩ && v ⟨0, Nat.zero_lt_succ m⟩)
                 (xor (a p'.succ && bit) (dotBool m (deleteBit p' (tailB a)) (tailB v))) =
             xor (a p'.succ && bit)
                 (xor (a ⟨0, Nat.zero_lt_succ (m + 1)⟩ && v ⟨0, Nat.zero_lt_succ m⟩)
                      (dotBool m (deleteBit p' (tailB a)) (tailB v)))
      cases (a ⟨0, Nat.zero_lt_succ (m + 1)⟩ && v ⟨0, Nat.zero_lt_succ m⟩) <;>
        cases (a p'.succ && bit) <;> cases (dotBool m (deleteBit p' (tailB a)) (tailB v)) <;> rfl

/-- Exact summation identity for hyperplane restriction: summing `(L.eval u == b) && h u`
    over `F_2^{k+1}` equals summing `h ((hyperplaneMap L p b).eval v)` over `F_2^k`! -/
theorem sumF2_hyperplane {k : Nat} (L : AffForm (k + 1)) (p : Fin (k + 1))
    (hp : L.lin p = true) (b : Bool) (h : BitVecN (k + 1) → Bool) :
    sumF2 (k + 1) (fun u => (L.eval u == b) && h u) =
      sumF2 k (fun v => h ((hyperplaneMap L p b).eval v)) := by
  -- Prove by pulling `sumF2 (k + 1)` across coordinate `p` (sum over `v : BitVecN k` of `bit=false xor bit=true`)!
  have hsum_split : ∀ (m : Nat) (q : Fin (m + 1)) (f : BitVecN (m + 1) → Bool),
      sumF2 (m + 1) f = sumF2 m (fun v => xor (f (insertBit q false v)) (f (insertBit q true v))) := by
    intro m
    induction m with
    | zero =>
      intro q f
      have hq0 : q = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
      subst hq0
      unfold sumF2
      have h1 : insertBit ⟨0, Nat.zero_lt_succ 0⟩ false (fun i => Fin.elim0 i) =
                consB false (fun i => Fin.elim0 i) := by
        funext i; have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega); subst hi; rfl
      have h2 : insertBit ⟨0, Nat.zero_lt_succ 0⟩ true (fun i => Fin.elim0 i) =
                consB true (fun i => Fin.elim0 i) := by
        funext i; have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega); subst hi; rfl
      change xor (f (consB false (fun i => Fin.elim0 i))) (f (consB true (fun i => Fin.elim0 i))) =
             xor (f (insertBit ⟨0, Nat.zero_lt_succ 0⟩ false (fun i => Fin.elim0 i)))
                 (f (insertBit ⟨0, Nat.zero_lt_succ 0⟩ true (fun i => Fin.elim0 i)))
      rw [h1, h2]
    | succ r ihr =>
      intro q f
      refine Fin.cases ?_ ?_ q
      · have hL : sumF2 (r + 2) f = xor (sumF2 (r + 1) (fun x => f (consB false x)))
                                        (sumF2 (r + 1) (fun x => f (consB true x))) := rfl
        rw [hL, ← sumF2_xor]
        congr 1; funext v
        have h1 : insertBit (0 : Fin (r + 2)) false v = consB false v := by
          funext i; refine Fin.cases ?_ ?_ i
          · simp [insertBit, consB]
          · intro j; simp [insertBit, consB]
        have h2 : insertBit (0 : Fin (r + 2)) true v = consB true v := by
          funext i; refine Fin.cases ?_ ?_ i
          · simp [insertBit, consB]
          · intro j; simp [insertBit, consB]
        rw [h1, h2]
      · intro q'
        have hL : sumF2 (r + 2) f = xor (sumF2 (r + 1) (fun x => f (consB false x)))
                                        (sumF2 (r + 1) (fun x => f (consB true x))) := rfl
        have hR : sumF2 (r + 1) (fun v => xor (f (insertBit q'.succ false v)) (f (insertBit q'.succ true v))) =
                  xor (sumF2 r (fun v' => xor (f (insertBit q'.succ false (consB false v')))
                                              (f (insertBit q'.succ true (consB false v')))))
                      (sumF2 r (fun v' => xor (f (insertBit q'.succ false (consB true v')))
                                              (f (insertBit q'.succ true (consB true v'))))) := rfl
        rw [hL, hR, ihr q' (fun u => f (consB false u)), ihr q' (fun u => f (consB true u))]
        have h1 : ∀ (c bit : Bool) (v' : BitVecN r),
            consB c (insertBit q' bit v') = insertBit q'.succ bit (consB c v') := by
          intro c bit v'; funext i
          refine Fin.cases ?_ ?_ i
          · simp [consB, insertBit]
          · intro j
            simp only [consB_succ, insertBit, Fin.val_succ]
            by_cases hlt : j.val < q'.val
            · have hlt' : j.val + 1 < q'.val + 1 := by omega
              simp only [hlt, hlt', ↓reduceDIte]; rfl
            · by_cases heq : j.val = q'.val
              · have hlt' : ¬ (j.val + 1 < q'.val + 1) := by omega
                have heq' : j.val + 1 = q'.val + 1 := by omega
                simp only [hlt, heq, hlt', heq', Nat.lt_irrefl, ↓reduceDIte]
              · have hlt' : ¬ (j.val + 1 < q'.val + 1) := by omega
                have heq' : ¬ (j.val + 1 = q'.val + 1) := by omega
                simp only [hlt, heq, hlt', heq', ↓reduceDIte]
                have hcast : (⟨j.val + 1 - 1, by omega⟩ : Fin (r + 1)) = (⟨j.val - 1, by omega⟩ : Fin r).succ := by
                  apply Fin.ext; simp; omega
                rw [hcast, consB_succ]
        congr 1
        · congr 1; funext v'; rw [h1 false false v', h1 false true v']
        · congr 1; funext v'; rw [h1 true false v', h1 true true v']
  rw [hsum_split k p]
  congr 1; funext v
  rw [hyperplaneMap_eval_eq]
  unfold AffForm.eval
  rw [dotBool_insertBit k p L.lin false v, dotBool_insertBit k p L.lin true v, hp]
  cases L.shift <;> cases b <;> cases (dotBool k (deleteBit p L.lin) v) <;>
    simp [Bool.xor_false, Bool.false_xor]

/-- An affine clause is the OR of its affine forms. -/
def evalClause {n : Nat} (C : List (AffForm n)) (x : BitVecN n) : Bool :=
  C.any (fun L => L.eval x)

/-- An affine CNF is the AND of its affine clauses. -/
def evalCNF {n : Nat} (Φ : List (List (AffForm n))) (x : BitVecN n) : Bool :=
  Φ.all (fun C => evalClause C x)

/-- Pullback of a clause / CNF along an affine map `φ : AffMap s n`. -/
def pullbackClause {s n : Nat} (C : List (AffForm n)) (φ : AffMap s n) : List (AffForm s) :=
  C.map (fun L => L.pullback φ)

def pullbackCNF {s n : Nat} (Φ : List (List (AffForm n))) (φ : AffMap s n) : List (List (AffForm s)) :=
  Φ.map (fun C => pullbackClause C φ)

theorem evalClause_pullback {s n : Nat} (C : List (AffForm n)) (φ : AffMap s n) (u : BitVecN s) :
    evalClause (pullbackClause C φ) u = evalClause C (φ.eval u) := by
  induction C with
  | nil => rfl
  | cons L tl ih =>
    change ((L.pullback φ).eval u || evalClause (pullbackClause tl φ) u) =
           (L.eval (φ.eval u) || evalClause tl (φ.eval u))
    rw [AffForm.eval_pullback, ih]

theorem evalCNF_pullback {s n : Nat} (Φ : List (List (AffForm n))) (φ : AffMap s n) (u : BitVecN s) :
    evalCNF (pullbackCNF Φ φ) u = evalCNF Φ (φ.eval u) := by
  induction Φ with
  | nil => rfl
  | cons C tl ih =>
    change (evalClause (pullbackClause C φ) u && evalCNF (pullbackCNF tl φ) u) =
           (evalClause C (φ.eval u) && evalCNF tl (φ.eval u))
    rw [evalClause_pullback, ih]

/-! ## 3. Universal Subspace Hankel Feature Bound (`s > 2d -> 0`, `s <= 2d -> 2^s`) -/

/-- Exact degree-d Hankel vanishing on `F_2^s` whenever `s > 2 * d`! -/
theorem sumF2_deg_gt_two_d (s d : Nat) (hgt : s > 2 * d) (p q : BitVecN s → Bool)
    (hp : hasDegLe s d p) (hq : hasDegLe s d q) :
    sumF2 s (fun u => p u && q u) = false := by
  apply sumF2_bilinear_vanish s d p q _ hq
  intro t hlo
  exact hp t (by omega)

/-- Minimal feature-bit budget for a single affine subspace of dim `s` at degree `d`:
    `0` if `s > 2 * d`, and `2 ^ s` if `s <= 2 * d`! -/
def subFeatDim (s d : Nat) : Nat :=
  if s ≤ 2 * d then 2 ^ s else 0

/-- Feature map for a SINGLE affine subspace `A` of `F_2^n`:
    returns `0` bits if `A.dim > 2*d`, and the `2^{A.dim}` evaluation bits of `p o A.param` if `A.dim <= 2*d`! -/
def evalSubFeatures {n : Nat} (d : Nat) (A : AffineSubspace n) (p : BitVecN n → Bool) :
    BitVecN (subFeatDim A.dim d) :=
  fun idx =>
    if hle : A.dim ≤ 2 * d then
      let u := (allBitVecs A.dim).get ⟨idx.val, by
        rw [allBitVecs_length]
        have hlt := idx.isLt
        unfold subFeatDim at hlt
        simp only [hle, ↓reduceIte] at hlt
        exact hlt⟩
      p (A.param.eval u)
    else
      false

theorem evalSubFeatures_xor {n : Nat} (d : Nat) (A : AffineSubspace n) (p1 p2 : BitVecN n → Bool) :
    evalSubFeatures d A (fun x => xor (p1 x) (p2 x)) =
      fun idx => xor (evalSubFeatures d A p1 idx) (evalSubFeatures d A p2 idx) := by
  funext idx
  unfold evalSubFeatures
  split
  · rfl
  · rfl

theorem evalSubFeatures_vanish {n : Nat} (d : Nat) (A : AffineSubspace n)
    (p q : BitVecN n → Bool)
    (hp : hasDegLe A.dim d (fun u => p (A.param.eval u)))
    (hq : hasDegLe A.dim d (fun u => q (A.param.eval u)))
    (hzero : evalSubFeatures d A p = fun _ => false) :
    sumF2 n (fun x => A.ind x && p x && q x) = false := by
  have hassoc : (fun x => A.ind x && p x && q x) = (fun x => A.ind x && (p x && q x)) := by
    funext x; exact Bool.and_assoc _ _ _
  rw [hassoc, A.sum_eq]
  by_cases hle : A.dim ≤ 2 * d
  · have hp0 : ∀ u : BitVecN A.dim, p (A.param.eval u) = false := by
      intro u
      have hmem : u ∈ allBitVecs A.dim := mem_allBitVecs A.dim u
      obtain ⟨idx_fin, hget⟩ := List.mem_iff_get.mp hmem
      have hlt : idx_fin.val < subFeatDim A.dim d := by
        unfold subFeatDim; simp only [hle, ↓reduceIte]; rw [← allBitVecs_length]; exact idx_fin.isLt
      have hz := congrFun hzero ⟨idx_fin.val, hlt⟩
      simp only [evalSubFeatures, hle, ↓reduceDIte] at hz
      have hget' : (allBitVecs A.dim).get ⟨idx_fin.val, idx_fin.isLt⟩ = u := hget
      rw [hget'] at hz
      exact hz
    have hf : (fun u => p (A.param.eval u) && q (A.param.eval u)) = (fun _ => false) := by
      funext u; rw [hp0 u]; rfl
    rw [hf, sumF2_false]
  · exact sumF2_deg_gt_two_d A.dim d (by omega) _ _ hp hq

/-- Total feature bits for a list of heterogeneous affine subspaces! -/
def listFeatDim {n : Nat} (d : Nat) : List (AffineSubspace n) → Nat
  | [] => 0
  | A :: rest => subFeatDim A.dim d + listFeatDim d rest

theorem listFeatDim_append {n : Nat} (d : Nat) (l1 l2 : List (AffineSubspace n)) :
    listFeatDim d (l1 ++ l2) = listFeatDim d l1 + listFeatDim d l2 := by
  induction l1 with
  | nil => simp [listFeatDim]
  | cons a t ih => simp [listFeatDim, ih, Nat.add_assoc]

/-- Concatenated feature vector for a heterogeneous list of affine subspaces! -/
def listSubFeatures {n : Nat} (d : Nat) :
    (subs : List (AffineSubspace n)) → (BitVecN n → Bool) → BitVecN (listFeatDim d subs)
  | [], _ => fun i => Fin.elim0 i
  | A :: rest, p => fun idx =>
    if hlt : idx.val < subFeatDim A.dim d then
      evalSubFeatures d A p ⟨idx.val, hlt⟩
    else
      listSubFeatures d rest p ⟨idx.val - subFeatDim A.dim d, by
        have := idx.isLt; unfold listFeatDim at this; omega⟩

theorem listSubFeatures_xor {n : Nat} (d : Nat) (subs : List (AffineSubspace n)) (p1 p2 : BitVecN n → Bool) :
    listSubFeatures d subs (fun x => xor (p1 x) (p2 x)) =
      fun idx => xor (listSubFeatures d subs p1 idx) (listSubFeatures d subs p2 idx) := by
  induction subs with
  | nil => funext i; exact Fin.elim0 i
  | cons A rest ih =>
    funext idx
    unfold listSubFeatures
    split
    · exact congrFun (evalSubFeatures_xor d A p1 p2) _
    · exact congrFun ih _

theorem listSubFeatures_vanish {n : Nat} (d : Nat) (subs : List (AffineSubspace n))
    (p q : BitVecN n → Bool)
    (hp : ∀ A ∈ subs, hasDegLe A.dim d (fun u => p (A.param.eval u)))
    (hq : ∀ A ∈ subs, hasDegLe A.dim d (fun u => q (A.param.eval u)))
    (hzero : listSubFeatures d subs p = fun _ => false) :
    sumF2 n (fun x => xorFuns (subs.map AffineSubspace.ind) x && p x && q x) = false := by
  induction subs with
  | nil =>
    have hf : (fun x => xorFuns (([] : List (AffineSubspace n)).map AffineSubspace.ind) x && p x && q x) =
              (fun _ => false) := by funext x; rfl
    rw [hf, sumF2_false]
  | cons A rest ih =>
    have hsplit : (fun x => xorFuns ((A :: rest).map AffineSubspace.ind) x && p x && q x) =
                  (fun x => xor (A.ind x && p x && q x)
                                (xorFuns (rest.map AffineSubspace.ind) x && p x && q x)) := by
      funext x
      simp only [List.map_cons, xorFuns, List.foldr]
      cases (A.ind x) <;> cases (List.foldr (fun f acc => xor (f x) acc) false (rest.map AffineSubspace.ind)) <;>
        cases (p x) <;> cases (q x) <;> rfl
    rw [hsplit, sumF2_xor]
    have hzA : evalSubFeatures d A p = fun _ => false := by
      funext bi
      have hlt : bi.val < listFeatDim d (A :: rest) := by unfold listFeatDim; omega
      have h := congrFun hzero ⟨bi.val, hlt⟩
      simp only [listSubFeatures, bi.isLt, ↓reduceDIte] at h
      exact h
    have hzRest : listSubFeatures d rest p = fun _ => false := by
      funext bi
      have hlt : subFeatDim A.dim d + bi.val < listFeatDim d (A :: rest) := by unfold listFeatDim; omega
      have h := congrFun hzero ⟨subFeatDim A.dim d + bi.val, hlt⟩
      have hnot : ¬ (subFeatDim A.dim d + bi.val < subFeatDim A.dim d) := by omega
      simp only [listSubFeatures, hnot, ↓reduceDIte] at h
      have hsub : (⟨subFeatDim A.dim d + bi.val - subFeatDim A.dim d, by omega⟩ : Fin (listFeatDim d rest)) = bi := by
        apply Fin.ext; simp only [Fin.val_mk]; omega
      rw [hsub] at h
      exact h
    rw [evalSubFeatures_vanish d A p q (hp A (List.Mem.head _)) (hq A (List.Mem.head _)) hzA]
    rw [ih (fun B hB => hp B (List.Mem.tail _ hB)) (fun B hB => hq B (List.Mem.tail _ hB)) hzRest]
    rfl

/-! ## 4. Exact Disjoint Branching of Any Affine k-CNF (ALL k, ALL n, ALL d!) -/

/-- Pure-Nat branching condition for `(k, L, Q)`:
    `sum_{j=1}^k Q^j * L^(k - j) <= L^k` (written recursively as `branchSum k L Q <= L^k`). -/
def branchSum (L Q : Nat) : Nat → Nat
  | 0 => 0
  | r + 1 => Q * L ^ r + Q * branchSum L Q r

theorem branchSum_mono (L Q : Nat) {r k : Nat} (hrk : r ≤ k) :
    branchSum L Q r * L ^ (k - r) ≤ branchSum L Q k := by
  induction hrk with
  | refl => simp
  | @step m hrm ih =>
    have hsub : m + 1 - r = (m - r) + 1 := Nat.succ_sub hrm
    rw [hsub, Nat.pow_succ, ← Nat.mul_assoc]
    -- Need: (branchSum r * L^(m-r)) * L <= Q * L^m + Q * branchSum m!
    -- Actually simpler: prove `branchSum (r+1) >= L * branchSum r`! Wait:
    -- branchSum (m+1) = Q*L^m + Q*branchSum m = L * branchSum m + Q^{m+1}!!
    have hshift : ∀ t : Nat, branchSum L Q (t + 1) = L * branchSum L Q t + Q ^ (t + 1) := by
      intro t
      induction t with
      | zero => simp [branchSum]
      | succ u ihu =>
        unfold branchSum
        rw [ihu, Nat.mul_add, Nat.pow_succ L u, Nat.pow_succ Q (u + 1)]
        have h1 : Q * (L ^ u * L) + Q * (L * branchSum L Q u) =
                  L * (Q * L ^ u + Q * branchSum L Q u) := by
          rw [Nat.mul_add]
          have a1 : Q * (L ^ u * L) = L * (Q * L ^ u) := by ac_rfl
          have a2 : Q * (L * branchSum L Q u) = L * (Q * branchSum L Q u) := by ac_rfl
          rw [a1, a2]
        have h2 : Q * Q ^ (u + 1) = Q ^ (u + 1) * Q := Nat.mul_comm _ _
        rw [← Nat.add_assoc, h1, h2]
    rw [hshift m]
    have hmul := Nat.mul_le_mul_left L ih
    calc branchSum L Q r * L ^ (m - r) * L
      _ = L * (branchSum L Q r * L ^ (m - r)) := Nat.mul_comm _ _
      _ ≤ L * branchSum L Q m := hmul
      _ ≤ L * branchSum L Q m + Q ^ (m + 1) := Nat.le_add_right _ _

/-- Key Pure-Nat Base-Case Bound: if `Q <= L <= 2*Q`, then for EVERY `s, d : Nat`:
      `Q^s * L^(2*d) * subFeatDim s d <= L^s * (2*Q)^(2*d)`! -/
theorem subFeatDim_weighted_bound (s d L Q : Nat) (hL2Q : L ≤ 2 * Q) :
    Q ^ s * L ^ (2 * d) * subFeatDim s d ≤ L ^ s * (2 * Q) ^ (2 * d) := by
  unfold subFeatDim
  by_cases hle : s ≤ 2 * d
  · simp only [hle, ↓reduceIte]
    have heq : 2 * d = s + (2 * d - s) := (Nat.add_sub_of_le hle).symm
    rw [heq, Nat.pow_add L s (2 * d - s), Nat.pow_add (2 * Q) s (2 * d - s)]
    have hpow_le : L ^ (2 * d - s) ≤ (2 * Q) ^ (2 * d - s) := Nat.pow_le_pow_left hL2Q _
    have h2Q : Q ^ s * 2 ^ s = (2 * Q) ^ s := by
      rw [Nat.mul_comm 2 Q, Nat.mul_pow]
    calc Q ^ s * (L ^ s * L ^ (2 * d - s)) * 2 ^ s
      _ = (L ^ s * (Q ^ s * 2 ^ s)) * L ^ (2 * d - s) := by ac_rfl
      _ = (L ^ s * (2 * Q) ^ s) * L ^ (2 * d - s) := by rw [h2Q]
      _ ≤ (L ^ s * (2 * Q) ^ s) * (2 * Q) ^ (2 * d - s) := Nat.mul_le_mul_left _ hpow_le
      _ = L ^ s * ((2 * Q) ^ s * (2 * Q) ^ (2 * d - s)) := by ac_rfl
  · simp only [hle, ↓reduceIte, Nat.mul_zero]
    exact Nat.zero_le _

theorem xorFuns_append {n : Nat} (l1 l2 : List (BitVecN n → Bool)) (x : BitVecN n) :
    xorFuns (l1 ++ l2) x = xor (xorFuns l1 x) (xorFuns l2 x) := by
  induction l1 with
  | nil => simp [xorFuns]
  | cons f fs ih =>
    have h1 : xorFuns ((f :: fs) ++ l2) x = xor (f x) (xorFuns (fs ++ l2) x) := rfl
    have h2 : xorFuns (f :: fs) x = xor (f x) (xorFuns fs x) := rfl
    rw [h1, h2, ih]
    cases (f x) <;> cases (xorFuns fs x) <;> cases (xorFuns l2 x) <;> rfl

/-- Every point in an `AffineSubspace n` lies in the range of its affine parameterization `A.param`. -/
theorem subspace_mem_range {n : Nat} (A : AffineSubspace n) (x : BitVecN n) (hx : A.ind x = true) :
    ∃ u : BitVecN A.dim, A.param.eval u = x := by
  have hsum := A.sum_eq (fun y => beqBitVecN n y x)
  have h2 : (fun y => A.ind y && beqBitVecN n y x) = (fun y => beqBitVecN n y x) := by
    funext y
    cases hb : beqBitVecN n y x with
    | false => simp
    | true => rw [(beqBitVecN_eq_true_iff n y x).mp hb, hx]; rfl
  rw [h2, sumF2_indicator_point] at hsum
  -- If sumF2 A.dim g = true, then ∃ u, g u = true!
  have hex : ∀ (m : Nat) (g : BitVecN m → Bool), sumF2 m g = true → ∃ u : BitVecN m, g u = true := by
    intro m
    induction m with
    | zero =>
      intro g hg
      exact ⟨fun i => Fin.elim0 i, hg⟩
    | succ r ihr =>
      intro g hg
      unfold sumF2 at hg
      cases h0 : sumF2 r (fun v => g (consB false v)) with
      | true =>
        obtain ⟨v, hv⟩ := ihr (fun v => g (consB false v)) h0
        exact ⟨consB false v, hv⟩
      | false =>
        rw [h0, Bool.false_xor] at hg
        obtain ⟨v, hv⟩ := ihr (fun v => g (consB true v)) hg
        exact ⟨consB true v, hv⟩
  obtain ⟨u, hu⟩ := hex A.dim (fun u => beqBitVecN n (A.param.eval u) x) hsum.symm
  exact ⟨u, (beqBitVecN_eq_true_iff n _ _).mp hu⟩

theorem branchSum_step_shift (L Q t : Nat) :
    branchSum L Q (t + 1) = L * branchSum L Q t + Q ^ (t + 1) := by
  induction t with
  | zero => simp [branchSum]
  | succ u ihu =>
    unfold branchSum
    rw [ihu, Nat.mul_add, Nat.pow_succ L u, Nat.pow_succ Q (u + 1)]
    have h1 : Q * (L ^ u * L) + Q * (L * branchSum L Q u) =
              L * (Q * L ^ u + Q * branchSum L Q u) := by
      rw [Nat.mul_add]
      have a1 : Q * (L ^ u * L) = L * (Q * L ^ u) := by ac_rfl
      have a2 : Q * (L * branchSum L Q u) = L * (Q * branchSum L Q u) := by ac_rfl
      rw [a1, a2]
    have h2 : Q * Q ^ (u + 1) = Q ^ (u + 1) * Q := Nat.mul_comm _ _
    rw [← Nat.add_assoc, h1, h2]

theorem branchSum_le_succ (L Q r : Nat) :
    L * branchSum L Q r ≤ branchSum L Q (r + 1) := by
  rw [branchSum_step_shift]
  exact Nat.le_add_right _ _

/-- Restrict an `AffineSubspace n` `B` (of dim `s' + 1`) by an affine equation `L0(x) = b`,
    where `L0.pullback B.param` has pivot `p` (`lin p = true`), yielding an `AffineSubspace n` of dim `s'`! -/
def restrictSubspace {n s' : Nat} (B : AffineSubspace n) (hdim : B.dim = s' + 1)
    (L0 : AffForm n) (p : Fin (s' + 1))
    (hp : (L0.pullback (hdim ▸ B.param)).lin p = true) (b : Bool) : AffineSubspace n where
  ind := fun x => B.ind x && (L0.eval x == b)
  dim := s'
  param := compAffMap (hdim ▸ B.param) (hyperplaneMap (L0.pullback (hdim ▸ B.param)) p b)
  sum_eq := by
    intro h
    have hassoc : (fun x => (B.ind x && (L0.eval x == b)) && h x) =
                  (fun x => B.ind x && ((L0.eval x == b) && h x)) := by
      funext x; exact Bool.and_assoc _ _ _
    rw [hassoc, B.sum_eq]
    cases B with
    | mk bind bdim bparam bsum =>
      dsimp only at hdim hp ⊢
      subst hdim
      have hpull : (fun u => (L0.eval (bparam.eval u) == b) && h (bparam.eval u)) =
                   (fun u => ((L0.pullback bparam).eval u == b) && h (bparam.eval u)) := by
        funext u; rw [AffForm.eval_pullback]
      rw [hpull, sumF2_hyperplane (L0.pullback bparam) p hp b (fun u => h (bparam.eval u))]
      congr 1; funext v; rw [compAffMap_eval]

/-- Recursive Decomposition of an affine k-CNF `Φ` restricted to an affine subspace `A` of dim `s`!
    Returns a list of affine subspaces `subs` whose XOR equals `A.ind && evalCNF Φ`,
    with weighted feature bound `Q^s * L^(2*d) * listFeatDim d subs <= L^s * (2*Q)^(2*d)`! -/
theorem affine_kcnf_decomp_aux (n k d L Q : Nat)
    (hQL : Q ≤ L) (hL2Q : L ≤ 2 * Q) (hQpos : Q > 0)
    (hbranch : branchSum L Q k ≤ L ^ k) :
    ∀ (s : Nat) (A : AffineSubspace n) (_ : A.dim = s)
      (Φ : List (List (AffForm n))) (_ : ∀ C ∈ Φ, C.length ≤ k),
      ∃ subs : List (AffineSubspace n),
        (∀ x : BitVecN n, (A.ind x && evalCNF Φ x) = xorFuns (subs.map AffineSubspace.ind) x) ∧
        Q ^ s * L ^ (2 * d) * listFeatDim d subs ≤ L ^ s * (2 * Q) ^ (2 * d) := by
  have hLpos : L > 0 := by omega
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih_s =>
    intro A hdim Φ hlen
    induction Φ with
    | nil =>
      refine ⟨[A], ?_, ?_⟩
      · intro x; simp [evalCNF, xorFuns]
      · simp only [listFeatDim, Nat.add_zero]
        rw [hdim]
        exact subFeatDim_weighted_bound s d L Q hL2Q
    | cons C rest ih_Φ =>
      have hC_len : C.length ≤ k := hlen C (List.Mem.head _)
      have hrest_len : ∀ C' ∈ rest, C'.length ≤ k := fun C' hC' => hlen C' (List.Mem.tail _ hC')
      -- Walk the literals of `C` starting from any subspace `B` of dim `s_cur <= s`:
      -- EITHER `C_rem` is a tautology on `B`, OR `B.ind && evalClause C_rem && evalCNF rest`
      -- decomposes into `subs` satisfying the exact `branchSum L Q r` weighted bound!
      have hwalk : ∀ (C_rem : List (AffForm n)) (s_cur : Nat) (B : AffineSubspace n)
          (_ : B.dim = s_cur) (_ : s_cur ≤ s),
          (∀ x : BitVecN n, B.ind x = true → evalClause C_rem x = true) ∨
          (∃ subs : List (AffineSubspace n),
            (∀ x : BitVecN n, (B.ind x && evalClause C_rem x && evalCNF rest x) =
                              xorFuns (subs.map AffineSubspace.ind) x) ∧
            L ^ C_rem.length * Q ^ s_cur * L ^ (2 * d) * listFeatDim d subs ≤
              branchSum L Q C_rem.length * L ^ s_cur * (2 * Q) ^ (2 * d)) := by
        intro C_rem
        induction C_rem with
        | nil =>
          intro s_cur B _ _
          right
          refine ⟨[], ?_, ?_⟩
          · intro x; simp [evalClause, xorFuns]
          · simp [listFeatDim, branchSum]
        | cons L0 C_tl ih_C =>
          intro s_cur B hBdim hs_le
          let φB : AffMap s_cur n := hBdim ▸ B.param
          let L_sub : AffForm s_cur := L0.pullback φB
          have hL0_on_B : ∀ x : BitVecN n, B.ind x = true →
              ∃ u : BitVecN s_cur, L0.eval x = L_sub.eval u := by
            intro x hx
            obtain ⟨u0, hu0⟩ := subspace_mem_range B x hx
            refine ⟨hBdim ▸ u0, ?_⟩
            have heval : φB.eval (hBdim ▸ u0) = B.param.eval u0 := by
              cases B; dsimp only at hBdim ⊢; subst hBdim; rfl
            rw [AffForm.eval_pullback, heval, hu0]
          cases hft : findTrue s_cur L_sub.lin with
          | none =>
            have hall_f := findTrue_none hft
            cases hsh : L_sub.shift with
            | true =>
              left
              intro x hx
              obtain ⟨u, hu⟩ := hL0_on_B x hx
              have hval : L0.eval x = true := by
                rw [hu]; unfold AffForm.eval
                rw [hsh, dotBool_zero_of_all_false hall_f u]; rfl
              simp [evalClause, hval]
            | false =>
              have hval_f : ∀ x : BitVecN n, B.ind x = true → L0.eval x = false := by
                intro x hx
                obtain ⟨u, hu⟩ := hL0_on_B x hx
                rw [hu]; unfold AffForm.eval
                rw [hsh, dotBool_zero_of_all_false hall_f u]; rfl
              have hcl_eq : ∀ x : BitVecN n, (B.ind x && evalClause (L0 :: C_tl) x) =
                                             (B.ind x && evalClause C_tl x) := by
                intro x
                cases hbx : B.ind x with
                | false => rfl
                | true => simp [evalClause, hval_f x hbx]
              rcases ih_C s_cur B hBdim hs_le with htaut | ⟨subs, heq, hbd⟩
              · left
                intro x hx
                have := hcl_eq x; rw [hx, Bool.true_and, Bool.true_and] at this
                rw [this]; exact htaut x hx
              · right
                refine ⟨subs, ?_, ?_⟩
                · intro x; rw [hcl_eq x, heq x]
                · simp only [List.length_cons, Nat.pow_succ]
                  have hmul := Nat.mul_le_mul_left L hbd
                  have hstep := branchSum_le_succ L Q C_tl.length
                  calc L ^ C_tl.length * L * Q ^ s_cur * L ^ (2 * d) * listFeatDim d subs
                    _ = L * (L ^ C_tl.length * Q ^ s_cur * L ^ (2 * d) * listFeatDim d subs) := by ac_rfl
                    _ ≤ L * (branchSum L Q C_tl.length * L ^ s_cur * (2 * Q) ^ (2 * d)) := hmul
                    _ = (L * branchSum L Q C_tl.length) * (L ^ s_cur * (2 * Q) ^ (2 * d)) := by ac_rfl
                    _ ≤ branchSum L Q (C_tl.length + 1) * (L ^ s_cur * (2 * Q) ^ (2 * d)) :=
                          Nat.mul_le_mul_right _ hstep
                    _ = branchSum L Q (C_tl.length + 1) * L ^ s_cur * (2 * Q) ^ (2 * d) := by ac_rfl
          | some p =>
            cases s_cur with
            | zero => exact Fin.elim0 p
            | succ s' =>
              have hp : L_sub.lin p = true := findTrue_some hft
              let B_true  : AffineSubspace n := restrictSubspace B hBdim L0 p hp true
              let B_false : AffineSubspace n := restrictSubspace B hBdim L0 p hp false
              have hBt_dim : B_true.dim = s' := rfl
              have hBf_dim : B_false.dim = s' := rfl
              rcases ih_C s' B_false hBf_dim (by omega) with htaut_f | ⟨subs2, heq2, hbd2⟩
              · -- `C_tl` is a tautology on `B_false`, and `L0 = true` on `B_true`, so `L0 :: C_tl` is a tautology on `B`!
                left
                intro x hx
                cases hL : L0.eval x with
                | true => simp [evalClause, hL]
                | false =>
                  have hBf_x : B_false.ind x = true := by
                    change (B.ind x && (L0.eval x == false)) = true
                    rw [hx, hL]; rfl
                  have htl_t := htaut_f x hBf_x
                  change (L0.eval x || evalClause C_tl x) = true
                  rw [hL, htl_t]; rfl
              · -- Branch 1 (`B_true`, dim `s' < s`): apply OUTER strong induction `ih_s` on `rest`!
                obtain ⟨subs1, heq1, hbd1⟩ := ih_s s' (by omega) B_true hBt_dim rest hrest_len
                right
                refine ⟨subs1 ++ subs2, ?_, ?_⟩
                · intro x
                  rw [List.map_append, xorFuns_append, ← heq1 x, ← heq2 x]
                  change (B.ind x && (L0.eval x || evalClause C_tl x) && evalCNF rest x) =
                    xor ((B.ind x && (L0.eval x == true)) && evalCNF rest x)
                        (((B.ind x && (L0.eval x == false)) && evalClause C_tl x) && evalCNF rest x)
                  cases (B.ind x) <;> cases (L0.eval x) <;>
                    cases (evalClause C_tl x) <;> cases (evalCNF rest x) <;> rfl
                · rw [listFeatDim_append, Nat.mul_add]
                  simp only [List.length_cons, Nat.pow_succ]
                  have h1 : L ^ C_tl.length * L * (Q ^ s' * Q) * L ^ (2 * d) * listFeatDim d subs1 ≤
                            Q * L ^ C_tl.length * (L ^ s' * L) * (2 * Q) ^ (2 * d) := by
                    have hm := Nat.mul_le_mul_left (Q * L ^ C_tl.length * L) hbd1
                    calc L ^ C_tl.length * L * (Q ^ s' * Q) * L ^ (2 * d) * listFeatDim d subs1
                      _ = (Q * L ^ C_tl.length * L) * (Q ^ s' * L ^ (2 * d) * listFeatDim d subs1) := by ac_rfl
                      _ ≤ (Q * L ^ C_tl.length * L) * (L ^ s' * (2 * Q) ^ (2 * d)) := hm
                      _ = Q * L ^ C_tl.length * (L ^ s' * L) * (2 * Q) ^ (2 * d) := by ac_rfl
                  have h2 : L ^ C_tl.length * L * (Q ^ s' * Q) * L ^ (2 * d) * listFeatDim d subs2 ≤
                            Q * branchSum L Q C_tl.length * (L ^ s' * L) * (2 * Q) ^ (2 * d) := by
                    have hm := Nat.mul_le_mul_left (Q * L) hbd2
                    calc L ^ C_tl.length * L * (Q ^ s' * Q) * L ^ (2 * d) * listFeatDim d subs2
                      _ = (Q * L) * (L ^ C_tl.length * Q ^ s' * L ^ (2 * d) * listFeatDim d subs2) := by ac_rfl
                      _ ≤ (Q * L) * (branchSum L Q C_tl.length * L ^ s' * (2 * Q) ^ (2 * d)) := hm
                      _ = Q * branchSum L Q C_tl.length * (L ^ s' * L) * (2 * Q) ^ (2 * d) := by ac_rfl
                  have hsum := Nat.add_le_add h1 h2
                  have hrhs : Q * L ^ C_tl.length * (L ^ s' * L) * (2 * Q) ^ (2 * d) +
                              Q * branchSum L Q C_tl.length * (L ^ s' * L) * (2 * Q) ^ (2 * d) =
                              branchSum L Q (C_tl.length + 1) * (L ^ s' * L) * (2 * Q) ^ (2 * d) := by
                    have hdef : branchSum L Q (C_tl.length + 1) = Q * L ^ C_tl.length + Q * branchSum L Q C_tl.length := rfl
                    rw [hdef, Nat.add_mul, Nat.add_mul]
                  rw [hrhs] at hsum
                  exact hsum
      -- Now finish `cons C rest` using `hwalk C s A hdim (Nat.le_refl s)`!
      rcases hwalk C s A hdim (Nat.le_refl s) with htaut | ⟨subs, heq, hbd⟩
      · obtain ⟨subs_r, heq_r, hbd_r⟩ := ih_Φ hrest_len
        refine ⟨subs_r, ?_, hbd_r⟩
        intro x
        rw [← heq_r x]
        cases hax : A.ind x with
        | false => rfl
        | true => simp [evalCNF, htaut x hax]
      · refine ⟨subs, ?_, ?_⟩
        · intro x
          rw [← heq x]
          simp only [evalCNF, List.all_cons]
          exact (Bool.and_assoc _ _ _).symm
        · -- Cancel `L ^ k > 0` using `branchSum_mono` and `hbranch`!
          have hpow_pos : L ^ k > 0 := Nat.pow_pos hLpos
          apply Nat.le_of_mul_le_mul_left _ hpow_pos
          have hsplit : L ^ k = L ^ C.length * L ^ (k - C.length) := by
            rw [← Nat.pow_add, Nat.add_sub_of_le hC_len]
          have hmono := branchSum_mono L Q hC_len
          have hle_k : branchSum L Q C.length * L ^ (k - C.length) ≤ L ^ k :=
            Nat.le_trans hmono hbranch
          have hmul := Nat.mul_le_mul_left (L ^ (k - C.length)) hbd
          calc L ^ k * (Q ^ s * L ^ (2 * d) * listFeatDim d subs)
            _ = L ^ (k - C.length) * (L ^ C.length * Q ^ s * L ^ (2 * d) * listFeatDim d subs) := by
                  rw [hsplit]; ac_rfl
            _ ≤ L ^ (k - C.length) * (branchSum L Q C.length * L ^ s * (2 * Q) ^ (2 * d)) := hmul
            _ = (branchSum L Q C.length * L ^ (k - C.length)) * (L ^ s * (2 * Q) ^ (2 * d)) := by ac_rfl
            _ ≤ L ^ k * (L ^ s * (2 * Q) ^ (2 * d)) := Nat.mul_le_mul_right _ hle_k

/-- Full ambient space `F_2^n` as an `AffineSubspace n` of dimension `n`. -/
def fullSubspace (n : Nat) : AffineSubspace n where
  ind := fun _ => true
  dim := n
  param := { shift := fun _ => false, lin := fun i j => decide (j.val = i.val) }
  sum_eq := by
    intro h
    have htr : (fun x => true && h x) = h := by funext x; rfl
    have hid : ∀ u : BitVecN n,
        ({ shift := fun _ => false, lin := fun i j => decide (j.val = i.val) } : AffMap n n).eval u = u := by
      intro u; funext i
      unfold AffMap.eval
      rw [Bool.false_xor, dotBool_unit_vec n i u]
    rw [htr]
    congr 1; funext u; rw [hid u]

/-- Pulling back any monomial `evalMon n m` along `φ : AffMap s n` has degree <= `wt n m`! -/
theorem evalMon_pullback_deg (n s : Nat) (m : BitVecN n) (φ : AffMap s n) :
    hasDegLe s (wt n m) (fun u => evalMon n m (φ.eval u)) := by
  induction n with
  | zero =>
    have hc : (fun u => evalMon 0 m (φ.eval u)) = (fun _ => true) := by funext u; rfl
    rw [hc]; exact hasDegLe_const s (wt 0 m) true
  | succ k ih =>
    let φ_tl : AffMap s k := { shift := tailB φ.shift, lin := fun j => φ.lin j.succ }
    have htl_eval : ∀ u, tailB (φ.eval u) = φ_tl.eval u := fun _ => rfl
    have hih := ih (tailB m) φ_tl
    cases hm0 : m ⟨0, Nat.zero_lt_succ k⟩ with
    | false =>
      have hwt : wt (k + 1) m = wt k (tailB m) := by
        have hstep : wt (k + 1) m = (if m ⟨0, Nat.zero_lt_succ k⟩ = true then 1 else 0) + wt k (tailB m) := rfl
        rw [hstep, hm0]; simp
      have hfn : (fun u => evalMon (k + 1) m (φ.eval u)) = (fun u => evalMon k (tailB m) (φ_tl.eval u)) := by
        funext u
        have hstep : evalMon (k + 1) m (φ.eval u) =
            ((if m ⟨0, Nat.zero_lt_succ k⟩ = true then φ.eval u ⟨0, Nat.zero_lt_succ k⟩ else true) &&
             evalMon k (tailB m) (tailB (φ.eval u))) := rfl
        rw [hstep, hm0, htl_eval u]; rfl
      rw [hwt, hfn]; exact hih
    | true =>
      have hwt : wt (k + 1) m = wt k (tailB m) + 1 := by
        have hstep : wt (k + 1) m = (if m ⟨0, Nat.zero_lt_succ k⟩ = true then 1 else 0) + wt k (tailB m) := rfl
        rw [hstep, hm0]; simp only [↓reduceIte]; omega
      have hfn : (fun u => evalMon (k + 1) m (φ.eval u)) =
                 (fun u => evalMon k (tailB m) (φ_tl.eval u) && xor (φ.shift ⟨0, Nat.zero_lt_succ k⟩)
                           (dotBool s (φ.lin ⟨0, Nat.zero_lt_succ k⟩) u)) := by
        funext u
        have hstep : evalMon (k + 1) m (φ.eval u) =
            ((if m ⟨0, Nat.zero_lt_succ k⟩ = true then φ.eval u ⟨0, Nat.zero_lt_succ k⟩ else true) &&
             evalMon k (tailB m) (tailB (φ.eval u))) := rfl
        rw [hstep, hm0, htl_eval u]
        exact Bool.and_comm _ _
      rw [hwt, hfn]
      exact hasDegLe_mul_affine s (wt k (tailB m)) (φ.shift ⟨0, Nat.zero_lt_succ k⟩)
              (φ.lin ⟨0, Nat.zero_lt_succ k⟩) _ hih

/-- `vecsOfWt n d` has no duplicates and every element has exact weight `d`! -/
theorem vecsOfWt_wt (n d : Nat) : ∀ m ∈ vecsOfWt n d, wt n m = d := by
  induction n generalizing d with
  | zero =>
    cases d with
    | zero => intro m hm; simp [vecsOfWt] at hm; subst hm; rfl
    | succ r => intro m hm; simp [vecsOfWt] at hm
  | succ k ih =>
    cases d with
    | zero =>
      intro m hm
      simp only [vecsOfWt, List.mem_map] at hm
      obtain ⟨m', hmem, rfl⟩ := hm
      have h := ih 0 m' hmem
      unfold wt; rw [consB_zero]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact h
    | succ r =>
      intro m hm
      simp only [vecsOfWt, List.mem_append, List.mem_map] at hm
      rcases hm with ⟨m', hmem, rfl⟩ | ⟨m', hmem, rfl⟩
      · have h := ih r m' hmem
        unfold wt; rw [consB_zero]; simp only [↓reduceIte]; change 1 + wt k m' = r + 1; omega
      · have h := ih (r + 1) m' hmem
        unfold wt; rw [consB_zero]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact h

theorem vecsOfWt_nodup (n d : Nat) : (vecsOfWt n d).Nodup := by
  induction n generalizing d with
  | zero => cases d <;> simp [vecsOfWt]
  | succ k ih =>
    cases d with
    | zero => exact nodup_map_of (fun _ _ h => (consB_inj h).2) (ih 0)
    | succ r =>
      simp only [vecsOfWt]
      apply nodup_append_of
      · exact nodup_map_of (fun _ _ h => (consB_inj h).2) (ih r)
      · exact nodup_map_of (fun _ _ h => (consB_inj h).2) (ih (r + 1))
      · intro x hx y hy hxy
        rw [List.mem_map] at hx hy
        obtain ⟨_, _, rfl⟩ := hx; obtain ⟨_, _, rfl⟩ := hy
        have hb := (consB_inj hxy).1
        cases hb

/-- Extracting coefficient `c idx` from `linCombList L c (evalMon n)` via `M_{EXACT_d}`! -/
theorem linCombList_exactWt_extract (n d : Nat) (L : List (BitVecN n))
    (hwt : ∀ m ∈ L, wt n m = d) (hnd : L.Nodup)
    (c : BitVecN L.length) (idx : Fin L.length) :
    sumF2 n (fun x => exactWt n d x && linCombList L c (evalMon n) x && evalMon n (L.get idx) x) = c idx := by
  have hnotmem : ∀ (xs : List (BitVecN n)), (∀ m ∈ xs, wt n m = d) →
      ∀ (target : BitVecN n), wt n target = d → target ∉ xs →
      ∀ (cs : BitVecN xs.length),
      sumF2 n (fun x => exactWt n d x && linCombList xs cs (evalMon n) x && evalMon n target x) = false := by
    intro xs hxs target ht hnm cs
    induction xs with
    | nil =>
      have hf : (fun x => exactWt n d x && linCombList [] cs (evalMon n) x && evalMon n target x) =
                (fun _ => false) := by funext x; simp [linCombList]
      rw [hf, sumF2_false]
    | cons a as ih =>
      have hne : a ≠ target := fun h => hnm (h ▸ List.Mem.head _)
      have hnm_tl : target ∉ as := fun h => hnm (List.Mem.tail _ h)
      have hsplit : (fun x => exactWt n d x && linCombList (a :: as) cs (evalMon n) x && evalMon n target x) =
          (fun x => xor (cs ⟨0, Nat.zero_lt_succ _⟩ &&
                         (exactWt n d x && evalMon n a x && evalMon n target x))
                        (exactWt n d x && linCombList as (tailB cs) (evalMon n) x && evalMon n target x)) := by
        funext x; simp only [linCombList]
        cases (exactWt n d x) <;> cases (cs ⟨0, Nat.zero_lt_succ _⟩) <;>
          cases (evalMon n a x) <;> cases (linCombList as (tailB cs) (evalMon n) x) <;>
          cases (evalMon n target x) <;> rfl
      rw [hsplit, sumF2_xor, sumF2_const_and,
          exactWt_hankel_identity n d a target (hxs a (List.Mem.head _)) ht]
      have hbeq_f : beqBitVecN n a target = false := by
        cases hb : beqBitVecN n a target with
        | false => rfl
        | true => exact absurd ((beqBitVecN_eq_true_iff n a target).mp hb) hne
      rw [hbeq_f, Bool.and_false, Bool.false_xor]
      exact ih (fun m hm => hxs m (List.Mem.tail _ hm)) hnm_tl (tailB cs)
  induction L with
  | nil => exact Fin.elim0 idx
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    have ha_wt : wt n a = d := hwt a (List.Mem.head _)
    have has_wt : ∀ m ∈ as, wt n m = d := fun m hm => hwt m (List.Mem.tail _ hm)
    have hsplit : (fun x => exactWt n d x && linCombList (a :: as) c (evalMon n) x && evalMon n ((a :: as).get idx) x) =
        (fun x => xor (c ⟨0, Nat.zero_lt_succ _⟩ &&
                       (exactWt n d x && evalMon n a x && evalMon n ((a :: as).get idx) x))
                      (exactWt n d x && linCombList as (tailB c) (evalMon n) x && evalMon n ((a :: as).get idx) x)) := by
      funext x; simp only [linCombList]
      cases (exactWt n d x) <;> cases (c ⟨0, Nat.zero_lt_succ _⟩) <;>
        cases (evalMon n a x) <;> cases (linCombList as (tailB c) (evalMon n) x) <;>
        cases (evalMon n ((a :: as).get idx) x) <;> rfl
    rw [hsplit, sumF2_xor, sumF2_const_and,
        exactWt_hankel_identity n d a ((a :: as).get idx) ha_wt (hwt _ (List.get_mem _ idx idx.isLt))]
    refine Fin.cases ?_ ?_ idx
    · have hget : (a :: as).get (0 : Fin (as.length + 1)) = a := rfl
      rw [hget]
      have hself : beqBitVecN n a a = true := (beqBitVecN_eq_true_iff n a a).mpr rfl
      rw [hself, Bool.and_true, hnotmem as has_wt a ha_wt hnd.1 (tailB c), Bool.xor_false]
      rfl
    · intro j
      have hget : (a :: as).get j.succ = as.get j := rfl
      rw [hget]
      have hne : a ≠ as.get j := fun h => hnd.1 (h ▸ List.get_mem as j j.isLt)
      have hbeq_f : beqBitVecN n a (as.get j) = false := by
        cases hb : beqBitVecN n a (as.get j) with
        | false => rfl
        | true => exact absurd ((beqBitVecN_eq_true_iff n a (as.get j)).mp hb) hne
      rw [hbeq_f, Bool.and_false, Bool.false_xor]
      exact ih has_wt hnd.2 (tailB c) j

/-- Pulling back `linCombList (vecsOfWt n d) c (evalMon n)` along any `φ : AffMap s n` has degree <= d! -/
theorem linCombList_evalMon_pullback_deg (n d s : Nat) (L : List (BitVecN n))
    (hwt : ∀ m ∈ L, wt n m = d) (c : BitVecN L.length) (φ : AffMap s n) :
    hasDegLe s d (fun u => linCombList L c (evalMon n) (φ.eval u)) := by
  induction L with
  | nil => exact hasDegLe_const s d false
  | cons hd tl ih =>
    simp only [linCombList]
    have hhd : hasDegLe s d (fun u => c ⟨0, Nat.zero_lt_succ _⟩ && evalMon n hd (φ.eval u)) := by
      have h1 := evalMon_pullback_deg n s hd φ
      rw [hwt hd (List.Mem.head _)] at h1
      exact hasDegLe_const_and _ h1
    exact hasDegLe_xor hhd (ih (fun m hm => hwt m (List.Mem.tail _ hm)) (tailB c))

/-! ## 5. MAIN THEOREMS: Depth-4 `MOD_2 o AND o OR_k o MOD_2` Lower Bound & `k = 2` Exponential Corollary -/

/-- Helper: decompose a LIST of `S` affine k-CNFs into a single list of affine subspaces `subs`
    summing mod 2 to the XOR of all `S` affine k-CNFs, with total feature count bounded by `S` times
    the single-CNF bound! -/
theorem affine_kcnf_list_decomp (n k d L Q : Nat)
    (hQL : Q ≤ L) (hL2Q : L ≤ 2 * Q) (hQpos : Q > 0)
    (hbranch : branchSum L Q k ≤ L ^ k)
    (cnfs : List (List (List (AffForm n))))
    (hlen : ∀ Φ ∈ cnfs, ∀ C ∈ Φ, C.length ≤ k) :
    ∃ subs : List (AffineSubspace n),
      (∀ x : BitVecN n, xorFuns (cnfs.map evalCNF) x = xorFuns (subs.map AffineSubspace.ind) x) ∧
      Q ^ n * L ^ (2 * d) * listFeatDim d subs ≤ L ^ n * (2 * Q) ^ (2 * d) * cnfs.length := by
  induction cnfs with
  | nil =>
    refine ⟨[], ?_, ?_⟩
    · intro x; rfl
    · simp [listFeatDim]
  | cons Φ rest ih =>
    obtain ⟨subs1, heq1, hbd1⟩ :=
      affine_kcnf_decomp_aux n k d L Q hQL hL2Q hQpos hbranch n (fullSubspace n) rfl Φ
        (hlen Φ (List.Mem.head _))
    obtain ⟨subs2, heq2, hbd2⟩ := ih (fun Ψ hΨ => hlen Ψ (List.Mem.tail _ hΨ))
    refine ⟨subs1 ++ subs2, ?_, ?_⟩
    · intro x
      rw [List.map_append, xorFuns_append, ← heq1 x, ← heq2 x]
      simp only [List.map_cons, xorFuns, List.foldr, fullSubspace, Bool.true_and]
    · rw [listFeatDim_append, Nat.mul_add]
      simp only [List.length_cons, Nat.mul_succ]
      have hsum := Nat.add_le_add hbd1 hbd2
      omega

/-- MAIN GENERAL THEOREM (ALL k, n, d, L, Q : Nat — ZERO MATHLIB, ZERO SORRY):
    For EVERY depth-4 `MOD_2 o AND o OR_k o MOD_2` circuit (a list `cnfs` of affine k-CNFs)
    computing the explicit symmetric function `EXACT_d` on `F_2^n`:
      Q^n * L^(2*d) * choose n d <= L^n * (2*Q)^(2*d) * cnfs.length. -/
theorem depth4_affine_kcnf_lower_bound (n k d L Q : Nat)
    (hQL : Q ≤ L) (hL2Q : L ≤ 2 * Q) (hQpos : Q > 0)
    (hbranch : branchSum L Q k ≤ L ^ k)
    (cnfs : List (List (List (AffForm n))))
    (hlen : ∀ Φ ∈ cnfs, ∀ C ∈ Φ, C.length ≤ k)
    (hcomp : ∀ x : BitVecN n, exactWt n d x = xorFuns (cnfs.map evalCNF) x) :
    Q ^ n * L ^ (2 * d) * choose n d ≤ L ^ n * (2 * Q) ^ (2 * d) * cnfs.length := by
  obtain ⟨subs, hsubs_eq, hsubs_bd⟩ := affine_kcnf_list_decomp n k d L Q hQL hL2Q hQpos hbranch cnfs hlen
  -- Step 1: Prove `choose n d <= listFeatDim d subs` via injective feature map on `vecsOfWt n d`!
  have hchoose_le : choose n d ≤ listFeatDim d subs := by
    let M := vecsOfWt n d
    have hM_len : M.length = choose n d := vecsOfWt_length n d
    rw [← hM_len]
    let Φ_map : BitVecN M.length → BitVecN (listFeatDim d subs) :=
      fun c => listSubFeatures d subs (linCombList M c (evalMon n))
    apply bitVecN_inj_le Φ_map
    intro c1 c2 hsame
    let c : BitVecN M.length := fun i => xor (c1 i) (c2 i)
    have hp_xor : linCombList M c (evalMon n) =
        fun x => xor (linCombList M c1 (evalMon n) x) (linCombList M c2 (evalMon n) x) := by
      funext x; exact linCombList_xor M c1 c2 (evalMon n) x
    have hzero : listSubFeatures d subs (linCombList M c (evalMon n)) = fun _ => false := by
      rw [hp_xor, listSubFeatures_xor]
      funext idx
      have hidx := congrFun hsame idx
      change xor (Φ_map c1 idx) (Φ_map c2 idx) = false
      rw [hidx, Bool.xor_self]
    funext idx
    have hci : c idx = false := by
      rw [← linCombList_exactWt_extract n d M (vecsOfWt_wt n d) (vecsOfWt_nodup n d) c idx]
      have hfn : (fun x => exactWt n d x && linCombList M c (evalMon n) x && evalMon n (M.get idx) x) =
                 (fun x => xorFuns (subs.map AffineSubspace.ind) x &&
                           linCombList M c (evalMon n) x && evalMon n (M.get idx) x) := by
        funext x; rw [hcomp x, hsubs_eq x]
      rw [hfn]
      apply listSubFeatures_vanish d subs _ _ _ _ hzero
      · intro A _
        exact linCombList_evalMon_pullback_deg n d A.dim M (vecsOfWt_wt n d) c A.param
      · intro A _
        have h1 := evalMon_pullback_deg n A.dim (M.get idx) A.param
        rw [vecsOfWt_wt n d (M.get idx) (List.get_mem M idx idx.isLt)] at h1
        exact h1
    change xor (c1 idx) (c2 idx) = false at hci
    cases h1 : c1 idx <;> cases h2 : c2 idx <;> rw [h1, h2] at hci <;> first | rfl | cases hci
  -- Step 2: Combine `hchoose_le` with `hsubs_bd`!
  exact Nat.le_trans (Nat.mul_le_mul_left (Q ^ n * L ^ (2 * d)) hchoose_le) hsubs_bd

/-! ## 6. Concrete Exponential Corollary for Depth-4 `MOD_2 o AND o OR_2 o MOD_2`:
       `3125^m <= (5*m + 1) * 2808^m * cnfs.length`  (i.e. `S >= (3125/2808)^m / (5m + 1) ~ 2^{0.03089 n} / n`)! -/

theorem choose_eq_zero_of_gt {n k : Nat} (h : k > n) : choose n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ r => rfl
  | succ m ih =>
    cases k with
    | zero => omega
    | succ r =>
      unfold choose
      rw [ih (by omega), ih (by omega)]

theorem choose_self_eq_one (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold choose
    rw [ih, choose_eq_zero_of_gt (Nat.lt_succ_self m)]

/-- Binomial expansion `(a + b)^n = sum_{j=0}^n choose(n, j) * a^j * b^(n - j)`. -/
def binomSum (n a b : Nat) : Nat → Nat
  | 0 => choose n 0 * a ^ 0 * b ^ n
  | r + 1 => binomSum n a b r + choose n (r + 1) * a ^ (r + 1) * b ^ (n - (r + 1))

theorem binomSum_eq_pow (n a b : Nat) : binomSum n a b n = (a + b) ^ n := by
  -- Prove generalized sum for `k <= n`: standard Pascal identity!
  have haux : ∀ (m : Nat), binomSum m a b m = (a + b) ^ m := by
    intro m
    induction m with
    | zero => simp [binomSum, choose]
    | succ r ih =>
      -- Show `binomSum (r+1) a b (r+1) = (a + b) * binomSum r a b r`!
      have hsplit : ∀ j ≤ r,
          binomSum (r + 1) a b j + choose r j * a ^ (j + 1) * b ^ (r - j) =
          (a + b) * binomSum r a b j := by
        intro j hj
        induction j with
        | zero =>
          simp only [binomSum, choose, Nat.pow_zero, Nat.mul_one, Nat.one_mul, Nat.sub_zero, Nat.zero_add, Nat.pow_one]
          rw [Nat.pow_succ b r, Nat.add_mul]
          have h1 : b ^ r * b + a * b ^ r = a * b ^ r + b * b ^ r := by
            rw [Nat.mul_comm (b ^ r) b, Nat.add_comm]
          exact h1
        | succ u ihu =>
          have hu : u ≤ r := by omega
          have hprev := ihu hu
          unfold binomSum
          have hpas : choose (r + 1) (u + 1) = choose r u + choose r (u + 1) := rfl
          have hsub : r + 1 - (u + 1) = r - u := by omega
          have hsub2 : r - u = (r - (u + 1)) + 1 := by omega
          rw [hpas, hsub, Nat.add_mul, Nat.add_mul, Nat.mul_add]
          rw [← hprev]
          have ht2 : choose r (u + 1) * a ^ (u + 1) * b ^ (r - u) +
                     choose r (u + 1) * a ^ (u + 1 + 1) * b ^ (r - (u + 1)) =
                     (a + b) * (choose r (u + 1) * a ^ (u + 1) * b ^ (r - (u + 1))) := by
            rw [Nat.add_mul, hsub2, Nat.pow_succ b (r - (u + 1)), Nat.pow_succ a (u + 1)]
            have p1 : choose r (u + 1) * a ^ (u + 1) * (b ^ (r - (u + 1)) * b) =
                      b * (choose r (u + 1) * a ^ (u + 1) * b ^ (r - (u + 1))) := by ac_rfl
            have p2 : choose r (u + 1) * (a ^ (u + 1) * a) * b ^ (r - (u + 1)) =
                      a * (choose r (u + 1) * a ^ (u + 1) * b ^ (r - (u + 1))) := by ac_rfl
            rw [p1, p2, Nat.add_comm]
          omega
      have htop := hsplit r (Nat.le_refl r)
      have hlast : binomSum (r + 1) a b (r + 1) =
                   binomSum (r + 1) a b r + choose r r * a ^ (r + 1) * b ^ (r - r) := by
        have hstep : binomSum (r + 1) a b (r + 1) =
            binomSum (r + 1) a b r + choose (r + 1) (r + 1) * a ^ (r + 1) * b ^ (r + 1 - (r + 1)) := rfl
        have hc : choose (r + 1) (r + 1) = choose r r := by
          rw [choose_self_eq_one (r + 1), choose_self_eq_one r]
        have hs1 : r + 1 - (r + 1) = 0 := by omega
        have hs2 : r - r = 0 := by omega
        rw [hstep, hc, hs1, hs2]
      rw [hlast, htop, ih, Nat.pow_succ, Nat.mul_comm]
  exact haux n

/-- Unimodality of `T(j) = choose(5m, j) * 2^j * 3^(5m - j)`: EVERY term `j <= 5m` is `<= T(2m)`! -/
theorem binom_5m_term_le_peak (m j : Nat) (hj : j ≤ 5 * m) :
    choose (5 * m) j * 2 ^ j * 3 ^ (5 * m - j) ≤ choose (5 * m) (2 * m) * 2 ^ (2 * m) * 3 ^ (3 * m) := by
  -- Adjacent ratio lemma:
  -- For u < 2m:  T(u) <= T(u + 1)  (since 3*(u+1)*T(u+1) = 2*(5m-u)*T(u) and 3*(u+1) <= 2*(5m-u)!)
  -- For u >= 2m: T(u+1) <= T(u)    (since 2*(5m-u) <= 3*(u+1)!)
  have hstep : ∀ u < 5 * m,
      (u + 1) * (choose (5 * m) (u + 1) * 2 ^ (u + 1) * 3 ^ (5 * m - (u + 1))) * 3 =
      (5 * m - u) * (choose (5 * m) u * 2 ^ u * 3 ^ (5 * m - u)) * 2 := by
    intro u hu
    -- Use `choose_succ_mul` / `choose_symm_mul` from `HankelExponentialLowerBound`:
    -- `(u + 1) * choose (5m) (u + 1) = (5m - u) * choose (5m) u`!
    have hbin : ∀ N r, r < N → (r + 1) * choose N (r + 1) = (N - r) * choose N r := by
      intro N r hr
      cases N with
      | zero => omega
      | succ N' =>
        have h1 := choose_succ_mul N' r
        have h2 := choose_symm_mul N' r (by omega)
        have hsub : N' - r + 1 = N' + 1 - r := by omega
        rw [hsub] at h2
        -- Multiply h1 by (N'+1 - r) vs compare directly!
        -- Wait: h1 says `(r+1) * choose (N'+1) (r+1) = (N'+1) * choose N' r`!
        -- And h2 says `(N'+1 - r) * choose (N'+1) r = (N'+1) * choose N' r`!
        rw [h1, ← h2]
    have hb := hbin (5 * m) u hu
    have hsub : 5 * m - u = (5 * m - (u + 1)) + 1 := by omega
    have h3pow : 3 ^ (5 * m - u) = 3 ^ (5 * m - (u + 1)) * 3 := by rw [hsub, Nat.pow_succ]
    rw [h3pow, Nat.pow_succ 2 u]
    calc (u + 1) * (choose (5 * m) (u + 1) * (2 ^ u * 2) * 3 ^ (5 * m - (u + 1))) * 3
      _ = ((u + 1) * choose (5 * m) (u + 1)) * (2 ^ u * 3 ^ (5 * m - (u + 1)) * 3 * 2) := by ac_rfl
      _ = ((5 * m - u) * choose (5 * m) u) * (2 ^ u * 3 ^ (5 * m - (u + 1)) * 3 * 2) := by rw [hb]
      _ = (5 * m - u) * (choose (5 * m) u * 2 ^ u * (3 ^ (5 * m - (u + 1)) * 3)) * 2 := by ac_rfl
  have hinc : ∀ u, u ≤ 2 * m →
      choose (5 * m) u * 2 ^ u * 3 ^ (5 * m - u) ≤
      choose (5 * m) (2 * m) * 2 ^ (2 * m) * 3 ^ (3 * m) := by
    intro u hu
    -- Induction on `2*m - u`!
    generalize hd : 2 * m - u = diff
    induction diff generalizing u with
    | zero =>
      have heq : u = 2 * m := by omega
      subst heq
      have hs : 5 * m - 2 * m = 3 * m := by omega
      rw [hs]; exact Nat.le_refl _
    | succ r ih =>
      have hu_lt : u < 2 * m := by omega
      have hnext := ih (u + 1) (by omega) (by omega)
      have hst := hstep u (by omega)
      have hcmp : 3 * (u + 1) ≤ 2 * (5 * m - u) := by omega
      have hle_u : choose (5 * m) u * 2 ^ u * 3 ^ (5 * m - u) ≤
                   choose (5 * m) (u + 1) * 2 ^ (u + 1) * 3 ^ (5 * m - (u + 1)) := by
        have hpos : 3 * (u + 1) > 0 := by omega
        apply Nat.le_of_mul_le_mul_left _ hpos
        have h1 : 3 * (u + 1) * (choose (5 * m) u * 2 ^ u * 3 ^ (5 * m - u)) ≤
                  2 * (5 * m - u) * (choose (5 * m) u * 2 ^ u * 3 ^ (5 * m - u)) :=
          Nat.mul_le_mul_right _ hcmp
        have h2 : 2 * (5 * m - u) * (choose (5 * m) u * 2 ^ u * 3 ^ (5 * m - u)) =
                  3 * (u + 1) * (choose (5 * m) (u + 1) * 2 ^ (u + 1) * 3 ^ (5 * m - (u + 1))) := by
          calc 2 * (5 * m - u) * (choose (5 * m) u * 2 ^ u * 3 ^ (5 * m - u))
            _ = (5 * m - u) * (choose (5 * m) u * 2 ^ u * 3 ^ (5 * m - u)) * 2 := by ac_rfl
            _ = (u + 1) * (choose (5 * m) (u + 1) * 2 ^ (u + 1) * 3 ^ (5 * m - (u + 1))) * 3 := hst.symm
            _ = 3 * (u + 1) * (choose (5 * m) (u + 1) * 2 ^ (u + 1) * 3 ^ (5 * m - (u + 1))) := by ac_rfl
        rw [h2] at h1
        exact h1
      exact Nat.le_trans hle_u hnext
  have hdec : ∀ u, 2 * m ≤ u → u ≤ 5 * m →
      choose (5 * m) u * 2 ^ u * 3 ^ (5 * m - u) ≤
      choose (5 * m) (2 * m) * 2 ^ (2 * m) * 3 ^ (3 * m) := by
    intro u hlo hhi
    generalize hd : u - 2 * m = diff
    induction diff generalizing u with
    | zero =>
      have heq : u = 2 * m := by omega
      subst heq
      have hs : 5 * m - 2 * m = 3 * m := by omega
      rw [hs]; exact Nat.le_refl _
    | succ r ih =>
      have hprev := ih (u - 1) (by omega) (by omega) (by omega)
      have hu1 : u = (u - 1) + 1 := by omega
      have hst := hstep (u - 1) (by omega)
      rw [← hu1] at hst
      have hcmp : 2 * (5 * m - (u - 1)) ≤ 3 * u := by omega
      have hle_u : choose (5 * m) u * 2 ^ u * 3 ^ (5 * m - u) ≤
                   choose (5 * m) (u - 1) * 2 ^ (u - 1) * 3 ^ (5 * m - (u - 1)) := by
        have hpos : 3 * u > 0 := by omega
        apply Nat.le_of_mul_le_mul_left _ hpos
        have h1 : 3 * u * (choose (5 * m) u * 2 ^ u * 3 ^ (5 * m - u)) =
                  2 * (5 * m - (u - 1)) * (choose (5 * m) (u - 1) * 2 ^ (u - 1) * 3 ^ (5 * m - (u - 1))) := by
          calc 3 * u * (choose (5 * m) u * 2 ^ u * 3 ^ (5 * m - u))
            _ = u * (choose (5 * m) u * 2 ^ u * 3 ^ (5 * m - u)) * 3 := by ac_rfl
            _ = (5 * m - (u - 1)) * (choose (5 * m) (u - 1) * 2 ^ (u - 1) * 3 ^ (5 * m - (u - 1))) * 2 := hst
            _ = 2 * (5 * m - (u - 1)) * (choose (5 * m) (u - 1) * 2 ^ (u - 1) * 3 ^ (5 * m - (u - 1))) := by ac_rfl
        rw [h1]
        exact Nat.mul_le_mul_right _ hcmp
      exact Nat.le_trans hle_u hprev
  by_cases hle : j ≤ 2 * m
  · exact hinc j hle
  · exact hdec j (by omega) hj

theorem binom_5m_2m_lower (m : Nat) :
    3125 ^ m ≤ (5 * m + 1) * 108 ^ m * choose (5 * m) (2 * m) := by
  have hsum_le : ∀ r ≤ 5 * m,
      binomSum (5 * m) 2 3 r ≤ (r + 1) * (choose (5 * m) (2 * m) * 2 ^ (2 * m) * 3 ^ (3 * m)) := by
    intro r hr
    induction r with
    | zero =>
      simp only [binomSum, Nat.zero_add, Nat.one_mul]
      exact binom_5m_term_le_peak m 0 (by omega)
    | succ u ih =>
      unfold binomSum
      have h1 := ih (by omega)
      have h2 := binom_5m_term_le_peak m (u + 1) hr
      have hadd := Nat.add_le_add h1 h2
      have hrhs : (u + 1) * (choose (5 * m) (2 * m) * 2 ^ (2 * m) * 3 ^ (3 * m)) +
                  choose (5 * m) (2 * m) * 2 ^ (2 * m) * 3 ^ (3 * m) =
                  (u + 1 + 1) * (choose (5 * m) (2 * m) * 2 ^ (2 * m) * 3 ^ (3 * m)) := by
        rw [Nat.add_mul (u + 1) 1, Nat.one_mul]
      rw [hrhs] at hadd
      exact hadd
  have hfull := hsum_le (5 * m) (Nat.le_refl _)
  rw [binomSum_eq_pow] at hfull
  have h3125 : (2 + 3) ^ (5 * m) = 3125 ^ m := by
    change 5 ^ (5 * m) = (5 ^ 5) ^ m
    rw [Nat.pow_mul]
  have h108 : 2 ^ (2 * m) * 3 ^ (3 * m) = 108 ^ m := by
    rw [Nat.pow_mul 2 2 m, Nat.pow_mul 3 3 m, ← Nat.mul_pow]
  rw [h3125] at hfull
  calc 3125 ^ m
    _ ≤ (5 * m + 1) * (choose (5 * m) (2 * m) * 2 ^ (2 * m) * 3 ^ (3 * m)) := hfull
    _ = (5 * m + 1) * (2 ^ (2 * m) * 3 ^ (3 * m)) * choose (5 * m) (2 * m) := by ac_rfl
    _ = (5 * m + 1) * 108 ^ m * choose (5 * m) (2 * m) := by rw [h108]

/-- FLAGSHIP EXPONENTIAL COROLLARY (ALL m : Nat — ZERO MATHLIB, ZERO SORRY):
    For EVERY m : Nat and EVERY depth-4 `MOD_2 o AND o OR_2 o MOD_2` circuit (list `cnfs`
    of arbitrary affine 2-CNFs on `5*m` variables) computing `EXACT_{2m}`:
      3125^m <= (5*m + 1) * 2808^m * cnfs.length
    (i.e. `cnfs.length >= (3125/2808)^m / (5m + 1) ~ 2^{0.03089 n} / (n + 1)`!). -/
theorem depth4_affine_2cnf_exponential_lower_bound (m : Nat)
    (cnfs : List (List (List (AffForm (5 * m)))))
    (hlen : ∀ Φ ∈ cnfs, ∀ C ∈ Φ, C.length ≤ 2)
    (hcomp : ∀ x : BitVecN (5 * m), exactWt (5 * m) (2 * m) x = xorFuns (cnfs.map evalCNF) x) :
    3125 ^ m ≤ (5 * m + 1) * 2808 ^ m * cnfs.length := by
  have hbr : branchSum 13 8 2 ≤ 13 ^ 2 := by decide
  have hlb := depth4_affine_kcnf_lower_bound (5 * m) 2 (2 * m) 13 8
                (by decide) (by decide) (by decide) hbr cnfs hlen hcomp
  -- Simplify powers in `hlb`:
  -- LHS: 8^(5m) * 13^(4m) * choose (5m) (2m)
  -- RHS: 13^(5m) * 16^(4m) * cnfs.length
  -- Cancel common factor `8^(4m) * 13^(4m)`? Wait: `16^(4m) = 2^(4m) * 8^(4m)`!
  -- Actually `8^(5m) = 8^(4m) * 8^m` and `16^(4m) = 8^(4m) * 16^m`!
  -- So canceling `8^(4m) * 13^(4m)` leaves:
  --   `8^m * choose (5m) (2m) <= 13^m * 16^m * cnfs.length = 8^m * 26^m * cnfs.length`!
  -- Cancel `8^m` too: `choose (5m) (2m) <= 26^m * cnfs.length`!!
  have hcancel : choose (5 * m) (2 * m) ≤ 26 ^ m * cnfs.length := by
    have hfac_pos : 8 ^ (5 * m) * 13 ^ (2 * (2 * m)) > 0 :=
      Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    apply Nat.le_of_mul_le_mul_left _ hfac_pos
    have hpow_rhs : 13 ^ (5 * m) * (2 * 8) ^ (2 * (2 * m)) =
                    (8 ^ (5 * m) * 13 ^ (2 * (2 * m))) * 26 ^ m := by
      have h13 : 13 ^ (5 * m) = 13 ^ (2 * (2 * m)) * 13 ^ m := by
        rw [← Nat.pow_add]; congr 1; omega
      have h16 : (2 * 8) ^ (2 * (2 * m)) = 8 ^ (5 * m) * 2 ^ m := by
        have h28 : (2 * 8) ^ (2 * (2 * m)) = 2 ^ (4 * m) * 8 ^ (4 * m) := by
          rw [show 2 * (2 * m) = 4 * m by omega, Nat.mul_pow]
        have h24 : 2 ^ (4 * m) = 8 ^ m * 2 ^ m := by
          have : 4 * m = 3 * m + m := by omega
          rw [this, Nat.pow_add, Nat.pow_mul]
        have h85 : 8 ^ (5 * m) = 8 ^ m * 8 ^ (4 * m) := by
          rw [← Nat.pow_add]; congr 1; omega
        rw [h28, h24, h85]; ac_rfl
      have h26 : 13 ^ m * 2 ^ m = 26 ^ m := by rw [← Nat.mul_pow]
      rw [h13, h16]
      calc 13 ^ (2 * (2 * m)) * 13 ^ m * (8 ^ (5 * m) * 2 ^ m)
        _ = (8 ^ (5 * m) * 13 ^ (2 * (2 * m))) * (13 ^ m * 2 ^ m) := by ac_rfl
        _ = (8 ^ (5 * m) * 13 ^ (2 * (2 * m))) * 26 ^ m := by rw [h26]
    calc 8 ^ (5 * m) * 13 ^ (2 * (2 * m)) * choose (5 * m) (2 * m)
      _ ≤ 13 ^ (5 * m) * (2 * 8) ^ (2 * (2 * m)) * cnfs.length := hlb
      _ = (8 ^ (5 * m) * 13 ^ (2 * (2 * m))) * (26 ^ m * cnfs.length) := by rw [hpow_rhs, Nat.mul_assoc]
  have hpeak := binom_5m_2m_lower m
  have h2808 : 108 ^ m * 26 ^ m = 2808 ^ m := by rw [← Nat.mul_pow]
  calc 3125 ^ m
    _ ≤ (5 * m + 1) * 108 ^ m * choose (5 * m) (2 * m) := hpeak
    _ ≤ (5 * m + 1) * 108 ^ m * (26 ^ m * cnfs.length) := Nat.mul_le_mul_left _ hcancel
    _ = (5 * m + 1) * (108 ^ m * 26 ^ m) * cnfs.length := by ac_rfl
    _ = (5 * m + 1) * 2808 ^ m * cnfs.length := by rw [h2808]

end PnpFrontiers.Depth4AffineKCNF
