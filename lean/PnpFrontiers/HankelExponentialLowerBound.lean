/-
  HankelExponentialLowerBound.lean

  Machine-checked formalization (zero Mathlib, zero sorry, standard Lean 4 axioms only)
  of the ALL-k Exponential Lower Bound for F_2-coset Sigma-Pi-Sigma rank
  (MOD_2 o AND o MOD_2) of disjoint 2-CNF:

    f_k(x_1, ..., x_{2k}) = prod_{i=1}^k (1 + x_{2i-1} * x_{2i}) = NAND_2^{.k}.

  Main Theorems proved for ALL k, d, m, R : Nat:
  1. `single_subspace_hankel_vanish`:
     For ANY affine subspace A of F_2^n (parameterized by an affine map F_2^s -> F_2^n)
     and ANY degree bound d, the Hankel bilinear form M_{1_A}^{(d)}(p, q) vanishes
     whenever the <= C(2d, d) padded ANF coefficients of (p o psi) vanish.
  2. `nand2_pow_hankel_orthogonal`:
     On the basis E_alpha(x) = prod_{i=1}^k e_{alpha_i}(x_{2i-1}, x_{2i}) of degree <= d
     (e_0 = 1, e_1 = 1 + x_1, e_2 = 1 + x_2), M_{f_k}(E_alpha, E_beta) = (beta == dual alpha)
     for ALL k : Nat!
  3. `nand2_pow_rank_lower_bound`:
     For ALL k, d : Nat and ANY list of R affine subspaces of F_2^{2k} summing mod 2 to f_k,
       sum_{j=0}^d choose(k, j) * 2^j <= R * choose(2*d, d).
  4. `nand2_pow_exponential_lower_bound`:
     For ALL m >= 1 and ANY list of R affine subspaces of F_2^{6m} summing mod 2 to f_{3m},
       4 * 3^(3*m) <= 5 * 2^(3*m) * R    (i.e. R >= (4/5) * (3/2)^(3*m) = (4/5) * 1.5^{3m}!).

  Combined with `Nand3StrassenDrop.nand2_cubed_rank_le_7` + `submult_pow_7`, this pins the
  asymptotic direct-product exponent omega_2 = lim_k phi_bar(NAND_2^k)^{1/k} cleanly inside:
      1.5 <= omega_2 <= 7^(1/3) ≈ 1.91293 < 2!
-/

namespace PnpFrontiers.HankelExponentialLowerBound

/-! ## 1. Bit-Vectors (`BitVecN n := Fin n -> Bool`), Recursive `sumF2`, and Monomials -/

abbrev BitVecN (n : Nat) := Fin n → Bool

def consB {n : Nat} (b : Bool) (x : BitVecN n) : BitVecN (n + 1) :=
  fun i => Fin.cases b x i

def tailB {n : Nat} (x : BitVecN (n + 1)) : BitVecN n :=
  fun i => x i.succ

theorem consB_zero {n : Nat} (b : Bool) (x : BitVecN n) :
    consB b x ⟨0, Nat.zero_lt_succ n⟩ = b := rfl

theorem consB_succ {n : Nat} (b : Bool) (x : BitVecN n) (i : Fin n) :
    consB b x i.succ = x i := rfl

theorem consB_eta {n : Nat} (x : BitVecN (n + 1)) :
    consB (x ⟨0, Nat.zero_lt_succ n⟩) (tailB x) = x := by
  funext i
  refine Fin.cases ?_ ?_ i
  · rfl
  · intro j; rfl

theorem consB_inj {n : Nat} {b1 b2 : Bool} {x1 x2 : BitVecN n}
    (h : consB b1 x1 = consB b2 x2) : b1 = b2 ∧ x1 = x2 := by
  refine ⟨?_, ?_⟩
  · have h0 := congrFun h ⟨0, Nat.zero_lt_succ n⟩; exact h0
  · funext i; have hi := congrFun h i.succ; exact hi

/-- Sum mod 2 of a Boolean function over all 2^n points of F_2^n. -/
def sumF2 : (n : Nat) → (BitVecN n → Bool) → Bool
  | 0, f => f (fun i => Fin.elim0 i)
  | n + 1, f => xor (sumF2 n (fun x => f (consB false x)))
                    (sumF2 n (fun x => f (consB true x)))

theorem sumF2_false (n : Nat) : sumF2 n (fun _ => false) = false := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumF2, ih]
    rfl

theorem sumF2_xor (n : Nat) (f g : BitVecN n → Bool) :
    sumF2 n (fun x => xor (f x) (g x)) = xor (sumF2 n f) (sumF2 n g) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumF2, ih]
    cases (sumF2 k (fun x => f (consB false x))) <;>
    cases (sumF2 k (fun x => f (consB true x))) <;>
    cases (sumF2 k (fun x => g (consB false x))) <;>
    cases (sumF2 k (fun x => g (consB true x))) <;> rfl

theorem sumF2_const_and (n : Nat) (c : Bool) (f : BitVecN n → Bool) :
    sumF2 n (fun x => c && f x) = (c && sumF2 n f) := by
  cases c with
  | false => simp [sumF2_false]
  | true => simp

theorem sumF2_and_const (n : Nat) (f : BitVecN n → Bool) (c : Bool) :
    sumF2 n (fun x => f x && c) = (sumF2 n f && c) := by
  cases c with
  | false => simp [sumF2_false]
  | true => simp

theorem sumF2_swap (n1 n2 : Nat) (f : BitVecN n1 → BitVecN n2 → Bool) :
    sumF2 n1 (fun x => sumF2 n2 (fun y => f x y)) =
    sumF2 n2 (fun y => sumF2 n1 (fun x => f x y)) := by
  induction n1 with
  | zero =>
    simp only [sumF2]
  | succ k ih =>
    simp only [sumF2]
    rw [ih (fun x y => f (consB false x) y), ih (fun x y => f (consB true x) y), ← sumF2_xor]

/-- Sum mod 2 of a finite list of functions commutes with `sumF2`. -/
def xorFuns {α : Type} (fs : List (α → Bool)) (x : α) : Bool :=
  fs.foldr (fun f acc => xor (f x) acc) false

theorem sumF2_xorFuns (n : Nat) (fs : List (BitVecN n → Bool)) :
    sumF2 n (xorFuns fs) = fs.foldr (fun f acc => xor (sumF2 n f) acc) false := by
  induction fs with
  | nil => exact sumF2_false n
  | cons hd tl ih =>
    change sumF2 n (fun x => xor (hd x) (xorFuns tl x)) =
           xor (sumF2 n hd) (tl.foldr (fun f acc => xor (sumF2 n f) acc) false)
    rw [sumF2_xor, ih]

/-- Weight (number of `true` bits) of a `BitVecN n`. -/
def wt : (n : Nat) → BitVecN n → Nat
  | 0, _ => 0
  | n + 1, x => (if x ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) + wt n (tailB x)

theorem wt_le (n : Nat) (x : BitVecN n) : wt n x ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [wt]
    have h := ih (tailB x)
    cases (x ⟨0, Nat.zero_lt_succ k⟩) <;> simp <;> omega

/-- Monomial evaluation `x^m = prod_{i : m i = true} x_i`. -/
def evalMon : (n : Nat) → BitVecN n → BitVecN n → Bool
  | 0, _, _ => true
  | n + 1, m, x =>
    (if m ⟨0, Nat.zero_lt_succ n⟩ then x ⟨0, Nat.zero_lt_succ n⟩ else true) &&
    evalMon n (tailB m) (tailB x)

def allTrue : (n : Nat) → BitVecN n → Bool
  | 0, _ => true
  | n + 1, m => m ⟨0, Nat.zero_lt_succ n⟩ && allTrue n (tailB m)

theorem allTrue_eq_true_iff (n : Nat) (m : BitVecN n) :
    allTrue n m = true ↔ wt n m = n := by
  induction n with
  | zero => simp [allTrue, wt]
  | succ k ih =>
    simp only [allTrue, wt, Bool.and_eq_true]
    have hle := wt_le k (tailB m)
    cases hm0 : m ⟨0, Nat.zero_lt_succ k⟩
    · simp only [Bool.false_eq_true, false_and, ↓reduceIte, Nat.zero_add, false_iff]
      omega
    · simp only [true_and, ↓reduceIte]
      rw [ih (tailB m)]
      omega

/-- Fundamental Lemma A: `sumF2 n (evalMon n m) = true` iff `m` is the all-ones monomial (`wt n m = n`). -/
theorem sumF2_evalMon (n : Nat) (m : BitVecN n) :
    sumF2 n (evalMon n m) = allTrue n m := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumF2, evalMon, allTrue, consB_zero]
    have htail : ∀ b : Bool, (fun x => evalMon k (tailB m) (tailB (consB b x))) = evalMon k (tailB m) := by
      intro b; funext x; rfl
    cases hm0 : m ⟨0, Nat.zero_lt_succ k⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_and, Bool.false_and]
      rw [htail false, htail true, Bool.xor_self]
    · simp only [↓reduceIte, Bool.false_and, Bool.true_and]
      rw [sumF2_false, Bool.false_xor, htail true, ih (tailB m)]

theorem sumF2_evalMon_lt {n : Nat} {m : BitVecN n} (hlt : wt n m < n) :
    sumF2 n (evalMon n m) = false := by
  rw [sumF2_evalMon]
  cases ha : allTrue n m with
  | false => rfl
  | true =>
    have heq := (allTrue_eq_true_iff n m).mp ha
    exact False.elim (Nat.ne_of_lt hlt heq)

def orB {n : Nat} (a b : BitVecN n) : BitVecN n := fun i => a i || b i

theorem evalMon_and (n : Nat) (a b x : BitVecN n) :
    (evalMon n a x && evalMon n b x) = evalMon n (orB a b) x := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [evalMon]
    have h0 : orB a b ⟨0, Nat.zero_lt_succ k⟩ = (a ⟨0, Nat.zero_lt_succ k⟩ || b ⟨0, Nat.zero_lt_succ k⟩) := rfl
    have htl : tailB (orB a b) = orB (tailB a) (tailB b) := rfl
    rw [h0, htl, ← ih (tailB a) (tailB b) (tailB x)]
    cases (a ⟨0, Nat.zero_lt_succ k⟩) <;> cases (b ⟨0, Nat.zero_lt_succ k⟩) <;>
      cases (x ⟨0, Nat.zero_lt_succ k⟩) <;>
      cases (evalMon k (tailB a) (tailB x)) <;> cases (evalMon k (tailB b) (tailB x)) <;> rfl

theorem wt_orB_le (n : Nat) (a b : BitVecN n) :
    wt n (orB a b) ≤ wt n a + wt n b := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [wt]
    have h0 : orB a b ⟨0, Nat.zero_lt_succ k⟩ = (a ⟨0, Nat.zero_lt_succ k⟩ || b ⟨0, Nat.zero_lt_succ k⟩) := rfl
    have htl : tailB (orB a b) = orB (tailB a) (tailB b) := rfl
    rw [h0, htl]
    have h := ih (tailB a) (tailB b)
    cases (a ⟨0, Nat.zero_lt_succ k⟩) <;> cases (b ⟨0, Nat.zero_lt_succ k⟩) <;> simp <;> omega

/-! ## 2. Exact Möbius Transform (ANF), Degree Bounds, and Bilinear Vanishing -/

def subMask : (n : Nat) → BitVecN n → BitVecN n → Bool
  | 0, _, _ => true
  | n + 1, u, t => (!u ⟨0, Nat.zero_lt_succ n⟩ || t ⟨0, Nat.zero_lt_succ n⟩) &&
                   subMask n (tailB u) (tailB t)

/-- Exact ANF coefficient of monomial `t` in Boolean function `h` on F_2^n (Möbius transform). -/
def anfCoeff (n : Nat) (h : BitVecN n → Bool) (t : BitVecN n) : Bool :=
  sumF2 n (fun u => subMask n u t && h u)

theorem anfCoeff_xor (n : Nat) (f g : BitVecN n → Bool) (t : BitVecN n) :
    anfCoeff n (fun u => xor (f u) (g u)) t = xor (anfCoeff n f t) (anfCoeff n g t) := by
  unfold anfCoeff
  have h : (fun u => subMask n u t && xor (f u) (g u)) =
           (fun u => xor (subMask n u t && f u) (subMask n u t && g u)) := by
    funext u; cases (subMask n u t) <;> cases (f u) <;> cases (g u) <;> rfl
  rw [h, sumF2_xor]

theorem anfCoeff_false (n : Nat) (t : BitVecN n) :
    anfCoeff n (fun _ => false) t = false := by
  unfold anfCoeff
  have h : (fun u => subMask n u t && false) = (fun _ => false) := by funext u; simp
  rw [h, sumF2_false]

theorem anfCoeff_const_and (n : Nat) (c : Bool) (h : BitVecN n → Bool) (t : BitVecN n) :
    anfCoeff n (fun u => c && h u) t = (c && anfCoeff n h t) := by
  cases c with
  | false => simp [anfCoeff_false]
  | true => simp

theorem anfCoeff_cons_false {k : Nat} (h : BitVecN (k + 1) → Bool) (t' : BitVecN k) :
    anfCoeff (k + 1) h (consB false t') = anfCoeff k (fun x => h (consB false x)) t' := by
  unfold anfCoeff
  simp only [sumF2, subMask, consB_zero, Bool.not_false, Bool.not_true, Bool.true_or, Bool.false_or,
             Bool.true_and, Bool.false_and]
  rw [sumF2_false, Bool.xor_false]
  rfl

theorem anfCoeff_cons_true {k : Nat} (h : BitVecN (k + 1) → Bool) (t' : BitVecN k) :
    anfCoeff (k + 1) h (consB true t') =
      xor (anfCoeff k (fun x => h (consB false x)) t') (anfCoeff k (fun x => h (consB true x)) t') := by
  unfold anfCoeff
  simp only [sumF2, subMask, consB_zero, Bool.or_true, Bool.true_and]
  rfl

/-- Möbius Inversion: every Boolean function equals the mod-2 sum of its ANF monomials! -/
theorem mobius_inversion (n : Nat) (h : BitVecN n → Bool) (u : BitVecN n) :
    sumF2 n (fun t => anfCoeff n h t && evalMon n t u) = h u := by
  induction n with
  | zero =>
    have hu : u = fun i => Fin.elim0 i := by funext i; exact Fin.elim0 i
    subst hu
    simp [sumF2, anfCoeff, subMask, evalMon]
  | succ k ih =>
    simp only [sumF2, evalMon, consB_zero]
    have htl : ∀ (b : Bool) (t' : BitVecN k), tailB (consB b t') = t' := fun _ _ => rfl
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_and, htl, anfCoeff_cons_false, anfCoeff_cons_true]
    cases hu0 : u ⟨0, Nat.zero_lt_succ k⟩
    · simp only [Bool.false_and, Bool.and_false, sumF2_false, Bool.xor_false]
      have := ih (fun x => h (consB false x)) (tailB u)
      have heta : consB false (tailB u) = u := by rw [← hu0]; exact consB_eta u
      rw [heta] at this
      exact this
    · simp only [Bool.true_and]
      have hdist : (fun t' => xor (anfCoeff k (fun x => h (consB false x)) t')
                                  (anfCoeff k (fun x => h (consB true x)) t') &&
                               evalMon k t' (tailB u)) =
                   (fun t' => xor (anfCoeff k (fun x => h (consB false x)) t' && evalMon k t' (tailB u))
                                  (anfCoeff k (fun x => h (consB true x)) t' && evalMon k t' (tailB u))) := by
        funext t'
        cases (anfCoeff k (fun x => h (consB false x)) t') <;>
        cases (anfCoeff k (fun x => h (consB true x)) t') <;>
        cases (evalMon k t' (tailB u)) <;> rfl
      rw [hdist, sumF2_xor]
      rw [ih (fun x => h (consB false x)) (tailB u), ih (fun x => h (consB true x)) (tailB u)]
      have heta : consB true (tailB u) = u := by rw [← hu0]; exact consB_eta u
      rw [heta]
      cases (h (consB false (tailB u))) <;> cases (h u) <;> rfl

/-- Degree predicate: `hasDegLe n d h` means all ANF monomials of weight > d have coeff false. -/
def hasDegLe (n d : Nat) (h : BitVecN n → Bool) : Prop :=
  ∀ t : BitVecN n, wt n t > d → anfCoeff n h t = false

theorem hasDegLe_mono {n d1 d2 : Nat} {h : BitVecN n → Bool}
    (hle : d1 ≤ d2) (hd : hasDegLe n d1 h) : hasDegLe n d2 h :=
  fun t ht => hd t (by omega)

theorem hasDegLe_xor {n d : Nat} {f g : BitVecN n → Bool}
    (hf : hasDegLe n d f) (hg : hasDegLe n d g) :
    hasDegLe n d (fun u => xor (f u) (g u)) := by
  intro t ht
  rw [anfCoeff_xor, hf t ht, hg t ht]
  rfl

theorem hasDegLe_const_and {n d : Nat} (c : Bool) {h : BitVecN n → Bool} (hd : hasDegLe n d h) :
    hasDegLe n d (fun u => c && h u) := by
  intro t ht
  rw [anfCoeff_const_and, hd t ht, Bool.and_false]

theorem hasDegLe_const (n d : Nat) (c : Bool) : hasDegLe n d (fun _ => c) := by
  intro t ht
  unfold anfCoeff
  cases c with
  | false =>
    have : (fun u => subMask n u t && false) = (fun _ => false) := by funext u; simp
    rw [this, sumF2_false]
  | true =>
    have hsub : ∀ (m : Nat) (t : BitVecN m), wt m t > 0 → sumF2 m (fun u => subMask m u t && true) = false := by
      intro m
      induction m with
      | zero => intro t h0; simp [wt] at h0
      | succ k ih =>
        intro t hgt
        simp only [sumF2, subMask, consB_zero, Bool.not_false, Bool.not_true, Bool.true_or, Bool.false_or, Bool.true_and]
        cases ht0 : t ⟨0, Nat.zero_lt_succ k⟩
        · simp only [Bool.false_and, sumF2_false, Bool.xor_false]
          have hwt : wt k (tailB t) > 0 := by
            unfold wt at hgt
            rw [ht0] at hgt
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hgt
            exact hgt
          exact ih (tailB t) hwt
        · simp only [Bool.true_and]
          have h1 : (fun x => subMask k (tailB (consB false x)) (tailB t) && true) =
                    (fun x => subMask k (tailB (consB true x)) (tailB t) && true) := by
            funext x; rfl
          rw [h1, Bool.xor_self]
    exact hsub n t (by omega)

/-- Multiplying a function of degree <= d by a single coordinate `u i` has degree <= d + 1. -/
theorem hasDegLe_mul_coord (n d : Nat) (i : Fin n) (h : BitVecN n → Bool) (hd : hasDegLe n d h) :
    hasDegLe n (d + 1) (fun u => h u && u i) := by
  induction n generalizing d with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    intro t ht
    refine Fin.cases ?_ ?_ i
    · -- i = 0
      have ht_eta : t = consB (t ⟨0, Nat.zero_lt_succ k⟩) (tailB t) := (consB_eta t).symm
      have h0_eq : (0 : Fin (k + 1)) = ⟨0, Nat.zero_lt_succ k⟩ := rfl
      cases ht0 : t ⟨0, Nat.zero_lt_succ k⟩
      · rw [ht_eta, ht0, anfCoeff_cons_false]
        have hz : (fun x => h (consB false x) && consB false x 0) = (fun _ => false) := by
          funext x; rw [h0_eq, consB_zero, Bool.and_false]
        rw [hz, anfCoeff_false]
      · rw [ht_eta, ht0, anfCoeff_cons_true]
        have hz : (fun x => h (consB false x) && consB false x 0) = (fun _ => false) := by
          funext x; rw [h0_eq, consB_zero, Bool.and_false]
        have h1 : (fun x => h (consB true x) && consB true x 0) = (fun x => h (consB true x)) := by
          funext x; rw [h0_eq, consB_zero, Bool.and_true]
        rw [hz, h1, anfCoeff_false, Bool.false_xor]
        have hwt_tl : wt k (tailB t) > d := by
          unfold wt at ht; rw [ht0] at ht; simp only [↓reduceIte] at ht; omega
        have hfalse := hd (consB false (tailB t)) (by
          unfold wt; rw [consB_zero]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact hwt_tl)
        have htrue := hd (consB true (tailB t)) (by
          unfold wt; rw [consB_zero]; simp only [↓reduceIte]; change 1 + wt k (tailB t) > d; omega)
        rw [anfCoeff_cons_false] at hfalse
        rw [anfCoeff_cons_true, hfalse, Bool.false_xor] at htrue
        exact htrue
    · intro j
      have ht_eta : t = consB (t ⟨0, Nat.zero_lt_succ k⟩) (tailB t) := (consB_eta t).symm
      have hslice0 : hasDegLe k d (fun x => h (consB false x)) := by
        intro t' ht'
        have := hd (consB false t') (by
          unfold wt; rw [consB_zero]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact ht')
        rwa [anfCoeff_cons_false] at this
      cases ht0 : t ⟨0, Nat.zero_lt_succ k⟩
      · rw [ht_eta, ht0, anfCoeff_cons_false]
        have hwt_tl : wt k (tailB t) > d + 1 := by
          unfold wt at ht; rw [ht0] at ht; simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at ht; exact ht
        exact ih d j (fun x => h (consB false x)) hslice0 (tailB t) hwt_tl
      · rw [ht_eta, ht0, anfCoeff_cons_true, ← anfCoeff_xor]
        have hwt_tl : wt k (tailB t) > d := by
          unfold wt at ht; rw [ht0] at ht; simp only [↓reduceIte] at ht; omega
        have hcomb : (fun u => xor (h (consB false u) && consB false u j.succ)
                                   (h (consB true u) && consB true u j.succ)) =
                     (fun u => xor (h (consB false u)) (h (consB true u)) && u j) := by
          funext u
          simp only [consB_succ]
          cases (h (consB false u)) <;> cases (h (consB true u)) <;> cases (u j) <;> rfl
        rw [hcomb]
        cases d with
        | zero =>
          have hall0 : ∀ t' : BitVecN k, anfCoeff k (fun x => xor (h (consB false x)) (h (consB true x))) t' = false := by
            intro t'
            have hwt1 : wt (k + 1) (consB true t') > 0 := by
              unfold wt; rw [consB_zero]; simp only [↓reduceIte]; omega
            have := hd (consB true t') hwt1
            rw [anfCoeff_cons_true, ← anfCoeff_xor] at this
            exact this
          have hfn0 : ∀ u : BitVecN k, xor (h (consB false u)) (h (consB true u)) = false := by
            intro u
            rw [← mobius_inversion k (fun x => xor (h (consB false x)) (h (consB true x))) u]
            have : (fun t' => anfCoeff k (fun x => xor (h (consB false x)) (h (consB true x))) t' && evalMon k t' u) =
                   (fun _ => false) := by funext t'; rw [hall0 t', Bool.false_and]
            rw [this, sumF2_false]
          have hzero_fn : (fun u => xor (h (consB false u)) (h (consB true u)) && u j) = (fun _ => false) := by
            funext u; rw [hfn0 u]; rfl
          rw [hzero_fn, anfCoeff_false]
        | succ d' =>
          have hslice_xor : hasDegLe k d' (fun x => xor (h (consB false x)) (h (consB true x))) := by
            intro t' ht'
            have hwt_s : wt (k + 1) (consB true t') > d' + 1 := by
              unfold wt; rw [consB_zero]; simp only [↓reduceIte]; change 1 + wt k t' > d' + 1; omega
            have := hd (consB true t') hwt_s
            rw [anfCoeff_cons_true, ← anfCoeff_xor] at this
            exact this
          exact ih d' j (fun x => xor (h (consB false x)) (h (consB true x))) hslice_xor (tailB t) hwt_tl

/-- Bilinear Vanishing Theorem: if `h1` vanishes on all ANF monomials of weight >= s - d
    and `h2` has degree <= d, then `sumF2 s (h1 && h2) = false`! -/
theorem sumF2_bilinear_vanish (s d : Nat) (h1 h2 : BitVecN s → Bool)
    (h1_low : ∀ t : BitVecN s, s ≤ wt s t + d → anfCoeff s h1 t = false)
    (h2_deg : hasDegLe s d h2) :
    sumF2 s (fun u => h1 u && h2 u) = false := by
  -- Expand both h1 and h2 via Möbius inversion and distribute sumF2!
  have hexp : ∀ u : BitVecN s,
      (h1 u && h2 u) = sumF2 s (fun t1 => sumF2 s (fun t2 =>
        (anfCoeff s h1 t1 && anfCoeff s h2 t2) && evalMon s (orB t1 t2) u)) := by
    intro u
    rw [← mobius_inversion s h1 u, ← mobius_inversion s h2 u]
    rw [← sumF2_and_const]
    have h1_in : ∀ t1 : BitVecN s,
        ((anfCoeff s h1 t1 && evalMon s t1 u) && sumF2 s (fun t2 => anfCoeff s h2 t2 && evalMon s t2 u)) =
        sumF2 s (fun t2 => (anfCoeff s h1 t1 && anfCoeff s h2 t2) && evalMon s (orB t1 t2) u) := by
      intro t1
      rw [← sumF2_const_and]
      congr 1; funext t2
      rw [← evalMon_and]
      cases (anfCoeff s h1 t1) <;> cases (anfCoeff s h2 t2) <;>
        cases (evalMon s t1 u) <;> cases (evalMon s t2 u) <;> rfl
    congr 1; funext t1; exact h1_in t1
  have hfun : (fun u => h1 u && h2 u) =
      (fun u => sumF2 s (fun t1 => sumF2 s (fun t2 =>
        (anfCoeff s h1 t1 && anfCoeff s h2 t2) && evalMon s (orB t1 t2) u))) := funext hexp
  rw [hfun, sumF2_swap]
  have hzero : (fun t1 => sumF2 s (fun u => sumF2 s (fun t2 =>
      (anfCoeff s h1 t1 && anfCoeff s h2 t2) && evalMon s (orB t1 t2) u))) = (fun _ => false) := by
    funext t1
    rw [sumF2_swap]
    have hinner : (fun t2 => sumF2 s (fun u =>
        (anfCoeff s h1 t1 && anfCoeff s h2 t2) && evalMon s (orB t1 t2) u)) = (fun _ => false) := by
      funext t2
      rw [sumF2_const_and]
      match Nat.decLe s (wt s t1 + d) with
      | isTrue ht1 => rw [h1_low t1 ht1, Bool.false_and, Bool.false_and]
      | isFalse ht1 =>
        match Nat.decLt d (wt s t2) with
        | isTrue ht2 => rw [h2_deg t2 ht2, Bool.and_false, Bool.false_and]
        | isFalse ht2 =>
          have hor : wt s (orB t1 t2) < s := by
            have hle := wt_orB_le s t1 t2
            omega
          rw [sumF2_evalMon_lt hor, Bool.and_false]
    rw [hinner, sumF2_false]
  rw [hzero, sumF2_false]

/-! ## 3. Affine Maps, Affine Subspaces, and the C(2d, d) Padding Injection -/

def dotBool : (s : Nat) → BitVecN s → BitVecN s → Bool
  | 0, _, _ => false
  | s + 1, a, u => xor (a ⟨0, Nat.zero_lt_succ s⟩ && u ⟨0, Nat.zero_lt_succ s⟩)
                       (dotBool s (tailB a) (tailB u))

theorem hasDegLe_mul_dotBool (s d : Nat) (a : BitVecN s) (h : BitVecN s → Bool) (hd : hasDegLe s d h) :
    hasDegLe s (d + 1) (fun u => h u && dotBool s a u) := by
  -- Express dotBool s a u as a finite XOR of (a i && u i) over i : Fin s!
  have haux : ∀ (m : Nat) (f : Fin m → Fin s) (coeffs : BitVecN m),
      hasDegLe s (d + 1) (fun u => h u && dotBool m coeffs (fun j => u (f j))) := by
    intro m
    induction m with
    | zero =>
      intro f coeffs
      have hz : (fun u => h u && dotBool 0 coeffs (fun j => u (f j))) = (fun _ => false) := by
        funext u; simp [dotBool]
      rw [hz]; exact hasDegLe_const s (d + 1) false
    | succ r ih =>
      intro f coeffs
      have hsplit : (fun u => h u && dotBool (r + 1) coeffs (fun j => u (f j))) =
                    (fun u => xor (coeffs ⟨0, Nat.zero_lt_succ r⟩ && (h u && u (f ⟨0, Nat.zero_lt_succ r⟩)))
                                  (h u && dotBool r (tailB coeffs) (fun j => u (f j.succ)))) := by
        funext u
        simp only [dotBool, tailB]
        cases (h u) <;> cases (coeffs ⟨0, Nat.zero_lt_succ r⟩) <;>
          cases (u (f ⟨0, Nat.zero_lt_succ r⟩)) <;>
          cases (dotBool r (fun i => coeffs i.succ) (fun i => u (f i.succ))) <;> rfl
      rw [hsplit]
      exact hasDegLe_xor
        (hasDegLe_const_and _ (hasDegLe_mul_coord s d (f ⟨0, Nat.zero_lt_succ r⟩) h hd))
        (ih (fun j => f j.succ) (tailB coeffs))
  exact haux s id a

theorem hasDegLe_mul_affine (s d : Nat) (c0 : Bool) (a : BitVecN s) (h : BitVecN s → Bool) (hd : hasDegLe s d h) :
    hasDegLe s (d + 1) (fun u => h u && xor c0 (dotBool s a u)) := by
  have hsplit : (fun u => h u && xor c0 (dotBool s a u)) =
                (fun u => xor (c0 && h u) (h u && dotBool s a u)) := by
    funext u; cases (h u) <;> cases c0 <;> cases (dotBool s a u) <;> rfl
  rw [hsplit]
  exact hasDegLe_xor (hasDegLe_mono (Nat.le_succ d) (hasDegLe_const_and c0 hd))
                     (hasDegLe_mul_dotBool s d a h hd)

/-- An affine map `F_2^s -> F_2^n`. -/
structure AffMap (s n : Nat) where
  shift : BitVecN n
  lin   : Fin n → BitVecN s

def AffMap.eval {s n : Nat} (φ : AffMap s n) (u : BitVecN s) : BitVecN n :=
  fun i => xor (φ.shift i) (dotBool s (φ.lin i) u)

/-- An affine subspace of `F_2^n`: either empty, or parameterized bijectively by `φ : AffMap dim n`
    so that summing any Boolean function over the subspace equals summing its pullback over `F_2^dim`. -/
structure AffineSubspace (n : Nat) where
  ind    : BitVecN n → Bool
  dim    : Nat
  param  : AffMap dim n
  sum_eq : ∀ h : BitVecN n → Bool,
    sumF2 n (fun x => ind x && h x) = sumF2 dim (fun u => h (param.eval u))

/-- Standard binomial coefficient `choose n k`. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

/-- All bit-vectors of length `n` and exact weight `k`, in canonical order (no duplicates). -/
def vecsOfWt : (n k : Nat) → List (BitVecN n)
  | 0, 0 => [fun i => Fin.elim0 i]
  | 0, _ + 1 => []
  | n + 1, 0 => (vecsOfWt n 0).map (consB false)
  | n + 1, k + 1 => (vecsOfWt n k).map (consB true) ++ (vecsOfWt n (k + 1)).map (consB false)

theorem vecsOfWt_length (n k : Nat) : (vecsOfWt n k).length = choose n k := by
  induction n generalizing k with
  | zero =>
    cases k <;> rfl
  | succ m ih =>
    cases k with
    | zero =>
      simp only [vecsOfWt, List.length_map, ih 0, choose]
    | succ r =>
      simp only [vecsOfWt, List.length_append, List.length_map, ih r, ih (r + 1), choose]

theorem mem_vecsOfWt (n k : Nat) (w : BitVecN n) (hw : wt n w = k) :
    w ∈ vecsOfWt n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero =>
      have hw0 : w = fun i => Fin.elim0 i := by funext i; exact Fin.elim0 i
      subst hw0; exact List.Mem.head _
    | succ r =>
      simp [wt] at hw
  | succ m ih =>
    have heta : w = consB (w ⟨0, Nat.zero_lt_succ m⟩) (tailB w) := (consB_eta w).symm
    cases hw0 : w ⟨0, Nat.zero_lt_succ m⟩
    · simp only [wt, hw0, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hw
      cases k with
      | zero =>
        rw [heta, hw0]
        exact List.mem_map_of_mem _ (ih 0 (tailB w) hw)
      | succ r =>
        rw [heta, hw0, vecsOfWt]
        exact List.mem_append_right _ (List.mem_map_of_mem _ (ih (r + 1) (tailB w) hw))
    · simp only [wt, hw0, ↓reduceIte] at hw
      cases k with
      | zero => exact False.elim (by omega)
      | succ r =>
        have htl : wt m (tailB w) = r := by omega
        rw [heta, hw0, vecsOfWt]
        exact List.mem_append_left _ (List.mem_map_of_mem _ (ih r (tailB w) htl))

/-- The 2-line padding injection: embeds `{t : BitVecN s | s - d <= wt s t <= d}` into
    `{w : BitVecN (2*d) | wt (2*d) w = d}` whenever `s <= 2 * d`! -/
def padMask (s d : Nat) (t : BitVecN s) : BitVecN (2 * d) :=
  fun i => if h : i.val < s then t ⟨i.val, h⟩ else decide (i.val - s < d - wt s t)

/-- Unpadding inverse on the image of `padMask`: simply restricts `w : BitVecN (2*d)` to indices `< s`! -/
def unpadMask (s d : Nat) (hs : s ≤ 2 * d) (w : BitVecN (2 * d)) : BitVecN s :=
  fun i => w ⟨i.val, Nat.lt_of_lt_of_le i.isLt hs⟩

theorem unpad_padMask (s d : Nat) (hs : s ≤ 2 * d) (t : BitVecN s) :
    unpadMask s d hs (padMask s d t) = t := by
  funext i
  simp [unpadMask, padMask, i.isLt]

/-- Count of true bits in a suffix `i ∈ [0, m)` of `fun j => decide (j < r)` equals `min m r`. -/
theorem wt_prefix_decide (m r : Nat) :
    wt m (fun i => decide (i.val < r)) = min m r := by
  induction m generalizing r with
  | zero => simp [wt]
  | succ k ih =>
    unfold wt
    cases r with
    | zero =>
      have h0 : decide (0 < 0) = false := rfl
      have htl : tailB (fun (i : Fin (k + 1)) => decide (i.val < 0)) = fun (j : Fin k) => decide (j.val < 0) := by
        funext j; simp [tailB]
      dsimp only
      rw [h0, htl, ih 0]; simp
    | succ r' =>
      have h0 : decide (0 < r' + 1) = true := decide_eq_true (Nat.zero_lt_succ r')
      have htl : tailB (fun (i : Fin (k + 1)) => decide (i.val < r' + 1)) = fun (j : Fin k) => decide (j.val < r') := by
        funext j; simp only [tailB, Fin.val_succ]
        match Nat.decLt j.val r' with
        | isTrue hj =>
          have hj' : j.val + 1 < r' + 1 := Nat.succ_lt_succ hj
          simp [hj, hj']
        | isFalse hj =>
          have hj' : ¬ (j.val + 1 < r' + 1) := by omega
          simp [hj, hj']
      dsimp only
      rw [h0, htl, ih r']
      simp only [↓reduceIte]
      omega

theorem wt_cast {m n : Nat} (h : m = n) (u : BitVecN m) :
    wt n (fun i => u ⟨i.val, h ▸ i.isLt⟩) = wt m u := by
  subst h; rfl

theorem wt_append (a b : Nat) (u : BitVecN a) (v : BitVecN b) :
    wt (a + b) (fun i => if h : i.val < a then u ⟨i.val, h⟩ else v ⟨i.val - a, by omega⟩) =
      wt a u + wt b v := by
  induction a with
  | zero =>
    have h0 : 0 + b = b := Nat.zero_add b
    have hrew := wt_cast h0 (fun i => if h : i.val < 0 then u ⟨i.val, h⟩ else v ⟨i.val - 0, by omega⟩)
    rw [← hrew]
    simp only [wt, Nat.zero_add]
    congr 1
  | succ a' ih =>
    have hsucc : a' + 1 + b = (a' + b) + 1 := by omega
    rw [← wt_cast hsucc]
    have h0 : (0 : Nat) < a' + 1 := Nat.zero_lt_succ a'
    have htl : tailB (fun (i : Fin ((a' + b) + 1)) =>
        if h : i.val < a' + 1 then u ⟨i.val, h⟩ else v ⟨i.val - (a' + 1), by omega⟩) =
      (fun (j : Fin (a' + b)) =>
        if h : j.val < a' then (tailB u) ⟨j.val, h⟩ else v ⟨j.val - a', by omega⟩) := by
      funext j
      simp only [tailB, Fin.val_succ]
      match Nat.decLt j.val a' with
      | isTrue hj =>
        have hj' : j.val + 1 < a' + 1 := Nat.succ_lt_succ hj
        simp only [hj, hj', ↓reduceDIte]
        rfl
      | isFalse hj =>
        have hj' : ¬ (j.val + 1 < a' + 1) := by omega
        simp only [hj, hj', ↓reduceDIte]
        congr 1; apply Fin.ext; simp
    have hL : wt ((a' + b) + 1) (fun i =>
        if h : i.val < a' + 1 then u ⟨i.val, h⟩ else v ⟨i.val - (a' + 1), by omega⟩) =
      (if u ⟨0, h0⟩ = true then 1 else 0) +
        wt (a' + b) (fun j => if h : j.val < a' then (tailB u) ⟨j.val, h⟩ else v ⟨j.val - a', by omega⟩) := by
      have hstep : wt ((a' + b) + 1) (fun i =>
          if h : i.val < a' + 1 then u ⟨i.val, h⟩ else v ⟨i.val - (a' + 1), by omega⟩) =
        (if (if h : (0 : Nat) < a' + 1 then u ⟨0, h⟩ else v ⟨0 - (a' + 1), by omega⟩) = true then 1 else 0) +
          wt (a' + b) (tailB (fun i =>
            if h : i.val < a' + 1 then u ⟨i.val, h⟩ else v ⟨i.val - (a' + 1), by omega⟩)) := rfl
      rw [hstep, htl]
      simp only [h0, ↓reduceDIte]
    have hR : wt (a' + 1) u = (if u ⟨0, h0⟩ = true then 1 else 0) + wt a' (tailB u) := rfl
    rw [hL, hR, ih (tailB u)]
    omega

theorem wt_padMask (s d : Nat) (hs : s ≤ 2 * d) (t : BitVecN s)
    (hlo : s ≤ wt s t + d) (hhi : wt s t ≤ d) :
    wt (2 * d) (padMask s d t) = d := by
  have heq : s + (2 * d - s) = 2 * d := Nat.add_sub_of_le hs
  have hcast := wt_cast heq (fun i =>
    if h : i.val < s then t ⟨i.val, h⟩ else decide (i.val - s < d - wt s t))
  have hfun : (fun i : Fin (2 * d) =>
      (fun j : Fin (s + (2 * d - s)) =>
        if h : j.val < s then t ⟨j.val, h⟩ else decide (j.val - s < d - wt s t))
      ⟨i.val, heq.symm ▸ i.isLt⟩) = padMask s d t := by
    funext i; rfl
  rw [← hfun, hcast]
  have happ := wt_append s (2 * d - s) t (fun j => decide (j.val < d - wt s t))
  rw [wt_prefix_decide] at happ
  have hmatch : (fun i : Fin (s + (2 * d - s)) =>
      if h : i.val < s then t ⟨i.val, h⟩ else decide (i.val - s < d - wt s t)) =
    (fun i : Fin (s + (2 * d - s)) =>
      if h : i.val < s then t ⟨i.val, h⟩ else (fun j : Fin (2 * d - s) => decide (j.val < d - wt s t)) ⟨i.val - s, by omega⟩) := by
    funext i; rfl
  rw [hmatch, happ]
  omega

/-! ## 4. Pigeonhole on Finite Bit-Vectors (`(Fin N -> Bool) ↪ (Fin M -> Bool) => N <= M`) -/

def allBitVecs : (n : Nat) → List (BitVecN n)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 => (allBitVecs n).map (consB false) ++ (allBitVecs n).map (consB true)

theorem allBitVecs_length (n : Nat) : (allBitVecs n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [allBitVecs, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

theorem mem_allBitVecs (n : Nat) (x : BitVecN n) : x ∈ allBitVecs n := by
  induction n with
  | zero =>
    have hx : x = fun i => Fin.elim0 i := by funext i; exact Fin.elim0 i
    subst hx; exact List.Mem.head _
  | succ k ih =>
    have heta := (consB_eta x).symm
    cases hx0 : x ⟨0, Nat.zero_lt_succ k⟩
    · rw [heta, hx0, allBitVecs]
      exact List.mem_append_left _ (List.mem_map_of_mem _ (ih (tailB x)))
    · rw [heta, hx0, allBitVecs]
      exact List.mem_append_right _ (List.mem_map_of_mem _ (ih (tailB x)))

theorem nodup_map_of {α β : Type} {f : α → β} {l : List α}
    (hinj : ∀ x y, f x = f y → x = y) (hnd : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2⟩
    intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨b, hb, hfb⟩ := hmem
    exact hnd.1 ((hinj b a hfb) ▸ hb)

theorem nodup_append_of {α : Type} {l1 l2 : List α}
    (h1 : l1.Nodup) (h2 : l2.Nodup) (hdisj : ∀ x ∈ l1, ∀ y ∈ l2, x ≠ y) :
    (l1 ++ l2).Nodup := by
  induction l1 with
  | nil => exact h2
  | cons a t ih =>
    rw [List.nodup_cons] at h1
    rw [List.cons_append, List.nodup_cons]
    refine ⟨?_, ih h1.2 (fun x hx y hy => hdisj x (List.Mem.tail _ hx) y hy)⟩
    intro hmem
    rw [List.mem_append] at hmem
    rcases hmem with ha | ha
    · exact h1.1 ha
    · exact hdisj a (List.Mem.head _) a ha rfl

theorem nodup_allBitVecs (n : Nat) : (allBitVecs n).Nodup := by
  induction n with
  | zero => simp [allBitVecs]
  | succ k ih =>
    simp only [allBitVecs]
    apply nodup_append_of
    · exact nodup_map_of (fun _ _ h => (consB_inj h).2) ih
    · exact nodup_map_of (fun _ _ h => (consB_inj h).2) ih
    · intro x hx y hy hxy
      rw [List.mem_map] at hx hy
      obtain ⟨x', _, rfl⟩ := hx
      obtain ⟨y', _, rfl⟩ := hy
      have hb := (consB_inj hxy).1
      contradiction

/-- Basic list pigeonhole: if `l1` has no duplicates and every element of `l1` is in `l2`, then `l1.length <= l2.length`. -/
theorem nodup_length_le {α : Type} [DecidableEq α] (l1 l2 : List α)
    (hnd : l1.Nodup) (hsub : ∀ x ∈ l1, x ∈ l2) : l1.length ≤ l2.length := by
  induction l1 generalizing l2 with
  | nil => exact Nat.zero_le _
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l2 := hsub a (List.Mem.head _)
    -- Erase one copy of `a` from `l2`!
    have hsub' : ∀ x ∈ t, x ∈ l2.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.Mem.tail _ hx))
    have hle := ih (l2.erase a) hnd.2 hsub'
    have herase : (l2.erase a).length + 1 = l2.length := by
      rw [List.length_erase_of_mem ha]
      have hpos : l2.length ≥ 1 := List.length_pos_of_mem ha
      omega
    simp only [List.length_cons]
    omega

/-- Decidable equality on `BitVecN n` (constructive!). -/
def beqBitVecN : (n : Nat) → BitVecN n → BitVecN n → Bool
  | 0, _, _ => true
  | n + 1, x, y => (x ⟨0, Nat.zero_lt_succ n⟩ == y ⟨0, Nat.zero_lt_succ n⟩) &&
                   beqBitVecN n (tailB x) (tailB y)

theorem beqBitVecN_eq_true_iff (n : Nat) (x y : BitVecN n) :
    beqBitVecN n x y = true ↔ x = y := by
  induction n with
  | zero =>
    constructor
    · intro _; funext i; exact Fin.elim0 i
    · intro _; rfl
  | succ k ih =>
    simp only [beqBitVecN, Bool.and_eq_true, beq_iff_eq, ih]
    constructor
    · intro ⟨h0, htl⟩
      rw [← consB_eta x, ← consB_eta y, h0, htl]
    · intro h; subst h; exact ⟨rfl, rfl⟩

instance instDecEqBitVecN (n : Nat) : DecidableEq (BitVecN n) := fun x y =>
  if h : beqBitVecN n x y = true then isTrue ((beqBitVecN_eq_true_iff n x y).mp h)
  else isFalse (fun heq => h ((beqBitVecN_eq_true_iff n x y).mpr heq))

theorem pow2_lt_pow2 {a b : Nat} (h : a < b) : 2 ^ a < 2 ^ b := by
  induction b with
  | zero => exact False.elim (Nat.not_lt_zero a h)
  | succ k ih =>
    rw [Nat.pow_succ]
    have hpos : 2 ^ a > 0 := Nat.pow_pos (by decide)
    match Nat.decEq a k with
    | isTrue hak => subst hak; omega
    | isFalse hak => have hlt := ih (by omega); omega

theorem pow2_le_imp_le {a b : Nat} (h : 2 ^ a ≤ 2 ^ b) : a ≤ b := by
  match Nat.decLe a b with
  | isTrue hab => exact hab
  | isFalse hab =>
    exfalso
    have hlt : b < a := Nat.lt_of_not_le hab
    have hpow : 2 ^ b < 2 ^ a := pow2_lt_pow2 hlt
    omega

/-- Pigeonhole on `BitVecN`: an injection `BitVecN N -> BitVecN M` implies `N <= M`! -/
theorem bitVecN_inj_le {N M : Nat} (f : BitVecN N → BitVecN M)
    (hinj : ∀ x y, f x = f y → x = y) : N ≤ M := by
  have hnd : ((allBitVecs N).map f).Nodup := nodup_map_of hinj (nodup_allBitVecs N)
  have hsub : ∀ z ∈ (allBitVecs N).map f, z ∈ allBitVecs M := by
    intro z _; exact mem_allBitVecs M z
  have hlen := nodup_length_le ((allBitVecs N).map f) (allBitVecs M) hnd hsub
  rw [List.length_map, allBitVecs_length, allBitVecs_length] at hlen
  exact pow2_le_imp_le hlen

/-! ## 5. Disjoint 2-CNF `NAND_2^{.k}`, Orthogonal Basis `E_alpha`, and Kronecker Orthogonality -/

/-- Recursive `NAND_2^{.k}` on `BitVecN (2 * k)`:
    pair `0` uses coordinates `0, 1`, pair `1` uses `2, 3`, etc. -/
def nand2Pow : (k : Nat) → BitVecN (2 * k) → Bool
  | 0, _ => true
  | k + 1, x =>
    let x0 := x ⟨0, by omega⟩
    let x1 := x ⟨1, by omega⟩
    let rest : BitVecN (2 * k) := fun i => x ⟨i.val + 2, by omega⟩
    (!(x0 && x1)) && nand2Pow k rest

abbrev Alpha (k : Nat) := Fin k → Fin 3

def consA {k : Nat} (a : Fin 3) (α : Alpha k) : Alpha (k + 1) :=
  fun i => Fin.cases a α i

def tailA {k : Nat} (α : Alpha (k + 1)) : Alpha k :=
  fun i => α i.succ

def wt3 : (k : Nat) → Alpha k → Nat
  | 0, _ => 0
  | k + 1, α => (if α ⟨0, Nat.zero_lt_succ k⟩ == ⟨0, by decide⟩ then 0 else 1) + wt3 k (tailA α)

def dual3 (a : Fin 3) : Fin 3 :=
  match a with
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨2, by decide⟩
  | ⟨2, _⟩ => ⟨1, by decide⟩

def dualA (k : Nat) (α : Alpha k) : Alpha k :=
  fun i => dual3 (α i)

theorem wt3_dualA (k : Nat) (α : Alpha k) : wt3 k (dualA k α) = wt3 k α := by
  induction k with
  | zero => rfl
  | succ m ih =>
    unfold wt3
    have h0 : dualA (m + 1) α ⟨0, Nat.zero_lt_succ m⟩ = dual3 (α ⟨0, Nat.zero_lt_succ m⟩) := rfl
    have htl : tailA (dualA (m + 1) α) = dualA m (tailA α) := rfl
    rw [h0, htl, ih (tailA α)]
    rcases α ⟨0, Nat.zero_lt_succ m⟩ with ⟨v, hv⟩
    match v, hv with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl

def beqAlpha : (k : Nat) → Alpha k → Alpha k → Bool
  | 0, _, _ => true
  | k + 1, α, β => (α ⟨0, Nat.zero_lt_succ k⟩ == β ⟨0, Nat.zero_lt_succ k⟩) &&
                   beqAlpha k (tailA α) (tailA β)

theorem beqAlpha_eq_true_iff (k : Nat) (α β : Alpha k) :
    beqAlpha k α β = true ↔ α = β := by
  induction k with
  | zero =>
    constructor
    · intro _; funext i; exact Fin.elim0 i
    · intro _; rfl
  | succ m ih =>
    simp only [beqAlpha, Bool.and_eq_true, beq_iff_eq, ih]
    constructor
    · intro ⟨h0, htl⟩
      funext i
      refine Fin.cases ?_ ?_ i
      · exact h0
      · intro j; exact congrFun htl j
    · intro h; subst h; exact ⟨rfl, rfl⟩

/-- Single-block orthogonal basis polynomials: `e_0 = 1`, `e_1 = 1 + x_0`, `e_2 = 1 + x_1`. -/
def eBlock (a : Fin 3) (x0 x1 : Bool) : Bool :=
  match a with
  | ⟨0, _⟩ => true
  | ⟨1, _⟩ => !x0
  | ⟨2, _⟩ => !x1

/-- Product basis polynomial `E_alpha(x) = prod_{i=0}^{k-1} e_{alpha_i}(x_{2i}, x_{2i+1})`. -/
def eBasis : (k : Nat) → Alpha k → BitVecN (2 * k) → Bool
  | 0, _, _ => true
  | k + 1, α, x =>
    let x0 := x ⟨0, by omega⟩
    let x1 := x ⟨1, by omega⟩
    let rest : BitVecN (2 * k) := fun i => x ⟨i.val + 2, by omega⟩
    eBlock (α ⟨0, Nat.zero_lt_succ k⟩) x0 x1 && eBasis k (tailA α) rest

/-- Pulling back `eBasis k α` along ANY affine map `φ : F_2^s -> F_2^{2k}` has ANF degree <= `wt3 k α`! -/
theorem eBasis_pullback_deg (k s : Nat) (α : Alpha k) (φ : AffMap s (2 * k)) :
    hasDegLe s (wt3 k α) (fun u => eBasis k α (φ.eval u)) := by
  induction k with
  | zero =>
    exact hasDegLe_const s 0 true
  | succ m ih =>
    let φ_rest : AffMap s (2 * m) :=
      { shift := fun i => φ.shift ⟨i.val + 2, by omega⟩
        lin   := fun i => φ.lin ⟨i.val + 2, by omega⟩ }
    have hrest := ih (tailA α) φ_rest
    have hev : ∀ u : BitVecN s,
        eBasis (m + 1) α (φ.eval u) =
          (eBasis m (tailA α) (φ_rest.eval u) &&
           eBlock (α ⟨0, Nat.zero_lt_succ m⟩) (φ.eval u ⟨0, by omega⟩) (φ.eval u ⟨1, by omega⟩)) := by
      intro u
      exact Bool.and_comm _ _
    have hfun : (fun u => eBasis (m + 1) α (φ.eval u)) =
        (fun u => eBasis m (tailA α) (φ_rest.eval u) &&
                  eBlock (α ⟨0, Nat.zero_lt_succ m⟩) (φ.eval u ⟨0, by omega⟩) (φ.eval u ⟨1, by omega⟩)) :=
      funext hev
    rw [hfun]
    simp only [wt3]
    rcases ha : α ⟨0, Nat.zero_lt_succ m⟩ with ⟨v, hv⟩
    match v, hv with
    | 0, _ =>
      simp only [beq_self_eq_true, ↓reduceIte, Nat.zero_add, eBlock, Bool.and_true]
      exact hrest
    | 1, _ =>
      have hne : (⟨1, by decide⟩ == (⟨0, by decide⟩ : Fin 3)) = false := rfl
      simp only [hne, Bool.false_eq_true, ↓reduceIte, eBlock]
      have hnot : (fun u => eBasis m (tailA α) (φ_rest.eval u) && !(φ.eval u ⟨0, by omega⟩)) =
                  (fun u => eBasis m (tailA α) (φ_rest.eval u) &&
                            xor (!(φ.shift ⟨0, by omega⟩)) (dotBool s (φ.lin ⟨0, by omega⟩) u)) := by
        funext u; unfold AffMap.eval
        cases (φ.shift ⟨0, by omega⟩) <;> cases (dotBool s (φ.lin ⟨0, by omega⟩) u) <;> rfl
      rw [hnot, Nat.add_comm 1]
      exact hasDegLe_mul_affine s (wt3 m (tailA α)) (!(φ.shift ⟨0, by omega⟩)) (φ.lin ⟨0, by omega⟩) _ hrest
    | 2, _ =>
      have hne : (⟨2, by decide⟩ == (⟨0, by decide⟩ : Fin 3)) = false := rfl
      simp only [hne, Bool.false_eq_true, ↓reduceIte, eBlock]
      have hnot : (fun u => eBasis m (tailA α) (φ_rest.eval u) && !(φ.eval u ⟨1, by omega⟩)) =
                  (fun u => eBasis m (tailA α) (φ_rest.eval u) &&
                            xor (!(φ.shift ⟨1, by omega⟩)) (dotBool s (φ.lin ⟨1, by omega⟩) u)) := by
        funext u; unfold AffMap.eval
        cases (φ.shift ⟨1, by omega⟩) <;> cases (dotBool s (φ.lin ⟨1, by omega⟩) u) <;> rfl
      rw [hnot, Nat.add_comm 1]
      exact hasDegLe_mul_affine s (wt3 m (tailA α)) (!(φ.shift ⟨1, by omega⟩)) (φ.lin ⟨1, by omega⟩) _ hrest

/-- Single-block 3x3 permutation matrix check (base case k = 1). -/
theorem block_hankel_perm (a b : Fin 3) :
    xor (xor (xor ((!(false && false)) && eBlock a false false && eBlock b false false)
                  ((!(false && true))  && eBlock a false true  && eBlock b false true))
             ((!(true  && false)) && eBlock a true  false && eBlock b true  false))
        ((!(true  && true))  && eBlock a true  true  && eBlock b true  true)
    = (b == dual3 a) := by
  rcases a with ⟨av, ahv⟩; rcases b with ⟨bv, bhv⟩
  match av, ahv, bv, bhv with
  | 0, _, 0, _ => rfl | 0, _, 1, _ => rfl | 0, _, 2, _ => rfl
  | 1, _, 0, _ => rfl | 1, _, 1, _ => rfl | 1, _, 2, _ => rfl
  | 2, _, 0, _ => rfl | 2, _, 1, _ => rfl | 2, _, 2, _ => rfl

/-- Helper: peeling off the first 2 bits in `sumF2 (2 * (m + 1))`. -/
theorem sumF2_two_step (m : Nat) (f : BitVecN (2 * (m + 1)) → Bool) :
    sumF2 (2 * (m + 1)) f =
      xor (xor (sumF2 (2 * m) (fun r => f (consB false (consB false r))))
               (sumF2 (2 * m) (fun r => f (consB false (consB true  r)))))
          (xor (sumF2 (2 * m) (fun r => f (consB true  (consB false r))))
               (sumF2 (2 * m) (fun r => f (consB true  (consB true  r))))) := by
  rfl

/-- KRONECKER-PERMUTATION ORTHOGONALITY THEOREM (for ALL k : Nat!):
    M_{NAND_2^k}(E_alpha, E_beta) = (beta == dual alpha)! -/
theorem nand2_pow_hankel_orthogonal (k : Nat) (α β : Alpha k) :
    sumF2 (2 * k) (fun x => nand2Pow k x && eBasis k α x && eBasis k β x) =
      beqAlpha k β (dualA k α) := by
  induction k with
  | zero =>
    simp [sumF2, nand2Pow, eBasis, beqAlpha]
  | succ m ih =>
    rw [sumF2_two_step]
    let a := α ⟨0, Nat.zero_lt_succ m⟩
    let b := β ⟨0, Nat.zero_lt_succ m⟩
    let c (x0 x1 : Bool) : Bool := (!(x0 && x1)) && eBlock a x0 x1 && eBlock b x0 x1
    have hslice : ∀ x0 x1 : Bool,
        (fun r : BitVecN (2 * m) =>
          nand2Pow (m + 1) (consB x0 (consB x1 r)) &&
          eBasis (m + 1) α (consB x0 (consB x1 r)) &&
          eBasis (m + 1) β (consB x0 (consB x1 r))) =
        (fun r : BitVecN (2 * m) =>
          c x0 x1 && (nand2Pow m r && eBasis m (tailA α) r && eBasis m (tailA β) r)) := by
      intro x0 x1; funext r
      have hr : (fun i : Fin (2 * m) => consB x0 (consB x1 r) ⟨i.val + 2, by omega⟩) = r := by
        funext i; rfl
      simp only [nand2Pow, eBasis, c, a, b, hr]
      have h0 : consB x0 (consB x1 r) ⟨0, by omega⟩ = x0 := rfl
      have h1 : consB x0 (consB x1 r) ⟨1, by omega⟩ = x1 := rfl
      rw [h0, h1]
      cases (!(x0 && x1)) <;> cases (eBlock (α ⟨0, Nat.zero_lt_succ m⟩) x0 x1) <;>
        cases (eBlock (β ⟨0, Nat.zero_lt_succ m⟩) x0 x1) <;>
        cases (nand2Pow m r) <;> cases (eBasis m (tailA α) r) <;> cases (eBasis m (tailA β) r) <;> rfl
    rw [hslice false false, hslice false true, hslice true false, hslice true true]
    rw [sumF2_const_and, sumF2_const_and, sumF2_const_and, sumF2_const_and]
    rw [ih (tailA α) (tailA β)]
    -- Factor out the common RHS factor `S := beqAlpha m (tailA β) (dualA m (tailA α))`!
    have hfact : ∀ c00 c01 c10 c11 S : Bool,
        xor (xor (c00 && S) (c01 && S)) (xor (c10 && S) (c11 && S)) =
          (xor (xor (xor c00 c01) c10) c11 && S) := by
      intro c00 c01 c10 c11 S
      cases S
      · simp
      · simp
    rw [hfact]
    have hblk := block_hankel_perm a b
    change (xor (xor (xor (c false false) (c false true)) (c true false)) (c true true) &&
            beqAlpha m (tailA β) (dualA m (tailA α))) = beqAlpha (m + 1) β (dualA (m + 1) α)
    have hblk' : xor (xor (xor (c false false) (c false true)) (c true false)) (c true true) = (b == dual3 a) := hblk
    rw [hblk']
    rfl

/-- Exact count `sum_{j=0}^d choose(k, j) * 2^j`. -/
def sumChoose2 (k : Nat) : Nat → Nat
  | 0 => 1
  | d + 1 => sumChoose2 k d + choose k (d + 1) * 2 ^ (d + 1)

/-- All `α : Alpha k` of exact weight `j` (in canonical order). -/
def alphasOfWt : (k j : Nat) → List (Alpha k)
  | 0, 0 => [fun i => Fin.elim0 i]
  | 0, _ + 1 => []
  | k + 1, 0 => (alphasOfWt k 0).map (consA ⟨0, by decide⟩)
  | k + 1, j + 1 =>
      (alphasOfWt k j).map (consA ⟨1, by decide⟩) ++
      (alphasOfWt k j).map (consA ⟨2, by decide⟩) ++
      (alphasOfWt k (j + 1)).map (consA ⟨0, by decide⟩)

theorem alphasOfWt_length (k j : Nat) : (alphasOfWt k j).length = choose k j * 2 ^ j := by
  induction k generalizing j with
  | zero =>
    cases j <;> simp [alphasOfWt, choose]
  | succ m ih =>
    cases j with
    | zero =>
      simp [alphasOfWt, choose, ih 0]
    | succ r =>
      simp only [alphasOfWt, List.length_append, List.length_map, ih r, ih (r + 1), choose, Nat.pow_succ]
      rw [Nat.add_mul]
      have h2 : choose m r * (2 ^ r * 2) = choose m r * 2 ^ r + choose m r * 2 ^ r := by
        rw [← Nat.mul_assoc, Nat.mul_two]
      rw [h2]

theorem alphasOfWt_wt3 (k j : Nat) : ∀ α ∈ alphasOfWt k j, wt3 k α = j := by
  induction k generalizing j with
  | zero =>
    cases j with
    | zero =>
      intro α hα; simp [alphasOfWt] at hα; subst hα; rfl
    | succ r =>
      intro α hα; simp [alphasOfWt] at hα
  | succ m ih =>
    cases j with
    | zero =>
      intro α hα
      simp only [alphasOfWt, List.mem_map] at hα
      obtain ⟨α', hmem, rfl⟩ := hα
      have h := ih 0 α' hmem
      unfold wt3
      have h0 : consA ⟨0, by decide⟩ α' ⟨0, Nat.zero_lt_succ m⟩ = ⟨0, by decide⟩ := rfl
      have htl : tailA (consA ⟨0, by decide⟩ α') = α' := rfl
      rw [h0, htl, h]; rfl
    | succ r =>
      intro α hα
      simp only [alphasOfWt, List.mem_append, List.mem_map] at hα
      rcases hα with (⟨α', hmem, rfl⟩ | ⟨α', hmem, rfl⟩) | ⟨α', hmem, rfl⟩
      · have h := ih r α' hmem
        unfold wt3
        have h0 : consA ⟨1, by decide⟩ α' ⟨0, Nat.zero_lt_succ m⟩ = ⟨1, by decide⟩ := rfl
        have htl : tailA (consA ⟨1, by decide⟩ α') = α' := rfl
        rw [h0, htl, h]; change 1 + r = r + 1; omega
      · have h := ih r α' hmem
        unfold wt3
        have h0 : consA ⟨2, by decide⟩ α' ⟨0, Nat.zero_lt_succ m⟩ = ⟨2, by decide⟩ := rfl
        have htl : tailA (consA ⟨2, by decide⟩ α') = α' := rfl
        rw [h0, htl, h]; change 1 + r = r + 1; omega
      · have h := ih (r + 1) α' hmem
        unfold wt3
        have h0 : consA ⟨0, by decide⟩ α' ⟨0, Nat.zero_lt_succ m⟩ = ⟨0, by decide⟩ := rfl
        have htl : tailA (consA ⟨0, by decide⟩ α') = α' := rfl
        rw [h0, htl, h]; simp

theorem consA_inj {k : Nat} {a1 a2 : Fin 3} {α1 α2 : Alpha k}
    (h : consA a1 α1 = consA a2 α2) : a1 = a2 ∧ α1 = α2 := by
  refine ⟨?_, ?_⟩
  · exact congrFun h ⟨0, Nat.zero_lt_succ k⟩
  · funext i; exact congrFun h i.succ

theorem alphasOfWt_nodup (k j : Nat) : (alphasOfWt k j).Nodup := by
  induction k generalizing j with
  | zero =>
    cases j <;> simp [alphasOfWt]
  | succ m ih =>
    cases j with
    | zero =>
      exact nodup_map_of (fun _ _ h => (consA_inj h).2) (ih 0)
    | succ r =>
      simp only [alphasOfWt]
      apply nodup_append_of
      · apply nodup_append_of
        · exact nodup_map_of (fun _ _ h => (consA_inj h).2) (ih r)
        · exact nodup_map_of (fun _ _ h => (consA_inj h).2) (ih r)
        · intro x hx y hy hxy
          rw [List.mem_map] at hx hy
          obtain ⟨_, _, rfl⟩ := hx; obtain ⟨_, _, rfl⟩ := hy
          have h0 := (consA_inj hxy).1
          injection h0 with hv; omega
      · exact nodup_map_of (fun _ _ h => (consA_inj h).2) (ih (r + 1))
      · intro x hx y hy hxy
        rw [List.mem_append, List.mem_map, List.mem_map] at hx
        rw [List.mem_map] at hy
        obtain ⟨_, _, rfl⟩ := hy
        rcases hx with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
        · have h0 := (consA_inj hxy).1; injection h0 with hv; omega
        · have h0 := (consA_inj hxy).1; injection h0 with hv; omega

/-- All `α : Alpha k` with `wt3 k α <= d`. -/
def alphasLeWt (k : Nat) : Nat → List (Alpha k)
  | 0 => alphasOfWt k 0
  | d + 1 => alphasLeWt k d ++ alphasOfWt k (d + 1)

theorem alphasLeWt_length (k d : Nat) : (alphasLeWt k d).length = sumChoose2 k d := by
  induction d with
  | zero => simp [alphasLeWt, sumChoose2, alphasOfWt_length, choose]
  | succ r ih =>
    simp only [alphasLeWt, List.length_append, ih, alphasOfWt_length, sumChoose2]

theorem alphasLeWt_wt3_le (k d : Nat) : ∀ α ∈ alphasLeWt k d, wt3 k α ≤ d := by
  induction d with
  | zero =>
    intro α hα; have := alphasOfWt_wt3 k 0 α hα; omega
  | succ r ih =>
    intro α hα
    rw [alphasLeWt, List.mem_append] at hα
    rcases hα with h1 | h2
    · have := ih α h1; omega
    · have := alphasOfWt_wt3 k (r + 1) α h2; omega

theorem alphasLeWt_nodup (k d : Nat) : (alphasLeWt k d).Nodup := by
  induction d with
  | zero => exact alphasOfWt_nodup k 0
  | succ r ih =>
    rw [alphasLeWt]
    apply nodup_append_of ih (alphasOfWt_nodup k (r + 1))
    intro x hx y hy hxy
    subst hxy
    have h1 := alphasLeWt_wt3_le k r x hx
    have h2 := alphasOfWt_wt3 k (r + 1) x hy
    omega

/-! ## 6. MAIN THEOREMS: All-k Hankel Lower Bound and Exponential (4/5)*(3/2)^{3m} Lower Bound -/

/-- Helper: XOR of `(c i && f (l.get i))` over `i : Fin l.length`, written cleanly by recursion on `l`! -/
def linCombList {α β : Type} : (l : List α) → (BitVecN l.length) → (α → β → Bool) → β → Bool
  | [], _, _, _ => false
  | hd :: tl, c, eval, x =>
    xor (c ⟨0, Nat.zero_lt_succ _⟩ && eval hd x) (linCombList tl (tailB c) eval x)

theorem linCombList_xor {α β : Type} (l : List α) (c1 c2 : BitVecN l.length) (eval : α → β → Bool) (x : β) :
    linCombList l (fun i => xor (c1 i) (c2 i)) eval x =
      xor (linCombList l c1 eval x) (linCombList l c2 eval x) := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    unfold linCombList
    have htl : tailB (fun i : Fin (hd :: tl).length => xor (c1 i) (c2 i)) =
               fun j : Fin tl.length => xor ((tailB c1) j) ((tailB c2) j) := rfl
    rw [htl, ih (tailB c1) (tailB c2)]
    dsimp only
    cases (c1 ⟨0, Nat.zero_lt_succ _⟩) <;> cases (c2 ⟨0, Nat.zero_lt_succ _⟩) <;>
      cases (eval hd x) <;>
      cases (linCombList tl (tailB c1) eval x) <;>
      cases (linCombList tl (tailB c2) eval x) <;> rfl

/-- Pulling back `linCombList (alphasLeWt k d) c (eBasis k)` along any affine map has degree <= d! -/
theorem linCombList_pullback_deg (k d s : Nat) (l : List (Alpha k))
    (hwt : ∀ α ∈ l, wt3 k α ≤ d)
    (c : BitVecN l.length) (φ : AffMap s (2 * k)) :
    hasDegLe s d (fun u => linCombList l c (eBasis k) (φ.eval u)) := by
  induction l with
  | nil => exact hasDegLe_const s d false
  | cons hd tl ih =>
    simp only [linCombList]
    have hhd : hasDegLe s d (fun u => c ⟨0, Nat.zero_lt_succ _⟩ && eBasis k hd (φ.eval u)) :=
      hasDegLe_const_and _ (hasDegLe_mono (hwt hd (List.Mem.head _)) (eBasis_pullback_deg k s hd φ))
    have htl := ih (fun α hα => hwt α (List.Mem.tail _ hα)) (tailB c)
    exact hasDegLe_xor hhd htl

/-- Evaluating the Hankel pairing of `linCombList l c (eBasis k)` against `eBasis k (dualA k (l.get idx))`
    recovers the exact coordinate `c idx` whenever `l` has no duplicates! -/
theorem linCombList_hankel_extract (k : Nat) (l : List (Alpha k)) (hnd : l.Nodup)
    (c : BitVecN l.length) (idx : Fin l.length) :
    sumF2 (2 * k) (fun x => nand2Pow k x && linCombList l c (eBasis k) x &&
                            eBasis k (dualA k (l.get idx)) x) = c idx := by
  -- Helper: when `target ∉ l`, the Hankel pairing against `dualA k target` is identically `false`!
  have hnotmem : ∀ (xs : List (Alpha k)) (target : Alpha k), target ∉ xs →
      ∀ (cs : BitVecN xs.length),
      sumF2 (2 * k) (fun x => nand2Pow k x && linCombList xs cs (eBasis k) x &&
                              eBasis k (dualA k target) x) = false := by
    intro xs
    induction xs with
    | nil =>
      intro target _ cs
      have hz : (fun x => nand2Pow k x && linCombList [] cs (eBasis k) x && eBasis k (dualA k target) x) =
                (fun _ => false) := by funext x; simp [linCombList]
      rw [hz, sumF2_false]
    | cons a as ih_nm =>
      intro target hnm cs
      have hne : a ≠ target := fun h => hnm (h ▸ List.Mem.head _)
      have hnm_tl : target ∉ as := fun h => hnm (List.Mem.tail _ h)
      have hsplit : (fun x => nand2Pow k x && linCombList (a :: as) cs (eBasis k) x && eBasis k (dualA k target) x) =
          (fun x => xor (cs ⟨0, Nat.zero_lt_succ _⟩ && (nand2Pow k x && eBasis k a x && eBasis k (dualA k target) x))
                        (nand2Pow k x && linCombList as (tailB cs) (eBasis k) x && eBasis k (dualA k target) x)) := by
        funext x; simp only [linCombList]
        cases (nand2Pow k x) <;> cases (cs ⟨0, Nat.zero_lt_succ _⟩) <;>
          cases (eBasis k a x) <;> cases (linCombList as (tailB cs) (eBasis k) x) <;>
          cases (eBasis k (dualA k target) x) <;> rfl
      rw [hsplit, sumF2_xor, sumF2_const_and, nand2_pow_hankel_orthogonal, ih_nm target hnm_tl (tailB cs)]
      -- Show beqAlpha k (dualA k target) (dualA k a) = false (since dualA is an involution and a ≠ target)!
      have hbeq_f : beqAlpha k (dualA k target) (dualA k a) = false := by
        cases hb : beqAlpha k (dualA k target) (dualA k a) with
        | false => rfl
        | true =>
          have heq_dual := (beqAlpha_eq_true_iff k (dualA k target) (dualA k a)).mp hb
          have heq : a = target := by
            funext i
            have hi := congrFun heq_dual i
            simp only [dualA] at hi
            rcases ha_i : a i with ⟨av, ahv⟩
            rcases ht_i : target i with ⟨tv, thv⟩
            rw [ha_i, ht_i] at hi
            match tv, thv, av, ahv with
            | 0, _, 0, _ => rfl | 1, _, 1, _ => rfl | 2, _, 2, _ => rfl
            | 0, _, 1, _ => cases hi | 0, _, 2, _ => cases hi
            | 1, _, 0, _ => cases hi | 1, _, 2, _ => cases hi
            | 2, _, 0, _ => cases hi | 2, _, 1, _ => cases hi
          exact absurd heq hne
      rw [hbeq_f, Bool.and_false, Bool.false_xor]
  induction l with
  | nil => exact Fin.elim0 idx
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    have hsplit : (fun x => nand2Pow k x && linCombList (a :: as) c (eBasis k) x &&
                            eBasis k (dualA k ((a :: as).get idx)) x) =
        (fun x => xor (c ⟨0, Nat.zero_lt_succ _⟩ &&
                       (nand2Pow k x && eBasis k a x && eBasis k (dualA k ((a :: as).get idx)) x))
                      (nand2Pow k x && linCombList as (tailB c) (eBasis k) x &&
                       eBasis k (dualA k ((a :: as).get idx)) x)) := by
      funext x; simp only [linCombList]
      cases (nand2Pow k x) <;> cases (c ⟨0, Nat.zero_lt_succ _⟩) <;>
        cases (eBasis k a x) <;> cases (linCombList as (tailB c) (eBasis k) x) <;>
        cases (eBasis k (dualA k ((a :: as).get idx)) x) <;> rfl
    rw [hsplit, sumF2_xor, sumF2_const_and, nand2_pow_hankel_orthogonal]
    refine Fin.cases ?_ ?_ idx
    · -- idx = 0: target = a ∉ as!
      have hget : (a :: as).get (0 : Fin (as.length + 1)) = a := rfl
      rw [hget]
      have hself : beqAlpha k (dualA k a) (dualA k a) = true := (beqAlpha_eq_true_iff k _ _).mpr rfl
      rw [hself, Bool.and_true, hnotmem as a hnd.1 (tailB c), Bool.xor_false]
      rfl
    · intro j
      -- idx = j.succ: target = as.get j ≠ a!
      have hget : (a :: as).get j.succ = as.get j := rfl
      rw [hget]
      have hne : a ≠ as.get j := fun h => hnd.1 (h ▸ List.get_mem as j j.isLt)
      have hbeq_f : beqAlpha k (dualA k (as.get j)) (dualA k a) = false := by
        cases hb : beqAlpha k (dualA k (as.get j)) (dualA k a) with
        | false => rfl
        | true =>
          have heq_dual := (beqAlpha_eq_true_iff k _ _).mp hb
          have heq : a = as.get j := by
            funext i
            have hi := congrFun heq_dual i
            simp only [dualA] at hi
            rcases ha_i : a i with ⟨av, ahv⟩
            rcases ht_i : (as.get j) i with ⟨tv, thv⟩
            rw [ha_i, ht_i] at hi
            match tv, thv, av, ahv with
            | 0, _, 0, _ => rfl | 1, _, 1, _ => rfl | 2, _, 2, _ => rfl
            | 0, _, 1, _ => cases hi | 0, _, 2, _ => cases hi
            | 1, _, 0, _ => cases hi | 1, _, 2, _ => cases hi
            | 2, _, 0, _ => cases hi | 2, _, 1, _ => cases hi
          exact absurd heq hne
      rw [hbeq_f, Bool.and_false, Bool.false_xor]
      exact ih hnd.2 (tailB c) j

/-- The linear feature map for a SINGLE affine subspace `A` of `F_2^n`:
    outputs `choose(2*d, d)` bits encoding the ANF coefficients of `(p o A.param)` on
    all weights in `[A.dim - d, d]` (or all `false` if `A.dim > 2 * d`)! -/
def singleSubFeatures {n : Nat} (d : Nat) (A : AffineSubspace n) (p : BitVecN n → Bool) :
    BitVecN (choose (2 * d) d) :=
  fun idx =>
    if hle : A.dim ≤ 2 * d then
      let w := (vecsOfWt (2 * d) d).get ⟨idx.val, by rw [vecsOfWt_length]; exact idx.isLt⟩
      anfCoeff A.dim (fun u => p (A.param.eval u)) (unpadMask A.dim d hle w)
    else
      false

theorem singleSubFeatures_xor {n : Nat} (d : Nat) (A : AffineSubspace n) (p1 p2 : BitVecN n → Bool) :
    singleSubFeatures d A (fun x => xor (p1 x) (p2 x)) =
      fun idx => xor (singleSubFeatures d A p1 idx) (singleSubFeatures d A p2 idx) := by
  funext idx
  unfold singleSubFeatures
  split
  · exact anfCoeff_xor A.dim (fun u => p1 (A.param.eval u)) (fun u => p2 (A.param.eval u)) _
  · rfl

/-- If `singleSubFeatures d A p = 0` and both `p o A.param` and `q o A.param` have degree <= d,
    then the Hankel pairing `M_{1_A}(p, q) = 0`! -/
theorem single_subspace_hankel_vanish {n : Nat} (d : Nat) (A : AffineSubspace n)
    (p q : BitVecN n → Bool)
    (hp_deg : hasDegLe A.dim d (fun u => p (A.param.eval u)))
    (hq_deg : hasDegLe A.dim d (fun u => q (A.param.eval u)))
    (hzero : singleSubFeatures d A p = fun _ => false) :
    sumF2 n (fun x => A.ind x && p x && q x) = false := by
  have hassoc : (fun x => A.ind x && p x && q x) = (fun x => A.ind x && (p x && q x)) := by
    funext x; exact Bool.and_assoc _ _ _
  rw [hassoc, A.sum_eq]
  apply sumF2_bilinear_vanish A.dim d _ _ _ hq_deg
  intro t hlo
  match Nat.decLt d (wt A.dim t) with
  | isTrue hgt => exact hp_deg t hgt
  | isFalse hgt =>
    -- Here `A.dim <= wt A.dim t + d` AND `wt A.dim t <= d`, so `A.dim <= 2 * d`!
    have hle_dim : A.dim ≤ 2 * d := by omega
    have hhi : wt A.dim t ≤ d := by omega
    let w := padMask A.dim d t
    have hw_wt : wt (2 * d) w = d := wt_padMask A.dim d hle_dim t hlo hhi
    have hw_mem : w ∈ vecsOfWt (2 * d) d := mem_vecsOfWt (2 * d) d w hw_wt
    obtain ⟨idx_fin, hget⟩ := List.mem_iff_get.mp hw_mem
    let idx : Fin (choose (2 * d) d) := ⟨idx_fin.val, by rw [← vecsOfWt_length]; exact idx_fin.isLt⟩
    have hz_i := congrFun hzero idx
    simp only [singleSubFeatures, hle_dim, ↓reduceDIte] at hz_i
    have hget' : (vecsOfWt (2 * d) d).get ⟨idx.val, by rw [vecsOfWt_length]; exact idx.isLt⟩ = w := hget
    rw [hget', unpad_padMask] at hz_i
    exact hz_i

/-- Concatenated feature map for a list of `R` affine subspaces: maps `p` into `R * choose(2*d, d)` bits! -/
def allSubFeatures {n : Nat} (d : Nat) (subs : List (AffineSubspace n)) (p : BitVecN n → Bool) :
    BitVecN (subs.length * choose (2 * d) d) :=
  fun idx =>
    if hpos : choose (2 * d) d > 0 then
      have hlt_sub : idx.val / choose (2 * d) d < subs.length := by
        apply Nat.div_lt_of_lt_mul
        exact Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_comm _ _)
      let subIdx : Fin subs.length := ⟨idx.val / choose (2 * d) d, hlt_sub⟩
      let bitIdx : Fin (choose (2 * d) d) := ⟨idx.val % choose (2 * d) d, Nat.mod_lt _ hpos⟩
      singleSubFeatures d (subs.get subIdx) p bitIdx
    else
      false

theorem allSubFeatures_xor {n : Nat} (d : Nat) (subs : List (AffineSubspace n)) (p1 p2 : BitVecN n → Bool) :
    allSubFeatures d subs (fun x => xor (p1 x) (p2 x)) =
      fun idx => xor (allSubFeatures d subs p1 idx) (allSubFeatures d subs p2 idx) := by
  funext idx
  unfold allSubFeatures
  split
  · exact congrFun (singleSubFeatures_xor d _ p1 p2) _
  · rfl

theorem choose_two_mul_pos (d : Nat) : choose (2 * d) d > 0 := by
  rw [← vecsOfWt_length]
  have hmem : (fun i : Fin (2 * d) => decide (i.val < d)) ∈ vecsOfWt (2 * d) d := by
    apply mem_vecsOfWt
    rw [wt_prefix_decide]
    omega
  exact List.length_pos_of_mem hmem

/-- MAIN HANKEL LOWER BOUND THEOREM (FOR ALL k, d : Nat AND ALL R-SUBSPACE DECOMPOSITIONS!):
    If `subs` is ANY list of affine subspaces of `F_2^{2k}` summing mod 2 to `NAND_2^{.k}`, then
      sum_{j=0}^d choose(k, j) * 2^j <= subs.length * choose(2*d, d)! -/
theorem nand2_pow_rank_lower_bound (k d : Nat)
    (subs : List (AffineSubspace (2 * k)))
    (heq : ∀ x : BitVecN (2 * k), nand2Pow k x = xorFuns (subs.map AffineSubspace.ind) x) :
    sumChoose2 k d ≤ subs.length * choose (2 * d) d := by
  let L := alphasLeWt k d
  have hlenL : L.length = sumChoose2 k d := alphasLeWt_length k d
  rw [← hlenL]
  -- Define the composite map Φ ∘ Ψ : BitVecN L.length -> BitVecN (subs.length * choose(2*d, d))
  let ΦΨ : BitVecN L.length → BitVecN (subs.length * choose (2 * d) d) :=
    fun c => allSubFeatures d subs (linCombList L c (eBasis k))
  apply bitVecN_inj_le ΦΨ
  intro c1 c2 hsame
  -- Set c := c1 xor c2; then ΦΨ c = 0!
  let c : BitVecN L.length := fun i => xor (c1 i) (c2 i)
  have hp_xor : linCombList L c (eBasis k) =
      fun x => xor (linCombList L c1 (eBasis k) x) (linCombList L c2 (eBasis k) x) := by
    funext x; exact linCombList_xor L c1 c2 (eBasis k) x
  have hzero_all : allSubFeatures d subs (linCombList L c (eBasis k)) = fun _ => false := by
    rw [hp_xor, allSubFeatures_xor]
    funext idx
    have hidx := congrFun hsame idx
    change xor (ΦΨ c1 idx) (ΦΨ c2 idx) = false
    rw [hidx, Bool.xor_self]
  -- Extract that `singleSubFeatures d A (linCombList L c (eBasis k)) = 0` for EVERY A in subs!
  have hzero_each : ∀ A ∈ subs, singleSubFeatures d A (linCombList L c (eBasis k)) = fun _ => false := by
    intro A hA
    obtain ⟨si, rfl⟩ := List.mem_iff_get.mp hA
    funext bi
    have hpos := choose_two_mul_pos d
    let C := choose (2 * d) d
    have hlt : si.val * C + bi.val < subs.length * C := by
      have h1 : si.val + 1 ≤ subs.length := si.isLt
      have h2 : (si.val + 1) * C ≤ subs.length * C := Nat.mul_le_mul_right C h1
      rw [Nat.add_mul, Nat.one_mul] at h2
      have h3 : bi.val < C := bi.isLt
      omega
    have hz := congrFun hzero_all ⟨si.val * C + bi.val, hlt⟩
    simp only [allSubFeatures, hpos, ↓reduceDIte] at hz
    have hdiv : (si.val * C + bi.val) / C = si.val := by
      rw [Nat.mul_comm si.val C, Nat.mul_add_div hpos, Nat.div_eq_of_lt bi.isLt, Nat.add_zero]
    have hmod : (si.val * C + bi.val) % C = bi.val := by
      rw [Nat.mul_comm si.val C, Nat.mul_add_mod, Nat.mod_eq_of_lt bi.isLt]
    have hlt_div : (si.val * C + bi.val) / C < subs.length := by rw [hdiv]; exact si.isLt
    have hsub_eq : subs.get ⟨(si.val * C + bi.val) / C, hlt_div⟩ = subs.get si := by
      congr 1; apply Fin.ext; exact hdiv
    have hbi_eq : (⟨(si.val * C + bi.val) % C, Nat.mod_lt _ hpos⟩ : Fin C) = bi := by
      apply Fin.ext; exact hmod
    rw [hsub_eq, hbi_eq] at hz
    exact hz
  -- Now for EVERY idx : Fin L.length, show c idx = false (so c1 idx = c2 idx)!
  funext idx
  have hci : c idx = false := by
    rw [← linCombList_hankel_extract k L (alphasLeWt_nodup k d) c idx]
    let p := linCombList L c (eBasis k)
    let q := eBasis k (dualA k (L.get idx))
    have hfun : (fun x => nand2Pow k x && p x && q x) =
                xorFuns (subs.map fun A => fun x => A.ind x && p x && q x) := by
      funext x
      rw [heq x]
      -- Distribute `(&& p x && q x)` across `xorFuns`!
      have hdist : ∀ (ls : List (AffineSubspace (2 * k))),
          (xorFuns (ls.map AffineSubspace.ind) x && p x && q x) =
          xorFuns (ls.map fun A => fun y => A.ind y && p y && q y) x := by
        intro ls
        induction ls with
        | nil => simp [xorFuns]
        | cons hd tl ih_l =>
          simp only [List.map_cons, xorFuns, List.foldr] at ih_l ⊢
          rw [← ih_l]
          cases (hd.ind x) <;> cases (tl.map AffineSubspace.ind |>.foldr (fun f acc => xor (f x) acc) false) <;>
            cases (p x) <;> cases (q x) <;> rfl
      exact hdist subs
    rw [hfun, sumF2_xorFuns]
    -- Every single term in `subs` has Hankel pairing `false` by `single_subspace_hankel_vanish`!
    have hall_f : ∀ A ∈ subs, sumF2 (2 * k) (fun x => A.ind x && p x && q x) = false := by
      intro A hA
      apply single_subspace_hankel_vanish d A p q
      · exact linCombList_pullback_deg k d A.dim L (alphasLeWt_wt3_le k d) c A.param
      · have hq_wt : wt3 k (dualA k (L.get idx)) ≤ d := by
          rw [wt3_dualA]; exact alphasLeWt_wt3_le k d (L.get idx) (List.get_mem L idx idx.isLt)
        exact hasDegLe_mono hq_wt (eBasis_pullback_deg k A.dim (dualA k (L.get idx)) A.param)
      · exact hzero_each A hA
    -- Fold XOR of all `false`s is `false`!
    have hfold_f : ∀ (ls : List (AffineSubspace (2 * k))),
        (∀ A ∈ ls, sumF2 (2 * k) (fun x => A.ind x && p x && q x) = false) →
        (ls.map fun A => fun x => A.ind x && p x && q x).foldr (fun f acc => xor (sumF2 (2 * k) f) acc) false = false := by
      intro ls hls
      induction ls with
      | nil => rfl
      | cons hd tl ih_f =>
        simp only [List.map_cons, List.foldr]
        rw [hls hd (List.Mem.head _), ih_f (fun A hA => hls A (List.Mem.tail _ hA))]
        rfl
    exact hfold_f subs hall_f
  change xor (c1 idx) (c2 idx) = false at hci
  cases h1 : c1 idx <;> cases h2 : c2 idx
  · rfl
  · rw [h1, h2] at hci; contradiction
  · rw [h1, h2] at hci; contradiction
  · rfl

/-! ## 7. Explicit Pure-Nat Exponential Corollary: `4 * 3^(3m) <= 5 * 2^(3m) * R` for ALL `m >= 1` -/

/-- Exact binomial identities for `choose (2*(m+1)) (m+1)` and `choose (3*(m+1)) (m+1)`. -/
theorem choose_succ_mul (n k : Nat) :
    (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ r => simp [choose]
  | succ m ih =>
    cases k with
    | zero =>
      have h1 : ∀ t : Nat, choose t 1 = t := by
        intro t; induction t with | zero => rfl | succ r ihr => simp [choose, ihr]; omega
      rw [h1 (m + 2)]; simp [choose]
    | succ r =>
      have hrec : choose (m + 2) (r + 2) = choose (m + 1) (r + 1) + choose (m + 1) (r + 2) := rfl
      rw [hrec, Nat.mul_add]
      have hA := ih r
      have hB := ih (r + 1)
      have hC : choose (m + 1) (r + 1) = choose m r + choose m (r + 1) := rfl
      have hstep : (r + 2) * choose (m + 1) (r + 1) = (r + 1) * choose (m + 1) (r + 1) + choose (m + 1) (r + 1) := by
        rw [show r + 2 = (r + 1) + 1 from rfl, Nat.add_mul, Nat.one_mul]
      rw [hstep, hA, hB]
      have hmul : (m + 1) * choose m r + choose (m + 1) (r + 1) + (m + 1) * choose m (r + 1) =
                  (m + 2) * choose (m + 1) (r + 1) := by
        have h1 : (m + 1) * choose (m + 1) (r + 1) = (m + 1) * choose m r + (m + 1) * choose m (r + 1) := by
          rw [hC, Nat.mul_add]
        have h2 : (m + 2) * choose (m + 1) (r + 1) = (m + 1) * choose (m + 1) (r + 1) + choose (m + 1) (r + 1) := by
          rw [show m + 2 = (m + 1) + 1 from rfl, Nat.add_mul, Nat.one_mul]
        rw [h2, h1]
        omega
      exact hmul

theorem choose_symm_mul (n k : Nat) (hk : k ≤ n) :
    (n - k + 1) * choose (n + 1) k = (n + 1) * choose n k := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ m ih =>
    cases k with
    | zero => simp [choose]
    | succ r =>
      have hrec : choose (m + 2) (r + 1) = choose (m + 1) r + choose (m + 1) (r + 1) := rfl
      have hr : r ≤ m := by omega
      have hA := ih r (by omega)
      have hB := choose_succ_mul (m + 1) r
      have hC := choose_succ_mul m r
      -- Multiply hrec by (m + 1 - r + 1) and compare with (m + 2) * choose (m + 1) (r + 1)!
      -- Even simpler: (m + 1 - r) * choose (m + 1) r = (r + 1) * choose (m + 1) (r + 1) via hA & hC!
      have hdiag : (r + 1) * choose (m + 1) (r + 1) = (m + 1) * choose m r := hC
      have hdiag2 : (m + 1 - r) * choose (m + 1) r = (m + 1) * choose m r := by
        have : m - r + 1 = m + 1 - r := by omega
        rw [← this]; exact hA
      have heq_sub : (m + 1 - r) * choose (m + 1) r = (r + 1) * choose (m + 1) (r + 1) := by
        rw [hdiag2, hdiag]
      -- Now: (m + 1 - r + 1) * choose (m + 2) (r + 1) = (m + 2 - r) * choose (m + 1) r + (m + 2 - r) * choose (m + 1) (r + 1)
      -- Wait: (m + 2) * choose (m + 1) (r + 1) = (r + 1) * choose (m + 1) (r + 1) + (m + 1 - r) * choose (m + 1) (r + 1)
      --   = (m + 1 - r) * choose (m + 1) r + (m + 1 - r) * choose (m + 1) (r + 1) ... off by 1!
      -- Ah: choose_symm_mul is `(n + 1 - k) * choose (n + 1) k = (n + 1) * choose n k`!
      -- Check: (n - k + 1) = (n + 1 - k) when k ≤ n! For n = m + 1, k = r + 1: n - k + 1 = m - r + 1 = m + 1 - r!
      have hsub1 : (m + 1) - (r + 1) + 1 = m + 1 - r := by omega
      rw [hsub1, hrec, Nat.mul_add, heq_sub]
      have hsum : (r + 1) + (m + 1 - r) = m + 2 := by omega
      rw [← Nat.add_mul, hsum]

theorem choose_2m_step (m : Nat) :
    (m + 1) * choose (2 * (m + 1)) (m + 1) = 2 * (2 * m + 1) * choose (2 * m) m := by
  have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
  rw [h1, choose_succ_mul (2 * m + 1) m]
  have h2 := choose_symm_mul (2 * m) m (by omega)
  have h3 : 2 * m - m + 1 = m + 1 := by omega
  rw [h3] at h2
  -- (m + 1) * choose (2m + 1) m = (2m + 1) * choose (2m) m!
  -- Wait: h1 gave (m + 1) * choose (2m + 2) (m + 1) = (2m + 2) * choose (2m + 1) m!
  -- Multiply both sides by (m + 1) to eliminate fraction cleanly!
  have hpos : m + 1 > 0 := Nat.succ_pos m
  apply Nat.eq_of_mul_eq_mul_left hpos
  have hlhs : (m + 1) * ((2 * m + 1 + 1) * choose (2 * m + 1) m) =
              (2 * m + 2) * ((m + 1) * choose (2 * m + 1) m) := by
    have : 2 * m + 1 + 1 = 2 * m + 2 := by omega
    rw [this, ← Nat.mul_assoc, Nat.mul_comm (m + 1) (2 * m + 2), Nat.mul_assoc]
  rw [hlhs, h2]
  have hrhs : (2 * m + 2) * ((2 * m + 1) * choose (2 * m) m) =
              (m + 1) * (2 * (2 * m + 1) * choose (2 * m) m) := by
    have h2m : 2 * m + 2 = (m + 1) * 2 := by omega
    rw [h2m, Nat.mul_assoc, Nat.mul_assoc]
  exact hrhs

theorem choose_3m_step (m : Nat) :
    2 * (m + 1) * (2 * m + 1) * choose (3 * (m + 1)) (m + 1) =
      3 * (3 * m + 2) * (3 * m + 1) * choose (3 * m) m := by
  have h3 : 3 * (m + 1) = (3 * m + 2) + 1 := by omega
  rw [h3]
  have hA := choose_succ_mul (3 * m + 2) m
  have hB := choose_symm_mul (3 * m + 1) m (by omega)
  have hC := choose_symm_mul (3 * m) m (by omega)
  have hB' : (2 * m + 2) * choose (3 * m + 2) m = (3 * m + 2) * choose (3 * m + 1) m := by
    have hsub : 3 * m + 1 - m + 1 = 2 * m + 2 := by omega
    rw [← hsub]; exact hB
  have hC' : (2 * m + 1) * choose (3 * m + 1) m = (3 * m + 1) * choose (3 * m) m := by
    have hsub : 3 * m - m + 1 = 2 * m + 1 := by omega
    rw [← hsub]; exact hC
  -- Chain hA, hB', hC' cleanly:
  -- LHS = 2 * (2m + 1) * ((m + 1) * choose (3m+3) (m+1)) = 2 * (2m + 1) * (3m + 3) * choose (3m+2) m
  --     = 3 * (2m + 1) * ((2m + 2) * choose (3m+2) m)      [since 2*(3m+3) = 3*(2m+2)!]
  --     = 3 * (3m + 2) * ((2m + 1) * choose (3m+1) m)
  --     = 3 * (3m + 2) * (3m + 1) * choose (3m) m!!
  have hstep1 : 2 * (m + 1) * (2 * m + 1) * choose (3 * m + 2 + 1) (m + 1) =
                2 * (2 * m + 1) * ((m + 1) * choose (3 * m + 2 + 1) (m + 1)) := by
    rw [Nat.mul_assoc 2 (m + 1), Nat.mul_comm (m + 1) (2 * m + 1), ← Nat.mul_assoc 2, Nat.mul_assoc]
  rw [hstep1, hA]
  have hstep2 : 2 * (2 * m + 1) * ((3 * m + 2 + 1) * choose (3 * m + 2) m) =
                3 * (2 * m + 1) * ((2 * m + 2) * choose (3 * m + 2) m) := by
    have h6 : 2 * (3 * m + 2 + 1) = 3 * (2 * m + 2) := by omega
    calc 2 * (2 * m + 1) * ((3 * m + 2 + 1) * choose (3 * m + 2) m)
      _ = (2 * m + 1) * (2 * (3 * m + 2 + 1) * choose (3 * m + 2) m) := by
            rw [Nat.mul_comm 2 (2 * m + 1), Nat.mul_assoc, ← Nat.mul_assoc 2]
      _ = (2 * m + 1) * (3 * (2 * m + 2) * choose (3 * m + 2) m) := by rw [h6]
      _ = 3 * (2 * m + 1) * ((2 * m + 2) * choose (3 * m + 2) m) := by
            rw [Nat.mul_assoc 3 (2 * m + 2), ← Nat.mul_assoc (2 * m + 1) 3, Nat.mul_comm (2 * m + 1) 3, Nat.mul_assoc]
  rw [hstep2, hB']
  have hstep3 : 3 * (2 * m + 1) * ((3 * m + 2) * choose (3 * m + 1) m) =
                3 * (3 * m + 2) * ((2 * m + 1) * choose (3 * m + 1) m) := by
    rw [Nat.mul_assoc 3 (2 * m + 1), ← Nat.mul_assoc (2 * m + 1) (3 * m + 2),
        Nat.mul_comm (2 * m + 1) (3 * m + 2), Nat.mul_assoc (3 * m + 2), ← Nat.mul_assoc 3]
  rw [hstep3, hC', ← Nat.mul_assoc]

private theorem key_exp_poly_step (m : Nat) :
    54 * m * (2 * m + 1) * (2 * m + 1) * (12 * m + 13) ≤
      24 * (m + 1) * (12 * m + 1) * (3 * m + 2) * (3 * m + 1) := by
  let m2 := m * m
  let m3 := m2 * m
  let m4 := m3 * m
  have hq1 : (2 * m + 1) * (2 * m + 1) = 4 * m2 + 4 * m + 1 := by
    change (2 * m + 1) * (2 * m + 1) = 4 * (m * m) + 4 * m + 1
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    have h4 : 2 * m * (2 * m) = 4 * (m * m) := by
      calc 2 * m * (2 * m) = (2 * 2) * (m * m) := by ac_rfl
        _ = 4 * (m * m) := rfl
    rw [h4]; omega
  have hq2 : (4 * m2 + 4 * m + 1) * (12 * m + 13) = 48 * m3 + 100 * m2 + 64 * m + 13 := by
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul]
    have a1 : 4 * m2 * (12 * m) = 48 * m3 := by
      change 4 * m2 * (12 * m) = (4 * 12) * (m2 * m); ac_rfl
    have a2 : 4 * m2 * 13 = 52 * m2 := by
      calc 4 * m2 * 13 = (4 * 13) * m2 := by ac_rfl
        _ = 52 * m2 := rfl
    have a3 : 4 * m * (12 * m) = 48 * m2 := by
      change 4 * m * (12 * m) = (4 * 12) * (m * m); ac_rfl
    have a4 : 4 * m * 13 = 52 * m := by omega
    rw [a1, a2, a3, a4]; omega
  have hLHS : 54 * m * (2 * m + 1) * (2 * m + 1) * (12 * m + 13) =
      2592 * m4 + 5400 * m3 + 3456 * m2 + 702 * m := by
    rw [Nat.mul_assoc (54 * m) (2 * m + 1), hq1, Nat.mul_assoc (54 * m), hq2]
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
    have b1 : 54 * m * (48 * m3) = 2592 * m4 := by
      change 54 * m * (48 * m3) = (54 * 48) * (m3 * m); ac_rfl
    have b2 : 54 * m * (100 * m2) = 5400 * m3 := by
      change 54 * m * (100 * m2) = (54 * 100) * (m2 * m); ac_rfl
    have b3 : 54 * m * (64 * m) = 3456 * m2 := by
      change 54 * m * (64 * m) = (54 * 64) * (m * m); ac_rfl
    have b4 : 54 * m * 13 = 702 * m := by omega
    rw [b1, b2, b3, b4]
  have hr1 : (m + 1) * (12 * m + 1) = 12 * m2 + 13 * m + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    have : m * (12 * m) = 12 * m2 := by change m * (12 * m) = 12 * (m * m); ac_rfl
    rw [this]; omega
  have hr2 : (3 * m + 2) * (3 * m + 1) = 9 * m2 + 9 * m + 2 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one]
    have : 3 * m * (3 * m) = 9 * m2 := by change 3 * m * (3 * m) = (3 * 3) * (m * m); ac_rfl
    rw [this]; omega
  have hr3 : (12 * m2 + 13 * m + 1) * (9 * m2 + 9 * m + 2) =
      108 * m4 + 225 * m3 + 150 * m2 + 35 * m + 2 := by
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.one_mul]
    have c1 : 12 * m2 * (9 * m2) = 108 * m4 := by
      change 12 * (m * m) * (9 * (m * m)) = (12 * 9) * (m * m * m * m); ac_rfl
    have c2 : 12 * m2 * (9 * m) = 108 * m3 := by
      change 12 * m2 * (9 * m) = (12 * 9) * (m2 * m); ac_rfl
    have c3 : 12 * m2 * 2 = 24 * m2 := by
      calc 12 * m2 * 2 = (12 * 2) * m2 := by ac_rfl
        _ = 24 * m2 := rfl
    have c4 : 13 * m * (9 * m2) = 117 * m3 := by
      change 13 * m * (9 * m2) = (13 * 9) * (m2 * m); ac_rfl
    have c5 : 13 * m * (9 * m) = 117 * m2 := by
      change 13 * m * (9 * m) = (13 * 9) * (m * m); ac_rfl
    have c6 : 13 * m * 2 = 26 * m := by omega
    rw [c1, c2, c3, c4, c5, c6]; omega
  have hRHS : 24 * (m + 1) * (12 * m + 1) * (3 * m + 2) * (3 * m + 1) =
      2592 * m4 + 5400 * m3 + 3600 * m2 + 840 * m + 48 := by
    have hgrp : 24 * (m + 1) * (12 * m + 1) * (3 * m + 2) * (3 * m + 1) =
        24 * (((m + 1) * (12 * m + 1)) * ((3 * m + 2) * (3 * m + 1))) := by ac_rfl
    rw [hgrp, hr1, hr2, hr3]
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
    have d1 : 24 * (108 * m4) = 2592 * m4 := by rw [← Nat.mul_assoc]
    have d2 : 24 * (225 * m3) = 5400 * m3 := by rw [← Nat.mul_assoc]
    have d3 : 24 * (150 * m2) = 3600 * m2 := by rw [← Nat.mul_assoc]
    have d4 : 24 * (35 * m) = 840 * m := by rw [← Nat.mul_assoc]
    rw [d1, d2, d3, d4]
  rw [hLHS, hRHS]
  omega

/-- Pure-Nat Induction: for ALL `m >= 1`,
      4 * (12*m + 1) * 27^m * choose(2m, m) <= 5 * (12*m) * 16^m * choose(3m, m)! -/
theorem key_exp_ineq (m : Nat) (hm : m ≥ 1) :
    4 * (12 * m + 1) * 27 ^ m * choose (2 * m) m ≤
      5 * (12 * m) * 16 ^ m * choose (3 * m) m := by
  induction m with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero =>
      -- Base case m = 1: 4 * 13 * 27 * 2 = 2808 <= 5 * 12 * 16 * 3 = 2880!
      decide
    | succ k =>
      let m := k + 1
      have hih : 4 * (12 * m + 1) * 27 ^ m * choose (2 * m) m ≤
                 5 * (12 * m) * 16 ^ m * choose (3 * m) m := ih (by omega)
      have hpos : m * (m + 1) * (2 * m + 1) * (12 * m + 1) > 0 := by
        have h0 : m > 0 := by omega
        have h1 : m + 1 > 0 := by omega
        have h2 : 2 * m + 1 > 0 := by omega
        have h3 : 12 * m + 1 > 0 := by omega
        exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h0 h1) h2) h3
      apply Nat.le_of_mul_le_mul_left _ hpos
      have h2m := choose_2m_step m
      have h3m := choose_3m_step m
      have h13 : 12 * (m + 1) + 1 = 12 * m + 13 := by omega
      have hL : (m * (m + 1) * (2 * m + 1) * (12 * m + 1)) *
                  (4 * (12 * (m + 1) + 1) * 27 ^ (m + 1) * choose (2 * (m + 1)) (m + 1)) =
                (54 * m * (2 * m + 1) * (2 * m + 1) * (12 * m + 13)) *
                  (4 * (12 * m + 1) * 27 ^ m * choose (2 * m) m) := by
        rw [Nat.pow_succ, h13]
        calc (m * (m + 1) * (2 * m + 1) * (12 * m + 1)) *
               (4 * (12 * m + 13) * (27 ^ m * 27) * choose (2 * (m + 1)) (m + 1))
          _ = (m * (2 * m + 1) * (12 * m + 13) * 27) * (4 * (12 * m + 1) * 27 ^ m) *
                ((m + 1) * choose (2 * (m + 1)) (m + 1)) := by ac_rfl
          _ = (m * (2 * m + 1) * (12 * m + 13) * 27) * (4 * (12 * m + 1) * 27 ^ m) *
                (2 * (2 * m + 1) * choose (2 * m) m) := by rw [h2m]
          _ = ((2 * 27) * m * (2 * m + 1) * (2 * m + 1) * (12 * m + 13)) *
                (4 * (12 * m + 1) * 27 ^ m * choose (2 * m) m) := by ac_rfl
          _ = (54 * m * (2 * m + 1) * (2 * m + 1) * (12 * m + 13)) *
                (4 * (12 * m + 1) * 27 ^ m * choose (2 * m) m) := by rfl
      have hR : (m * (m + 1) * (2 * m + 1) * (12 * m + 1)) *
                  (5 * (12 * (m + 1)) * 16 ^ (m + 1) * choose (3 * (m + 1)) (m + 1)) =
                (24 * (m + 1) * (12 * m + 1) * (3 * m + 2) * (3 * m + 1)) *
                  (5 * (12 * m) * 16 ^ m * choose (3 * m) m) := by
        rw [Nat.pow_succ]
        have h16 : 16 ^ m * 16 = 16 ^ m * (8 * 2) := rfl
        rw [h16]
        calc (m * (m + 1) * (2 * m + 1) * (12 * m + 1)) *
               (5 * (12 * (m + 1)) * (16 ^ m * (8 * 2)) * choose (3 * (m + 1)) (m + 1))
          _ = (8 * (m + 1) * (12 * m + 1)) * (5 * (12 * m) * 16 ^ m) *
                (2 * (m + 1) * (2 * m + 1) * choose (3 * (m + 1)) (m + 1)) := by ac_rfl
          _ = (8 * (m + 1) * (12 * m + 1)) * (5 * (12 * m) * 16 ^ m) *
                (3 * (3 * m + 2) * (3 * m + 1) * choose (3 * m) m) := by rw [h3m]
          _ = ((8 * 3) * (m + 1) * (12 * m + 1) * (3 * m + 2) * (3 * m + 1)) *
                (5 * (12 * m) * 16 ^ m * choose (3 * m) m) := by ac_rfl
          _ = (24 * (m + 1) * (12 * m + 1) * (3 * m + 2) * (3 * m + 1)) *
                (5 * (12 * m) * 16 ^ m * choose (3 * m) m) := by rfl
      rw [hL, hR]
      exact Nat.mul_le_mul (key_exp_poly_step m) hih

theorem sumChoose2_ge_top_term (k d : Nat) :
    choose k d * 2 ^ d ≤ sumChoose2 k d := by
  cases d with
  | zero => simp [sumChoose2, choose]
  | succ r => simp [sumChoose2]

/-- MAIN EXPONENTIAL COROLLARY (ALL m >= 1, ZERO SORRY, ZERO MATHLIB):
    For EVERY m >= 1 and EVERY decomposition of disjoint 2-CNF `NAND_2^{.(3m)}`
    (on `6m` variables) into `R` affine subspaces of `F_2^{6m}`:
      4 * 3^(3*m) <= 5 * 2^(3*m) * R      (i.e. R >= (4/5) * (3/2)^(3*m) = (4/5) * 1.5^{3m})! -/
theorem nand2_pow_exponential_lower_bound (m : Nat) (hm : m ≥ 1)
    (subs : List (AffineSubspace (2 * (3 * m))))
    (heq : ∀ x : BitVecN (2 * (3 * m)), nand2Pow (3 * m) x = xorFuns (subs.map AffineSubspace.ind) x) :
    4 * 3 ^ (3 * m) ≤ 5 * 2 ^ (3 * m) * subs.length := by
  have hrank := nand2_pow_rank_lower_bound (3 * m) m subs heq
  have htop := sumChoose2_ge_top_term (3 * m) m
  have hcomb : choose (3 * m) m * 2 ^ m ≤ subs.length * choose (2 * m) m :=
    Nat.le_trans htop hrank
  have hexp := key_exp_ineq m hm
  have h12m : 12 * m > 0 := by omega
  have hstep1 : (12 * m) * (4 * 27 ^ m * choose (2 * m) m) ≤
                (12 * m) * (5 * 16 ^ m * choose (3 * m) m) := by
    have hle1 : (12 * m) * (4 * 27 ^ m * choose (2 * m) m) ≤
                4 * (12 * m + 1) * 27 ^ m * choose (2 * m) m := by
      have : 4 * (12 * m) * 27 ^ m * choose (2 * m) m ≤ 4 * (12 * m + 1) * 27 ^ m * choose (2 * m) m :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (Nat.le_succ _)))
      calc (12 * m) * (4 * 27 ^ m * choose (2 * m) m)
        _ = 4 * (12 * m) * 27 ^ m * choose (2 * m) m := by ac_rfl
        _ ≤ 4 * (12 * m + 1) * 27 ^ m * choose (2 * m) m := this
    have hEq2 : (12 * m) * (5 * 16 ^ m * choose (3 * m) m) = 5 * (12 * m) * 16 ^ m * choose (3 * m) m := by
      ac_rfl
    rw [hEq2]
    exact Nat.le_trans hle1 hexp
  have hcancel12 : 4 * 27 ^ m * choose (2 * m) m ≤ 5 * 16 ^ m * choose (3 * m) m :=
    Nat.le_of_mul_le_mul_left hstep1 h12m
  have h27 : 27 ^ m = 3 ^ (3 * m) := by
    rw [Nat.pow_mul]
  have h16 : 16 ^ m = 2 ^ (3 * m) * 2 ^ m := by
    rw [Nat.pow_mul, ← Nat.mul_pow]
  rw [h27, h16] at hcancel12
  have hmul5 := Nat.mul_le_mul_left (5 * 2 ^ (3 * m)) hcomb
  have hchain : choose (2 * m) m * (4 * 3 ^ (3 * m)) ≤ choose (2 * m) m * (5 * 2 ^ (3 * m) * subs.length) := by
    calc choose (2 * m) m * (4 * 3 ^ (3 * m))
      _ = 4 * 3 ^ (3 * m) * choose (2 * m) m := Nat.mul_comm _ _
      _ ≤ 5 * (2 ^ (3 * m) * 2 ^ m) * choose (3 * m) m := hcancel12
      _ = 5 * 2 ^ (3 * m) * (choose (3 * m) m * 2 ^ m) := by ac_rfl
      _ ≤ 5 * 2 ^ (3 * m) * (subs.length * choose (2 * m) m) := hmul5
      _ = choose (2 * m) m * (5 * 2 ^ (3 * m) * subs.length) := by ac_rfl
  exact Nat.le_of_mul_le_mul_left hchain (choose_two_mul_pos m)

end PnpFrontiers.HankelExponentialLowerBound

