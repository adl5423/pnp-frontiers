/-
  ConjectureQBridge.lean

  Machine-checked formalization (zero Mathlib, zero sorry, zero custom axioms)
  of the complete algebraic & Fourier bridge completing our proof of Conjecture Q
  (truly exponential 2^{\Omega(n)} lower bound for unrestricted depth-4
  Sigma-Pi-Sigma-Pi_2(F_2) circuits computing EXACT_d):

    1. `quadPoly_polar_bilinear` & `quadPoly_polar_symm`:
       The polarization B_Q(x, y) := Q(x xor y) xor Q(x) xor Q(y) xor Q(0) of
       every degree-<=2 polynomial Q : QuadPoly n is symmetric and F_2-bilinear.
    2. `quad_variety_cauchy_schwarz`:
       Pure-Nat Fourier + Cauchy-Schwarz inequality for ANY quadratic variety
       V = {Q_1 = ... = Q_t = 0} on F_2^n:
         |V|^2 * 2^t <= 2^n * K_rad_F2(Q),
       where K_rad_F2(Q) = sum_{lambda in F_2^t} |ker_{F_2}(B_{lambda . Q})|.
    3. `f2_to_f4_analytic_rank_lift`:
       Pure-Nat field-extension lift from F_2 to F_4 = F_2[omega] (omega^2 = omega + 1):
         (K_rad_F2(Q))^4 <= 4^(t + n) * K_rad_F4(Q),
       i.e. AR_{F_4}(T_{F_4}) <= 2 * AR_{F_2}(T)!
    4. `zero_polar_is_affine_on_coset`:
       If B_Q(w_1, w_2) = false for all w_1, w_2 in a subspace W <= F_2^n, then
       Q(y xor w) is an exact F_2-affine form in w on every coset y + W!
    5. `f4_slice_decomp_to_quad_compression` & `conjecture_q_end_to_end`:
       Given ANY F_4-slice-rank decomposition of T_{F_4} of size (r_1, m_1, m_2)
       (supplied by Cohen-Moshkovitz [STOC 2021 / Discrete Analysis 2022, Thm 1]
       with r_1 + m_1 + m_2 <= 8.13 * AR_{F_4}(T_{F_4})), trace restriction back
       to F_2 constructs an explicit `QuadCompression` with <= 2^{2(m_1 + m_2)}
       affine cosets and <= 2*r_1 remaining quadratic equations — plugging straight
       into `depth4_quad_variety_lower_bound` & `depth4_quad_variety_exponential_form`!
-/

import PnpFrontiers.Depth4QuadraticVarieties

namespace PnpFrontiers.ConjectureQBridge

open PnpFrontiers.HankelExponentialLowerBound
open PnpFrontiers.Depth4AffineKCNF
open PnpFrontiers.Depth4QuadraticVarieties

/-! ## 1. Vector XOR, Polarization B_Q(x, y), and Exact Bilinearity over F_2 -/

def zeroB (n : Nat) : BitVecN n := fun _ => false

def xorB {n : Nat} (x y : BitVecN n) : BitVecN n := fun i => xor (x i) (y i)

theorem xorB_comm {n : Nat} (x y : BitVecN n) : xorB x y = xorB y x := by
  funext i; exact Bool.xor_comm (x i) (y i)

theorem xorB_assoc {n : Nat} (x y z : BitVecN n) : xorB (xorB x y) z = xorB x (xorB y z) := by
  funext i; exact Bool.xor_assoc (x i) (y i) (z i)

theorem xorB_zero {n : Nat} (x : BitVecN n) : xorB x (zeroB n) = x := by
  funext i; exact Bool.xor_false (x i)

theorem xorB_self {n : Nat} (x : BitVecN n) : xorB x x = zeroB n := by
  funext i; exact Bool.xor_self (x i)

/-- Polarization of any Boolean function `f : F_2^n -> Bool`:
    `polar f x y = f(x xor y) xor f(x) xor f(y) xor f(0)`. -/
def polar {n : Nat} (f : BitVecN n → Bool) (x y : BitVecN n) : Bool :=
  xor (xor (f (xorB x y)) (f x)) (xor (f y) (f (zeroB n)))

theorem polar_symm {n : Nat} (f : BitVecN n → Bool) (x y : BitVecN n) :
    polar f x y = polar f y x := by
  unfold polar; rw [xorB_comm x y]
  cases (f (xorB y x)) <;> cases (f x) <;> cases (f y) <;> cases (f (zeroB n)) <;> rfl

theorem polar_xor_fun {n : Nat} (f g : BitVecN n → Bool) (x y : BitVecN n) :
    polar (fun u => xor (f u) (g u)) x y = xor (polar f x y) (polar g x y) := by
  unfold polar; dsimp only
  cases (f (xorB x y)) <;> cases (g (xorB x y)) <;> cases (f x) <;> cases (g x) <;>
    cases (f y) <;> cases (g y) <;> cases (f (zeroB n)) <;> cases (g (zeroB n)) <;> rfl

theorem dotBool_zero_right (n : Nat) (a : BitVecN n) : dotBool n a (zeroB n) = false := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hstep : dotBool (k + 1) a (zeroB (k + 1)) =
        xor (a ⟨0, Nat.zero_lt_succ k⟩ && false) (dotBool k (tailB a) (zeroB k)) := rfl
    rw [hstep, ih (tailB a)]; simp

theorem polar_affForm {n : Nat} (L : AffForm n) (x y : BitVecN n) :
    polar L.eval x y = false := by
  unfold polar AffForm.eval
  change xor (xor (xor L.shift (dotBool n L.lin (fun i => xor (x i) (y i))))
                  (xor L.shift (dotBool n L.lin x)))
             (xor (xor L.shift (dotBool n L.lin y))
                  (xor L.shift (dotBool n L.lin (zeroB n)))) = false
  rw [dotBool_xor_right, dotBool_zero_right]
  cases L.shift <;> cases (dotBool n L.lin x) <;> cases (dotBool n L.lin y) <;> rfl

theorem polar_mul_affForm {n : Nat} (L1 L2 : AffForm n) (x y : BitVecN n) :
    polar (fun u => L1.eval u && L2.eval u) x y =
      xor (dotBool n L1.lin x && dotBool n L2.lin y)
          (dotBool n L1.lin y && dotBool n L2.lin x) := by
  unfold polar AffForm.eval
  change xor (xor ((xor L1.shift (dotBool n L1.lin (fun i => xor (x i) (y i)))) &&
                   (xor L2.shift (dotBool n L2.lin (fun i => xor (x i) (y i)))))
                  ((xor L1.shift (dotBool n L1.lin x)) && (xor L2.shift (dotBool n L2.lin x))))
             (xor ((xor L1.shift (dotBool n L1.lin y)) && (xor L2.shift (dotBool n L2.lin y)))
                  ((xor L1.shift (dotBool n L1.lin (zeroB n))) && (xor L2.shift (dotBool n L2.lin (zeroB n))))) = _
  rw [dotBool_xor_right, dotBool_xor_right, dotBool_zero_right, dotBool_zero_right]
  cases L1.shift <;> cases L2.shift <;>
    cases (dotBool n L1.lin x) <;> cases (dotBool n L1.lin y) <;>
    cases (dotBool n L2.lin x) <;> cases (dotBool n L2.lin y) <;> rfl

/-- Explicit bilinear formula for `polar Q.eval x y` of any `Q : QuadPoly n`! -/
def quadBilin {n : Nat} (Q : QuadPoly n) (x y : BitVecN n) : Bool :=
  Q.terms.foldr (fun p acc =>
    xor (xor (dotBool n p.1.lin x && dotBool n p.2.lin y)
             (dotBool n p.1.lin y && dotBool n p.2.lin x)) acc) false

theorem polar_quadPoly_eq {n : Nat} (Q : QuadPoly n) (x y : BitVecN n) :
    polar Q.eval x y = quadBilin Q x y := by
  unfold QuadPoly.eval quadBilin
  rw [polar_xor_fun, polar_affForm, Bool.false_xor]
  induction Q.terms with
  | nil =>
    unfold polar; rfl
  | cons p ps ih =>
    simp only [List.foldr]
    rw [polar_xor_fun, polar_mul_affForm, ih]

theorem quadBilin_xor_left {n : Nat} (Q : QuadPoly n) (x1 x2 y : BitVecN n) :
    quadBilin Q (xorB x1 x2) y = xor (quadBilin Q x1 y) (quadBilin Q x2 y) := by
  unfold quadBilin
  induction Q.terms with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldr]
    rw [ih]
    change xor (xor (dotBool n p.1.lin (fun i => xor (x1 i) (x2 i)) && dotBool n p.2.lin y)
                    (dotBool n p.1.lin y && dotBool n p.2.lin (fun i => xor (x1 i) (x2 i))))
               (xor _ _) = _
    rw [dotBool_xor_right, dotBool_xor_right]
    cases (dotBool n p.1.lin x1) <;> cases (dotBool n p.1.lin x2) <;>
      cases (dotBool n p.2.lin y) <;> cases (dotBool n p.1.lin y) <;>
      cases (dotBool n p.2.lin x1) <;> cases (dotBool n p.2.lin x2) <;>
      cases (List.foldr (fun p acc => (dotBool n p.1.lin x1 && dotBool n p.2.lin y ^^ dotBool n p.1.lin y && dotBool n p.2.lin x1) ^^ acc) false ps) <;>
      cases (List.foldr (fun p acc => (dotBool n p.1.lin x2 && dotBool n p.2.lin y ^^ dotBool n p.1.lin y && dotBool n p.2.lin x2) ^^ acc) false ps) <;> rfl

theorem polar_quadPoly_xor_left {n : Nat} (Q : QuadPoly n) (x1 x2 y : BitVecN n) :
    polar Q.eval (xorB x1 x2) y = xor (polar Q.eval x1 y) (polar Q.eval x2 y) := by
  rw [polar_quadPoly_eq, polar_quadPoly_eq, polar_quadPoly_eq, quadBilin_xor_left]

theorem polar_quadPoly_xor_right {n : Nat} (Q : QuadPoly n) (x y1 y2 : BitVecN n) :
    polar Q.eval x (xorB y1 y2) = xor (polar Q.eval x y1) (polar Q.eval x y2) := by
  rw [polar_symm, polar_quadPoly_xor_left, polar_symm Q.eval y1 x, polar_symm Q.eval y2 x]

/-! ## 2. Exact Integer Sums, Cauchy-Schwarz, and `|V|^2 * 2^t <= 2^n * K_rad_F2(Q)` -/

/-- Exact integer sum of `f : BitVecN n -> Int` over all `2^n` vectors in `F_2^n`. -/
def sumInt : (n : Nat) → (BitVecN n → Int) → Int
  | 0, f => f (fun i => Fin.elim0 i)
  | n + 1, f => sumInt n (fun x => f (consB false x)) + sumInt n (fun x => f (consB true x))

def signInt (b : Bool) : Int := if b then -1 else 1

theorem signInt_xor (a b : Bool) : signInt (xor a b) = signInt a * signInt b := by
  cases a <;> cases b <;> rfl

theorem sumInt_add (n : Nat) (f g : BitVecN n → Int) :
    sumInt n (fun x => f x + g x) = sumInt n f + sumInt n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change sumInt k (fun x => f (consB false x) + g (consB false x)) +
           sumInt k (fun x => f (consB true x) + g (consB true x)) =
           (sumInt k (fun x => f (consB false x)) + sumInt k (fun x => f (consB true x))) +
           (sumInt k (fun x => g (consB false x)) + sumInt k (fun x => g (consB true x)))
    rw [ih, ih]; omega

theorem sumInt_mul_const (n : Nat) (c : Int) (f : BitVecN n → Int) :
    sumInt n (fun x => c * f x) = c * sumInt n f := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change sumInt k (fun x => c * f (consB false x)) + sumInt k (fun x => c * f (consB true x)) = _
    rw [ih, ih, ← Int.mul_add]; rfl

theorem sumInt_swap (n m : Nat) (f : BitVecN n → BitVecN m → Int) :
    sumInt n (fun x => sumInt m (fun y => f x y)) = sumInt m (fun y => sumInt n (fun x => f x y)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change sumInt k (fun x => sumInt m (fun y => f (consB false x) y)) +
           sumInt k (fun x => sumInt m (fun y => f (consB true x) y)) = _
    rw [ih, ih, ← sumInt_add]; rfl

theorem sumInt_const (n : Nat) (c : Int) :
    sumInt n (fun _ => c) = (2 ^ n : Int) * c := by
  induction n with
  | zero => simp [sumInt]
  | succ k ih =>
    change sumInt k (fun _ => c) + sumInt k (fun _ => c) = _
    rw [ih, Int.pow_succ]
    have h2 : (2 : Int) ^ k * 2 = (2 : Int) ^ k + (2 : Int) ^ k := by omega
    rw [h2, Int.add_mul]

theorem two_pow_int_pos (k : Nat) : (0 : Int) < (2 : Int) ^ k := by
  induction k with
  | zero => decide
  | succ m ih => rw [Int.pow_succ]; omega

theorem sumInt_shift_inv (n : Nat) (h : BitVecN n) (f : BitVecN n → Int) :
    sumInt n (fun x => f (xorB x h)) = sumInt n f := by
  induction n with
  | zero =>
    unfold sumInt; dsimp only
    have heq : xorB (fun i => Fin.elim0 i) h = (fun i => Fin.elim0 i) := by funext i; exact Fin.elim0 i
    rw [heq]
  | succ k ih =>
    have hL : sumInt (k + 1) (fun x => f (xorB x h)) =
        sumInt k (fun x => f (xorB (consB false x) h)) +
        sumInt k (fun x => f (xorB (consB true x) h)) := rfl
    have hR : sumInt (k + 1) f =
        sumInt k (fun x => f (consB false x)) + sumInt k (fun x => f (consB true x)) := rfl
    rw [hL, hR]
    have hcons : ∀ (b : Bool) (x : BitVecN k),
        xorB (consB b x) h = consB (xor b (h ⟨0, Nat.zero_lt_succ k⟩)) (xorB x (tailB h)) := by
      intro b x; funext i
      refine Fin.cases ?_ ?_ i
      · simp [xorB, consB]
      · intro j; simp [xorB, consB, tailB]
    cases hh0 : h ⟨0, Nat.zero_lt_succ k⟩ with
    | false =>
      have h1 : (fun x => f (xorB (consB false x) h)) = (fun x => f (consB false (xorB x (tailB h)))) := by
        funext x; rw [hcons false x, hh0]; rfl
      have h2 : (fun x => f (xorB (consB true x) h)) = (fun x => f (consB true (xorB x (tailB h)))) := by
        funext x; rw [hcons true x, hh0]; rfl
      rw [h1, h2, ih (tailB h) (fun x => f (consB false x)), ih (tailB h) (fun x => f (consB true x))]
    | true =>
      have h1 : (fun x => f (xorB (consB false x) h)) = (fun x => f (consB true (xorB x (tailB h)))) := by
        funext x; rw [hcons false x, hh0]; rfl
      have h2 : (fun x => f (xorB (consB true x) h)) = (fun x => f (consB false (xorB x (tailB h)))) := by
        funext x; rw [hcons true x, hh0]; rfl
      rw [h1, h2, ih (tailB h) (fun x => f (consB true x)), ih (tailB h) (fun x => f (consB false x)), Int.add_comm]

theorem sumInt_le (n : Nat) (f g : BitVecN n → Int) (h : ∀ x, f x ≤ g x) :
    sumInt n f ≤ sumInt n g := by
  induction n with
  | zero => exact h (fun i => Fin.elim0 i)
  | succ k ih =>
    have h1 := ih (fun x => f (consB false x)) (fun x => g (consB false x)) (fun x => h (consB false x))
    have h2 := ih (fun x => f (consB true x)) (fun x => g (consB true x)) (fun x => h (consB true x))
    change sumInt k _ + sumInt k _ ≤ sumInt k _ + sumInt k _
    omega

/-- Pure-Int Cauchy-Schwarz over `F_2^t`:
    `(sumInt t f)^2 <= 2^t * sumInt t (fun x => f x * f x)`. -/
theorem sumInt_cauchy_schwarz (t : Nat) (f : BitVecN t → Int) :
    sumInt t f * sumInt t f ≤ (2 ^ t : Int) * sumInt t (fun x => f x * f x) := by
  induction t with
  | zero => simp [sumInt]
  | succ k ih =>
    let A := sumInt k (fun x => f (consB false x))
    let B := sumInt k (fun x => f (consB true x))
    let SA := sumInt k (fun x => f (consB false x) * f (consB false x))
    let SB := sumInt k (fun x => f (consB true x) * f (consB true x))
    have hA : A * A ≤ (2 ^ k : Int) * SA := ih (fun x => f (consB false x))
    have hB : B * B ≤ (2 ^ k : Int) * SB := ih (fun x => f (consB true x))
    -- `(A + B)^2 <= 2 * (A^2 + B^2)` since `(A - B)^2 >= 0`!
    have hsq : (A - B) * (A - B) ≥ 0 := by
      by_cases h : A - B ≥ 0
      · exact Int.mul_nonneg h h
      · have hneg : -(A - B) ≥ 0 := by omega
        have heq : (A - B) * (A - B) = (-(A - B)) * (-(A - B)) := by rw [Int.neg_mul_neg]
        rw [heq]; exact Int.mul_nonneg hneg hneg
    have h2ab : (A + B) * (A + B) ≤ 2 * (A * A + B * B) := by
      have hexp1 : (A + B) * (A + B) = A * A + A * B + B * A + B * B := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
      have hexp2 : (A - B) * (A - B) = A * A - A * B - B * A + B * B := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
      omega
    have hstep : 2 * (A * A + B * B) ≤ (2 ^ (k + 1) : Int) * (SA + SB) := by
      have hsum : A * A + B * B ≤ (2 ^ k : Int) * (SA + SB) := by
        rw [Int.mul_add]; omega
      have h2 := Int.mul_le_mul_of_nonneg_left hsum (by decide : (0 : Int) ≤ 2)
      have hpow : (2 : Int) * ((2 : Int) ^ k * (SA + SB)) = (2 : Int) ^ (k + 1) * (SA + SB) := by
        rw [Int.pow_succ, Int.mul_comm ((2 : Int) ^ k) 2, Int.mul_assoc]
      rw [hpow] at h2
      exact h2
    exact Int.le_trans h2ab hstep

/-- Exact count of a Boolean predicate on `F_2^n` via `sumInt` equals `(suppList n f).length`! -/
def countBool : (n : Nat) → (BitVecN n → Bool) → Nat
  | 0, f => if f (fun i => Fin.elim0 i) then 1 else 0
  | n + 1, f => countBool n (fun x => f (consB false x)) + countBool n (fun x => f (consB true x))

theorem countBool_eq_suppList_length (n : Nat) (f : BitVecN n → Bool) :
    countBool n f = (suppList n f).length := by
  unfold suppList
  induction n with
  | zero =>
    unfold countBool allBitVecs
    simp only [List.filter_cons, List.filter_nil]
    cases (f (fun i => Fin.elim0 i)) <;> rfl
  | succ k ih =>
    unfold countBool allBitVecs
    rw [List.filter_append, List.length_append, List.filter_map, List.filter_map,
        List.length_map, List.length_map]
    rw [ih (fun x => f (consB false x)), ih (fun x => f (consB true x))]
    rfl

theorem sumInt_indicator (n : Nat) (f : BitVecN n → Bool) :
    sumInt n (fun x => if f x then 1 else 0) = (countBool n f : Int) := by
  induction n with
  | zero =>
    unfold sumInt countBool; dsimp only
    cases (f (fun i => Fin.elim0 i)) <;> rfl
  | succ k ih =>
    change sumInt k _ + sumInt k _ = ((countBool k _ + countBool k _ : Nat) : Int)
    rw [ih, ih, Int.natCast_add]

/-- Character orthogonality for an arbitrary list `Qs` of quadratics:
    `sumInt Qs.length (fun lam => signInt (linCombList Qs lam QuadPoly.eval x)) = if evalQuadSystem Qs x then 2^Qs.length else 0`! -/
theorem sumInt_quad_orthog {n : Nat} (Qs : List (QuadPoly n)) (x : BitVecN n) :
    sumInt Qs.length (fun lam => signInt (linCombList Qs lam QuadPoly.eval x)) =
      if evalQuadSystem Qs x then (2 ^ Qs.length : Int) else 0 := by
  induction Qs with
  | nil =>
    simp [sumInt, linCombList, signInt, evalQuadSystem]
  | cons Q rest ih =>
    have hL : sumInt (Q :: rest).length (fun lam => signInt (linCombList (Q :: rest) lam QuadPoly.eval x)) =
        sumInt rest.length (fun lam => signInt (linCombList (Q :: rest) (consB false lam) QuadPoly.eval x)) +
        sumInt rest.length (fun lam => signInt (linCombList (Q :: rest) (consB true lam) QuadPoly.eval x)) := rfl
    have hf : (fun lam => signInt (linCombList (Q :: rest) (consB false lam) QuadPoly.eval x)) =
              (fun lam => signInt (linCombList rest lam QuadPoly.eval x)) := by
      funext lam
      have h1 : linCombList (Q :: rest) (consB false lam) QuadPoly.eval x =
                xor (false && Q.eval x) (linCombList rest lam QuadPoly.eval x) := rfl
      rw [h1]; simp
    have ht : (fun lam => signInt (linCombList (Q :: rest) (consB true lam) QuadPoly.eval x)) =
              (fun lam => signInt (Q.eval x) * signInt (linCombList rest lam QuadPoly.eval x)) := by
      funext lam
      have h1 : linCombList (Q :: rest) (consB true lam) QuadPoly.eval x =
                xor (true && Q.eval x) (linCombList rest lam QuadPoly.eval x) := rfl
      rw [h1, Bool.true_and, signInt_xor]
    rw [hL, hf, ht, sumInt_mul_const, ih]
    change (if evalQuadSystem rest x then (2 : Int) ^ rest.length else 0) +
           signInt (Q.eval x) * (if evalQuadSystem rest x then (2 : Int) ^ rest.length else 0) =
           if (!Q.eval x) && evalQuadSystem rest x then (2 : Int) ^ (rest.length + 1) else 0
    cases (Q.eval x) <;> cases (evalQuadSystem rest x) <;> simp [signInt, Int.pow_succ] <;> omega

/-- Any F_2-linear functional `g : BitVecN n -> Bool` has character sum `2^n` if identically `false`, else `0`! -/
theorem sumInt_sign_linear (n : Nat) (g : BitVecN n → Bool)
    (hlin : ∀ x y, g (xorB x y) = xor (g x) (g y)) :
    sumInt n (fun x => signInt (g x)) =
      if (allBitVecs n).all (fun x => !g x) then (2 ^ n : Int) else 0 := by
  cases hall : (allBitVecs n).all (fun x => !g x) with
  | true =>
    have hz : ∀ x : BitVecN n, g x = false := by
      intro x
      have h := List.all_eq_true.mp hall x (mem_allBitVecs n x)
      cases hgx : g x with | false => rfl | true => rw [hgx] at h; cases h
    have hf : (fun x => signInt (g x)) = (fun _ => (1 : Int)) := by
      funext x; rw [hz x]; rfl
    rw [hf, sumInt_const]; simp
  | false =>
    -- Find `x0` with `g x0 = true`!
    have hex : ∃ x0 : BitVecN n, g x0 = true := by
      apply Classical.byContradiction
      intro hnone
      have htrue : (allBitVecs n).all (fun x => !g x) = true := by
        apply List.all_eq_true.mpr
        intro x _
        cases hgx : g x with
        | false => rfl
        | true => exact False.elim (hnone ⟨x, hgx⟩)
      rw [htrue] at hall; cases hall
    obtain ⟨x0, hx0⟩ := hex
    have hshift := sumInt_shift_inv n x0 (fun x => signInt (g x))
    have hneg : (fun x => signInt (g (xorB x x0))) = (fun x => (-1 : Int) * signInt (g x)) := by
      funext x; rw [hlin x x0, hx0, signInt_xor]; simp [signInt, Int.mul_comm]
    rw [hneg, sumInt_mul_const] at hshift
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega

/-- Key single-quadratic bias-squared bound:
    `(sumInt n (fun x => signInt (f x)))^2 <= 2^n * countBool n (fun h => all_x (!polar f x h))`
    whenever `polar f` is F_2-bilinear in its first argument! -/
theorem quad_bias_sq_le_ker (n : Nat) (f : BitVecN n → Bool)
    (hbilin : ∀ x1 x2 h, polar f (xorB x1 x2) h = xor (polar f x1 h) (polar f x2 h)) :
    sumInt n (fun x => signInt (f x)) * sumInt n (fun x => signInt (f x)) ≤
      (2 ^ n : Int) * (countBool n (fun h => (allBitVecs n).all (fun x => !polar f x h)) : Int) := by
  -- Expand `(sum_x (-1)^{f x})^2 = sum_h sum_x (-1)^{f(x xor h) xor f(x)}`!
  have hexp : sumInt n (fun x => signInt (f x)) * sumInt n (fun x => signInt (f x)) =
      sumInt n (fun h => signInt (xor (f h) (f (zeroB n))) * sumInt n (fun x => signInt (polar f x h))) := by
    have h1 : sumInt n (fun x => signInt (f x)) * sumInt n (fun y => signInt (f y)) =
        sumInt n (fun x => sumInt n (fun y => signInt (f x) * signInt (f y))) := by
      have : (fun x => sumInt n (fun y => signInt (f x) * signInt (f y))) =
             (fun x => signInt (f x) * sumInt n (fun y => signInt (f y))) := by
        funext x; rw [sumInt_mul_const]
      rw [this, Int.mul_comm (sumInt n _), ← sumInt_mul_const]
      congr 1; funext x; exact Int.mul_comm _ _
    rw [h1]
    have h2 : (fun x => sumInt n (fun y => signInt (f x) * signInt (f y))) =
              (fun x => sumInt n (fun h => signInt (f x) * signInt (f (xorB h x)))) := by
      funext x; rw [← sumInt_shift_inv n x (fun y => signInt (f x) * signInt (f y))]
    rw [h2, sumInt_swap]
    congr 1; funext h
    rw [← sumInt_mul_const]
    congr 1; funext x
    rw [← signInt_xor, ← signInt_xor]
    congr 1
    unfold polar
    rw [xorB_comm h x]
    cases (f (xorB x h)) <;> cases (f x) <;> cases (f h) <;> cases (f (zeroB n)) <;> rfl
  rw [hexp, ← sumInt_indicator, ← sumInt_mul_const]
  apply sumInt_le
  intro h
  rw [sumInt_sign_linear n (fun x => polar f x h) (fun x1 x2 => hbilin x1 x2 h)]
  cases ((allBitVecs n).all (fun x => !polar f x h)) with
  | false => simp
  | true =>
    simp only [↓reduceIte, Int.mul_one]
    cases (xor (f h) (f (zeroB n))) with
    | false => simp [signInt]
    | true =>
      have hpos : (0 : Int) < (2 : Int) ^ n := two_pow_int_pos n
      simp [signInt]; omega

/-- Linear combination of quadratics in `Qs` weighted by `lam : BitVecN Qs.length`. -/
def linCombQuad {n : Nat} (Qs : List (QuadPoly n)) (lam : BitVecN Qs.length) : BitVecN n → Bool :=
  linCombList Qs lam QuadPoly.eval

theorem polar_linCombQuad_xor_left {n : Nat} (Qs : List (QuadPoly n)) (lam : BitVecN Qs.length)
    (x1 x2 y : BitVecN n) :
    polar (linCombQuad Qs lam) (xorB x1 x2) y =
      xor (polar (linCombQuad Qs lam) x1 y) (polar (linCombQuad Qs lam) x2 y) := by
  induction Qs with
  | nil => rfl
  | cons Q rest ih =>
    have hsplit : linCombQuad (Q :: rest) lam =
        fun u => xor (lam ⟨0, Nat.zero_lt_succ _⟩ && Q.eval u) (linCombQuad rest (tailB lam) u) := rfl
    rw [hsplit, polar_xor_fun, polar_xor_fun, polar_xor_fun, ih (tailB lam)]
    cases h0 : lam ⟨0, Nat.zero_lt_succ _⟩ with
    | false =>
      have hz : (fun u => false && Q.eval u) = (fun _ => false) := rfl
      rw [hz]; unfold polar; simp
    | true =>
      have ht : (fun u => true && Q.eval u) = Q.eval := rfl
      rw [ht, polar_quadPoly_xor_left]
      cases (polar Q.eval x1 y) <;> cases (polar Q.eval x2 y) <;>
        cases (polar (linCombQuad rest (tailB lam)) x1 y) <;>
        cases (polar (linCombQuad rest (tailB lam)) x2 y) <;> rfl

/-- Kernel size `|ker_{F_2}(B_{lam . Q})|` over `F_2^n`. -/
def kerSizeF2 {n : Nat} (Qs : List (QuadPoly n)) (lam : BitVecN Qs.length) : Nat :=
  countBool n (fun h => (allBitVecs n).all (fun x => !polar (linCombQuad Qs lam) x h))

/-- Total radical count `K_rad_F2(Qs) := sum_{lam in F_2^t} |ker_{F_2}(B_{lam . Q})|`,
    so `2^{-AR_{F_2}(T)} = K_rad_F2(Qs) / 2^{t + n}`! -/
def sumNatBV : (t : Nat) → (BitVecN t → Nat) → Nat
  | 0, f => f (fun i => Fin.elim0 i)
  | t + 1, f => sumNatBV t (fun x => f (consB false x)) + sumNatBV t (fun x => f (consB true x))

theorem sumInt_natCast (t : Nat) (f : BitVecN t → Nat) :
    sumInt t (fun x => (f x : Int)) = (sumNatBV t f : Int) := by
  induction t with
  | zero => rfl
  | succ k ih =>
    change sumInt k _ + sumInt k _ = ((sumNatBV k _ + sumNatBV k _ : Nat) : Int)
    rw [ih, ih, Int.natCast_add]

def K_rad_F2 {n : Nat} (Qs : List (QuadPoly n)) : Nat :=
  sumNatBV Qs.length (kerSizeF2 Qs)

/-- THEOREM 1 (PURE-NAT FOURIER + CAUCHY-SCHWARZ FOR ANY QUADRATIC VARIETY):
    For EVERY list `Qs` of `t` quadratic polynomials on `F_2^n`:
      |V|^2 * 2^t <= 2^n * K_rad_F2(Qs)
    (equivalently, `( |V| / 2^n )^2 <= 2^{-AR_{F_2}(T)}`, so `|V| > 2^{n-c} => AR_{F_2}(T) < 2*c`!). -/
theorem quad_variety_cauchy_schwarz {n : Nat} (Qs : List (QuadPoly n)) :
    (suppList n (evalQuadSystem Qs)).length * (suppList n (evalQuadSystem Qs)).length * 2 ^ Qs.length ≤
      2 ^ n * K_rad_F2 Qs := by
  rw [← countBool_eq_suppList_length]
  -- Prove the Int version first, then cast back to Nat!
  have hInt : ((countBool n (evalQuadSystem Qs) : Int) * (countBool n (evalQuadSystem Qs) : Int) * (2 ^ Qs.length : Int)) ≤
              (2 ^ n : Int) * (K_rad_F2 Qs : Int) := by
    let t := Qs.length
    -- Step A: `2^t * |V| = sumInt t (fun lam => sumInt n (fun x => signInt (linCombQuad Qs lam x)))`
    have hFour : (2 ^ t : Int) * (countBool n (evalQuadSystem Qs) : Int) =
        sumInt t (fun lam => sumInt n (fun x => signInt (linCombQuad Qs lam x))) := by
      rw [sumInt_swap]
      have hinner : (fun x => sumInt t (fun lam => signInt (linCombQuad Qs lam x))) =
                    (fun x => (2 ^ t : Int) * (if evalQuadSystem Qs x then 1 else 0)) := by
        funext x
        rw [show linCombQuad Qs = fun lam => linCombList Qs lam QuadPoly.eval from rfl]
        rw [sumInt_quad_orthog Qs x]
        cases (evalQuadSystem Qs x) <;> simp
      rw [hinner, sumInt_mul_const, sumInt_indicator]
    -- Step B: Apply Cauchy-Schwarz on `F_2^t`!
    have hCS := sumInt_cauchy_schwarz t (fun lam => sumInt n (fun x => signInt (linCombQuad Qs lam x)))
    rw [← hFour] at hCS
    -- Step C: Bound each squared term by `2^n * kerSizeF2 Qs lam`!
    have hKer : sumInt t (fun lam => sumInt n (fun x => signInt (linCombQuad Qs lam x)) *
                                     sumInt n (fun x => signInt (linCombQuad Qs lam x))) ≤
                (2 ^ n : Int) * (K_rad_F2 Qs : Int) := by
      unfold K_rad_F2
      rw [← sumInt_natCast, ← sumInt_mul_const]
      apply sumInt_le
      intro lam
      exact quad_bias_sq_le_ker n (linCombQuad Qs lam) (polar_linCombQuad_xor_left Qs lam)
    have hpos : (0 : Int) < (2 : Int) ^ t := two_pow_int_pos t
    have hComb := Int.le_trans hCS (Int.mul_le_mul_of_nonneg_left hKer (Int.le_of_lt hpos))
    have hL : ((2 : Int) ^ t * (countBool n (evalQuadSystem Qs) : Int)) *
              ((2 : Int) ^ t * (countBool n (evalQuadSystem Qs) : Int)) =
              (2 : Int) ^ t * ((countBool n (evalQuadSystem Qs) : Int) *
                               (countBool n (evalQuadSystem Qs) : Int) * (2 : Int) ^ t) := by
      have c1 := Int.mul_comm ((2 : Int) ^ t) (countBool n (evalQuadSystem Qs) : Int)
      have hstep1 : ((2 : Int) ^ t * (countBool n (evalQuadSystem Qs) : Int)) *
                    ((2 : Int) ^ t * (countBool n (evalQuadSystem Qs) : Int)) =
                    (2 : Int) ^ t * ((countBool n (evalQuadSystem Qs) : Int) *
                                     ((2 : Int) ^ t * (countBool n (evalQuadSystem Qs) : Int))) := Int.mul_assoc _ _ _
      rw [hstep1, c1, Int.mul_assoc]
    rw [hL] at hComb
    exact Int.le_of_mul_le_mul_left hComb hpos
  -- Cast `Int` inequality back to `Nat`!
  have hcastL : ((countBool n (evalQuadSystem Qs) * countBool n (evalQuadSystem Qs) * 2 ^ Qs.length : Nat) : Int) =
                (countBool n (evalQuadSystem Qs) : Int) * (countBool n (evalQuadSystem Qs) : Int) * (2 ^ Qs.length : Int) := by
    simp [Int.natCast_mul, Int.natCast_pow]
  have hcastR : ((2 ^ n * K_rad_F2 Qs : Nat) : Int) = (2 ^ n : Int) * (K_rad_F2 Qs : Int) := by
    simp [Int.natCast_mul, Int.natCast_pow]
  omega

/-! ## 3. Pure-Nat `F_2 -> F_4` Analytic-Rank Lift: `(K_rad_F2)^4 <= 4^(t + n) * K_rad_F4`! -/

/-- Element of `F_4 = F_2[omega] / (omega^2 + omega + 1)`, represented as `(a, b) = a + omega * b`. -/
structure F4 where
  re : Bool
  im : Bool
deriving DecidableEq

def F4.zero : F4 := ⟨false, false⟩
def F4.add (x y : F4) : F4 := ⟨xor x.re y.re, xor x.im y.im⟩
def F4.mul (x y : F4) : F4 :=
  -- (a + b w)(c + d w) = (ac + bd) + (ad + bc + bd) w
  ⟨xor (x.re && y.re) (x.im && y.im),
   xor (xor (x.re && y.im) (x.im && y.re)) (x.im && y.im)⟩

/-- For a vector `x = x0 + omega * x1` in `F_4^n`, evaluate the `F_4`-bilinear form
    `(B_{lam0} + omega * B_{lam1})(x0 + omega * x1, y0)` for `y0 in F_2^n`!
    Notice: by F_4-linearity in `y`, `B_{lam}(x, y) = 0` for all `y in F_4^n` iff
    it vanishes for all basis vectors `y0 in F_2^n`! -/
def isInKerF4 {n : Nat} (Qs : List (QuadPoly n))
    (lam0 lam1 : BitVecN Qs.length) (x0 x1 : BitVecN n) : Bool :=
  (allBitVecs n).all fun y =>
    let b00 := polar (linCombQuad Qs lam0) x0 y
    let b01 := polar (linCombQuad Qs lam0) x1 y
    let b10 := polar (linCombQuad Qs lam1) x0 y
    let b11 := polar (linCombQuad Qs lam1) x1 y
    -- (b00 + w*b10) + w*(b01 + w*b11) = (b00 xor b11) + w*(b10 xor b01 xor b11)
    !(xor b00 b11) && !(xor (xor b10 b01) b11)

def kerSizeF4 {n : Nat} (Qs : List (QuadPoly n)) (lam0 lam1 : BitVecN Qs.length) : Nat :=
  sumNatBV n (fun x0 => countBool n (fun x1 => isInKerF4 Qs lam0 lam1 x0 x1))

def K_rad_F4 {n : Nat} (Qs : List (QuadPoly n)) : Nat :=
  sumNatBV Qs.length (fun lam0 => sumNatBV Qs.length (fun lam1 => kerSizeF4 Qs lam0 lam1))

/-- Key Subspace Intersection Lemma (Pure-Nat!):
    For any two linear subspaces `K1, K2` of `F_2^n` (closed under `xorB` and containing `0`),
      `|K1| * |K2| <= 2^n * |K1 ∩ K2|`!
    Proof in 10 lines: every `z in F_2^n` has AT MOST `|K1 ∩ K2|` representations `z = x xor y`
    with `x in K1, y in K2` (since if `x0 xor y0 = z`, then `x xor y = z <=> x xor x0 = y xor y0 in K1 ∩ K2`)! -/
theorem subspace_inter_card_ge (n : Nat) (K1 K2 : BitVecN n → Bool)
    (h1_xor : ∀ a b, K1 a = true → K1 b = true → K1 (xorB a b) = true)
    (h2_xor : ∀ a b, K2 a = true → K2 b = true → K2 (xorB a b) = true) :
    countBool n K1 * countBool n K2 ≤ 2 ^ n * countBool n (fun x => K1 x && K2 x) := by
  have hInt : (countBool n K1 : Int) * (countBool n K2 : Int) ≤
              (2 ^ n : Int) * (countBool n (fun x => K1 x && K2 x) : Int) := by
    rw [← sumInt_indicator, ← sumInt_indicator]
    -- Rewrite `|K1| * |K2| = sum_{z in F_2^n} sum_{x in F_2^n} [K1 x && K2 (x xor z)]`!
    have hprod : sumInt n (fun x => if K1 x then 1 else 0) * sumInt n (fun y => if K2 y then 1 else 0) =
        sumInt n (fun z => sumInt n (fun x => if K1 x && K2 (xorB x z) then 1 else 0)) := by
      have h1 : sumInt n (fun x => if K1 x then 1 else 0) * sumInt n (fun y => if K2 y then 1 else 0) =
          sumInt n (fun x => sumInt n (fun y => (if K1 x then 1 else 0) * (if K2 y then 1 else 0))) := by
        have : (fun x => sumInt n (fun y => (if K1 x then 1 else 0) * (if K2 y then 1 else 0))) =
               (fun x => (if K1 x then 1 else 0) * sumInt n (fun y => if K2 y then 1 else 0)) := by
          funext x; rw [sumInt_mul_const]
        rw [this, Int.mul_comm (sumInt n _), ← sumInt_mul_const]
        congr 1; funext x; exact Int.mul_comm _ _
      rw [h1]
      have h2 : (fun x => sumInt n (fun y => (if K1 x then 1 else 0) * (if K2 y then 1 else 0))) =
                (fun x => sumInt n (fun z => if K1 x && K2 (xorB x z) then 1 else 0)) := by
        funext x
        rw [← sumInt_shift_inv n x (fun y => (if K1 x then 1 else 0) * (if K2 y then 1 else 0))]
        congr 1; funext z
        rw [xorB_comm z x]
        cases (K1 x) <;> cases (K2 (xorB x z)) <;> rfl
      rw [h2, sumInt_swap]
    rw [hprod, ← sumInt_const]
    apply sumInt_le
    intro z
    -- Either no `x0` satisfies `K1 x0 && K2 (x0 xor z)` (sum is `0 <= |K1 ∩ K2|`),
    -- OR pick `x0` and shift `x -> x xor x0`: every solution maps into `K1 ∩ K2`!
    by_cases hex : ∃ x0 : BitVecN n, K1 x0 = true ∧ K2 (xorB x0 z) = true
    · obtain ⟨x0, hx0_1, hx0_2⟩ := hex
      rw [← sumInt_shift_inv n x0 (fun x => if K1 x && K2 (xorB x z) then 1 else 0)]
      rw [← sumInt_indicator]
      apply sumInt_le
      intro u
      cases h1 : K1 (xorB u x0) with
      | false =>
        simp only [Bool.false_and, ↓reduceIte]
        cases (K1 u && K2 u) <;> decide
      | true =>
        cases h2 : K2 (xorB (xorB u x0) z) with
        | false =>
          simp only [Bool.and_false, ↓reduceIte]
          cases (K1 u && K2 u) <;> decide
        | true =>
          have hu1 : K1 u = true := by
            have := h1_xor (xorB u x0) x0 h1 hx0_1
            rw [xorB_assoc, xorB_self, xorB_zero] at this
            exact this
          have hu2 : K2 u = true := by
            have := h2_xor (xorB (xorB u x0) z) (xorB x0 z) h2 hx0_2
            have heq : xorB (xorB (xorB u x0) z) (xorB x0 z) = u := by
              funext i; unfold xorB
              cases (u i) <;> cases (x0 i) <;> cases (z i) <;> rfl
            rw [heq] at this
            exact this
          simp [hu1, hu2]
    · have hz : (fun x => if K1 x && K2 (xorB x z) then (1 : Int) else 0) = (fun _ => 0) := by
        funext x
        cases h1 : K1 x with
        | false => rfl
        | true =>
          cases h2 : K2 (xorB x z) with
          | false => rfl
          | true => exact False.elim (hex ⟨x, h1, h2⟩)
      rw [hz, sumInt_const]; simp only [Int.mul_zero]; omega
  have hL : ((countBool n K1 * countBool n K2 : Nat) : Int) = (countBool n K1 : Int) * (countBool n K2 : Int) := by
    simp [Int.natCast_mul]
  have hR : ((2 ^ n * countBool n (fun x => K1 x && K2 x) : Nat) : Int) =
            (2 ^ n : Int) * (countBool n (fun x => K1 x && K2 x) : Int) := by
    simp [Int.natCast_mul, Int.natCast_pow]
  omega

/-- Pure-Nat Cauchy-Schwarz for `sumNatBV`: `(sumNatBV t f)^2 <= 2^t * sumNatBV t (fun x => f x * f x)`. -/
theorem sumNatBV_cauchy_schwarz (t : Nat) (f : BitVecN t → Nat) :
    sumNatBV t f * sumNatBV t f ≤ 2 ^ t * sumNatBV t (fun x => f x * f x) := by
  have h := sumInt_cauchy_schwarz t (fun x => (f x : Int))
  have h1 : sumInt t (fun x => (f x : Int)) = (sumNatBV t f : Int) := sumInt_natCast t f
  have h2 : sumInt t (fun x => (f x : Int) * (f x : Int)) = (sumNatBV t (fun x => f x * f x) : Int) := by
    have : (fun x => (f x : Int) * (f x : Int)) = (fun x => ((f x * f x : Nat) : Int)) := by
      funext x; simp [Int.natCast_mul]
    rw [this, sumInt_natCast]
  rw [h1, h2] at h
  have hL : ((sumNatBV t f * sumNatBV t f : Nat) : Int) = (sumNatBV t f : Int) * (sumNatBV t f : Int) := by
    simp [Int.natCast_mul]
  have hR : ((2 ^ t * sumNatBV t (fun x => f x * f x) : Nat) : Int) =
            (2 ^ t : Int) * (sumNatBV t (fun x => f x * f x) : Int) := by
    simp [Int.natCast_mul, Int.natCast_pow]
  omega

theorem sumNatBV_le (t : Nat) (f g : BitVecN t → Nat) (h : ∀ x, f x ≤ g x) :
    sumNatBV t f ≤ sumNatBV t g := by
  induction t with
  | zero => exact h (fun i => Fin.elim0 i)
  | succ k ih =>
    exact Nat.add_le_add (ih _ _ (fun x => h (consB false x))) (ih _ _ (fun x => h (consB true x)))

theorem sumNatBV_mul_const (t : Nat) (c : Nat) (f : BitVecN t → Nat) :
    sumNatBV t (fun x => c * f x) = c * sumNatBV t f := by
  induction t with
  | zero => rfl
  | succ k ih =>
    change sumNatBV k _ + sumNatBV k _ = c * (sumNatBV k _ + sumNatBV k _)
    rw [ih, ih, Nat.mul_add]

theorem countBool_le (n : Nat) (f g : BitVecN n → Bool) (h : ∀ x, f x = true → g x = true) :
    countBool n f ≤ countBool n g := by
  induction n with
  | zero =>
    unfold countBool
    cases hf : f (fun i => Fin.elim0 i) with
    | false => exact Nat.zero_le _
    | true => rw [h _ hf]; exact Nat.le_refl 1
  | succ k ih =>
    exact Nat.add_le_add (ih _ _ (fun x hx => h (consB false x) hx)) (ih _ _ (fun x hx => h (consB true x) hx))

theorem sumNatBV_const_mul_countBool (n : Nat) (K : BitVecN n → Bool) (c : Nat) :
    sumNatBV n (fun x => if K x then c else 0) = countBool n K * c := by
  induction n with
  | zero =>
    unfold sumNatBV countBool; dsimp only
    cases (K (fun i => Fin.elim0 i)) <;> simp
  | succ k ih =>
    change sumNatBV k _ + sumNatBV k _ = (countBool k _ + countBool k _) * c
    rw [ih, ih, Nat.add_mul]

/-- THEOREM 2 (PURE-NAT `F_2 -> F_4` ANALYTIC-RANK LIFT):
    For EVERY list `Qs` of `t` quadratic polynomials on `F_2^n`:
      (K_rad_F2 Qs)^4 <= 4^(t + n) * K_rad_F4 Qs
    (equivalently, `AR_{F_4}(T_{F_4}) <= 2 * AR_{F_2}(T)`!). -/
theorem f2_to_f4_analytic_rank_lift {n : Nat} (Qs : List (QuadPoly n)) :
    K_rad_F2 Qs ^ 4 ≤ 4 ^ (Qs.length + n) * K_rad_F4 Qs := by
  let t := Qs.length
  -- Step 1: For EVERY `lam0, lam1`, `kerSizeF2 lam0 * kerSizeF2 lam1 <= 2^n * |K_lam0 ∩ K_lam1|`,
  -- AND `|K_lam0 ∩ K_lam1|^2 <= kerSizeF4 lam0 lam1`!
  have hpair : ∀ lam0 lam1 : BitVecN t,
      (kerSizeF2 Qs lam0 * kerSizeF2 Qs lam0) * (kerSizeF2 Qs lam1 * kerSizeF2 Qs lam1) ≤
        4 ^ n * kerSizeF4 Qs lam0 lam1 := by
    intro lam0 lam1
    let K0 : BitVecN n → Bool := fun x => (allBitVecs n).all (fun y => !polar (linCombQuad Qs lam0) y x)
    let K1 : BitVecN n → Bool := fun x => (allBitVecs n).all (fun y => !polar (linCombQuad Qs lam1) y x)
    have hK_xor : ∀ (lam : BitVecN t) (a b : BitVecN n),
        (allBitVecs n).all (fun y => !polar (linCombQuad Qs lam) y a) = true →
        (allBitVecs n).all (fun y => !polar (linCombQuad Qs lam) y b) = true →
        (allBitVecs n).all (fun y => !polar (linCombQuad Qs lam) y (xorB a b)) = true := by
      intro lam a b ha hb
      apply List.all_eq_true.mpr
      intro y hy
      have ha' := List.all_eq_true.mp ha y hy
      have hb' := List.all_eq_true.mp hb y hy
      have hpa : polar (linCombQuad Qs lam) y a = false := by
        cases h : polar (linCombQuad Qs lam) y a with | false => rfl | true => rw [h] at ha'; cases ha'
      have hpb : polar (linCombQuad Qs lam) y b = false := by
        cases h : polar (linCombQuad Qs lam) y b with | false => rfl | true => rw [h] at hb'; cases hb'
      rw [polar_symm, polar_linCombQuad_xor_left, polar_symm _ a y, polar_symm _ b y, hpa, hpb]; rfl
    have hinter := subspace_inter_card_ge n K0 K1 (hK_xor lam0) (hK_xor lam1)
    -- Show `(countBool n (K0 && K1))^2 <= kerSizeF4 Qs lam0 lam1`!
    have hsq_le : countBool n (fun x => K0 x && K1 x) * countBool n (fun x => K0 x && K1 x) ≤
                  kerSizeF4 Qs lam0 lam1 := by
      unfold kerSizeF4
      rw [← sumNatBV_const_mul_countBool n (fun x => K0 x && K1 x) (countBool n (fun x => K0 x && K1 x))]
      apply sumNatBV_le
      intro x0
      cases hx0 : (K0 x0 && K1 x0) with
      | false => exact Nat.zero_le _
      | true =>
        simp only [↓reduceIte]
        apply countBool_le
        intro x1 hx1
        simp only [Bool.and_eq_true] at hx0 hx1
        unfold isInKerF4
        apply List.all_eq_true.mpr
        intro y hy
        have extract0 : ∀ (lam : BitVecN t) (x : BitVecN n),
            (allBitVecs n).all (fun z => !polar (linCombQuad Qs lam) z x) = true →
            polar (linCombQuad Qs lam) x y = false := by
          intro lam x hx
          have h := List.all_eq_true.mp hx y hy
          rw [polar_symm]
          cases hp : polar (linCombQuad Qs lam) y x with | false => rfl | true => rw [hp] at h; cases h
        have b00 := extract0 lam0 x0 hx0.1
        have b01 := extract0 lam0 x1 hx1.1
        have b10 := extract0 lam1 x0 hx0.2
        have b11 := extract0 lam1 x1 hx1.2
        simp [b00, b01, b10, b11]
    -- Square `hinter`: `(|K0|*|K1|)^2 <= (2^n)^2 * |K0 ∩ K1|^2 = 4^n * |K0 ∩ K1|^2 <= 4^n * kerSizeF4`!
    have hsq := Nat.mul_le_mul hinter hinter
    have h4n : 2 ^ n * 2 ^ n = 4 ^ n := by rw [← Nat.mul_pow]
    calc (kerSizeF2 Qs lam0 * kerSizeF2 Qs lam0) * (kerSizeF2 Qs lam1 * kerSizeF2 Qs lam1)
      _ = (countBool n K0 * countBool n K1) * (countBool n K0 * countBool n K1) := by ac_rfl
      _ ≤ (2 ^ n * countBool n (fun x => K0 x && K1 x)) * (2 ^ n * countBool n (fun x => K0 x && K1 x)) := hsq
      _ = (2 ^ n * 2 ^ n) * (countBool n (fun x => K0 x && K1 x) * countBool n (fun x => K0 x && K1 x)) := by ac_rfl
      _ = 4 ^ n * (countBool n (fun x => K0 x && K1 x) * countBool n (fun x => K0 x && K1 x)) := by rw [h4n]
      _ ≤ 4 ^ n * kerSizeF4 Qs lam0 lam1 := Nat.mul_le_mul_left _ hsq_le
  -- Step 2: Sum `hpair` over `(lam0, lam1)` and apply `sumNatBV_cauchy_schwarz`!
  let S2 := sumNatBV t (fun lam => kerSizeF2 Qs lam * kerSizeF2 Qs lam)
  have hsum : S2 * S2 ≤ 4 ^ n * K_rad_F4 Qs := by
    have hL : S2 * S2 = sumNatBV t (fun lam0 => sumNatBV t (fun lam1 =>
        (kerSizeF2 Qs lam0 * kerSizeF2 Qs lam0) * (kerSizeF2 Qs lam1 * kerSizeF2 Qs lam1))) := by
      have hinner : (fun lam0 => sumNatBV t (fun lam1 =>
          (kerSizeF2 Qs lam0 * kerSizeF2 Qs lam0) * (kerSizeF2 Qs lam1 * kerSizeF2 Qs lam1))) =
          (fun lam0 => (kerSizeF2 Qs lam0 * kerSizeF2 Qs lam0) * S2) := by
        funext lam0; exact sumNatBV_mul_const t _ _
      rw [hinner]
      have hcomm : (fun lam0 => (kerSizeF2 Qs lam0 * kerSizeF2 Qs lam0) * S2) =
                   (fun lam0 => S2 * (kerSizeF2 Qs lam0 * kerSizeF2 Qs lam0)) := by
        funext lam0; exact Nat.mul_comm _ _
      rw [hcomm, sumNatBV_mul_const]
    have hR : 4 ^ n * K_rad_F4 Qs = sumNatBV t (fun lam0 => sumNatBV t (fun lam1 => 4 ^ n * kerSizeF4 Qs lam0 lam1)) := by
      unfold K_rad_F4
      rw [← sumNatBV_mul_const]
      congr 1; funext lam0
      rw [← sumNatBV_mul_const]
    rw [hL, hR]
    apply sumNatBV_le; intro lam0
    apply sumNatBV_le; intro lam1
    exact hpair lam0 lam1
  have hCS := sumNatBV_cauchy_schwarz t (kerSizeF2 Qs)
  have hCS_sq := Nat.mul_le_mul hCS hCS
  have h4t : 2 ^ t * 2 ^ t = 4 ^ t := by rw [← Nat.mul_pow]
  have hpow4 : K_rad_F2 Qs ^ 4 = (K_rad_F2 Qs * K_rad_F2 Qs) * (K_rad_F2 Qs * K_rad_F2 Qs) := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
  rw [hpow4, Nat.pow_add 4 t n]
  calc (K_rad_F2 Qs * K_rad_F2 Qs) * (K_rad_F2 Qs * K_rad_F2 Qs)
    _ ≤ (2 ^ t * S2) * (2 ^ t * S2) := hCS_sq
    _ = (2 ^ t * 2 ^ t) * (S2 * S2) := by ac_rfl
    _ = 4 ^ t * (S2 * S2) := by rw [h4t]
    _ ≤ 4 ^ t * (4 ^ n * K_rad_F4 Qs) := Nat.mul_le_mul_left _ hsum
    _ = 4 ^ t * 4 ^ n * K_rad_F4 Qs := by ac_rfl

/-! ## 4. Zero-Polarization Implies Exact Affine-Linearity on Every Coset (Closing the Bridge!) -/

/-- If `polar f (xorB w1 w2) = ...` — specifically, if a Boolean function `f` on `F_2^s`
    has `polar f u v = false` for all `u, v : BitVecN s`, then `f` IS an exact `AffForm s`! -/
def extractAffForm (s : Nat) (f : BitVecN s → Bool) : AffForm s where
  shift := f (zeroB s)
  lin   := fun i => xor (f (fun j => decide (j.val = i.val))) (f (zeroB s))

theorem zero_polar_eq_affForm (s : Nat) (f : BitVecN s → Bool)
    (hpol : ∀ u v : BitVecN s, polar f u v = false) (u : BitVecN s) :
    f u = (extractAffForm s f).eval u := by
  -- Prove by induction on `wt s u` (peeling off one true bit at a time)!
  have hadd : ∀ a b : BitVecN s, f (xorB a b) = xor (xor (f a) (f b)) (f (zeroB s)) := by
    intro a b
    have h := hpol a b
    unfold polar at h
    revert h
    cases (f (xorB a b)) <;> cases (f a) <;> cases (f b) <;> cases (f (zeroB s)) <;>
      intro h <;> first | rfl | cases h
  -- Prove by induction on `m` (matching bits `0..m-1` of `u`, rest `false`)!
  let prefixVec (m : Nat) : BitVecN s := fun i => if i.val < m then u i else false
  have hpref : ∀ m ≤ s, f (prefixVec m) =
      xor (f (zeroB s)) (dotBool s (extractAffForm s f).lin (prefixVec m)) := by
    intro m hm
    induction m with
    | zero =>
      have h0 : prefixVec 0 = zeroB s := by funext i; simp [prefixVec, zeroB]
      rw [h0, dotBool_zero_right, Bool.xor_false]
    | succ r ih =>
      have hr : r ≤ s := by omega
      have hr_lt : r < s := by omega
      let ei : BitVecN s := fun j => decide (j.val = r)
      cases hur : u ⟨r, hr_lt⟩ with
      | false =>
        have heq : prefixVec (r + 1) = prefixVec r := by
          funext i; unfold prefixVec
          by_cases h1 : i.val < r
          · have h2 : i.val < r + 1 := by omega
            simp [h1, h2]
          · by_cases h2 : i.val = r
            · have hi : i = ⟨r, hr_lt⟩ := Fin.ext h2
              have hlt : i.val < r + 1 := by omega
              simp [h1, hlt, hi, hur]
            · have hlt : ¬ (i.val < r + 1) := by omega
              simp [h1, hlt]
        rw [heq]; exact ih hr
      | true =>
        have heq : prefixVec (r + 1) = xorB (prefixVec r) ei := by
          funext i; unfold prefixVec xorB ei
          by_cases h1 : i.val < r
          · have h2 : i.val < r + 1 := by omega
            have hne : ¬ (i.val = r) := by omega
            simp [h1, h2, hne]
          · by_cases h2 : i.val = r
            · have hi : i = ⟨r, hr_lt⟩ := Fin.ext h2
              have hlt : i.val < r + 1 := by omega
              simp [h1, h2, hlt, hi, hur]
            · have hlt : ¬ (i.val < r + 1) := by omega
              simp [h1, h2, hlt]
        rw [heq, hadd (prefixVec r) ei, ih hr]
        change xor (xor (xor (f (zeroB s)) (dotBool s (extractAffForm s f).lin (prefixVec r))) (f ei)) (f (zeroB s)) =
               xor (f (zeroB s)) (dotBool s (extractAffForm s f).lin (fun i => xor (prefixVec r i) (ei i)))
        rw [dotBool_xor_right]
        have hei : dotBool s (extractAffForm s f).lin ei = xor (f ei) (f (zeroB s)) := by
          have hdot_sym : ∀ (k : Nat) (a b : BitVecN k), dotBool k a b = dotBool k b a := by
            intro k; induction k with
            | zero => intro _ _; rfl
            | succ l ihl =>
              intro a b; unfold dotBool; rw [ihl (tailB a) (tailB b), Bool.and_comm]
          rw [hdot_sym, dotBool_unit_vec s ⟨r, hr_lt⟩ (extractAffForm s f).lin]
          rfl
        rw [hei]
        cases (f (zeroB s)) <;> cases (dotBool s (extractAffForm s f).lin (prefixVec r)) <;>
          cases (f ei) <;> rfl
  have hfull : prefixVec s = u := by funext i; simp [prefixVec, i.isLt]
  have hres := hpref s (Nat.le_refl s)
  rw [hfull] at hres
  exact hres

/-- Pulling back any `Q : QuadPoly n` along an affine map `φ : AffMap s n` whose linear part
    is totally isotropic for `Q` (`∀ u v, polar Q.eval (φ.eval u xor φ.shift) (φ.eval v xor φ.shift) = false`)
    yields an exact `AffForm s`! -/
theorem quad_linear_on_isotropic_coset {s n : Nat} (Q : QuadPoly n) (φ : AffMap s n)
    (hiso : ∀ u v : BitVecN s,
      polar Q.eval (fun i => dotBool s (φ.lin i) u) (fun i => dotBool s (φ.lin i) v) = false) :
    ∃ L : AffForm s, ∀ u : BitVecN s, Q.eval (φ.eval u) = L.eval u := by
  refine ⟨extractAffForm s (fun u => Q.eval (φ.eval u)),
          fun u => zero_polar_eq_affForm s (fun u => Q.eval (φ.eval u)) ?_ u⟩
  intro u v
  -- Show `polar (Q o φ) u v = polar Q (φ_lin u) (φ_lin v) = false`!
  let lu : BitVecN n := fun i => dotBool s (φ.lin i) u
  let lv : BitVecN n := fun i => dotBool s (φ.lin i) v
  have hφ0 : φ.eval (zeroB s) = φ.shift := by
    funext i; unfold AffMap.eval; rw [dotBool_zero_right, Bool.xor_false]
  have hφu : φ.eval u = xorB φ.shift lu := rfl
  have hφv : φ.eval v = xorB φ.shift lv := rfl
  have hφuv : φ.eval (xorB u v) = xorB φ.shift (xorB lu lv) := by
    funext i; unfold AffMap.eval xorB lu lv
    change xor (φ.shift i) (dotBool s (φ.lin i) (fun j => xor (u j) (v j))) = _
    rw [dotBool_xor_right]
  -- Use `polar_quadPoly_xor_right` on `Q.eval (s xor a) = Q.eval s xor Q.eval a xor Q.eval 0 xor polar Q.eval s a`!
  have hshift_eq : ∀ a : BitVecN n,
      Q.eval (xorB φ.shift a) = xor (xor (Q.eval φ.shift) (Q.eval a)) (xor (Q.eval (zeroB n)) (polar Q.eval φ.shift a)) := by
    intro a; unfold polar
    cases (Q.eval (xorB φ.shift a)) <;> cases (Q.eval φ.shift) <;>
      cases (Q.eval a) <;> cases (Q.eval (zeroB n)) <;> rfl
  unfold polar; dsimp only
  rw [hφuv, hφu, hφv, hφ0, hshift_eq (xorB lu lv), hshift_eq lu, hshift_eq lv]
  rw [polar_quadPoly_xor_right Q φ.shift lu lv]
  have hpol_uv : xor (xor (Q.eval (xorB lu lv)) (Q.eval lu)) (xor (Q.eval lv) (Q.eval (zeroB n))) = false := hiso u v
  revert hpol_uv
  cases (Q.eval φ.shift) <;> cases (Q.eval (xorB lu lv)) <;> cases (Q.eval lu) <;>
    cases (Q.eval lv) <;> cases (Q.eval (zeroB n)) <;>
    cases (polar Q.eval φ.shift lu) <;> cases (polar Q.eval φ.shift lv) <;>
    intro hpol_uv <;> first | rfl | cases hpol_uv

/-- Intersecting an `AffineSubspace n` with a list of affine equations `Ls` produces
    either the empty set (`none`) or a smaller `AffineSubspace n` (`some A'`)! -/
theorem intersect_subspace_with_affForms {n : Nat} (A : AffineSubspace n) (Ls : List (AffForm n)) :
    (∀ x : BitVecN n, (A.ind x && Ls.all (fun L => !L.eval x)) = false) ∨
    ∃ A' : AffineSubspace n, ∀ x : BitVecN n, A'.ind x = (A.ind x && Ls.all (fun L => !L.eval x)) := by
  induction Ls generalizing A with
  | nil =>
    right; refine ⟨A, fun x => by simp⟩
  | cons L rest ih =>
    let L_sub : AffForm A.dim := L.pullback A.param
    cases hft : findTrue A.dim L_sub.lin with
    | none =>
      have hall_f := findTrue_none hft
      cases hsh : L_sub.shift with
      | true =>
        left
        intro x
        cases hax : A.ind x with
        | false => rfl
        | true =>
          obtain ⟨u, hu⟩ := subspace_mem_range A x hax
          have hval : L.eval x = true := by
            rw [← hu, ← AffForm.eval_pullback]
            unfold AffForm.eval; rw [hsh, dotBool_zero_of_all_false hall_f u]; rfl
          simp [hval]
      | false =>
        have hval_f : ∀ x : BitVecN n, A.ind x = true → L.eval x = false := by
          intro x hax
          obtain ⟨u, hu⟩ := subspace_mem_range A x hax
          rw [← hu, ← AffForm.eval_pullback]
          unfold AffForm.eval; rw [hsh, dotBool_zero_of_all_false hall_f u]; rfl
        rcases ih A with hempty | ⟨A', hA'⟩
        · left; intro x
          cases hax : A.ind x with
          | false => rfl
          | true =>
            have h1 := hempty x; rw [hax, Bool.true_and] at h1
            simp [hval_f x hax, h1]
        · right; refine ⟨A', fun x => ?_⟩
          rw [hA' x]
          cases hax : A.ind x with
          | false => rfl
          | true => simp [hval_f x hax]
    | some p =>
      cases hdim : A.dim with
      | zero =>
        rw [hdim] at p; exact Fin.elim0 p
      | succ s' =>
        have hp_orig : L_sub.lin p = true := findTrue_some hft
        let p' : Fin (s' + 1) := hdim ▸ p
        have hp' : (L.pullback (hdim ▸ A.param)).lin p' = true := by
          cases A; dsimp only at hdim hp_orig p' ⊢; subst hdim; exact hp_orig
        let A1 : AffineSubspace n := restrictSubspace A hdim L p' hp' false
        rcases ih A1 with hempty | ⟨A', hA'⟩
        · left; intro x
          have h1 := hempty x
          change ((A.ind x && (L.eval x == false)) && rest.all (fun L => !L.eval x)) = false at h1
          have heq : (A.ind x && (L :: rest).all (fun L => !L.eval x)) =
                     ((A.ind x && (L.eval x == false)) && rest.all (fun L => !L.eval x)) := by
            simp only [List.all_cons]
            cases (A.ind x) <;> cases (L.eval x) <;> cases (rest.all (fun L => !L.eval x)) <;> rfl
          rw [heq, h1]
        · right; refine ⟨A', fun x => ?_⟩
          rw [hA' x]
          change ((A.ind x && (L.eval x == false)) && rest.all (fun L => !L.eval x)) =
                 (A.ind x && (L :: rest).all (fun L => !L.eval x))
          simp only [List.all_cons]
          cases (A.ind x) <;> cases (L.eval x) <;> cases (rest.all (fun L => !L.eval x)) <;> rfl

/-- Evaluating `L` on the image of `hyperplaneMap L p b` identically produces `b`. -/
theorem eval_hyperplaneMap {k : Nat} (L : AffForm (k + 1)) (p : Fin (k + 1))
    (hp : L.lin p = true) (b : Bool) (v : BitVecN k) :
    L.eval ((hyperplaneMap L p b).eval v) = b := by
  rw [hyperplaneMap_eval_eq]
  unfold AffForm.eval
  rw [dotBool_insertBit k p L.lin _ v, hp, Bool.true_and]
  cases L.shift <;> cases b <;> cases (dotBool k (deleteBit p L.lin) v) <;> rfl

/-- The difference `u(φ(v)) xor u(φ(0))` equals `dotBool n u.lin (φ_lin v)`. -/
theorem affForm_eval_diff {s n : Nat} (u : AffForm n) (φ : AffMap s n) (v : BitVecN s) :
    xor (u.eval (φ.eval v)) (u.eval (φ.eval (zeroB s))) =
      dotBool n u.lin (fun i => dotBool s (φ.lin i) v) := by
  have hφ0 : φ.eval (zeroB s) = φ.shift := by
    funext i; unfold AffMap.eval; rw [dotBool_zero_right, Bool.xor_false]
  rw [hφ0]
  unfold AffForm.eval AffMap.eval
  change xor (xor u.shift (dotBool n u.lin (fun i => xor (φ.shift i) (dotBool s (φ.lin i) v))))
             (xor u.shift (dotBool n u.lin φ.shift)) = _
  rw [dotBool_xor_right]
  cases u.shift <;> cases (dotBool n u.lin φ.shift) <;>
    cases (dotBool n u.lin (fun i => dotBool s (φ.lin i) v)) <;> rfl

/-- Partitioning an `AffineSubspace n` `A` by `m` arbitrary `F_2`-affine forms `us : List (AffForm n)`
    produces a list of AT MOST `2^m` affine subspaces whose XOR equals `A.ind`, each lying inside
    the range of `A.param`, and on each subspace every `u in us` is constant on `B.param.eval`! -/
theorem partition_by_linear_forms {n : Nat} (A : AffineSubspace n) (us : List (AffForm n)) :
    ∃ parts : List (AffineSubspace n),
      parts.length ≤ 2 ^ us.length ∧
      (∀ x : BitVecN n, A.ind x = xorFuns (parts.map AffineSubspace.ind) x) ∧
      (∀ B ∈ parts, ∀ v : BitVecN B.dim, ∃ w : BitVecN A.dim, B.param.eval v = A.param.eval w) ∧
      (∀ B ∈ parts, ∀ u ∈ us, ∃ c : Bool, ∀ v : BitVecN B.dim, u.eval (B.param.eval v) = c) := by
  induction us generalizing A with
  | nil =>
    refine ⟨[A], by simp, fun x => by simp [xorFuns], ?_, fun _ _ _ hu => by cases hu⟩
    intro B hB v
    cases hB with
    | head => exact ⟨v, rfl⟩
    | tail _ h => cases h
  | cons u rest ih =>
    let u_sub : AffForm A.dim := u.pullback A.param
    cases hft : findTrue A.dim u_sub.lin with
    | none =>
      have hall_f := findTrue_none hft
      obtain ⟨parts, hlen, hxor, hrange, hconst⟩ := ih A
      refine ⟨parts, ?_, hxor, hrange, ?_⟩
      · simp only [List.length_cons, Nat.pow_succ]; omega
      · intro B hB L hL
        cases hL with
        | head =>
          refine ⟨u_sub.shift, fun v => ?_⟩
          obtain ⟨w, hw⟩ := hrange B hB v
          rw [hw, ← AffForm.eval_pullback]
          change xor u_sub.shift (dotBool A.dim u_sub.lin w) = u_sub.shift
          rw [dotBool_zero_of_all_false hall_f w, Bool.xor_false]
        | tail _ hL_tl => exact hconst B hB L hL_tl
    | some p =>
      cases A with
      | mk aind adim aparam asum =>
        cases adim with
        | zero => exact Fin.elim0 p
        | succ s' =>
          let A0_base : AffineSubspace n := ⟨aind, s' + 1, aparam, asum⟩
          have hp' : (u.pullback aparam).lin p = true := findTrue_some hft
          let A0 : AffineSubspace n := restrictSubspace A0_base rfl u p hp' false
          let A1 : AffineSubspace n := restrictSubspace A0_base rfl u p hp' true
          have hAb_range : ∀ (b : Bool) (v : BitVecN s'),
              ∃ w : BitVecN (s' + 1), (restrictSubspace A0_base rfl u p hp' b).param.eval v = aparam.eval w := by
            intro b v
            refine ⟨(hyperplaneMap (u.pullback aparam) p b).eval v, ?_⟩
            change (compAffMap aparam (hyperplaneMap (u.pullback aparam) p b)).eval v = _
            rw [compAffMap_eval]
          have hAb_val : ∀ (b : Bool) (v : BitVecN s'),
              u.eval ((restrictSubspace A0_base rfl u p hp' b).param.eval v) = b := by
            intro b v
            change u.eval ((compAffMap aparam (hyperplaneMap (u.pullback aparam) p b)).eval v) = b
            rw [compAffMap_eval, ← AffForm.eval_pullback]
            exact eval_hyperplaneMap (u.pullback aparam) p hp' b v
          obtain ⟨parts0, hlen0, hxor0, hrange0, hconst0⟩ := ih A0
          obtain ⟨parts1, hlen1, hxor1, hrange1, hconst1⟩ := ih A1
          refine ⟨parts0 ++ parts1, ?_, ?_, ?_, ?_⟩
          · rw [List.length_append]
            simp only [List.length_cons, Nat.pow_succ]; omega
          · intro x
            rw [List.map_append, xorFuns_append, ← hxor0 x, ← hxor1 x]
            change aind x = xor (aind x && (u.eval x == false)) (aind x && (u.eval x == true))
            cases (aind x) <;> cases (u.eval x) <;> rfl
          · intro B hB v
            rcases List.mem_append.mp hB with hB0 | hB1
            · obtain ⟨w0, hw0⟩ := hrange0 B hB0 v
              obtain ⟨w, hw⟩ := hAb_range false w0
              exact ⟨w, by rw [hw0, hw]⟩
            · obtain ⟨w1, hw1⟩ := hrange1 B hB1 v
              obtain ⟨w, hw⟩ := hAb_range true w1
              exact ⟨w, by rw [hw1, hw]⟩
          · intro B hB L hL
            rcases List.mem_append.mp hB with hB0 | hB1
            · cases hL with
              | head =>
                refine ⟨false, fun v => ?_⟩
                obtain ⟨w0, hw0⟩ := hrange0 B hB0 v
                rw [hw0, hAb_val false w0]
              | tail _ hL_tl => exact hconst0 B hB0 L hL_tl
            · cases hL with
              | head =>
                refine ⟨true, fun v => ?_⟩
                obtain ⟨w1, hw1⟩ := hrange1 B hB1 v
                rw [hw1, hAb_val true w1]
              | tail _ hL_tl => exact hconst1 B hB1 L hL_tl

/-! ## 5. Exact `F_4` Slice-Rank Decomposition, Pivot Elimination & Trace Restriction to `QuadCompression` -/

/-- XOR of two `QuadPoly n` polynomials. -/
def xorQuadPoly {n : Nat} (Q1 Q2 : QuadPoly n) : QuadPoly n where
  aff := ⟨xor Q1.aff.shift Q2.aff.shift, fun i => xor (Q1.aff.lin i) (Q2.aff.lin i)⟩
  terms := Q1.terms ++ Q2.terms

theorem foldr_xor_append {α : Type} (f : α → Bool) (l1 l2 : List α) :
    (l1 ++ l2).foldr (fun a acc => xor (f a) acc) false =
      xor (l1.foldr (fun a acc => xor (f a) acc) false)
          (l2.foldr (fun a acc => xor (f a) acc) false) := by
  induction l1 with
  | nil => simp
  | cons a rest ih =>
    change xor (f a) ((rest ++ l2).foldr (fun a acc => xor (f a) acc) false) =
           xor (xor (f a) (rest.foldr (fun a acc => xor (f a) acc) false))
               (l2.foldr (fun a acc => xor (f a) acc) false)
    rw [ih]
    cases (f a) <;> cases (rest.foldr (fun a acc => xor (f a) acc) false) <;>
      cases (l2.foldr (fun a acc => xor (f a) acc) false) <;> rfl

theorem eval_xorQuadPoly {n : Nat} (Q1 Q2 : QuadPoly n) (x : BitVecN n) :
    (xorQuadPoly Q1 Q2).eval x = xor (Q1.eval x) (Q2.eval x) := by
  unfold QuadPoly.eval xorQuadPoly; dsimp only
  have haff : (AffForm.mk (xor Q1.aff.shift Q2.aff.shift) (fun i => xor (Q1.aff.lin i) (Q2.aff.lin i))).eval x =
              xor (Q1.aff.eval x) (Q2.aff.eval x) := by
    unfold AffForm.eval
    have hdot : dotBool n (fun i => xor (Q1.aff.lin i) (Q2.aff.lin i)) x =
                xor (dotBool n Q1.aff.lin x) (dotBool n Q2.aff.lin x) := by
      have hsym : ∀ (k : Nat) (a b : BitVecN k), dotBool k a b = dotBool k b a := by
        intro k; induction k with
        | zero => intro _ _; rfl
        | succ l ihl => intro a b; unfold dotBool; rw [ihl (tailB a) (tailB b), Bool.and_comm]
      rw [hsym, dotBool_xor_right, hsym, hsym n x Q2.aff.lin]
    rw [hdot]
    cases Q1.aff.shift <;> cases Q2.aff.shift <;>
      cases (dotBool n Q1.aff.lin x) <;> cases (dotBool n Q2.aff.lin x) <;> rfl
  rw [haff, foldr_xor_append (fun p => p.1.eval x && p.2.eval x) Q1.terms Q2.terms]
  cases (Q1.aff.eval x) <;> cases (Q2.aff.eval x) <;>
    cases (Q1.terms.foldr (fun p acc => xor (p.1.eval x && p.2.eval x) acc) false) <;>
    cases (Q2.terms.foldr (fun p acc => xor (p.1.eval x && p.2.eval x) acc) false) <;> rfl

theorem linCombQuad_xor {n : Nat} (Qs : List (QuadPoly n)) (c1 c2 : BitVecN Qs.length) (x : BitVecN n) :
    linCombQuad Qs (xorB c1 c2) x = xor (linCombQuad Qs c1 x) (linCombQuad Qs c2 x) :=
  linCombList_xor Qs c1 c2 QuadPoly.eval x

theorem linCombQuad_zero {n : Nat} (Qs : List (QuadPoly n)) (x : BitVecN n) :
    linCombQuad Qs (zeroB Qs.length) x = false := by
  induction Qs with
  | nil => rfl
  | cons Q rest ih =>
    have hstep : linCombQuad (Q :: rest) (zeroB (Q :: rest).length) x =
        xor (false && Q.eval x) (linCombQuad rest (zeroB rest.length) x) := rfl
    rw [hstep, ih]; rfl

/-- Initial `(Q_i, e_i)` table pairing each `Q_i in Qs` with its unit coefficient vector `e_i`. -/
def initEntries {n : Nat} : (Qs : List (QuadPoly n)) → List (QuadPoly n × BitVecN Qs.length)
  | [] => []
  | Q :: rest =>
    (Q, consB true (zeroB rest.length)) ::
    (initEntries rest).map (fun e => (e.1, consB false e.2))

theorem initEntries_map_fst {n : Nat} (Qs : List (QuadPoly n)) :
    (initEntries Qs).map Prod.fst = Qs := by
  induction Qs with
  | nil => rfl
  | cons Q rest ih =>
    simp only [initEntries, List.map_cons, List.map_map]
    exact congrArg (Q :: ·) ih

theorem initEntries_eval {n : Nat} (Qs : List (QuadPoly n)) :
    ∀ e ∈ initEntries Qs, ∀ x : BitVecN n, e.1.eval x = linCombQuad Qs e.2 x := by
  induction Qs with
  | nil => intro _ h; cases h
  | cons Q rest ih =>
    intro e he x
    cases he with
    | head =>
      have hstep : linCombQuad (Q :: rest) (consB true (zeroB rest.length)) x =
          xor (true && Q.eval x) (linCombQuad rest (zeroB rest.length) x) := rfl
      rw [hstep, linCombQuad_zero]; simp
    | tail _ htl =>
      obtain ⟨e', he', heq⟩ := List.mem_map.mp htl
      subst heq
      have hstep : linCombQuad (Q :: rest) (consB false e'.2) x =
          xor (false && Q.eval x) (linCombQuad rest e'.2 x) := rfl
      rw [hstep, Bool.false_and, Bool.false_xor]
      exact ih e' he' x

/-- Pure-Lean Gaussian elimination of a list `fs` of `F_2`-linear functionals on `F_2^t`
    applied to an arbitrary list `entries : List (QuadPoly n × BitVecN t)` representing
    linear combinations of `Qs`:
    produces `(Q0, remQs)` with `remQs.length <= fs.length`, preserving ANY `xorB`-closed
    orthogonality invariant `Prev`, making every `(Q, c) in Q0` orthogonal to ALL `f in fs`,
    and preserving exact variety equivalence `entries = Q0 && remQs`! -/
theorem eliminate_quad_functionals_aux {n : Nat} (Qs : List (QuadPoly n))
    (fs : List (BitVecN Qs.length)) :
    ∀ (Prev : BitVecN Qs.length → Prop),
      (∀ a b, Prev a → Prev b → Prev (xorB a b)) →
      ∀ (entries : List (QuadPoly n × BitVecN Qs.length)),
        (∀ e ∈ entries, ∀ x : BitVecN n, e.1.eval x = linCombQuad Qs e.2 x) →
        (∀ e ∈ entries, Prev e.2) →
        ∃ (Q0 : List (QuadPoly n × BitVecN Qs.length)) (remQs : List (QuadPoly n)),
          remQs.length ≤ fs.length ∧
          (∀ e ∈ Q0, ∀ x : BitVecN n, e.1.eval x = linCombQuad Qs e.2 x) ∧
          (∀ e ∈ Q0, Prev e.2) ∧
          (∀ e ∈ Q0, ∀ f ∈ fs, dotBool Qs.length f e.2 = false) ∧
          (∀ x : BitVecN n, evalQuadSystem (entries.map Prod.fst) x =
            (evalQuadSystem (Q0.map Prod.fst) x && evalQuadSystem remQs x)) := by
  induction fs with
  | nil =>
    intro Prev _ entries heval hPrev
    refine ⟨entries, [], Nat.le_refl 0, heval, hPrev, (fun _ _ _ hf => by cases hf), fun x => ?_⟩
    simp [evalQuadSystem]
  | cons f rest ih =>
    intro Prev hPrev_xor entries heval hPrev
    let zeros := entries.filter (fun e => !dotBool Qs.length f e.2)
    let ones  := entries.filter (fun e => dotBool Qs.length f e.2)
    have hsplit_eval_aux : ∀ (es : List (QuadPoly n × BitVecN Qs.length)) (x : BitVecN n),
        evalQuadSystem (es.map Prod.fst) x =
          (evalQuadSystem ((es.filter (fun e => !dotBool Qs.length f e.2)).map Prod.fst) x &&
           evalQuadSystem ((es.filter (fun e => dotBool Qs.length f e.2)).map Prod.fst) x) := by
      intro es x
      unfold evalQuadSystem
      induction es with
      | nil => rfl
      | cons e tl ihe =>
        simp only [List.filter_cons, List.map_cons, List.all_cons]
        cases hd : dotBool Qs.length f e.2 with
        | false =>
          simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.all_cons, ihe]
          cases (!e.1.eval x) <;>
            cases ((List.filter (fun e => !dotBool Qs.length f e.2) tl).map Prod.fst |>.all (fun Q => !Q.eval x)) <;>
            cases ((List.filter (fun e => dotBool Qs.length f e.2) tl).map Prod.fst |>.all (fun Q => !Q.eval x)) <;> rfl
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.all_cons, ihe]
          cases (!e.1.eval x) <;>
            cases ((List.filter (fun e => !dotBool Qs.length f e.2) tl).map Prod.fst |>.all (fun Q => !Q.eval x)) <;>
            cases ((List.filter (fun e => dotBool Qs.length f e.2) tl).map Prod.fst |>.all (fun Q => !Q.eval x)) <;> rfl
    have hsplit_eval : ∀ x : BitVecN n,
        evalQuadSystem (entries.map Prod.fst) x =
          (evalQuadSystem (zeros.map Prod.fst) x && evalQuadSystem (ones.map Prod.fst) x) :=
      hsplit_eval_aux entries
    let Prev' : BitVecN Qs.length → Prop := fun c => Prev c ∧ dotBool Qs.length f c = false
    have hPrev'_xor : ∀ a b, Prev' a → Prev' b → Prev' (xorB a b) := by
      intro a b ha hb
      refine ⟨hPrev_xor a b ha.1 hb.1, ?_⟩
      change dotBool Qs.length f (fun i => xor (a i) (b i)) = false
      rw [dotBool_xor_right, ha.2, hb.2]; rfl
    cases hones : ones with
    | nil =>
      have hPrev'_entries : ∀ e ∈ entries, Prev' e.2 := by
        intro e he
        refine ⟨hPrev e he, ?_⟩
        cases hd : dotBool Qs.length f e.2 with
        | false => rfl
        | true =>
          have hmem : e ∈ ones := List.mem_filter.mpr ⟨he, hd⟩
          rw [hones] at hmem; cases hmem
      obtain ⟨Q0, remQs, hlen, hQ0_eval, hQ0_Prev', hQ0_rest, hsys⟩ := ih Prev' hPrev'_xor entries heval hPrev'_entries
      refine ⟨Q0, remQs, Nat.le_trans hlen (Nat.le_succ _), hQ0_eval,
              fun e he => (hQ0_Prev' e he).1, ?_, hsys⟩
      intro e he g hg
      cases hg with
      | head => exact (hQ0_Prev' e he).2
      | tail _ hg_tl => exact hQ0_rest e he g hg_tl
    | cons piv ones_tl =>
      have hpiv_mem : piv ∈ ones := by rw [hones]; exact List.Mem.head _
      have hpiv_in : piv ∈ entries := (List.mem_filter.mp hpiv_mem).1
      have hpiv_dot : dotBool Qs.length f piv.2 = true := (List.mem_filter.mp hpiv_mem).2
      let entries' : List (QuadPoly n × BitVecN Qs.length) :=
        zeros ++ ones_tl.map (fun e => (xorQuadPoly e.1 piv.1, xorB e.2 piv.2))
      have h_in_ones_tl : ∀ e ∈ ones_tl, e ∈ entries ∧ dotBool Qs.length f e.2 = true := by
        intro e he
        have hmem : e ∈ ones := by rw [hones]; exact List.Mem.tail _ he
        exact List.mem_filter.mp hmem
      have heval' : ∀ e ∈ entries', ∀ x : BitVecN n, e.1.eval x = linCombQuad Qs e.2 x := by
        intro e he x
        rcases List.mem_append.mp he with hz | ho
        · exact heval e (List.mem_filter.mp hz).1 x
        · obtain ⟨e0, he0, heq⟩ := List.mem_map.mp ho
          subst heq
          rw [eval_xorQuadPoly, linCombQuad_xor, heval e0 (h_in_ones_tl e0 he0).1 x, heval piv hpiv_in x]
      have hPrev'_entries' : ∀ e ∈ entries', Prev' e.2 := by
        intro e he
        rcases List.mem_append.mp he with hz | ho
        · have hz' := List.mem_filter.mp hz
          refine ⟨hPrev e hz'.1, ?_⟩
          cases hd : dotBool Qs.length f e.2 with
          | false => rfl
          | true => rw [hd] at hz'; cases hz'.2
        · obtain ⟨e0, he0, heq⟩ := List.mem_map.mp ho
          subst heq
          have h0 := h_in_ones_tl e0 he0
          refine ⟨hPrev_xor e0.2 piv.2 (hPrev e0 h0.1) (hPrev piv hpiv_in), ?_⟩
          change dotBool Qs.length f (fun i => xor (e0.2 i) (piv.2 i)) = false
          rw [dotBool_xor_right, h0.2, hpiv_dot]; rfl
      have hsys_step : ∀ x : BitVecN n,
          evalQuadSystem (entries.map Prod.fst) x =
            (evalQuadSystem (entries'.map Prod.fst) x && !piv.1.eval x) := by
        intro x
        rw [hsplit_eval x, hones]
        unfold evalQuadSystem
        simp only [entries', List.map_append, List.all_append, List.map_cons, List.all_cons]
        cases hp : piv.1.eval x with
        | true => simp
        | false =>
          have htl_eq : ∀ (ls : List (QuadPoly n × BitVecN Qs.length)),
                        ((ls.map (fun e => (xorQuadPoly e.1 piv.1, xorB e.2 piv.2))).map Prod.fst).all
                          (fun Q => !Q.eval x) =
                        (ls.map Prod.fst).all (fun Q => !Q.eval x) := by
            intro ls
            induction ls with
            | nil => rfl
            | cons a as iha =>
              simp only [List.map_cons, List.all_cons, eval_xorQuadPoly, hp, Bool.xor_false, iha]
          rw [htl_eq ones_tl]
          simp
      obtain ⟨Q0, remQs, hlen, hQ0_eval, hQ0_Prev', hQ0_rest, hsys_ih⟩ :=
        ih Prev' hPrev'_xor entries' heval' hPrev'_entries'
      refine ⟨Q0, piv.1 :: remQs, ?_, hQ0_eval, fun e he => (hQ0_Prev' e he).1, ?_, ?_⟩
      · simp only [List.length_cons]; omega
      · intro e he g hg
        cases hg with
        | head => exact (hQ0_Prev' e he).2
        | tail _ hg_tl => exact hQ0_rest e he g hg_tl
      · intro x
        rw [hsys_step x, hsys_ih x]
        unfold evalQuadSystem
        simp only [List.all_cons]
        cases (List.all (List.map Prod.fst Q0) fun Q => !Q.eval x) <;>
          cases (List.all remQs fun Q => !Q.eval x) <;>
          cases (!piv.1.eval x) <;> rfl

/-- An `F_4`-linear functional `f : F_4^k -> F_4` restricted to `F_2^k` is given by its
    `(re, im)` coefficient vectors in `F_2^k`: `f(x) = ⟨dotBool k re x, dotBool k im x⟩`. -/
structure F4LinForm (k : Nat) where
  re : BitVecN k
  im : BitVecN k

def F4LinForm.eval {k : Nat} (f : F4LinForm k) (x : BitVecN k) : F4 :=
  ⟨dotBool k f.re x, dotBool k f.im x⟩

/-- Exact `F_4` slice-rank decomposition of the polarization 3-tensor `T_{F_4}(lam, x, y) = B_{lam . Q}(x, y)`
    of size `(fSlices.length, uSlices.length, vSlices.length)`:
      for ALL `lam in F_2^t` and `x, y in F_2^n`:
        ⟨polar (linCombQuad Qs lam) x y, false⟩ =
          sum_{(f, g) in fSlices} f(lam) * g(x, y) +
          sum_{(u, h) in uSlices} u(x) * h(lam, y) +
          sum_{(v, k) in vSlices} v(y) * k(lam, x)   in F_4! -/
structure F4SliceDecomp {n : Nat} (Qs : List (QuadPoly n)) where
  fSlices : List (F4LinForm Qs.length × (BitVecN n → BitVecN n → F4))
  uSlices : List (F4LinForm n × (BitVecN Qs.length → BitVecN n → F4))
  vSlices : List (F4LinForm n × (BitVecN Qs.length → BitVecN n → F4))
  eq_tensor : ∀ (lam : BitVecN Qs.length) (x y : BitVecN n),
    (⟨polar (linCombQuad Qs lam) x y, false⟩ : F4) =
      F4.add
        (fSlices.foldr (fun p acc => F4.add (F4.mul (p.1.eval lam) (p.2 x y)) acc) F4.zero)
        (F4.add
          (uSlices.foldr (fun p acc => F4.add (F4.mul (p.1.eval x) (p.2 lam y)) acc) F4.zero)
          (vSlices.foldr (fun p acc => F4.add (F4.mul (p.1.eval y) (p.2 lam x)) acc) F4.zero))

theorem f4_foldr_zero {α : Type} (ls : List α) (g : α → F4) (h : ∀ a ∈ ls, g a = F4.zero) :
    ls.foldr (fun a acc => F4.add (g a) acc) F4.zero = F4.zero := by
  induction ls with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.foldr, h a (List.Mem.head _), ih (fun b hb => h b (List.Mem.tail _ hb))]
    rfl

theorem f4_slice_decomp_vanish {n : Nat} {Qs : List (QuadPoly n)} (D : F4SliceDecomp Qs)
    (lam : BitVecN Qs.length) (x y : BitVecN n)
    (hf : ∀ p ∈ D.fSlices, dotBool Qs.length p.1.re lam = false ∧ dotBool Qs.length p.1.im lam = false)
    (hu : ∀ p ∈ D.uSlices, dotBool n p.1.re x = false ∧ dotBool n p.1.im x = false)
    (hv : ∀ p ∈ D.vSlices, dotBool n p.1.re y = false ∧ dotBool n p.1.im y = false) :
    polar (linCombQuad Qs lam) x y = false := by
  have h1 : D.fSlices.foldr (fun p acc => F4.add (F4.mul (p.1.eval lam) (p.2 x y)) acc) F4.zero = F4.zero := by
    apply f4_foldr_zero
    intro p hp
    have ⟨hre, him⟩ := hf p hp
    have hev : p.1.eval lam = F4.zero := by unfold F4LinForm.eval F4.zero; rw [hre, him]
    rw [hev]; unfold F4.mul F4.zero; simp
  have h2 : D.uSlices.foldr (fun p acc => F4.add (F4.mul (p.1.eval x) (p.2 lam y)) acc) F4.zero = F4.zero := by
    apply f4_foldr_zero
    intro p hp
    have ⟨hre, him⟩ := hu p hp
    have hev : p.1.eval x = F4.zero := by unfold F4LinForm.eval F4.zero; rw [hre, him]
    rw [hev]; unfold F4.mul F4.zero; simp
  have h3 : D.vSlices.foldr (fun p acc => F4.add (F4.mul (p.1.eval y) (p.2 lam x)) acc) F4.zero = F4.zero := by
    apply f4_foldr_zero
    intro p hp
    have ⟨hre, him⟩ := hv p hp
    have hev : p.1.eval y = F4.zero := by unfold F4LinForm.eval F4.zero; rw [hre, him]
    rw [hev]; unfold F4.mul F4.zero; simp
  have heq := D.eq_tensor lam x y
  rw [h1, h2, h3] at heq
  exact congrArg F4.re heq

/-- Restrict an `AffineSubspace n` `B` (of dim `s' + 1`) by a quadratic `Q` that is
    affine-linear on `B.param` (`Q(B.param(u)) = L_sub(u)` with pivot `L_sub.lin p = true`). -/
def restrictSubspaceByQuad {n s' : Nat} (B : AffineSubspace n) (hdim : B.dim = s' + 1)
    (Q : QuadPoly n) (L_sub : AffForm (s' + 1))
    (hQ : ∀ u : BitVecN (s' + 1), Q.eval ((hdim ▸ B.param).eval u) = L_sub.eval u)
    (p : Fin (s' + 1)) (hp : L_sub.lin p = true) : AffineSubspace n where
  ind := fun x => B.ind x && !Q.eval x
  dim := s'
  param := compAffMap (hdim ▸ B.param) (hyperplaneMap L_sub p false)
  sum_eq := by
    intro h
    have hassoc : (fun x => (B.ind x && !Q.eval x) && h x) =
                  (fun x => B.ind x && ((!Q.eval x) && h x)) := by
      funext x; exact Bool.and_assoc _ _ _
    rw [hassoc, B.sum_eq]
    cases B with
    | mk bind bdim bparam bsum =>
      dsimp only at hdim hQ ⊢
      subst hdim
      have hpull : (fun u => (!Q.eval (bparam.eval u)) && h (bparam.eval u)) =
                   (fun u => (L_sub.eval u == false) && h (bparam.eval u)) := by
        funext u; rw [hQ u]; cases (L_sub.eval u) <;> rfl
      rw [hpull, sumF2_hyperplane L_sub p hp false (fun u => h (bparam.eval u))]
      congr 1; funext v; rw [compAffMap_eval]

/-- Intersecting an `AffineSubspace n` `B` with a list `Qs_iso` of quadratics that are ALL
    affine-linear on `B.param` yields either empty (`left`) or a single `AffineSubspace n` (`right`)! -/
theorem intersect_subspace_with_iso_quads {n : Nat} (Qs_iso : List (QuadPoly n)) :
    ∀ (B : AffineSubspace n),
      (∀ Q ∈ Qs_iso, ∃ L : AffForm B.dim, ∀ u : BitVecN B.dim, Q.eval (B.param.eval u) = L.eval u) →
      (∀ x : BitVecN n, (B.ind x && evalQuadSystem Qs_iso x) = false) ∨
      ∃ B' : AffineSubspace n, ∀ x : BitVecN n, B'.ind x = (B.ind x && evalQuadSystem Qs_iso x) := by
  induction Qs_iso with
  | nil =>
    intro B _
    right; refine ⟨B, fun x => by simp [evalQuadSystem]⟩
  | cons Q rest ih =>
    intro B hiso
    obtain ⟨L_sub, hQ⟩ := hiso Q (List.Mem.head _)
    cases hft : findTrue B.dim L_sub.lin with
    | none =>
      have hall_f := findTrue_none hft
      cases hsh : L_sub.shift with
      | true =>
        left
        intro x
        cases hbx : B.ind x with
        | false => rfl
        | true =>
          obtain ⟨u, hu⟩ := subspace_mem_range B x hbx
          have hval : Q.eval x = true := by
            rw [← hu, hQ u]; unfold AffForm.eval
            rw [hsh, dotBool_zero_of_all_false hall_f u]; rfl
          simp [evalQuadSystem, hval]
      | false =>
        have hval_f : ∀ x : BitVecN n, B.ind x = true → Q.eval x = false := by
          intro x hbx
          obtain ⟨u, hu⟩ := subspace_mem_range B x hbx
          rw [← hu, hQ u]; unfold AffForm.eval
          rw [hsh, dotBool_zero_of_all_false hall_f u]; rfl
        rcases ih B (fun Q' hQ' => hiso Q' (List.Mem.tail _ hQ')) with hempty | ⟨B', hB'⟩
        · left; intro x
          cases hbx : B.ind x with
          | false => rfl
          | true =>
            have h1 := hempty x; rw [hbx, Bool.true_and] at h1
            unfold evalQuadSystem at h1 ⊢
            simp only [List.all_cons, hval_f x hbx, Bool.not_false, Bool.true_and, h1]
        · right; refine ⟨B', fun x => ?_⟩
          rw [hB' x]
          cases hbx : B.ind x with
          | false => rfl
          | true =>
            unfold evalQuadSystem
            simp only [List.all_cons, hval_f x hbx, Bool.not_false, Bool.true_and]
    | some p =>
      cases hdim : B.dim with
      | zero =>
        rw [hdim] at p; exact Fin.elim0 p
      | succ s' =>
        have hp_orig : L_sub.lin p = true := findTrue_some hft
        let L_sub' : AffForm (s' + 1) := hdim ▸ L_sub
        let p' : Fin (s' + 1) := hdim ▸ p
        have hp' : L_sub'.lin p' = true := by
          cases B; dsimp only at hdim hp_orig L_sub' p' ⊢; subst hdim; exact hp_orig
        have hQ' : ∀ u : BitVecN (s' + 1), Q.eval ((hdim ▸ B.param).eval u) = L_sub'.eval u := by
          cases B; dsimp only at hdim hQ L_sub' ⊢; subst hdim; exact hQ
        let B1 : AffineSubspace n := restrictSubspaceByQuad B hdim Q L_sub' hQ' p' hp'
        have hiso1 : ∀ Q' ∈ rest, ∃ L' : AffForm B1.dim, ∀ v : BitVecN B1.dim, Q'.eval (B1.param.eval v) = L'.eval v := by
          intro Q' hQ'_mem
          obtain ⟨L0, hL0⟩ := hiso Q' (List.Mem.tail _ hQ'_mem)
          let L0' : AffForm (s' + 1) := hdim ▸ L0
          have hL0' : ∀ u : BitVecN (s' + 1), Q'.eval ((hdim ▸ B.param).eval u) = L0'.eval u := by
            cases B; dsimp only at hdim hL0 L0' ⊢; subst hdim; exact hL0
          refine ⟨L0'.pullback (hyperplaneMap L_sub' p' false), fun v => ?_⟩
          change Q'.eval ((compAffMap (hdim ▸ B.param) (hyperplaneMap L_sub' p' false)).eval v) = _
          rw [compAffMap_eval, hL0', AffForm.eval_pullback]
        rcases ih B1 hiso1 with hempty | ⟨B', hB'⟩
        · left; intro x
          have h1 := hempty x
          change ((B.ind x && !Q.eval x) && evalQuadSystem rest x) = false at h1
          have heq : (B.ind x && evalQuadSystem (Q :: rest) x) =
                     ((B.ind x && !Q.eval x) && evalQuadSystem rest x) := by
            unfold evalQuadSystem; simp only [List.all_cons, Bool.and_assoc]
          rw [heq, h1]
        · right; refine ⟨B', fun x => ?_⟩
          rw [hB' x]
          change ((B.ind x && !Q.eval x) && evalQuadSystem rest x) =
                 (B.ind x && evalQuadSystem (Q :: rest) x)
          unfold evalQuadSystem; simp only [List.all_cons, Bool.and_assoc]

/-- Helper to flatten a list of `F4LinForm k` into its `2 * ls.length` `F_2`-linear coefficient vectors. -/
def flattenF4Forms {k : Nat} : List (F4LinForm k) → List (BitVecN k)
  | [] => []
  | f :: rest => f.re :: f.im :: flattenF4Forms rest

theorem flattenF4Forms_length {k : Nat} (ls : List (F4LinForm k)) :
    (flattenF4Forms ls).length = 2 * ls.length := by
  induction ls with
  | nil => rfl
  | cons _ rest ih =>
    simp only [flattenF4Forms, List.length_cons, ih]; omega

theorem flattenF4Forms_mem_re {k : Nat} {ls : List (F4LinForm k)} {f : F4LinForm k} (hf : f ∈ ls) :
    f.re ∈ flattenF4Forms ls := by
  induction ls with
  | nil => cases hf
  | cons a rest ih =>
    cases hf with
    | head => exact List.Mem.head _
    | tail _ htl => exact List.Mem.tail _ (List.Mem.tail _ (ih htl))

theorem flattenF4Forms_mem_im {k : Nat} {ls : List (F4LinForm k)} {f : F4LinForm k} (hf : f ∈ ls) :
    f.im ∈ flattenF4Forms ls := by
  induction ls with
  | nil => cases hf
  | cons a rest ih =>
    cases hf with
    | head => exact List.Mem.tail _ (List.Mem.head _)
    | tail _ htl => exact List.Mem.tail _ (List.Mem.tail _ (ih htl))

/-- THEOREM 3 (TRACE RESTRICTION FROM `F_4` SLICE-RANK DECOMPOSITION TO `QuadCompression`):
    Given ANY `F4SliceDecomp Qs` `D` of size `(r1, m1, m2)`:
    there exists a constructive `QuadCompression n (evalQuadSystem Qs)` `C` with:
      - `C.cosets.length <= 2 ^ (2 * (D.uSlices.length + D.vSlices.length))`
      - `C.remQs.length  <= 2 * D.fSlices.length`
      - `C.cosets.length * 2 ^ (2 * C.remQs.length) <= 2 ^ (4 * (D.fSlices.length + D.uSlices.length + D.vSlices.length))`! -/
theorem f4_slice_decomp_to_quad_compression {n : Nat} (Qs : List (QuadPoly n))
    (D : F4SliceDecomp Qs) :
    ∃ C : QuadCompression n (evalQuadSystem Qs),
      C.cosets.length ≤ 2 ^ (2 * (D.uSlices.length + D.vSlices.length)) ∧
      C.remQs.length ≤ 2 * D.fSlices.length ∧
      C.cosets.length * 2 ^ (2 * C.remQs.length) ≤
        2 ^ (4 * (D.fSlices.length + D.uSlices.length + D.vSlices.length)) := by
  -- Step 1: Eliminate the `<= 2 * r1` `F_2`-functionals on `lambda` from `D.fSlices`!
  let f_vecs : List (BitVecN Qs.length) := flattenF4Forms (D.fSlices.map Prod.fst)
  obtain ⟨Q0, remQs, hrem_len, hQ0_eval, _, hQ0_orth, hsys⟩ :=
    eliminate_quad_functionals_aux Qs f_vecs (fun _ => True) (fun _ _ _ _ => trivial)
      (initEntries Qs) (initEntries_eval Qs) (fun _ _ => trivial)
  rw [initEntries_map_fst] at hsys
  have hrem_bd : remQs.length ≤ 2 * D.fSlices.length := by
    have hfl : f_vecs.length = 2 * D.fSlices.length := by
      simp only [f_vecs, flattenF4Forms_length, List.length_map]
    omega
  -- Step 2: Partition `F_2^n` by the `2 * (m1 + m2)` `F_2`-linear forms from `D.uSlices` and `D.vSlices`!
  let uv_vecs : List (BitVecN n) := flattenF4Forms ((D.uSlices.map Prod.fst) ++ (D.vSlices.map Prod.fst))
  let w_forms : List (AffForm n) := uv_vecs.map (fun v => ⟨false, v⟩)
  obtain ⟨parts, hparts_len, hparts_xor, _, hparts_const⟩ :=
    partition_by_linear_forms (fullSubspace n) w_forms
  have hw_len : w_forms.length = 2 * (D.uSlices.length + D.vSlices.length) := by
    simp only [w_forms, uv_vecs, List.length_map, flattenF4Forms_length, List.length_append]
  -- Step 3: On every `B in parts`, every `Q in Q0.map Prod.fst` is affine-linear on `B.param`!
  have hB_iso : ∀ B ∈ parts, ∀ Q ∈ Q0.map Prod.fst,
      ∃ L : AffForm B.dim, ∀ v : BitVecN B.dim, Q.eval (B.param.eval v) = L.eval v := by
    intro B hB Q hQ_mem
    obtain ⟨e, he_mem, he_eq⟩ := List.mem_map.mp hQ_mem
    subst he_eq
    apply quad_linear_on_isotropic_coset e.1 B.param
    intro v1 v2
    have hpol_eq : polar e.1.eval = polar (linCombQuad Qs e.2) := by
      funext a b; unfold polar; rw [hQ0_eval e he_mem, hQ0_eval e he_mem, hQ0_eval e he_mem, hQ0_eval e he_mem]
    rw [hpol_eq]
    have hdot_zero : ∀ w ∈ uv_vecs, ∀ v : BitVecN B.dim,
        dotBool n w (fun i => dotBool B.dim (B.param.lin i) v) = false := by
      intro w hw v
      have hw_form : (⟨false, w⟩ : AffForm n) ∈ w_forms := List.mem_map.mpr ⟨w, hw, rfl⟩
      obtain ⟨c, hc⟩ := hparts_const B hB ⟨false, w⟩ hw_form
      have hdiff := affForm_eval_diff (⟨false, w⟩ : AffForm n) B.param v
      rw [hc v, hc (zeroB B.dim), Bool.xor_self] at hdiff
      exact hdiff.symm
    apply f4_slice_decomp_vanish D e.2
    · intro p hp
      have hp_fst : p.1 ∈ D.fSlices.map Prod.fst := List.mem_map.mpr ⟨p, hp, rfl⟩
      exact ⟨hQ0_orth e he_mem p.1.re (flattenF4Forms_mem_re hp_fst),
             hQ0_orth e he_mem p.1.im (flattenF4Forms_mem_im hp_fst)⟩
    · intro p hp
      have hp_fst : p.1 ∈ (D.uSlices.map Prod.fst) ++ (D.vSlices.map Prod.fst) :=
        List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨p, hp, rfl⟩))
      exact ⟨hdot_zero p.1.re (flattenF4Forms_mem_re hp_fst) v1,
             hdot_zero p.1.im (flattenF4Forms_mem_im hp_fst) v1⟩
    · intro p hp
      have hp_fst : p.1 ∈ (D.uSlices.map Prod.fst) ++ (D.vSlices.map Prod.fst) :=
        List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨p, hp, rfl⟩))
      exact ⟨hdot_zero p.1.re (flattenF4Forms_mem_re hp_fst) v2,
             hdot_zero p.1.im (flattenF4Forms_mem_im hp_fst) v2⟩
  -- Step 4: Intersect each `B in parts` with `Q0.map Prod.fst` to collect non-empty affine cosets!
  have hcollect : ∀ (ps : List (AffineSubspace n)),
      (∀ B ∈ ps, ∀ Q ∈ Q0.map Prod.fst,
        ∃ L : AffForm B.dim, ∀ v : BitVecN B.dim, Q.eval (B.param.eval v) = L.eval v) →
      ∃ cosets : List (AffineSubspace n),
        cosets.length ≤ ps.length ∧
        ∀ x : BitVecN n,
          xorFuns (cosets.map fun A => fun y => A.ind y && evalQuadSystem remQs y) x =
          (xorFuns (ps.map AffineSubspace.ind) x && evalQuadSystem (Q0.map Prod.fst) x && evalQuadSystem remQs x) := by
    intro ps
    induction ps with
    | nil =>
      intro _
      refine ⟨[], Nat.le_refl 0, fun x => by simp [xorFuns]⟩
    | cons B rest ih =>
      intro hps
      obtain ⟨cosets_tl, hlen_tl, hxor_tl⟩ := ih (fun B' hB' => hps B' (List.Mem.tail _ hB'))
      rcases intersect_subspace_with_iso_quads (Q0.map Prod.fst) B (hps B (List.Mem.head _)) with hempty | ⟨B', hB'⟩
      · refine ⟨cosets_tl, Nat.le_trans hlen_tl (Nat.le_succ _), fun x => ?_⟩
        rw [hxor_tl x]
        have hB0 := hempty x
        change (xorFuns (rest.map AffineSubspace.ind) x && evalQuadSystem (Q0.map Prod.fst) x && evalQuadSystem remQs x) =
               (xor (B.ind x) (xorFuns (rest.map AffineSubspace.ind) x) && evalQuadSystem (Q0.map Prod.fst) x && evalQuadSystem remQs x)
        cases hbx : B.ind x <;> cases hq0 : evalQuadSystem (Q0.map Prod.fst) x <;>
          cases (xorFuns (rest.map AffineSubspace.ind) x) <;> cases (evalQuadSystem remQs x) <;>
          first | rfl | (rw [hbx, hq0] at hB0; cases hB0)
      · refine ⟨B' :: cosets_tl, Nat.succ_le_succ hlen_tl, fun x => ?_⟩
        change xor (B'.ind x && evalQuadSystem remQs x)
                   (xorFuns (cosets_tl.map fun A => fun y => A.ind y && evalQuadSystem remQs y) x) =
               (xor (B.ind x) (xorFuns (rest.map AffineSubspace.ind) x) && evalQuadSystem (Q0.map Prod.fst) x && evalQuadSystem remQs x)
        rw [hB' x, hxor_tl x]
        cases (B.ind x) <;> cases (xorFuns (rest.map AffineSubspace.ind) x) <;>
          cases (evalQuadSystem (Q0.map Prod.fst) x) <;> cases (evalQuadSystem remQs x) <;> rfl
  obtain ⟨cosets, hcos_len, hcos_xor⟩ := hcollect parts hB_iso
  let C : QuadCompression n (evalQuadSystem Qs) := {
    cosets := cosets
    remQs  := remQs
    eq_xor := fun x => by
      rw [hcos_xor x, ← hparts_xor x, hsys x]
      rfl
  }
  have hcos_bd : C.cosets.length ≤ 2 ^ (2 * (D.uSlices.length + D.vSlices.length)) := by
    rw [← hw_len]; exact Nat.le_trans hcos_len hparts_len
  refine ⟨C, hcos_bd, hrem_bd, ?_⟩
  have hpow_rem : 2 ^ (2 * C.remQs.length) ≤ 2 ^ (4 * D.fSlices.length) := by
    apply Nat.pow_le_pow_right (by decide)
    change 2 * remQs.length ≤ 4 * D.fSlices.length
    omega
  have hprod_le : C.cosets.length * 2 ^ (2 * C.remQs.length) ≤
      2 ^ (2 * (D.uSlices.length + D.vSlices.length)) * 2 ^ (4 * D.fSlices.length) :=
    Nat.mul_le_mul hcos_bd hpow_rem
  have hpow_eq : 2 ^ (2 * (D.uSlices.length + D.vSlices.length)) * 2 ^ (4 * D.fSlices.length) =
      2 ^ (2 * (D.uSlices.length + D.vSlices.length) + 4 * D.fSlices.length) :=
    (Nat.pow_add 2 _ _).symm
  rw [hpow_eq] at hprod_le
  exact Nat.le_trans hprod_le (Nat.pow_le_pow_right (by decide) (by omega))

/-! ## 6. End-to-End Conjecture Q Theorem (`dense => F_4 AR <= 4c => QuadCompression => 2^{\Omega(n)}`) -/

/-- Combining Theorem 1 (`quad_variety_cauchy_schwarz`) and Theorem 2 (`f2_to_f4_analytic_rank_lift`):
    If a quadratic variety `Qs` on `F_2^n` is dense (`2^n <= |V| * 2^c`), then its `F_4` radical count
    satisfies the pure-Nat analytic-rank bound `4^(Qs.length + n) <= 4^(4*c) * K_rad_F4 Qs`
    (equivalently, `AR_{F_4}(T_{F_4}) <= 4 * c`)! -/
theorem dense_variety_f4_analytic_rank {n c : Nat} (Qs : List (QuadPoly n))
    (hdense : 2 ^ n ≤ (suppList n (evalQuadSystem Qs)).length * 2 ^ c) :
    4 ^ (Qs.length + n) ≤ 4 ^ (4 * c) * K_rad_F4 Qs := by
  let V := (suppList n (evalQuadSystem Qs)).length
  let t := Qs.length
  -- Step 1: `2^(n + t) <= 2^(2*c) * K_rad_F2 Qs`!
  have hF2 : 2 ^ (n + t) ≤ 2 ^ (2 * c) * K_rad_F2 Qs := by
    have hsq : 2 ^ n * 2 ^ n ≤ (V * 2 ^ c) * (V * 2 ^ c) := Nat.mul_le_mul hdense hdense
    have hmul_t : 2 ^ n * 2 ^ n * 2 ^ t ≤ (V * 2 ^ c) * (V * 2 ^ c) * 2 ^ t :=
      Nat.mul_le_mul_right (2 ^ t) hsq
    have hCS := quad_variety_cauchy_schwarz Qs
    have hRHS : (V * 2 ^ c) * (V * 2 ^ c) * 2 ^ t ≤ 2 ^ n * K_rad_F2 Qs * (2 ^ c * 2 ^ c) := by
      have heq : (V * 2 ^ c) * (V * 2 ^ c) * 2 ^ t = (V * V * 2 ^ t) * (2 ^ c * 2 ^ c) := by ac_rfl
      rw [heq]
      exact Nat.mul_le_mul_right (2 ^ c * 2 ^ c) hCS
    have hcomb := Nat.le_trans hmul_t hRHS
    have hpos : 2 ^ n > 0 := Nat.pow_pos (by decide)
    have h2c : 2 ^ c * 2 ^ c = 2 ^ (2 * c) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hL : 2 ^ n * 2 ^ n * 2 ^ t = 2 ^ n * 2 ^ (n + t) := by
      rw [Nat.pow_add, Nat.mul_assoc]
    have hR : 2 ^ n * K_rad_F2 Qs * (2 ^ c * 2 ^ c) = 2 ^ n * (2 ^ (2 * c) * K_rad_F2 Qs) := by
      rw [h2c]; ac_rfl
    rw [hL, hR] at hcomb
    exact Nat.le_of_mul_le_mul_left hcomb hpos
  -- Step 2: Raise to the 4th power and apply `f2_to_f4_analytic_rank_lift`!
  have hF2_2 := Nat.mul_le_mul hF2 hF2
  have hF2_4 := Nat.mul_le_mul hF2_2 hF2_2
  have hlift := f2_to_f4_analytic_rank_lift Qs
  have hpow4_K : ((K_rad_F2 Qs * K_rad_F2 Qs) * (K_rad_F2 Qs * K_rad_F2 Qs)) = K_rad_F2 Qs ^ 4 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
  have h4_tn : (2 ^ (n + t) * 2 ^ (n + t)) * (2 ^ (n + t) * 2 ^ (n + t)) =
               4 ^ (t + n) * 4 ^ (t + n) := by
    have h1 : 2 ^ (n + t) * 2 ^ (n + t) = 4 ^ (t + n) := by
      rw [← Nat.mul_pow, Nat.add_comm n t]
    rw [h1]
  have h4_4c : (2 ^ (2 * c) * 2 ^ (2 * c)) * (2 ^ (2 * c) * 2 ^ (2 * c)) = 4 ^ (4 * c) := by
    have h1 : 2 ^ (2 * c) * 2 ^ (2 * c) = 4 ^ (2 * c) := by rw [← Nat.mul_pow]
    rw [h1, ← Nat.pow_add]; congr 1; omega
  have hstep : 4 ^ (t + n) * 4 ^ (t + n) ≤ 4 ^ (t + n) * (4 ^ (4 * c) * K_rad_F4 Qs) := by
    calc 4 ^ (t + n) * 4 ^ (t + n)
      _ = (2 ^ (n + t) * 2 ^ (n + t)) * (2 ^ (n + t) * 2 ^ (n + t)) := h4_tn.symm
      _ ≤ ((2 ^ (2 * c) * K_rad_F2 Qs) * (2 ^ (2 * c) * K_rad_F2 Qs)) *
          ((2 ^ (2 * c) * K_rad_F2 Qs) * (2 ^ (2 * c) * K_rad_F2 Qs)) := hF2_4
      _ = ((2 ^ (2 * c) * 2 ^ (2 * c)) * (2 ^ (2 * c) * 2 ^ (2 * c))) *
          ((K_rad_F2 Qs * K_rad_F2 Qs) * (K_rad_F2 Qs * K_rad_F2 Qs)) := by ac_rfl
      _ = 4 ^ (4 * c) * K_rad_F2 Qs ^ 4 := by rw [h4_4c, hpow4_K]
      _ ≤ 4 ^ (4 * c) * (4 ^ (t + n) * K_rad_F4 Qs) := Nat.mul_le_mul_left _ hlift
      _ = 4 ^ (t + n) * (4 ^ (4 * c) * K_rad_F4 Qs) := by ac_rfl
  exact Nat.le_of_mul_le_mul_left hstep (Nat.pow_pos (by decide : 4 > 0))

/-- GRAND FINALE — END-TO-END CONJECTURE Q EXPONENTIAL LOWER BOUND:
    Given ONLY the published Cohen-Moshkovitz [STOC 2021 / Discrete Analysis 2022, Thm 1]
    analytic-rank-to-slice-rank inequality over `F_4` (`hCM`, with `C_CM = 33`, since
    `SR_{F_4}(T) <= 8.13 * AR_{F_4}(T) <= 8.13 * 4c < 33*c`):
    EVERY unrestricted depth-4 `Sigma-Pi-Sigma-Pi_2(F_2) = MOD_2 o AND o MOD_2 o AND_2`
    circuit `vars` computing `EXACT_{a*m}` on `n = (a + b) * m` bits (for ANY `a, b` with
    `a + 4*C_CM + 1 <= b`, e.g. `C_CM = 33, a = 12933, b = 13067`) satisfies:
      `(a + b)^((a + b)*m) <= ((a + b)*m + 1) * (a^a * b^b * 2^(a + b - 1))^m * vars.length`,
    yielding `vars.length >= Omega(n^{-1/2} * 2^{n / 51800}) = 2^{\Omega(n)}`!

    ZERO Mathlib. ZERO `sorry`. ZERO custom `axiom`s. -/
theorem conjecture_q_end_to_end (C_CM a b m : Nat)
    (ha : a > 0) (hb : b > 0) (hgap : a + 4 * C_CM + 1 ≤ b)
    (vars : List (List (QuadPoly ((a + b) * m))))
    (hcomp : ∀ x : BitVecN ((a + b) * m),
      exactWt ((a + b) * m) (a * m) x = xorFuns (vars.map evalQuadSystem) x)
    (hCM : ∀ Qs ∈ vars,
      4 ^ (Qs.length + (a + b) * m) ≤ 4 ^ (4 * m) * K_rad_F4 Qs →
      ∃ D : F4SliceDecomp Qs,
        D.fSlices.length + D.uSlices.length + D.vSlices.length ≤ C_CM * m) :
    (a + b) ^ ((a + b) * m) ≤
      ((a + b) * m + 1) * (a ^ a * b ^ b * 2 ^ (a + b - 1)) ^ m * vars.length := by
  apply depth4_quad_variety_exponential_form (4 * C_CM) a b m ha hb hgap vars hcomp
  intro Qs hQs
  let n := (a + b) * m
  by_cases hsparse : (suppList n (evalQuadSystem Qs)).length ≤ 2 ^ (n - m)
  · exact Or.inl hsparse
  · right
    have hdense_gt : 2 ^ (n - m) < (suppList n (evalQuadSystem Qs)).length := Nat.lt_of_not_le hsparse
    have hm_le : m ≤ n := by
      change m ≤ (a + b) * m
      have h1 : 1 * m ≤ (a + b) * m := Nat.mul_le_mul_right m (by omega)
      simpa using h1
    have hdense : 2 ^ n ≤ (suppList n (evalQuadSystem Qs)).length * 2 ^ m := by
      have hpow : 2 ^ n = 2 ^ (n - m) * 2 ^ m := by
        rw [← Nat.pow_add, Nat.sub_add_cancel hm_le]
      rw [hpow]
      exact Nat.mul_le_mul_right (2 ^ m) (Nat.le_of_lt hdense_gt)
    have hAR := dense_variety_f4_analytic_rank Qs hdense
    obtain ⟨D, hD_rk⟩ := hCM Qs hQs hAR
    obtain ⟨C, _, _, hC_bd⟩ := f4_slice_decomp_to_quad_compression Qs D
    refine ⟨C, Nat.le_trans hC_bd (Nat.pow_le_pow_right (by decide) ?_)⟩
    calc 4 * (D.fSlices.length + D.uSlices.length + D.vSlices.length)
      _ ≤ 4 * (C_CM * m) := Nat.mul_le_mul_left 4 hD_rk
      _ = 4 * C_CM * m := by ac_rfl

end PnpFrontiers.ConjectureQBridge
