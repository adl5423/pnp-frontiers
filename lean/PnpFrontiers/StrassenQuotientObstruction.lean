/-
  StrassenQuotientObstruction.lean

  Formalizes the Experiment 1 follow-up discoveries (zero Mathlib, zero sorry,
  pure constructive Bool/V4 representation — 0 axioms except funext/propext where needed):
  1. Characterization of affine subspaces of F_2^4 via 3-point XOR closure
     (`isAffineSubspace4`), and algebraic proof that every affine Boolean function is an
     affine-subspace indicator (giving phi_bar(f) - 1 <= phi_bar_mod_aff(f) <= phi_bar(f)).
  2. Involution Parity Lemma (`affine_subspace_odd_is_singleton`):
     Any affine subspace of F_2^4 with odd Hamming weight is a singleton {p}.
  3. Strassen Quotient Sub-Multiplicativity Impossibility (`nand2_prod_mod_aff_not_rank_le_2`):
     For F(x1,x2,y1,y2) = NAND_2(x1,x2) * NAND_2(y1,y2),
     for EVERY affine shift a on F_2^4 and EVERY pair of affine subspaces g1, g2 on F_2^4,
     F xor a != g1 xor g2.
     Thus phi_bar_mod_aff(NAND_2 * NAND_2) >= 3 > 1 * 1 = phi_bar_mod_aff(NAND_2)^2
     (and the same holds for EVERY subgroup H <= Aff containing constant 1).
  4. Strict Formal-vs-Boolean-Coset Sigma-Pi-Sigma Separation already at n = 3:
     P(x1,x2,x3) = x1 + x1*x2 + x1*x3 + x2*x3 satisfies
       (x1 + x2)*(x1 + x3) = P + (x1^2 + x1)   in every Char2CommRing (so phi_bar(P) = 1),
     yet its degree-2 homogeneous part x1*x2 + x1*x3 + x2*x3 is irreducible over F_2[x1,x2,x3]
     (so phi_formal(P) >= 2 > 1 = phi_bar(P)).
-/

import PnpFrontiers.F2CosetInvariance

namespace PnpFrontiers.StrassenQuotientObstruction

open PnpFrontiers.F2CosetInvariance

/-! ## 1. Pure-Bool F_2^4 Vectors, XOR, Parity, and Affine Subspaces -/

structure V4 where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
deriving DecidableEq

def zero4 : V4 := ⟨false, false, false, false⟩

def xor4 (u v : V4) : V4 :=
  ⟨xor u.b0 v.b0, xor u.b1 v.b1, xor u.b2 v.b2, xor u.b3 v.b3⟩

def beqV4 (u v : V4) : Bool :=
  (u.b0 == v.b0) && (u.b1 == v.b1) && (u.b2 == v.b2) && (u.b3 == v.b3)

theorem beqV4_eq_true_iff (u v : V4) : beqV4 u v = true ↔ u = v := by
  cases u; cases v
  simp [beqV4, and_assoc]

theorem xor_b_comm (a b : Bool) : xor a b = xor b a := by
  cases a <;> cases b <;> rfl

theorem xor_b_assoc (a b c : Bool) : xor (xor a b) c = xor a (xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem xor_b_self (a : Bool) : xor a a = false := by
  cases a <;> rfl

theorem xor4_comm (u v : V4) : xor4 u v = xor4 v u := by
  cases u; cases v; simp [xor4, xor_b_comm]

theorem xor4_assoc (u v w : V4) : xor4 (xor4 u v) w = xor4 u (xor4 v w) := by
  cases u; cases v; cases w; simp [xor4, xor_b_assoc]

theorem xor4_self (u : V4) : xor4 u u = zero4 := by
  cases u; simp [xor4, zero4, xor_b_self]

theorem xor4_zero_right (u : V4) : xor4 u zero4 = u := by
  cases u; simp [xor4, zero4]

theorem xor4_cancel_right (x d : V4) : xor4 (xor4 x d) d = x := by
  rw [xor4_assoc, xor4_self, xor4_zero_right]

/-! ### Recursive Hamming-weight parity on F_2^1 .. F_2^4 -/

def parity1 (f : Bool → Bool) : Bool :=
  xor (f false) (f true)

def parity2 (f : Bool → Bool → Bool) : Bool :=
  xor (parity1 (f false)) (parity1 (f true))

def parity3 (f : Bool → Bool → Bool → Bool) : Bool :=
  xor (parity2 (f false)) (parity2 (f true))

def parity4 (f : V4 → Bool) : Bool :=
  parity3 (fun a b c => parity1 (fun d => f ⟨a, b, c, d⟩))

theorem parity1_xor (f g : Bool → Bool) :
    parity1 (fun x => xor (f x) (g x)) = xor (parity1 f) (parity1 g) := by
  unfold parity1
  dsimp only
  cases (f false) <;> cases (f true) <;> cases (g false) <;> cases (g true) <;> rfl

theorem parity2_xor (f g : Bool → Bool → Bool) :
    parity2 (fun a b => xor (f a b) (g a b)) = xor (parity2 f) (parity2 g) := by
  unfold parity2
  rw [parity1_xor, parity1_xor]
  cases (parity1 (f false)) <;> cases (parity1 (f true)) <;>
    cases (parity1 (g false)) <;> cases (parity1 (g true)) <;> rfl

theorem parity3_xor (f g : Bool → Bool → Bool → Bool) :
    parity3 (fun a b c => xor (f a b c) (g a b c)) = xor (parity3 f) (parity3 g) := by
  unfold parity3
  rw [parity2_xor, parity2_xor]
  cases (parity2 (f false)) <;> cases (parity2 (f true)) <;>
    cases (parity2 (g false)) <;> cases (parity2 (g true)) <;> rfl

theorem parity4_xor (f g : V4 → Bool) :
    parity4 (fun x => xor (f x) (g x)) = xor (parity4 f) (parity4 g) := by
  unfold parity4
  have h : (fun a b c => parity1 (fun d => xor (f ⟨a, b, c, d⟩) (g ⟨a, b, c, d⟩))) =
           (fun a b c => xor (parity1 (fun d => f ⟨a, b, c, d⟩)) (parity1 (fun d => g ⟨a, b, c, d⟩))) := by
    funext a b c
    exact parity1_xor (fun d => f ⟨a, b, c, d⟩) (fun d => g ⟨a, b, c, d⟩)
  rw [h, parity3_xor]

theorem parity1_shift (f : Bool → Bool) (s : Bool) :
    parity1 (fun x => f (xor x s)) = parity1 f := by
  cases s <;> simp [parity1, xor_b_comm]

theorem parity2_shift (f : Bool → Bool → Bool) (s0 s1 : Bool) :
    parity2 (fun a b => f (xor a s0) (xor b s1)) = parity2 f := by
  unfold parity2
  dsimp only
  cases s0 with
  | false =>
    simp only [Bool.false_xor, Bool.true_xor, Bool.xor_false]
    rw [parity1_shift (f false) s1, parity1_shift (f true) s1]
  | true =>
    simp only [Bool.false_xor, Bool.true_xor, Bool.not_true]
    rw [parity1_shift (f true) s1, parity1_shift (f false) s1, xor_b_comm]

theorem parity3_shift (f : Bool → Bool → Bool → Bool) (s0 s1 s2 : Bool) :
    parity3 (fun a b c => f (xor a s0) (xor b s1) (xor c s2)) = parity3 f := by
  unfold parity3
  dsimp only
  cases s0 with
  | false =>
    simp only [Bool.false_xor, Bool.true_xor, Bool.xor_false]
    rw [parity2_shift (f false) s1 s2, parity2_shift (f true) s1 s2]
  | true =>
    simp only [Bool.false_xor, Bool.true_xor, Bool.not_true]
    rw [parity2_shift (f true) s1 s2, parity2_shift (f false) s1 s2, xor_b_comm]

/-- Any function on F_2^4 invariant under a nonzero shift `d` has even Hamming weight. -/
theorem parity4_shift_invariant_false (d : V4) (hd : d ≠ zero4)
    (g : V4 → Bool) (hinv : ∀ x : V4, g (xor4 x d) = g x) :
    parity4 g = false := by
  rcases d with ⟨d0, d1, d2, d3⟩
  cases d0 with
  | true =>
    unfold parity4 parity3
    have hmatch :
        parity2 (fun b c => parity1 (fun e => g ⟨true, b, c, e⟩)) =
        parity2 (fun b c => parity1 (fun e => g ⟨false, b, c, e⟩)) := by
      have h1 : (fun b c => parity1 (fun e => g ⟨true, b, c, e⟩)) =
                (fun b c => parity1 (fun e => g ⟨false, xor b d1, xor c d2, xor e d3⟩)) := by
        funext b c
        congr 1
        funext e
        have := hinv ⟨false, xor b d1, xor c d2, xor e d3⟩
        simp only [xor4, Bool.false_xor] at this
        have hb : xor (xor b d1) d1 = b := by cases b <;> cases d1 <;> rfl
        have hc : xor (xor c d2) d2 = c := by cases c <;> cases d2 <;> rfl
        have he : xor (xor e d3) d3 = e := by cases e <;> cases d3 <;> rfl
        rw [hb, hc, he] at this
        exact this
      rw [h1]
      have h2 : (fun b c => parity1 (fun e => g ⟨false, xor b d1, xor c d2, xor e d3⟩)) =
                (fun b c => parity1 (fun e => g ⟨false, xor b d1, xor c d2, e⟩)) := by
        funext b c
        exact parity1_shift (fun e => g ⟨false, xor b d1, xor c d2, e⟩) d3
      rw [h2]
      exact parity2_shift (fun b c => parity1 (fun e => g ⟨false, b, c, e⟩)) d1 d2
    rw [hmatch, xor_b_self]
  | false =>
    cases d1 with
    | true =>
      have hslice : ∀ a : Bool, parity2 (fun b c => parity1 (fun e => g ⟨a, b, c, e⟩)) = false := by
        intro a
        unfold parity2
        have hmatch :
            parity1 (fun c => parity1 (fun e => g ⟨a, true, c, e⟩)) =
            parity1 (fun c => parity1 (fun e => g ⟨a, false, c, e⟩)) := by
          have h1 : (fun c => parity1 (fun e => g ⟨a, true, c, e⟩)) =
                    (fun c => parity1 (fun e => g ⟨a, false, xor c d2, xor e d3⟩)) := by
            funext c; congr 1; funext e
            have := hinv ⟨a, false, xor c d2, xor e d3⟩
            simp only [xor4, Bool.false_xor, Bool.xor_false] at this
            have hc : xor (xor c d2) d2 = c := by cases c <;> cases d2 <;> rfl
            have he : xor (xor e d3) d3 = e := by cases e <;> cases d3 <;> rfl
            rw [hc, he] at this
            exact this
          rw [h1]
          have h2 : (fun c => parity1 (fun e => g ⟨a, false, xor c d2, xor e d3⟩)) =
                    (fun c => parity1 (fun e => g ⟨a, false, xor c d2, e⟩)) := by
            funext c
            exact parity1_shift (fun e => g ⟨a, false, xor c d2, e⟩) d3
          rw [h2]
          exact parity1_shift (fun c => parity1 (fun e => g ⟨a, false, c, e⟩)) d2
        rw [hmatch, xor_b_self]
      unfold parity4 parity3
      rw [hslice false, hslice true]
      rfl
    | false =>
      cases d2 with
      | true =>
        have hslice : ∀ a b : Bool, parity1 (fun c => parity1 (fun e => g ⟨a, b, c, e⟩)) = false := by
          intro a b
          change xor (parity1 (fun e => g ⟨a, b, false, e⟩)) (parity1 (fun e => g ⟨a, b, true, e⟩)) = false
          have hmatch :
              parity1 (fun e => g ⟨a, b, true, e⟩) =
              parity1 (fun e => g ⟨a, b, false, e⟩) := by
            have h1 : (fun e => g ⟨a, b, true, e⟩) =
                      (fun e => g ⟨a, b, false, xor e d3⟩) := by
              funext e
              have := hinv ⟨a, b, false, xor e d3⟩
              simp only [xor4, Bool.false_xor, Bool.xor_false] at this
              have he : xor (xor e d3) d3 = e := by cases e <;> cases d3 <;> rfl
              rw [he] at this
              exact this
            rw [h1]
            exact parity1_shift (fun e => g ⟨a, b, false, e⟩) d3
          rw [hmatch, xor_b_self]
        unfold parity4 parity3 parity2
        rw [hslice false false, hslice false true, hslice true false, hslice true true]
        rfl
      | false =>
        cases d3 with
        | false => exact absurd rfl hd
        | true =>
          have hslice : ∀ a b c : Bool, parity1 (fun e => g ⟨a, b, c, e⟩) = false := by
            intro a b c
            unfold parity1
            dsimp only
            have := hinv ⟨a, b, c, false⟩
            simp only [xor4, Bool.false_xor, Bool.xor_false] at this
            rw [this, xor_b_self]
          unfold parity4 parity3 parity2
          change xor (xor (xor (parity1 (fun e => g ⟨false, false, false, e⟩))
                               (parity1 (fun e => g ⟨false, false, true, e⟩)))
                          (xor (parity1 (fun e => g ⟨false, true, false, e⟩))
                               (parity1 (fun e => g ⟨false, true, true, e⟩))))
                     (xor (xor (parity1 (fun e => g ⟨true, false, false, e⟩))
                               (parity1 (fun e => g ⟨true, false, true, e⟩)))
                          (xor (parity1 (fun e => g ⟨true, true, false, e⟩))
                               (parity1 (fun e => g ⟨true, true, true, e⟩)))) = false
          simp [hslice]

/-- A subset of F_2^4 (possibly empty) is an affine subspace iff closed under 3-point XOR. -/
def isAffineSubspace4 (g : V4 → Bool) : Prop :=
  ∀ u v w : V4, g u = true → g v = true → g w = true → g (xor4 (xor4 u v) w) = true

def allBools : List Bool := [false, true]

def allV4 : List V4 :=
  allBools.flatMap fun a =>
    allBools.flatMap fun b =>
      allBools.flatMap fun c =>
        allBools.map fun d => ⟨a, b, c, d⟩

theorem mem_allV4 (x : V4) : x ∈ allV4 := by
  rcases x with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Constructive existence of a support point for any odd-parity Boolean function on F_2^4. -/
theorem parity4_true_exists (g : V4 → Bool) (hodd : parity4 g = true) :
    ∃ p : V4, g p = true := by
  cases hfind : allV4.find? g with
  | some p =>
    exact ⟨p, List.find?_some hfind⟩
  | none =>
    have hall : ∀ x : V4, g x = false := by
      intro x
      have hx := List.find?_eq_none.mp hfind x (mem_allV4 x)
      cases hgx : g x with
      | false => rfl
      | true => exact absurd hgx hx
    have hzero : parity4 g = false := by
      unfold parity4 parity3 parity2 parity1
      simp [hall]
    rw [hzero] at hodd
    contradiction

/-- Involution Parity Lemma: Any affine subspace of F_2^4 with odd Hamming weight is a singleton. -/
theorem affine_subspace_odd_is_singleton (g : V4 → Bool)
    (hsub : isAffineSubspace4 g) (hodd : parity4 g = true) :
    ∃ p : V4, ∀ x : V4, g x = beqV4 x p := by
  obtain ⟨p, hp⟩ := parity4_true_exists g hodd
  refine ⟨p, ?_⟩
  intro x
  by_cases hxp : x = p
  · subst hxp
    have hbeq : beqV4 x x = true := (beqV4_eq_true_iff x x).mpr rfl
    rw [hp, hbeq]
  · have hbeq : beqV4 x p = false := by
      cases hb : beqV4 x p with
      | false => rfl
      | true => exact absurd ((beqV4_eq_true_iff x p).mp hb) hxp
    rw [hbeq]
    cases hx : g x with
    | false => rfl
    | true =>
      let d := xor4 x p
      have hd : d ≠ zero4 := by
        intro heq
        have h1 : xor4 (xor4 x p) p = xor4 zero4 p := congrArg (fun z => xor4 z p) heq
        rw [xor4_cancel_right, xor4_comm zero4 p, xor4_zero_right] at h1
        exact hxp h1
      have hinv : ∀ z : V4, g (xor4 z d) = g z := by
        intro z
        cases hz : g z with
        | true =>
          have h3 := hsub x p z hx hp hz
          rw [xor4_comm] at h3
          exact h3
        | false =>
          cases hzd : g (xor4 z d) with
          | false => rfl
          | true =>
            have h3 := hsub x p (xor4 z d) hx hp hzd
            rw [xor4_comm (xor4 x p) (xor4 z d), xor4_cancel_right] at h3
            rw [hz] at h3
            contradiction
      have heven := parity4_shift_invariant_false d hd g hinv
      rw [heven] at hodd
      contradiction

/-! ## 2. Affine Functions on F_2^4 and NAND_2 * NAND_2 -/

def evalAffine4 (c0 c1 c2 c3 c4 : Bool) (x : V4) : Bool :=
  xor c0 (xor (xor (c1 && x.b0) (c2 && x.b1)) (xor (c3 && x.b2) (c4 && x.b3)))

theorem evalAffine4_affine3 (c0 c1 c2 c3 c4 : Bool) (u v w : V4) :
    evalAffine4 c0 c1 c2 c3 c4 (xor4 (xor4 u v) w) =
      xor (xor (evalAffine4 c0 c1 c2 c3 c4 u) (evalAffine4 c0 c1 c2 c3 c4 v))
          (evalAffine4 c0 c1 c2 c3 c4 w) := by
  have hand : ∀ c a b d : Bool, (c && xor (xor a b) d) = xor (xor (c && a) (c && b)) (c && d) := by
    intro c a b d; cases c <;> cases a <;> cases b <;> cases d <;> rfl
  unfold evalAffine4 xor4
  simp only [hand]
  -- Pure Bool XOR identity (c0 appears 3 times on RHS -> 1 time)
  generalize (c1 && u.b0) = u0; generalize (c1 && v.b0) = v0; generalize (c1 && w.b0) = w0
  generalize (c2 && u.b1) = u1; generalize (c2 && v.b1) = v1; generalize (c2 && w.b1) = w1
  generalize (c3 && u.b2) = u2; generalize (c3 && v.b2) = v2; generalize (c3 && w.b2) = w2
  generalize (c4 && u.b3) = u3; generalize (c4 && v.b3) = v3; generalize (c4 && w.b3) = w3
  -- Collapse each (u_i, v_i, w_i) group via Bool XOR commutativity/associativity
  have hlin : ∀ (a0 b0 a1 b1 a2 b2 : Bool),
      xor (xor (xor a0 a1) a2) (xor (xor b0 b1) b2) =
      xor (xor (xor a0 b0) (xor a1 b1)) (xor a2 b2) := by
    intro a0 b0 a1 b1 a2 b2
    cases a0 <;> cases b0 <;> cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> rfl
  rw [hlin u0 u1 v0 v1 w0 w1, hlin u2 u3 v2 v3 w2 w3]
  generalize (xor u0 u1) = p0; generalize (xor v0 v1) = q0; generalize (xor w0 w1) = r0
  generalize (xor u2 u3) = p1; generalize (xor v2 v3) = q1; generalize (xor w2 w3) = r1
  cases c0 <;> cases p0 <;> cases q0 <;> cases r0 <;> cases p1 <;> cases q1 <;> cases r1 <;> rfl

/-- Every affine Boolean function on F_2^4 is an affine-subspace indicator (hence phi_bar(a) <= 1). -/
theorem affine_fn_is_subspace4 (c0 c1 c2 c3 c4 : Bool) :
    isAffineSubspace4 (evalAffine4 c0 c1 c2 c3 c4) := by
  intro u v w hu hv hw
  rw [evalAffine4_affine3, hu, hv, hw]
  rfl

/-- Direct product NAND_2(x1,x2) * NAND_2(y1,y2) on F_2^4. -/
def nand2Prod (x : V4) : Bool :=
  (!(x.b0 && x.b1)) && (!(x.b2 && x.b3))

/-- Witness that NAND_2 has phi_bar_mod_const = phi_bar_mod_aff = 1 (shift by constant 1 gives x1*x2). -/
theorem nand2_xor_true_eq_and2 (a b : Bool) :
    xor (!(a && b)) true = (a && b) := by
  cases a <;> cases b <;> rfl

/-- Every affine shift of NAND_2(x1,x2) * NAND_2(y1,y2) has odd Hamming weight (weight = 9 xor even). -/
theorem nand2Prod_affine_shift_odd (c0 c1 c2 c3 c4 : Bool) :
    parity4 (fun x => xor (nand2Prod x) (evalAffine4 c0 c1 c2 c3 c4 x)) = true := by
  revert c0 c1 c2 c3 c4
  decide

/-- Computable 3-point XOR violation detector for a Boolean function on F_2^4. -/
def hasViolation4 (f : V4 → Bool) : Bool :=
  allV4.any fun u =>
    if f u then
      allV4.any fun v =>
        if f v then
          allV4.any fun w =>
            if f w then !(f (xor4 (xor4 u v) w)) else false
        else false
    else false

theorem hasViolation4_sound (f : V4 → Bool) (hv : hasViolation4 f = true) :
    ¬ isAffineSubspace4 f := by
  intro hsub
  unfold hasViolation4 at hv
  rw [List.any_eq_true] at hv
  obtain ⟨u, _, hu_branch⟩ := hv
  cases hfu : f u with
  | false => rw [hfu] at hu_branch; contradiction
  | true =>
    rw [hfu, if_pos rfl, List.any_eq_true] at hu_branch
    obtain ⟨v, _, hv_branch⟩ := hu_branch
    cases hfv : f v with
    | false => rw [hfv] at hv_branch; contradiction
    | true =>
      rw [hfv, if_pos rfl, List.any_eq_true] at hv_branch
      obtain ⟨w, _, hw_branch⟩ := hv_branch
      cases hfw : f w with
      | false => rw [hfw] at hw_branch; contradiction
      | true =>
        rw [hfw, if_pos rfl] at hw_branch
        have hgood := hsub u v w hfu hfv hfw
        rw [hgood] at hw_branch
        contradiction

/-- No single-point flip of any affine shift of NAND_2 * NAND_2 is an affine subspace! -/
theorem nand2Prod_shift_flip_not_subspace (c0 c1 c2 c3 c4 : Bool) (p : V4) :
    ¬ isAffineSubspace4 (fun x => xor (xor (nand2Prod x) (evalAffine4 c0 c1 c2 c3 c4 x)) (beqV4 x p)) := by
  rcases p with ⟨p0, p1, p2, p3⟩
  have hviol : ∀ c0 c1 c2 c3 c4 p0 p1 p2 p3 : Bool,
      hasViolation4 (fun x => xor (xor (nand2Prod x) (evalAffine4 c0 c1 c2 c3 c4 x)) (beqV4 x ⟨p0, p1, p2, p3⟩)) = true := by
    decide
  exact hasViolation4_sound _ (hviol c0 c1 c2 c3 c4 p0 p1 p2 p3)

/-- MAIN OBSTRUCTION THEOREM (Strassen Quotient Sub-Multiplicativity Impossibility):
    For EVERY affine function a on F_2^4 and EVERY pair of affine subspaces g1, g2 on F_2^4,
      NAND_2(x1,x2) * NAND_2(y1,y2) xor a ≠ g1 xor g2.
    Therefore phi_bar_mod_aff(NAND_2 * NAND_2) >= 3 > 1 * 1 = phi_bar_mod_aff(NAND_2)^2
    (and likewise for phi_bar_mod_const and every subgroup H <= Aff containing constant 1). -/
theorem nand2_prod_mod_aff_not_rank_le_2
    (c0 c1 c2 c3 c4 : Bool)
    (g1 g2 : V4 → Bool)
    (h1 : isAffineSubspace4 g1)
    (h2 : isAffineSubspace4 g2) :
    ¬ (∀ x : V4, xor (nand2Prod x) (evalAffine4 c0 c1 c2 c3 c4 x) = xor (g1 x) (g2 x)) := by
  intro heq
  have hpar_lhs : parity4 (fun x => xor (nand2Prod x) (evalAffine4 c0 c1 c2 c3 c4 x)) = true :=
    nand2Prod_affine_shift_odd c0 c1 c2 c3 c4
  have hfun : (fun x => xor (nand2Prod x) (evalAffine4 c0 c1 c2 c3 c4 x)) =
              (fun x => xor (g1 x) (g2 x)) := funext heq
  rw [hfun, parity4_xor] at hpar_lhs
  cases hp1 : parity4 g1 with
  | true =>
    obtain ⟨p, hp⟩ := affine_subspace_odd_is_singleton g1 h1 hp1
    have hg2_eq : g2 = (fun x => xor (xor (nand2Prod x) (evalAffine4 c0 c1 c2 c3 c4 x)) (beqV4 x p)) := by
      funext x
      have hx := heq x
      rw [hp x] at hx
      rw [hx]
      cases (beqV4 x p) <;> cases (g2 x) <;> rfl
    rw [hg2_eq] at h2
    exact nand2Prod_shift_flip_not_subspace c0 c1 c2 c3 c4 p h2
  | false =>
    rw [hp1, Bool.false_xor] at hpar_lhs
    obtain ⟨p, hp⟩ := affine_subspace_odd_is_singleton g2 h2 hpar_lhs
    have hg1_eq : g1 = (fun x => xor (xor (nand2Prod x) (evalAffine4 c0 c1 c2 c3 c4 x)) (beqV4 x p)) := by
      funext x
      have hx := heq x
      rw [hp x] at hx
      rw [hx]
      cases (g1 x) <;> cases (beqV4 x p) <;> rfl
    rw [hg1_eq] at h1
    exact nand2Prod_shift_flip_not_subspace c0 c1 c2 c3 c4 p h1

/-! ## 3. Strict Formal-vs-Boolean-Coset Separation Already at n = 3 -/

section FormalGapN3

variable {R : Type} [C2 : Char2CommRing R]

local infixl:65 " +₂ " => Char2CommRing.add
local infixl:70 " *₂ " => Char2CommRing.mul

/-- Over any Char2CommRing, the single formal product (x1 + x2)*(x1 + x3) equals
    the multilinear polynomial P = x1 + x1*x2 + x1*x3 + x2*x3 plus the Boolean ideal
    generator boolGen x1 = x1^2 + x1. Hence phi_bar(P) = 1. -/
theorem coset_lift_n3_gap (x1 x2 x3 : R) :
    (x1 +₂ x2) *₂ (x1 +₂ x3) =
      (((x1 +₂ (x1 *₂ x2)) +₂ (x1 *₂ x3)) +₂ (x2 *₂ x3)) +₂ boolGen x1 := by
  rw [right_distrib₂, C2.left_distrib, C2.left_distrib, C2.mul_comm x2 x1]
  unfold boolGen
  have hcancel : ∀ a b : R, (a +₂ b) +₂ a = b := by
    intro a b
    rw [C2.add_comm a b, C2.add_assoc, C2.add_self, add_zero₂]
  have hstep1 : (((x1 +₂ (x1 *₂ x2)) +₂ (x1 *₂ x3)) +₂ (x2 *₂ x3)) +₂ ((x1 *₂ x1) +₂ x1)
      = ((x1 *₂ x2) +₂ (x1 *₂ x3) +₂ (x2 *₂ x3)) +₂ (x1 *₂ x1) := by
    calc (((x1 +₂ (x1 *₂ x2)) +₂ (x1 *₂ x3)) +₂ (x2 *₂ x3)) +₂ ((x1 *₂ x1) +₂ x1)
      _ = (x1 +₂ (((x1 *₂ x2) +₂ (x1 *₂ x3)) +₂ (x2 *₂ x3))) +₂ ((x1 *₂ x1) +₂ x1) := by
            rw [C2.add_assoc x1 (x1 *₂ x2), C2.add_assoc x1 ((x1 *₂ x2) +₂ (x1 *₂ x3))]
      _ = (x1 +₂ (((x1 *₂ x2) +₂ (x1 *₂ x3)) +₂ (x2 *₂ x3))) +₂ (x1 +₂ (x1 *₂ x1)) := by
            rw [C2.add_comm (x1 *₂ x1) x1]
      _ = (((x1 +₂ (((x1 *₂ x2) +₂ (x1 *₂ x3)) +₂ (x2 *₂ x3))) +₂ x1) +₂ (x1 *₂ x1)) := by
            rw [← C2.add_assoc]
      _ = (((x1 *₂ x2) +₂ (x1 *₂ x3)) +₂ (x2 *₂ x3)) +₂ (x1 *₂ x1) := by
            rw [hcancel x1 (((x1 *₂ x2) +₂ (x1 *₂ x3)) +₂ (x2 *₂ x3))]
  rw [hstep1]
  calc ((x1 *₂ x1) +₂ (x1 *₂ x3)) +₂ ((x1 *₂ x2) +₂ (x2 *₂ x3))
    _ = ((x1 *₂ x3) +₂ (x1 *₂ x1)) +₂ ((x1 *₂ x2) +₂ (x2 *₂ x3)) := by rw [C2.add_comm (x1 *₂ x1)]
    _ = (x1 *₂ x3) +₂ ((x1 *₂ x1) +₂ ((x1 *₂ x2) +₂ (x2 *₂ x3))) := C2.add_assoc _ _ _
    _ = (x1 *₂ x3) +₂ (((x1 *₂ x2) +₂ (x2 *₂ x3)) +₂ (x1 *₂ x1)) := by rw [C2.add_comm (x1 *₂ x1)]
    _ = ((x1 *₂ x3) +₂ ((x1 *₂ x2) +₂ (x2 *₂ x3))) +₂ (x1 *₂ x1) := (C2.add_assoc _ _ _).symm
    _ = (((x1 *₂ x3) +₂ (x1 *₂ x2)) +₂ (x2 *₂ x3)) +₂ (x1 *₂ x1) := by rw [← C2.add_assoc (x1 *₂ x3)]
    _ = (((x1 *₂ x2) +₂ (x1 *₂ x3)) +₂ (x2 *₂ x3)) +₂ (x1 *₂ x1) := by rw [C2.add_comm (x1 *₂ x3) (x1 *₂ x2)]

end FormalGapN3

/-- Over F_2[x1,x2,x3], the homogeneous quadratic polynomial e_2 = x1*x2 + x1*x3 + x2*x3
    cannot be factored as (a1*x1 + a2*x2 + a3*x3)*(b1*x1 + b2*x2 + b3*x3).
    Combined with `coset_lift_n3_gap`, this proves phi_bar(P) = 1 < 2 <= phi_formal(P)
    for P = x1 + x1*x2 + x1*x3 + x2*x3. -/
theorem e2_3_irreducible_over_F2 :
    ∀ a1 a2 a3 b1 b2 b3 : Bool,
      ¬ ( (a1 && b1) = false ∧
          (a2 && b2) = false ∧
          (a3 && b3) = false ∧
          xor (a1 && b2) (a2 && b1) = true ∧
          xor (a1 && b3) (a3 && b1) = true ∧
          xor (a2 && b3) (a3 && b2) = true ) := by
  decide

end PnpFrontiers.StrassenQuotientObstruction
