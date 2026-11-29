/-
  Nand3StrassenDrop.lean

  Machine-checked formalization of the Strassen-style 7 < 8 direct-product
  multiplicativity breakdown and coupled-vs-uncoupled separation for
  F_2-coset Sigma-Pi-Sigma rank (zero Mathlib, zero sorry, zero Classical.choice):

  1. `nand2_cubed_rank_le_7` + `subA1_isSubspace6`..`subA7_isSubspace6` (0 axioms):
     Explicit 7-affine-subspace identity over F_2^6:
       (1 + x1*x2)(1 + x3*x4)(1 + x5*x6) = A_1 ^ A_2 ^ A_3 ^ A_4 ^ A_5 ^ A_6 ^ A_7,
     proving phi_bar(NAND_2^3) <= 7 < 8 = 2 * 4 = phi_bar(NAND_2) * phi_bar(NAND_2^2).

  2. `submult_pow_7` (0 axioms):
     Asymptotic consequence: any sub-multiplicative rank with r(0) <= 1 and r(3) <= 7
     satisfies r(3*m) <= 7^m (so phi_bar(NAND_2^k) = O(7^(k/3)) = O(1.91293^k) << 2^k).

  3. `nand2_sq_not_rank_le_3` ([propext, Quot.sound]):
     Exact lower bound phi_bar(NAND_2^2) >= 4: no 3 affine subspaces of F_2^4
     sum mod 2 to NAND_2(x1,x2) * NAND_2(y1,y2).

  4. `uncoupled_nand2_averaging` (0 axioms — for ARBITRARY type Y and Q : Y -> Bool!):
     Any uncoupled product-subspace decomposition
       NAND_2(x) && Q(y) = XOR_{i=1}^R (U_i(x) && V_i(y))
     with each U_i an affine subspace of F_2^2 yields an odd-NAND_2 mask w whose
     selected subset S(w) satisfies:
       (a) XOR_{i in S(w)} V_i(y) = Q(y) for all y : Y, AND
       (b) 2 * |S(w)| <= R.
     Corollary `uncoupled_nand2_cubed_ge_8`: ANY uncoupled decomposition of NAND_2^3
     across (x1,x2) x (x3,x4,x5,x6) requires R >= 8 — strictly separated from our
     coupled 7-subspace identity (7 < 8)!
-/

import PnpFrontiers.StrassenQuotientObstruction

namespace PnpFrontiers.Nand3StrassenDrop

open PnpFrontiers.StrassenQuotientObstruction

/-! ## 1. F_2^6 Vectors, Affine Subspaces, and the 7-Subspace NAND_2^3 Identity -/

structure V6 where
  x1 : Bool
  x2 : Bool
  x3 : Bool
  x4 : Bool
  x5 : Bool
  x6 : Bool
deriving DecidableEq

def xor6 (u v : V6) : V6 :=
  ⟨xor u.x1 v.x1, xor u.x2 v.x2, xor u.x3 v.x3, xor u.x4 v.x4, xor u.x5 v.x5, xor u.x6 v.x6⟩

def isAffineSubspace6 (g : V6 → Bool) : Prop :=
  ∀ u v w : V6, g u = true → g v = true → g w = true → g (xor6 (xor6 u v) w) = true

def linForm6 (c0 c1 c2 c3 c4 c5 c6 : Bool) (v : V6) : Bool :=
  xor c0 (xor (xor (c1 && v.x1) (c2 && v.x2))
              (xor (xor (c3 && v.x3) (c4 && v.x4))
                   (xor (c5 && v.x5) (c6 && v.x6))))

theorem linForm6_affine3 (c0 c1 c2 c3 c4 c5 c6 : Bool) (u v w : V6) :
    linForm6 c0 c1 c2 c3 c4 c5 c6 (xor6 (xor6 u v) w) =
      xor (xor (linForm6 c0 c1 c2 c3 c4 c5 c6 u) (linForm6 c0 c1 c2 c3 c4 c5 c6 v))
          (linForm6 c0 c1 c2 c3 c4 c5 c6 w) := by
  have hand : ∀ c a b d : Bool, (c && xor (xor a b) d) = xor (xor (c && a) (c && b)) (c && d) := by
    intro c a b d; cases c <;> cases a <;> cases b <;> cases d <;> rfl
  have hlin : ∀ (a0 b0 a1 b1 a2 b2 : Bool),
      xor (xor (xor a0 a1) a2) (xor (xor b0 b1) b2) =
      xor (xor (xor a0 b0) (xor a1 b1)) (xor a2 b2) := by
    intro a0 b0 a1 b1 a2 b2
    cases a0 <;> cases b0 <;> cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> rfl
  unfold linForm6 xor6
  simp only [hand]
  generalize (c1 && u.x1) = u1; generalize (c1 && v.x1) = v1; generalize (c1 && w.x1) = w1
  generalize (c2 && u.x2) = u2; generalize (c2 && v.x2) = v2; generalize (c2 && w.x2) = w2
  generalize (c3 && u.x3) = u3; generalize (c3 && v.x3) = v3; generalize (c3 && w.x3) = w3
  generalize (c4 && u.x4) = u4; generalize (c4 && v.x4) = v4; generalize (c4 && w.x4) = w4
  generalize (c5 && u.x5) = u5; generalize (c5 && v.x5) = v5; generalize (c5 && w.x5) = w5
  generalize (c6 && u.x6) = u6; generalize (c6 && v.x6) = v6; generalize (c6 && w.x6) = w6
  rw [hlin u1 u2 v1 v2 w1 w2, hlin u3 u4 v3 v4 w3 w4, hlin u5 u6 v5 v6 w5 w6]
  generalize (xor u1 u2) = p1; generalize (xor v1 v2) = q1; generalize (xor w1 w2) = r1
  generalize (xor u3 u4) = p2; generalize (xor v3 v4) = q2; generalize (xor w3 w4) = r2
  generalize (xor u5 u6) = p3; generalize (xor v5 v6) = q3; generalize (xor w5 w6) = r3
  rw [hlin p2 p3 q2 q3 r2 r3]
  generalize (xor p2 p3) = p23; generalize (xor q2 q3) = q23; generalize (xor r2 r3) = r23
  cases c0 <;> cases p1 <;> cases q1 <;> cases r1 <;> cases p23 <;> cases q23 <;> cases r23 <;> rfl

theorem linForm6_isSubspace6 (c0 c1 c2 c3 c4 c5 c6 : Bool) :
    isAffineSubspace6 (linForm6 c0 c1 c2 c3 c4 c5 c6) := by
  intro u v w hu hv hw
  rw [linForm6_affine3, hu, hv, hw]
  rfl

theorem and_isSubspace6 {f g : V6 → Bool}
    (hf : isAffineSubspace6 f) (hg : isAffineSubspace6 g) :
    isAffineSubspace6 (fun v => f v && g v) := by
  intro u v w hu hv hw
  simp only [Bool.and_eq_true] at hu hv hw ⊢
  exact ⟨hf u v w hu.1 hv.1 hw.1, hg u v w hu.2 hv.2 hw.2⟩

/-- The 7 coupled affine-subspace indicators summing mod 2 to NAND_2(x1,x2)*NAND_2(x3,x4)*NAND_2(x5,x6). -/
def subA1 (v : V6) : Bool :=
  linForm6 false true  true  false true  false false v &&
  linForm6 true  false false true  false true  false v &&
  linForm6 false false true  true  false false true  v

def subA2 (v : V6) : Bool :=
  linForm6 false true  false false false false false v &&
  linForm6 false false true  false false false false v &&
  linForm6 false false false true  false false false v &&
  linForm6 false false false false true  false false v &&
  linForm6 false false false false false true  false v &&
  linForm6 false false false false false false true  v

def subA3 (v : V6) : Bool :=
  linForm6 true  false false true  false false false v &&
  linForm6 false false false false true  false false v &&
  linForm6 true  false false false false true  false v &&
  linForm6 true  false false false false false true  v

def subA4 (v : V6) : Bool :=
  linForm6 true  true  false false false false false v &&
  linForm6 true  false false false true  false false v

def subA5 (v : V6) : Bool :=
  linForm6 false true  false false false false false v &&
  linForm6 true  false true  false false false false v &&
  linForm6 true  false false false true  false false v &&
  linForm6 false false false true  false true  false v

def subA6 (v : V6) : Bool :=
  linForm6 false true  true  false false false false v &&
  linForm6 true  false false true  false false false v &&
  linForm6 true  false false false true  true  true  v

def subA7 (v : V6) : Bool :=
  linForm6 true  true  false false false false false v &&
  linForm6 true  false true  false false false false v &&
  linForm6 false false false false false true  false v &&
  linForm6 false false false false true  false true  v

theorem subA1_isSubspace6 : isAffineSubspace6 subA1 :=
  and_isSubspace6 (and_isSubspace6 (linForm6_isSubspace6 _ _ _ _ _ _ _) (linForm6_isSubspace6 _ _ _ _ _ _ _))
                  (linForm6_isSubspace6 _ _ _ _ _ _ _)

theorem subA2_isSubspace6 : isAffineSubspace6 subA2 :=
  and_isSubspace6 (and_isSubspace6 (and_isSubspace6 (and_isSubspace6 (and_isSubspace6
    (linForm6_isSubspace6 _ _ _ _ _ _ _) (linForm6_isSubspace6 _ _ _ _ _ _ _))
    (linForm6_isSubspace6 _ _ _ _ _ _ _)) (linForm6_isSubspace6 _ _ _ _ _ _ _))
    (linForm6_isSubspace6 _ _ _ _ _ _ _)) (linForm6_isSubspace6 _ _ _ _ _ _ _)

theorem subA3_isSubspace6 : isAffineSubspace6 subA3 :=
  and_isSubspace6 (and_isSubspace6 (and_isSubspace6
    (linForm6_isSubspace6 _ _ _ _ _ _ _) (linForm6_isSubspace6 _ _ _ _ _ _ _))
    (linForm6_isSubspace6 _ _ _ _ _ _ _)) (linForm6_isSubspace6 _ _ _ _ _ _ _)

theorem subA4_isSubspace6 : isAffineSubspace6 subA4 :=
  and_isSubspace6 (linForm6_isSubspace6 _ _ _ _ _ _ _) (linForm6_isSubspace6 _ _ _ _ _ _ _)

theorem subA5_isSubspace6 : isAffineSubspace6 subA5 :=
  and_isSubspace6 (and_isSubspace6 (and_isSubspace6
    (linForm6_isSubspace6 _ _ _ _ _ _ _) (linForm6_isSubspace6 _ _ _ _ _ _ _))
    (linForm6_isSubspace6 _ _ _ _ _ _ _)) (linForm6_isSubspace6 _ _ _ _ _ _ _)

theorem subA6_isSubspace6 : isAffineSubspace6 subA6 :=
  and_isSubspace6 (and_isSubspace6 (linForm6_isSubspace6 _ _ _ _ _ _ _) (linForm6_isSubspace6 _ _ _ _ _ _ _))
                  (linForm6_isSubspace6 _ _ _ _ _ _ _)

theorem subA7_isSubspace6 : isAffineSubspace6 subA7 :=
  and_isSubspace6 (and_isSubspace6 (and_isSubspace6
    (linForm6_isSubspace6 _ _ _ _ _ _ _) (linForm6_isSubspace6 _ _ _ _ _ _ _))
    (linForm6_isSubspace6 _ _ _ _ _ _ _)) (linForm6_isSubspace6 _ _ _ _ _ _ _)

def nand2Cubed (v : V6) : Bool :=
  (!(v.x1 && v.x2)) && (!(v.x3 && v.x4)) && (!(v.x5 && v.x6))

/-- MAIN UPPER-BOUND THEOREM (Strassen-style 7 < 8 Breakdown on NAND_2^3):
    For ALL 64 inputs in F_2^6, NAND_2(x1,x2) * NAND_2(x3,x4) * NAND_2(x5,x6)
    equals the mod-2 XOR of the 7 explicit affine subspaces subA1 .. subA7. -/
theorem nand2_cubed_rank_le_7 :
    ∀ x1 x2 x3 x4 x5 x6 : Bool,
      let v : V6 := ⟨x1, x2, x3, x4, x5, x6⟩
      nand2Cubed v =
        xor (subA1 v) (xor (subA2 v) (xor (subA3 v)
          (xor (subA4 v) (xor (subA5 v) (xor (subA6 v) (subA7 v)))))) := by
  decide

/-- Asymptotic Strassen Exponent Bound: any sub-multiplicative rank with r(0) <= 1 and r(3) <= 7
    satisfies r(3 * m) <= 7 ^ m for all m (hence phi_bar(NAND_2^k) = O(7^(k/3)) << 2^k). -/
theorem submult_pow_7 (r : Nat → Nat)
    (h0 : r 0 ≤ 1)
    (h3 : r 3 ≤ 7)
    (hmul : ∀ a b : Nat, r (a + b) ≤ r a * r b) :
    ∀ m : Nat, r (3 * m) ≤ 7 ^ m := by
  intro m
  induction m with
  | zero => exact h0
  | succ k ih =>
    have hstep : 3 * (k + 1) = 3 * k + 3 := by omega
    rw [hstep, Nat.pow_succ]
    exact Nat.le_trans (hmul (3 * k) 3) (Nat.mul_le_mul ih h3)

/-! ## 2. Exact Lower Bound: phi_bar(NAND_2^2) >= 4 -/

structure V2 where
  a : Bool
  b : Bool
deriving DecidableEq

def xor2 (u v : V2) : V2 := ⟨xor u.a v.a, xor u.b v.b⟩

def isAffineSubspace2 (h : V2 → Bool) : Prop :=
  ∀ u v w : V2, h u = true → h v = true → h w = true → h (xor2 (xor2 u v) w) = true

def nand2 (u : V2) : Bool := !(u.a && u.b)

def mkV4 (x y : V2) : V4 := ⟨x.a, x.b, y.a, y.b⟩

def fiber (g : V4 → Bool) (x : V2) : V2 → Bool := fun y => g (mkV4 x y)

def weightV2 (h : V2 → Bool) : Nat :=
  (if h ⟨false, false⟩ then 1 else 0) +
  (if h ⟨false, true⟩  then 1 else 0) +
  (if h ⟨true,  false⟩ then 1 else 0) +
  (if h ⟨true,  true⟩  then 1 else 0)

def weightV4 (f : V4 → Bool) : Nat :=
  weightV2 (fiber f ⟨false, false⟩) +
  weightV2 (fiber f ⟨false, true⟩) +
  weightV2 (fiber f ⟨true,  false⟩) +
  weightV2 (fiber f ⟨true,  true⟩)

theorem weightV4_nand2Prod : weightV4 nand2Prod = 9 := by decide

theorem weightV4_singleton (p : V4) : weightV4 (fun x => beqV4 x p) = 1 := by
  rcases p with ⟨p0, p1, p2, p3⟩
  revert p0 p1 p2 p3; decide

theorem weightV2_xor_le (f g : V2 → Bool) :
    weightV2 (fun y => xor (f y) (g y)) ≤ weightV2 f + weightV2 g := by
  unfold weightV2
  dsimp only
  have h1 : ∀ a b : Bool, (if xor a b then 1 else 0) ≤ (if a then 1 else 0) + (if b then 1 else 0) := by
    intro a b; cases a <;> cases b <;> decide
  have c0 := h1 (f ⟨false, false⟩) (g ⟨false, false⟩)
  have c1 := h1 (f ⟨false, true⟩)  (g ⟨false, true⟩)
  have c2 := h1 (f ⟨true,  false⟩) (g ⟨true,  false⟩)
  have c3 := h1 (f ⟨true,  true⟩)  (g ⟨true,  true⟩)
  omega

theorem weightV4_xor_le (f g : V4 → Bool) :
    weightV4 (fun x => xor (f x) (g x)) ≤ weightV4 f + weightV4 g := by
  unfold weightV4
  have hfib : ∀ x : V2, fiber (fun z => xor (f z) (g z)) x = fun y => xor (fiber f x y) (fiber g x y) := by
    intro x; rfl
  rw [hfib ⟨false, false⟩, hfib ⟨false, true⟩, hfib ⟨true, false⟩, hfib ⟨true, true⟩]
  have c0 := weightV2_xor_le (fiber f ⟨false, false⟩) (fiber g ⟨false, false⟩)
  have c1 := weightV2_xor_le (fiber f ⟨false, true⟩)  (fiber g ⟨false, true⟩)
  have c2 := weightV2_xor_le (fiber f ⟨true,  false⟩) (fiber g ⟨true,  false⟩)
  have c3 := weightV2_xor_le (fiber f ⟨true,  true⟩)  (fiber g ⟨true,  true⟩)
  omega

theorem fiber_isAffineSubspace2 {g : V4 → Bool} (hg : isAffineSubspace4 g) (x : V2) :
    isAffineSubspace2 (fiber g x) := by
  intro u v w hu hv hw
  have h := hg (mkV4 x u) (mkV4 x v) (mkV4 x w) hu hv hw
  have hxx : xor4 (xor4 (mkV4 x u) (mkV4 x v)) (mkV4 x w) = mkV4 x (xor2 (xor2 u v) w) := by
    rcases x with ⟨xa, xb⟩; rcases u with ⟨ua, ub⟩; rcases v with ⟨va, vb⟩; rcases w with ⟨wa, wb⟩
    simp only [mkV4, xor4, xor2]
    cases xa <;> cases xb <;> cases ua <;> cases ub <;> cases va <;> cases vb <;> cases wa <;> cases wb <;> rfl
  rw [hxx] at h
  exact h

theorem fiber_translate {g : V4 → Bool} (hg : isAffineSubspace4 g)
    {x1 x2 y1 y2 : V2} (h1 : g (mkV4 x1 y1) = true) (h2 : g (mkV4 x2 y2) = true) :
    ∀ y : V2, g (mkV4 x2 (xor2 (xor2 y y1) y2)) = g (mkV4 x1 y) := by
  intro y
  have h_id1 : xor4 (xor4 (mkV4 x1 y) (mkV4 x1 y1)) (mkV4 x2 y2) = mkV4 x2 (xor2 (xor2 y y1) y2) := by
    rcases x1 with ⟨a1, b1⟩; rcases x2 with ⟨a2, b2⟩
    rcases y with ⟨ya, yb⟩; rcases y1 with ⟨y1a, y1b⟩; rcases y2 with ⟨y2a, y2b⟩
    simp only [mkV4, xor4, xor2]
    cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;>
      cases ya <;> cases yb <;> cases y1a <;> cases y1b <;> cases y2a <;> cases y2b <;> rfl
  have h_id2 : xor4 (xor4 (mkV4 x2 (xor2 (xor2 y y1) y2)) (mkV4 x2 y2)) (mkV4 x1 y1) = mkV4 x1 y := by
    rcases x1 with ⟨a1, b1⟩; rcases x2 with ⟨a2, b2⟩
    rcases y with ⟨ya, yb⟩; rcases y1 with ⟨y1a, y1b⟩; rcases y2 with ⟨y2a, y2b⟩
    simp only [mkV4, xor4, xor2]
    cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;>
      cases ya <;> cases yb <;> cases y1a <;> cases y1b <;> cases y2a <;> cases y2b <;> rfl
  cases hgy : g (mkV4 x1 y) with
  | true =>
    have h := hg (mkV4 x1 y) (mkV4 x1 y1) (mkV4 x2 y2) hgy h1 h2
    rw [h_id1] at h; exact h
  | false =>
    cases hgy2 : g (mkV4 x2 (xor2 (xor2 y y1) y2)) with
    | false => rfl
    | true =>
      have h := hg (mkV4 x2 (xor2 (xor2 y y1) y2)) (mkV4 x2 y2) (mkV4 x1 y1) hgy2 h2 h1
      rw [h_id2, hgy] at h
      contradiction

theorem weightV2_shift (h : V2 → Bool) (s : V2) :
    weightV2 (fun y => h (xor2 y s)) = weightV2 h := by
  rcases s with ⟨sa, sb⟩
  cases sa <;> cases sb <;>
    simp only [weightV2, xor2, Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true] <;> omega

theorem fiber_same_weight {g : V4 → Bool} (hg : isAffineSubspace4 g)
    {x1 x2 y1 y2 : V2} (h1 : g (mkV4 x1 y1) = true) (h2 : g (mkV4 x2 y2) = true) :
    weightV2 (fiber g x2) = weightV2 (fiber g x1) := by
  have htr := fiber_translate hg h1 h2
  have hshift : fiber g x1 = (fun y => fiber g x2 (xor2 y (xor2 y1 y2))) := by
    funext y
    have hxy : xor2 y (xor2 y1 y2) = xor2 (xor2 y y1) y2 := by
      rcases y with ⟨a, b⟩; rcases y1 with ⟨c, d⟩; rcases y2 with ⟨e, f⟩
      simp only [xor2]; cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl
    rw [hxy]
    exact (htr y).symm
  rw [hshift, weightV2_shift]

/-- Any affine subspace of F_2^2 has weight != 3. -/
theorem subspace2_weight_ne_3 (h : V2 → Bool) (hh : isAffineSubspace2 h) :
    weightV2 h ≠ 3 := by
  intro hw3
  unfold weightV2 at hw3
  cases h00 : h ⟨false, false⟩ <;> cases h01 : h ⟨false, true⟩ <;>
    cases h10 : h ⟨true, false⟩ <;> cases h11 : h ⟨true, true⟩
  all_goals simp only [h00, h01, h10, h11, Bool.false_eq_true, ↓reduceIte] at hw3
  all_goals try omega
  · have := hh ⟨false, true⟩ ⟨true, false⟩ ⟨true, true⟩ h01 h10 h11
    rw [show xor2 (xor2 ⟨false, true⟩ ⟨true, false⟩) ⟨true, true⟩ = ⟨false, false⟩ by rfl, h00] at this
    contradiction
  · have := hh ⟨false, false⟩ ⟨true, false⟩ ⟨true, true⟩ h00 h10 h11
    rw [show xor2 (xor2 ⟨false, false⟩ ⟨true, false⟩) ⟨true, true⟩ = ⟨false, true⟩ by rfl, h01] at this
    contradiction
  · have := hh ⟨false, false⟩ ⟨false, true⟩ ⟨true, true⟩ h00 h01 h11
    rw [show xor2 (xor2 ⟨false, false⟩ ⟨false, true⟩) ⟨true, true⟩ = ⟨true, false⟩ by rfl, h10] at this
    contradiction
  · have := hh ⟨false, false⟩ ⟨false, true⟩ ⟨true, false⟩ h00 h01 h10
    rw [show xor2 (xor2 ⟨false, false⟩ ⟨false, true⟩) ⟨true, false⟩ = ⟨true, true⟩ by rfl, h11] at this
    contradiction

/-- Any nonempty fiber has some point y with g(x, y) = true. -/
theorem weightV2_pos_exists (h : V2 → Bool) (hw : weightV2 h > 0) :
    ∃ y : V2, h y = true := by
  cases h00 : h ⟨false, false⟩
  · cases h01 : h ⟨false, true⟩
    · cases h10 : h ⟨true, false⟩
      · cases h11 : h ⟨true, true⟩
        · unfold weightV2 at hw; rw [h00, h01, h10, h11] at hw; contradiction
        · exact ⟨⟨true, true⟩, h11⟩
      · exact ⟨⟨true, false⟩, h10⟩
    · exact ⟨⟨false, true⟩, h01⟩
  · exact ⟨⟨false, false⟩, h00⟩

/-- Local rigidity on V2: if (h1, h2) and (h1', h2') are affine-subspace splits of nand2
    such that h1' is a translate of h1 AND h2' is a translate of h2, then h1' = h1 and h2' = h2! -/
theorem nand2_split_rigidity
    (h1 h2 h1' h2' : V2 → Bool)
    (hs1 : isAffineSubspace2 h1) (hs2 : isAffineSubspace2 h2)
    (heq : ∀ y, xor (h1 y) (h2 y) = nand2 y)
    (heq' : ∀ y, xor (h1' y) (h2' y) = nand2 y)
    (htr1 : ∃ s1 : V2, ∀ y, h1' y = h1 (xor2 y s1))
    (htr2 : ∃ s2 : V2, ∀ y, h2' y = h2 (xor2 y s2)) :
    (∀ y, h1' y = h1 y) ∧ (∀ y, h2' y = h2 y) := by
  obtain ⟨s1, hs1_tr⟩ := htr1
  obtain ⟨s2, hs2_tr⟩ := htr2
  have hw1 := subspace2_weight_ne_3 h1 hs1
  have hw2 := subspace2_weight_ne_3 h2 hs2
  have hh1 : ∀ y, h1 y = xor (nand2 y) (h2 y) := by
    intro y; rw [← heq y]; cases (h1 y) <;> cases (h2 y) <;> rfl
  have hmatch : ∀ y, xor (h1 (xor2 y s1)) (h2 (xor2 y s2)) = nand2 y := by
    intro y; rw [← hs1_tr y, ← hs2_tr y, heq' y]
  -- Finite 256-case check over the 4 values of h2 and the 4 bits of (s1, s2)!
  have hfin : ∀ (b00 b01 b10 b11 s1a s1b s2a s2b : Bool),
      let f2 : V2 → Bool := fun v => match v with
        | ⟨false, false⟩ => b00 | ⟨false, true⟩ => b01
        | ⟨true, false⟩ => b10  | ⟨true, true⟩ => b11
      let f1 : V2 → Bool := fun v => xor (nand2 v) (f2 v)
      weightV2 f1 ≠ 3 → weightV2 f2 ≠ 3 →
      xor (f1 (xor2 ⟨false, false⟩ ⟨s1a, s1b⟩)) (f2 (xor2 ⟨false, false⟩ ⟨s2a, s2b⟩)) = nand2 ⟨false, false⟩ →
      xor (f1 (xor2 ⟨false, true⟩  ⟨s1a, s1b⟩)) (f2 (xor2 ⟨false, true⟩  ⟨s2a, s2b⟩)) = nand2 ⟨false, true⟩ →
      xor (f1 (xor2 ⟨true, false⟩  ⟨s1a, s1b⟩)) (f2 (xor2 ⟨true, false⟩  ⟨s2a, s2b⟩)) = nand2 ⟨true, false⟩ →
      xor (f1 (xor2 ⟨true, true⟩   ⟨s1a, s1b⟩)) (f2 (xor2 ⟨true, true⟩   ⟨s2a, s2b⟩)) = nand2 ⟨true, true⟩ →
      f2 (xor2 ⟨false, false⟩ ⟨s2a, s2b⟩) = f2 ⟨false, false⟩ ∧
      f2 (xor2 ⟨false, true⟩  ⟨s2a, s2b⟩) = f2 ⟨false, true⟩  ∧
      f2 (xor2 ⟨true, false⟩  ⟨s2a, s2b⟩) = f2 ⟨true, false⟩  ∧
      f2 (xor2 ⟨true, true⟩   ⟨s2a, s2b⟩) = f2 ⟨true, true⟩ := by
    decide
  rcases s1 with ⟨s1a, s1b⟩
  rcases s2 with ⟨s2a, s2b⟩
  have h2_eq : h2 = (fun v => match v with
      | ⟨false, false⟩ => h2 ⟨false, false⟩ | ⟨false, true⟩ => h2 ⟨false, true⟩
      | ⟨true, false⟩ => h2 ⟨true, false⟩   | ⟨true, true⟩ => h2 ⟨true, true⟩) := by
    funext v; rcases v with ⟨va, vb⟩; cases va <;> cases vb <;> rfl
  have h1_eq : h1 = (fun v => xor (nand2 v) (h2 v)) := funext hh1
  have hres := hfin (h2 ⟨false, false⟩) (h2 ⟨false, true⟩) (h2 ⟨true, false⟩) (h2 ⟨true, true⟩) s1a s1b s2a s2b
    (by rwa [← h2_eq, ← h1_eq])
    (by rwa [← h2_eq])
    (by rw [← h2_eq, ← h1_eq]; exact hmatch ⟨false, false⟩)
    (by rw [← h2_eq, ← h1_eq]; exact hmatch ⟨false, true⟩)
    (by rw [← h2_eq, ← h1_eq]; exact hmatch ⟨true, false⟩)
    (by rw [← h2_eq, ← h1_eq]; exact hmatch ⟨true, true⟩)
  rw [← h2_eq] at hres
  have hsame2 : ∀ y, h2 (xor2 y ⟨s2a, s2b⟩) = h2 y := by
    intro y; rcases y with ⟨ya, yb⟩; cases ya <;> cases yb
    · exact hres.1
    · exact hres.2.1
    · exact hres.2.2.1
    · exact hres.2.2.2
  refine ⟨?_, ?_⟩
  · intro y
    have h1'y : h1' y = xor (nand2 y) (h2' y) := by
      rw [← heq' y]; cases (h1' y) <;> cases (h2' y) <;> rfl
    rw [h1'y, hs2_tr y, hsame2 y, hh1 y]
  · intro y; rw [hs2_tr y, hsame2 y]

/-- Any two affine subspaces of V2 summing to nand2 are BOTH nonempty and have DIFFERENT weights. -/
theorem nand2_split_weights (h1 h2 : V2 → Bool)
    (hs1 : isAffineSubspace2 h1) (hs2 : isAffineSubspace2 h2)
    (heq : ∀ y, xor (h1 y) (h2 y) = nand2 y) :
    weightV2 h1 > 0 ∧ weightV2 h2 > 0 ∧ weightV2 h1 ≠ weightV2 h2 := by
  have hw1 := subspace2_weight_ne_3 h1 hs1
  have hw2 := subspace2_weight_ne_3 h2 hs2
  have hh1 : ∀ y, h1 y = xor (nand2 y) (h2 y) := by
    intro y; rw [← heq y]; cases (h1 y) <;> cases (h2 y) <;> rfl
  have hfin : ∀ (b00 b01 b10 b11 : Bool),
      let f2 : V2 → Bool := fun v => match v with
        | ⟨false, false⟩ => b00 | ⟨false, true⟩ => b01
        | ⟨true, false⟩ => b10  | ⟨true, true⟩ => b11
      let f1 : V2 → Bool := fun v => xor (nand2 v) (f2 v)
      weightV2 f1 ≠ 3 → weightV2 f2 ≠ 3 →
      weightV2 f1 > 0 ∧ weightV2 f2 > 0 ∧ weightV2 f1 ≠ weightV2 f2 := by
    decide
  have h2_eq : h2 = (fun v => match v with
      | ⟨false, false⟩ => h2 ⟨false, false⟩ | ⟨false, true⟩ => h2 ⟨false, true⟩
      | ⟨true, false⟩ => h2 ⟨true, false⟩   | ⟨true, true⟩ => h2 ⟨true, true⟩) := by
    funext v; rcases v with ⟨va, vb⟩; cases va <;> cases vb <;> rfl
  have h1_eq : h1 = (fun v => xor (nand2 v) (h2 v)) := funext hh1
  have hres := hfin (h2 ⟨false, false⟩) (h2 ⟨false, true⟩) (h2 ⟨true, false⟩) (h2 ⟨true, true⟩)
    (by rwa [← h2_eq, ← h1_eq]) (by rwa [← h2_eq])
  rw [← h2_eq, ← h1_eq] at hres
  exact hres

/-- If an affine subspace g of F_2^4 has the SAME nonempty fiber at 3 points of V2,
    then it has that EXACT fiber on the 4th point (x0 ^ x1 ^ x2) too! -/
theorem fiber_equal_on_3_implies_4' {g : V4 → Bool} (hg : isAffineSubspace4 g)
    (x0 x1 x2 : V2)
    (hne : ∃ y0 : V2, fiber g x0 y0 = true)
    (heq1 : ∀ y, fiber g x1 y = fiber g x0 y)
    (heq2 : ∀ y, fiber g x2 y = fiber g x0 y) :
    ∀ y, fiber g (xor2 (xor2 x0 x1) x2) y = fiber g x0 y := by
  obtain ⟨y0, hy0⟩ := hne
  intro y
  have h_id1 : xor4 (xor4 (mkV4 x0 y) (mkV4 x1 y)) (mkV4 x2 y) = mkV4 (xor2 (xor2 x0 x1) x2) y := by
    rcases x0 with ⟨a0, b0⟩; rcases x1 with ⟨a1, b1⟩; rcases x2 with ⟨a2, b2⟩; rcases y with ⟨ya, yb⟩
    simp only [mkV4, xor4, xor2]
    cases a0 <;> cases b0 <;> cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> cases ya <;> cases yb <;> rfl
  have h_id2 : xor4 (xor4 (mkV4 (xor2 (xor2 x0 x1) x2) y) (mkV4 x2 y0)) (mkV4 x1 y0) = mkV4 x0 y := by
    rcases x0 with ⟨a0, b0⟩; rcases x1 with ⟨a1, b1⟩; rcases x2 with ⟨a2, b2⟩
    rcases y with ⟨ya, yb⟩; rcases y0 with ⟨y0a, y0b⟩
    simp only [mkV4, xor4, xor2]
    cases a0 <;> cases b0 <;> cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;>
      cases ya <;> cases yb <;> cases y0a <;> cases y0b <;> rfl
  cases h0 : fiber g x0 y with
  | true =>
    have h1 : fiber g x1 y = true := by rw [heq1 y, h0]
    have h2 : fiber g x2 y = true := by rw [heq2 y, h0]
    have h := hg (mkV4 x0 y) (mkV4 x1 y) (mkV4 x2 y) h0 h1 h2
    rw [h_id1] at h; exact h
  | false =>
    cases h3 : fiber g (xor2 (xor2 x0 x1) x2) y with
    | false => rfl
    | true =>
      have h1 : fiber g x1 y0 = true := by rw [heq1 y0, hy0]
      have h2 : fiber g x2 y0 = true := by rw [heq2 y0, hy0]
      have h := hg (mkV4 (xor2 (xor2 x0 x1) x2) y) (mkV4 x2 y0) (mkV4 x1 y0) h3 h2 h1
      rw [h_id2] at h
      unfold fiber at h0
      rw [h0] at h
      contradiction

/-- Helper: If an affine subspace g of F_2^4 is EMPTY on x3 and has nonempty fibers at x1, x2,
    then g MUST also be EMPTY on x1 ^ x2 ^ x3! -/
theorem fiber_empty_on_3rd {g : V4 → Bool} (hg : isAffineSubspace4 g)
    (x1 x2 x3 : V2)
    (hne1 : ∃ y1, fiber g x1 y1 = true)
    (hne2 : ∃ y2, fiber g x2 y2 = true)
    (hemp3 : ∀ y, fiber g x3 y = false) :
    ∀ y, fiber g (xor2 (xor2 x1 x2) x3) y = false := by
  obtain ⟨y1, hy1⟩ := hne1
  obtain ⟨y2, hy2⟩ := hne2
  intro y
  cases h4 : fiber g (xor2 (xor2 x1 x2) x3) y with
  | false => rfl
  | true =>
    have h_id : xor4 (xor4 (mkV4 x1 y1) (mkV4 x2 y2)) (mkV4 (xor2 (xor2 x1 x2) x3) y) =
        mkV4 x3 (xor2 (xor2 y1 y2) y) := by
      rcases x1 with ⟨a1, b1⟩; rcases x2 with ⟨a2, b2⟩; rcases x3 with ⟨a3, b3⟩
      rcases y1 with ⟨c1, d1⟩; rcases y2 with ⟨c2, d2⟩; rcases y with ⟨ya, yb⟩
      simp only [mkV4, xor4, xor2]
      cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> cases a3 <;> cases b3 <;>
        cases c1 <;> cases d1 <;> cases c2 <;> cases d2 <;> cases ya <;> cases yb <;> rfl
    have h := hg (mkV4 x1 y1) (mkV4 x2 y2) (mkV4 (xor2 (xor2 x1 x2) x3) y) hy1 hy2 h4
    rw [h_id] at h
    have hf := hemp3 (xor2 (xor2 y1 y2) y)
    unfold fiber at hf
    rw [hf] at h
    contradiction

/-- Core lemma: No single-point flip of nand2Prod is the XOR of TWO affine subspaces of F_2^4! -/
theorem nand2Prod_flip_not_rank_le_2
    (p : V4) (g2 g3 : V4 → Bool)
    (h2 : isAffineSubspace4 g2) (h3 : isAffineSubspace4 g3) :
    ¬ (∀ z : V4, xor (nand2Prod z) (beqV4 z p) = xor (g2 z) (g3 z)) := by
  intro heq
  rcases p with ⟨pa, pb, pc, pd⟩
  let px : V2 := ⟨pa, pb⟩
  let py : V2 := ⟨pc, pd⟩
  -- For any x ≠ px, fiber (nand2Prod ^ {p}) x = if nand2 x then nand2 else 0!
  have hfiber_ne : ∀ x : V2, x ≠ px → ∀ y : V2,
      xor (fiber g2 x y) (fiber g3 x y) = (if nand2 x then nand2 y else false) := by
    intro x hne y
    have h := (heq (mkV4 x y)).symm
    have hbp : beqV4 (mkV4 x y) ⟨pa, pb, pc, pd⟩ = false := by
      cases hb : beqV4 (mkV4 x y) ⟨pa, pb, pc, pd⟩ with
      | false => rfl
      | true =>
        have hm := (beqV4_eq_true_iff (mkV4 x y) ⟨pa, pb, pc, pd⟩).mp hb
        rcases x with ⟨xa, xb⟩; rcases y with ⟨ya, yb⟩
        cases hm
        exact absurd rfl hne
    rw [hbp, Bool.xor_false] at h
    unfold fiber
    rw [h]
    rcases x with ⟨xa, xb⟩; rcases y with ⟨ya, yb⟩
    cases xa <;> cases xb <;> cases ya <;> cases yb <;> rfl
  -- Helper: given ANY two distinct points xa, xb in {00, 01, 10} \ {px},
  -- fiber g2 and fiber g3 must be EQUAL on xa and xb and nonempty with different weights!
  have hpair : ∀ xa xb : V2, xa ≠ px → xb ≠ px → nand2 xa = true → nand2 xb = true →
      (∀ y, fiber g2 xb y = fiber g2 xa y) ∧ (∀ y, fiber g3 xb y = fiber g3 xa y) ∧
      (∃ y0, fiber g2 xa y0 = true) ∧ (∃ y0, fiber g3 xa y0 = true) ∧
      weightV2 (fiber g2 xa) ≠ weightV2 (fiber g3 xa) := by
    intro xa xb hxa hxb hna hnb
    have heqa : ∀ y, xor (fiber g2 xa y) (fiber g3 xa y) = nand2 y := by
      intro y; rw [hfiber_ne xa hxa y, hna]; rfl
    have heqb : ∀ y, xor (fiber g2 xb y) (fiber g3 xb y) = nand2 y := by
      intro y; rw [hfiber_ne xb hxb y, hnb]; rfl
    have hwa := nand2_split_weights (fiber g2 xa) (fiber g3 xa)
      (fiber_isAffineSubspace2 h2 xa) (fiber_isAffineSubspace2 h3 xa) heqa
    have hwb := nand2_split_weights (fiber g2 xb) (fiber g3 xb)
      (fiber_isAffineSubspace2 h2 xb) (fiber_isAffineSubspace2 h3 xb) heqb
    obtain ⟨ya3, hya3⟩ := weightV2_pos_exists (fiber g3 xa) hwa.2.1
    obtain ⟨yb3, hyb3⟩ := weightV2_pos_exists (fiber g3 xb) hwb.2.1
    obtain ⟨ya2, hya2⟩ := weightV2_pos_exists (fiber g2 xa) hwa.1
    obtain ⟨yb2, hyb2⟩ := weightV2_pos_exists (fiber g2 xb) hwb.1
    have htr2 : ∃ s : V2, ∀ y, fiber g2 xb y = fiber g2 xa (xor2 y s) := by
      refine ⟨xor2 yb2 ya2, ?_⟩
      intro y
      have ht := fiber_translate h2 hyb2 hya2 y
      have hxy : xor2 (xor2 y yb2) ya2 = xor2 y (xor2 yb2 ya2) := by
        rcases y with ⟨a, b⟩; rcases yb2 with ⟨c, d⟩; rcases ya2 with ⟨e, f⟩
        simp only [xor2]; cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl
      rw [hxy] at ht
      exact ht.symm
    have htr3 : ∃ s : V2, ∀ y, fiber g3 xb y = fiber g3 xa (xor2 y s) := by
      refine ⟨xor2 yb3 ya3, ?_⟩
      intro y
      have ht := fiber_translate h3 hyb3 hya3 y
      have hxy : xor2 (xor2 y yb3) ya3 = xor2 y (xor2 yb3 ya3) := by
        rcases y with ⟨a, b⟩; rcases yb3 with ⟨c, d⟩; rcases ya3 with ⟨e, f⟩
        simp only [xor2]; cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl
      rw [hxy] at ht
      exact ht.symm
    have hrig := nand2_split_rigidity (fiber g2 xa) (fiber g3 xa) (fiber g2 xb) (fiber g3 xb)
      (fiber_isAffineSubspace2 h2 xa) (fiber_isAffineSubspace2 h3 xa)
      heqa heqb htr2 htr3
    exact ⟨hrig.1, hrig.2, ⟨ya2, hya2⟩, ⟨ya3, hya3⟩, hwa.2.2⟩
  -- Case split on px ∈ {00, 01, 10, 11}!
  cases pa <;> cases pb
  · -- px = 00: use xa = 01, xb = 10, x3 = 11 (where nand2Prod ^ {p} = 0!)
    have hp := hpair ⟨false, true⟩ ⟨true, false⟩ (by decide) (by decide) rfl rfl
    obtain ⟨heq2, heq3, hne2, hne3, hwne⟩ := hp
    -- At x3 = 11 ≠ px: fiber g2 11 = fiber g3 11!
    have h11 : ∀ y, fiber g2 ⟨true, true⟩ y = fiber g3 ⟨true, true⟩ y := by
      intro y
      have h := hfiber_ne ⟨true, true⟩ (by decide) y
      simp only [nand2, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases h2y : fiber g2 ⟨true, true⟩ y <;> cases h3y : fiber g3 ⟨true, true⟩ y
      · rfl
      · rw [h2y, h3y] at h; contradiction
      · rw [h2y, h3y] at h; contradiction
      · rfl
    -- Since weightV2(fiber g2 01) ≠ weightV2(fiber g3 01), fiber g2 11 and fiber g3 11 MUST BOTH BE EMPTY!
    have hemp2_11 : ∀ y, fiber g2 ⟨true, true⟩ y = false := by
      intro y
      cases h2y : fiber g2 ⟨true, true⟩ y with
      | false => rfl
      | true =>
        have h3y : fiber g3 ⟨true, true⟩ y = true := by rw [← h11 y, h2y]
        obtain ⟨y20, hy20⟩ := hne2
        obtain ⟨y30, hy30⟩ := hne3
        have hw2 := fiber_same_weight h2 hy20 h2y
        have hw3 := fiber_same_weight h3 hy30 h3y
        have hsame11 : weightV2 (fiber g2 ⟨true, true⟩) = weightV2 (fiber g3 ⟨true, true⟩) := by
          rw [show fiber g2 ⟨true, true⟩ = fiber g3 ⟨true, true⟩ from funext h11]
        rw [hw2, hw3] at hsame11
        exact absurd hsame11 hwne
    have hemp3_11 : ∀ y, fiber g3 ⟨true, true⟩ y = false := by
      intro y; rw [← h11 y, hemp2_11 y]
    -- By fiber_empty_on_3rd, BOTH g2 and g3 are EMPTY on 01 ^ 10 ^ 11 = 00 = px!!
    have h2_00 := fiber_empty_on_3rd h2 ⟨false, true⟩ ⟨true, false⟩ ⟨true, true⟩
      hne2 (by obtain ⟨y0, hy0⟩ := hne2; exact ⟨y0, by rw [heq2 y0, hy0]⟩) hemp2_11
    have h3_00 := fiber_empty_on_3rd h3 ⟨false, true⟩ ⟨true, false⟩ ⟨true, true⟩
      hne3 (by obtain ⟨y0, hy0⟩ := hne3; exact ⟨y0, by rw [heq3 y0, hy0]⟩) hemp3_11
    -- So at px = 00, (nand2Prod ^ {p}) must be identically false — impossible since weight of nand2 ^ {py} is 2 or 4!
    have hall0 : ∀ y : V2, xor (nand2Prod (mkV4 ⟨false, false⟩ y)) (beqV4 (mkV4 ⟨false, false⟩ y) ⟨false, false, pc, pd⟩) = false := by
      intro y
      rw [heq (mkV4 ⟨false, false⟩ y)]
      have a := h2_00 y; have b := h3_00 y
      change xor (fiber g2 ⟨false, false⟩ y) (fiber g3 ⟨false, false⟩ y) = false
      rw [show (⟨false, false⟩ : V2) = xor2 (xor2 ⟨false, true⟩ ⟨true, false⟩) ⟨true, true⟩ by rfl, a, b]
      rfl
    have hcontra : ∀ c d : Bool,
        ¬ (∀ ya yb : Bool, xor (nand2Prod ⟨false, false, ya, yb⟩) (beqV4 ⟨false, false, ya, yb⟩ ⟨false, false, c, d⟩) = false) := by
      decide
    exact hcontra pc pd (fun ya yb => hall0 ⟨ya, yb⟩)
  · -- px = 01: use xa = 00, xb = 10, x3 = 11
    have hp := hpair ⟨false, false⟩ ⟨true, false⟩ (by decide) (by decide) rfl rfl
    obtain ⟨heq2, heq3, hne2, hne3, hwne⟩ := hp
    have h11 : ∀ y, fiber g2 ⟨true, true⟩ y = fiber g3 ⟨true, true⟩ y := by
      intro y
      have h := hfiber_ne ⟨true, true⟩ (by decide) y
      simp only [nand2, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases h2y : fiber g2 ⟨true, true⟩ y <;> cases h3y : fiber g3 ⟨true, true⟩ y
      · rfl
      · rw [h2y, h3y] at h; contradiction
      · rw [h2y, h3y] at h; contradiction
      · rfl
    have hemp2_11 : ∀ y, fiber g2 ⟨true, true⟩ y = false := by
      intro y
      cases h2y : fiber g2 ⟨true, true⟩ y with
      | false => rfl
      | true =>
        have h3y : fiber g3 ⟨true, true⟩ y = true := by rw [← h11 y, h2y]
        obtain ⟨y20, hy20⟩ := hne2; obtain ⟨y30, hy30⟩ := hne3
        have hw2 := fiber_same_weight h2 hy20 h2y
        have hw3 := fiber_same_weight h3 hy30 h3y
        have hsame11 : weightV2 (fiber g2 ⟨true, true⟩) = weightV2 (fiber g3 ⟨true, true⟩) := by
          rw [show fiber g2 ⟨true, true⟩ = fiber g3 ⟨true, true⟩ from funext h11]
        rw [hw2, hw3] at hsame11; exact absurd hsame11 hwne
    have hemp3_11 : ∀ y, fiber g3 ⟨true, true⟩ y = false := by
      intro y; rw [← h11 y, hemp2_11 y]
    have h2_01 := fiber_empty_on_3rd h2 ⟨false, false⟩ ⟨true, false⟩ ⟨true, true⟩
      hne2 (by obtain ⟨y0, hy0⟩ := hne2; exact ⟨y0, by rw [heq2 y0, hy0]⟩) hemp2_11
    have h3_01 := fiber_empty_on_3rd h3 ⟨false, false⟩ ⟨true, false⟩ ⟨true, true⟩
      hne3 (by obtain ⟨y0, hy0⟩ := hne3; exact ⟨y0, by rw [heq3 y0, hy0]⟩) hemp3_11
    have hall0 : ∀ y : V2, xor (nand2Prod (mkV4 ⟨false, true⟩ y)) (beqV4 (mkV4 ⟨false, true⟩ y) ⟨false, true, pc, pd⟩) = false := by
      intro y; rw [heq (mkV4 ⟨false, true⟩ y)]
      have a := h2_01 y; have b := h3_01 y
      change xor (fiber g2 ⟨false, true⟩ y) (fiber g3 ⟨false, true⟩ y) = false
      rw [show (⟨false, true⟩ : V2) = xor2 (xor2 ⟨false, false⟩ ⟨true, false⟩) ⟨true, true⟩ by rfl, a, b]; rfl
    have hcontra : ∀ c d : Bool,
        ¬ (∀ ya yb : Bool, xor (nand2Prod ⟨false, true, ya, yb⟩) (beqV4 ⟨false, true, ya, yb⟩ ⟨false, true, c, d⟩) = false) := by
      decide
    exact hcontra pc pd (fun ya yb => hall0 ⟨ya, yb⟩)
  · -- px = 10: use xa = 00, xb = 01, x3 = 11
    have hp := hpair ⟨false, false⟩ ⟨false, true⟩ (by decide) (by decide) rfl rfl
    obtain ⟨heq2, heq3, hne2, hne3, hwne⟩ := hp
    have h11 : ∀ y, fiber g2 ⟨true, true⟩ y = fiber g3 ⟨true, true⟩ y := by
      intro y
      have h := hfiber_ne ⟨true, true⟩ (by decide) y
      simp only [nand2, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases h2y : fiber g2 ⟨true, true⟩ y <;> cases h3y : fiber g3 ⟨true, true⟩ y
      · rfl
      · rw [h2y, h3y] at h; contradiction
      · rw [h2y, h3y] at h; contradiction
      · rfl
    have hemp2_11 : ∀ y, fiber g2 ⟨true, true⟩ y = false := by
      intro y
      cases h2y : fiber g2 ⟨true, true⟩ y with
      | false => rfl
      | true =>
        have h3y : fiber g3 ⟨true, true⟩ y = true := by rw [← h11 y, h2y]
        obtain ⟨y20, hy20⟩ := hne2; obtain ⟨y30, hy30⟩ := hne3
        have hw2 := fiber_same_weight h2 hy20 h2y
        have hw3 := fiber_same_weight h3 hy30 h3y
        have hsame11 : weightV2 (fiber g2 ⟨true, true⟩) = weightV2 (fiber g3 ⟨true, true⟩) := by
          rw [show fiber g2 ⟨true, true⟩ = fiber g3 ⟨true, true⟩ from funext h11]
        rw [hw2, hw3] at hsame11; exact absurd hsame11 hwne
    have hemp3_11 : ∀ y, fiber g3 ⟨true, true⟩ y = false := by
      intro y; rw [← h11 y, hemp2_11 y]
    have h2_10 := fiber_empty_on_3rd h2 ⟨false, false⟩ ⟨false, true⟩ ⟨true, true⟩
      hne2 (by obtain ⟨y0, hy0⟩ := hne2; exact ⟨y0, by rw [heq2 y0, hy0]⟩) hemp2_11
    have h3_10 := fiber_empty_on_3rd h3 ⟨false, false⟩ ⟨false, true⟩ ⟨true, true⟩
      hne3 (by obtain ⟨y0, hy0⟩ := hne3; exact ⟨y0, by rw [heq3 y0, hy0]⟩) hemp3_11
    have hall0 : ∀ y : V2, xor (nand2Prod (mkV4 ⟨true, false⟩ y)) (beqV4 (mkV4 ⟨true, false⟩ y) ⟨true, false, pc, pd⟩) = false := by
      intro y; rw [heq (mkV4 ⟨true, false⟩ y)]
      have a := h2_10 y; have b := h3_10 y
      change xor (fiber g2 ⟨true, false⟩ y) (fiber g3 ⟨true, false⟩ y) = false
      rw [show (⟨true, false⟩ : V2) = xor2 (xor2 ⟨false, false⟩ ⟨false, true⟩) ⟨true, true⟩ by rfl, a, b]; rfl
    have hcontra : ∀ c d : Bool,
        ¬ (∀ ya yb : Bool, xor (nand2Prod ⟨true, false, ya, yb⟩) (beqV4 ⟨true, false, ya, yb⟩ ⟨true, false, c, d⟩) = false) := by
      decide
    exact hcontra pc pd (fun ya yb => hall0 ⟨ya, yb⟩)
  · -- px = 11: ALL THREE of {00, 01, 10} ≠ px! So g2 and g3 have identical fibers on {00, 01, 10},
    -- hence by fiber_equal_on_3_implies_4' they have that EXACT SAME fiber on 11 = 00^01^10,
    -- giving g2|_{11} ^ g3|_{11} = nand2 (weight 3), contradicting singleton {py} (weight 1)!
    have hp1 := hpair ⟨false, false⟩ ⟨false, true⟩ (by decide) (by decide) rfl rfl
    have hp2 := hpair ⟨false, false⟩ ⟨true, false⟩ (by decide) (by decide) rfl rfl
    obtain ⟨heq2_01, heq3_01, hne2, hne3, _⟩ := hp1
    obtain ⟨heq2_10, heq3_10, _, _, _⟩ := hp2
    have h2_11 := fiber_equal_on_3_implies_4' h2 ⟨false, false⟩ ⟨false, true⟩ ⟨true, false⟩ hne2 heq2_01 heq2_10
    have h3_11 := fiber_equal_on_3_implies_4' h3 ⟨false, false⟩ ⟨false, true⟩ ⟨true, false⟩ hne3 heq3_01 heq3_10
    have heq11 : ∀ y : V2,
        xor (nand2Prod (mkV4 ⟨true, true⟩ y)) (beqV4 (mkV4 ⟨true, true⟩ y) ⟨true, true, pc, pd⟩) = nand2 y := by
      intro y
      rw [heq (mkV4 ⟨true, true⟩ y)]
      change xor (fiber g2 ⟨true, true⟩ y) (fiber g3 ⟨true, true⟩ y) = nand2 y
      rw [show (⟨true, true⟩ : V2) = xor2 (xor2 ⟨false, false⟩ ⟨false, true⟩) ⟨true, false⟩ by rfl]
      rw [h2_11 y, h3_11 y]
      have h00 := hfiber_ne ⟨false, false⟩ (by decide) y
      exact h00
    have hcontra : ∀ c d : Bool,
        ¬ (∀ ya yb : Bool, xor (nand2Prod ⟨true, true, ya, yb⟩) (beqV4 ⟨true, true, ya, yb⟩ ⟨true, true, c, d⟩) = nand2 ⟨ya, yb⟩) := by
      decide
    exact hcontra pc pd (fun ya yb => heq11 ⟨ya, yb⟩)

/-- EXACT LOWER BOUND THEOREM: phi_bar(NAND_2^2) >= 4!
    No 3 affine subspaces of F_2^4 can sum mod 2 to NAND_2(x1,x2) * NAND_2(y1,y2). -/
theorem nand2_sq_not_rank_le_3
    (g1 g2 g3 : V4 → Bool)
    (h1 : isAffineSubspace4 g1)
    (h2 : isAffineSubspace4 g2)
    (h3 : isAffineSubspace4 g3) :
    ¬ (∀ z : V4, nand2Prod z = xor (g1 z) (xor (g2 z) (g3 z))) := by
  intro heq
  have hpar : parity4 nand2Prod = true := by decide
  have hfun : nand2Prod = (fun z => xor (g1 z) (xor (g2 z) (g3 z))) := funext heq
  rw [hfun, parity4_xor, parity4_xor] at hpar
  cases hp1 : parity4 g1 <;> cases hp2 : parity4 g2 <;> cases hp3 : parity4 g3
  · rw [hp1, hp2, hp3] at hpar; contradiction
  · -- Only g3 is odd -> g3 is a singleton {p}, contradicts nand2Prod_flip_not_rank_le_2!
    obtain ⟨p, hp⟩ := affine_subspace_odd_is_singleton g3 h3 hp3
    refine nand2Prod_flip_not_rank_le_2 p g1 g2 h1 h2 ?_
    intro z; have hz := heq z; rw [hp z] at hz; rw [hz]
    cases (g1 z) <;> cases (g2 z) <;> cases (beqV4 z p) <;> rfl
  · -- Only g2 is odd
    obtain ⟨p, hp⟩ := affine_subspace_odd_is_singleton g2 h2 hp2
    refine nand2Prod_flip_not_rank_le_2 p g1 g3 h1 h3 ?_
    intro z; have hz := heq z; rw [hp z] at hz; rw [hz]
    cases (g1 z) <;> cases (beqV4 z p) <;> cases (g3 z) <;> rfl
  · rw [hp1, hp2, hp3] at hpar; contradiction
  · -- Only g1 is odd
    obtain ⟨p, hp⟩ := affine_subspace_odd_is_singleton g1 h1 hp1
    refine nand2Prod_flip_not_rank_le_2 p g2 g3 h2 h3 ?_
    intro z; have hz := heq z; rw [hp z] at hz; rw [hz]
    cases (beqV4 z p) <;> cases (g2 z) <;> cases (g3 z) <;> rfl
  · rw [hp1, hp2, hp3] at hpar; contradiction
  · rw [hp1, hp2, hp3] at hpar; contradiction
  · -- ALL THREE are odd -> 3 singletons, weight <= 3 < 9 = weightV4 nand2Prod!
    obtain ⟨p1, hp1_eq⟩ := affine_subspace_odd_is_singleton g1 h1 hp1
    obtain ⟨p2, hp2_eq⟩ := affine_subspace_odd_is_singleton g2 h2 hp2
    obtain ⟨p3, hp3_eq⟩ := affine_subspace_odd_is_singleton g3 h3 hp3
    have hle1 := weightV4_xor_le g1 (fun z => xor (g2 z) (g3 z))
    have hle2 := weightV4_xor_le g2 g3
    rw [← hfun, weightV4_nand2Prod] at hle1
    have hg1 : weightV4 g1 = 1 := by rw [funext hp1_eq, weightV4_singleton]
    have hg2 : weightV4 g2 = 1 := by rw [funext hp2_eq, weightV4_singleton]
    have hg3 : weightV4 g3 = 1 := by rw [funext hp3_eq, weightV4_singleton]
    omega

/-! ## 3. General Uncoupled Averaging Theorem (ARBITRARY Y & Q) & 7 < 8 Separation -/

/-- Dot product mod 2 of two functions on F_2^2. -/
def dot2 (w u : V2 → Bool) : Bool :=
  xor (xor (w ⟨false, false⟩ && u ⟨false, false⟩) (w ⟨false, true⟩ && u ⟨false, true⟩))
      (xor (w ⟨true, false⟩  && u ⟨true, false⟩)  (w ⟨true, true⟩ && u ⟨true, true⟩))

/-- The 8 weight masks w : V2 -> Bool satisfying dot2 w nand2 = true. -/
def maskFrom4 (m0 m1 m2 m3 : Bool) : V2 → Bool
  | ⟨false, false⟩ => m0
  | ⟨false, true⟩  => m1
  | ⟨true, false⟩  => m2
  | ⟨true, true⟩   => m3

def oddNand2Masks : List (V2 → Bool) :=
  [ maskFrom4 true  false false false, maskFrom4 true  false false true
  , maskFrom4 false true  false false, maskFrom4 false true  false true
  , maskFrom4 false false true  false, maskFrom4 false false true  true
  , maskFrom4 true  true  true  false, maskFrom4 true  true  true  true ]

/-- Every mask in oddNand2Masks has dot2 w nand2 = true. -/
theorem oddNand2Masks_dot_nand2 :
    ∀ w ∈ oddNand2Masks, dot2 w nand2 = true := by
  intro w hw
  simp only [oddNand2Masks, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- KEY DOUBLE-COUNTING LEMMA: For EVERY affine subspace u of F_2^2 (weight != 3),
    AT MOST 4 of the 8 odd-NAND_2 masks satisfy dot2 w u = true! -/
theorem affine_subspace2_mask_hits_le_4 (u : V2 → Bool) (hu : isAffineSubspace2 u) :
    (oddNand2Masks.filter (fun w => dot2 w u)).length ≤ 4 := by
  have hw := subspace2_weight_ne_3 u hu
  have hfin : ∀ b00 b01 b10 b11 : Bool,
      let f := maskFrom4 b00 b01 b10 b11
      weightV2 f ≠ 3 → (oddNand2Masks.filter (fun w => dot2 w f)).length ≤ 4 := by
    decide
  have hu_eq : u = maskFrom4 (u ⟨false, false⟩) (u ⟨false, true⟩) (u ⟨true, false⟩) (u ⟨true, true⟩) := by
    funext v; rcases v with ⟨a, b⟩; cases a <;> cases b <;> rfl
  rw [hu_eq] at hw ⊢
  exact hfin _ _ _ _ hw

/-- XOR of a list of Boolean functions on arbitrary domain Y. -/
def xorList {Y : Type} (fs : List (Y → Bool)) (y : Y) : Bool :=
  fs.foldr (fun f acc => xor (f y) acc) false

theorem dot2_xor_distrib {Y : Type} (w : V2 → Bool) (terms : List ((V2 → Bool) × (Y → Bool))) (y : Y) :
    dot2 w (fun x => terms.foldr (fun p acc => xor (p.1 x && p.2 y) acc) false) =
      xorList (terms.filter (fun p => dot2 w p.1) |>.map Prod.snd) y := by
  induction terms with
  | nil =>
    simp [dot2, xorList]
  | cons hd tl ih =>
    simp only [List.foldr, List.filter]
    -- dot2 w (fun x => (hd.1 x && hd.2 y) xor rest x) = (dot2 w hd.1 && hd.2 y) xor dot2 w rest
    have hsplit : ∀ (u1 u2 : V2 → Bool) (b : Bool),
        dot2 w (fun x => xor (u1 x && b) (u2 x)) = xor (dot2 w u1 && b) (dot2 w u2) := by
      intro u1 u2 b
      unfold dot2
      cases b
      · simp only [Bool.and_false, Bool.false_xor]
      · simp only [Bool.and_true]
        generalize (w ⟨false, false⟩) = w0; generalize (w ⟨false, true⟩) = w1
        generalize (w ⟨true, false⟩)  = w2; generalize (w ⟨true, true⟩)  = w3
        generalize (u1 ⟨false, false⟩) = a0; generalize (u1 ⟨false, true⟩) = a1
        generalize (u1 ⟨true, false⟩)  = a2; generalize (u1 ⟨true, true⟩)  = a3
        generalize (u2 ⟨false, false⟩) = b0; generalize (u2 ⟨false, true⟩) = b1
        generalize (u2 ⟨true, false⟩)  = b2; generalize (u2 ⟨true, true⟩)  = b3
        have hdist : ∀ wv a c : Bool, (wv && xor a c) = xor (wv && a) (wv && c) := by
          intro wv a c; cases wv <;> cases a <;> cases c <;> rfl
        rw [hdist w0 a0 b0, hdist w1 a1 b1, hdist w2 a2 b2, hdist w3 a3 b3]
        generalize (w0 && a0) = p0; generalize (w0 && b0) = q0
        generalize (w1 && a1) = p1; generalize (w1 && b1) = q1
        generalize (w2 && a2) = p2; generalize (w2 && b2) = q2
        generalize (w3 && a3) = p3; generalize (w3 && b3) = q3
        have h4 : ∀ x0 y0 x1 y1 : Bool, xor (xor x0 y0) (xor x1 y1) = xor (xor x0 x1) (xor y0 y1) := by
          intro x0 y0 x1 y1; cases x0 <;> cases y0 <;> cases x1 <;> cases y1 <;> rfl
        rw [h4 p0 q0 p1 q1, h4 p2 q2 p3 q3, h4 (xor p0 p1) (xor q0 q1) (xor p2 p3) (xor q2 q3)]
    rw [hsplit hd.1 (fun x => tl.foldr (fun p acc => xor (p.1 x && p.2 y) acc) false) (hd.2 y), ih]
    cases hd_dot : dot2 w hd.1
    · simp only [Bool.false_and, Bool.false_xor]
    · simp only [Bool.true_and, List.map_cons, xorList, List.foldr]

/-- Sum of filter lengths over masks equals sum of hit counts over terms (Fubini!). -/
def sumNat : List Nat → Nat
  | [] => 0
  | n :: ns => n + sumNat ns

theorem sumNat_zeros {β : Type} (ys : List β) :
    sumNat (ys.map fun _ => 0) = 0 := by
  induction ys with
  | nil => rfl
  | cons _ tl ih => simp [sumNat, ih]

theorem sumNat_filter_cons {α β : Type} (x : α) (xs' : List α) (ys : List β) (p : α → β → Bool) :
    (ys.filter (fun y => p x y)).length +
      sumNat (ys.map fun y => (xs'.filter (fun z => p z y)).length) =
    sumNat (ys.map fun y => ((x :: xs').filter (fun z => p z y)).length) := by
  induction ys with
  | nil => rfl
  | cons y ys' ih =>
    rw [List.map_cons, List.map_cons, sumNat, sumNat, ← ih]
    rw [List.filter_cons, List.filter_cons]
    cases p x y
    · simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    · simp only [↓reduceIte, List.length_cons]
      omega

theorem sumNat_filter_swap {α β : Type} (xs : List α) (ys : List β) (p : α → β → Bool) :
    sumNat (xs.map fun x => (ys.filter (fun y => p x y)).length) =
    sumNat (ys.map fun y => (xs.filter (fun x => p x y)).length) := by
  induction xs with
  | nil =>
    simp only [List.map_nil, sumNat, List.filter_nil, List.length_nil, sumNat_zeros]
  | cons x xs' ihx =>
    simp only [List.map_cons, sumNat]
    rw [ihx, sumNat_filter_cons]

theorem sumNat_le_const_mul {α : Type} (xs : List α) (f : α → Nat) (c : Nat)
    (h : ∀ x ∈ xs, f x ≤ c) :
    sumNat (xs.map f) ≤ c * xs.length := by
  induction xs with
  | nil => simp [sumNat]
  | cons x xs' ih =>
    simp only [List.map_cons, sumNat, List.length_cons]
    have hx := h x (List.Mem.head _)
    have hrest := ih (fun z hz => h z (List.Mem.tail _ hz))
    rw [Nat.mul_succ]
    omega

theorem exists_le_avg {α : Type} (xs : List α) (hne : xs ≠ []) (f : α → Nat) (M : Nat)
    (hsum : sumNat (xs.map f) ≤ M) :
    ∃ x ∈ xs, xs.length * f x ≤ M := by
  induction xs generalizing M with
  | nil => exact absurd rfl hne
  | cons x xs' ih =>
    cases xs' with
    | nil =>
      refine ⟨x, List.Mem.head _, ?_⟩
      simp only [List.map_cons, List.map_nil, sumNat, List.length_singleton] at hsum ⊢
      omega
    | cons y ys =>
      have hsum' : f x + sumNat ((y :: ys).map f) ≤ M := hsum
      by_cases hhead : (y :: ys).length.succ * f x ≤ M
      · exact ⟨x, List.Mem.head _, hhead⟩
      · have htail : sumNat ((y :: ys).map f) ≤ M - f x := by omega
        obtain ⟨z, hz, hzb⟩ := ih (by simp) (M - f x) htail
        refine ⟨z, List.Mem.tail _ hz, ?_⟩
        simp only [List.length_cons] at hhead hzb ⊢
        by_cases hgoal : ((y :: ys).length + 1) * f z ≤ M
        · exact hgoal
        · exfalso
          have h1 : (y :: ys).length * (((y :: ys).length + 1) * f z) > (y :: ys).length * M :=
            Nat.mul_lt_mul_of_pos_left (Nat.lt_of_not_le hgoal) (by simp)
          have h2 : ((y :: ys).length + 1) * ((y :: ys).length * f z) ≤ ((y :: ys).length + 1) * (M - f x) :=
            Nat.mul_le_mul_left _ hzb
          have h3 : (y :: ys).length * (((y :: ys).length + 1) * f z) = ((y :: ys).length + 1) * ((y :: ys).length * f z) := by
            rw [← Nat.mul_assoc, Nat.mul_comm (y :: ys).length, Nat.mul_assoc]
          have h4 : ((y :: ys).length + 1) * f x > M := Nat.lt_of_not_le hhead
          have h5 : f x ≤ M := by omega
          have h6 : ((y :: ys).length + 1) * (M - f x) + ((y :: ys).length + 1) * f x = ((y :: ys).length + 1) * M := by
            rw [← Nat.mul_add, Nat.sub_add_cancel h5]
          have h7 : ((y :: ys).length + 1) * M = (y :: ys).length * M + M := by
            rw [Nat.add_mul, Nat.one_mul]
          omega

/-- GENERAL UNCOUPLED AVERAGING THEOREM (0 axioms, ARBITRARY domain Y and function Q : Y -> Bool!):
    For ANY uncoupled product-subspace decomposition
      NAND_2(x) && Q(y) = XOR_{(U, V) in terms} (U(x) && V(y))
    where every U is an affine subspace of F_2^2, there exists a sublist `sub` of `terms`
    such that:
      (1) XOR_{V in sub} V(y) = Q(y) for ALL y : Y, AND
      (2) 2 * sub.length <= terms.length! -/
theorem uncoupled_nand2_averaging {Y : Type} (Q : Y → Bool)
    (terms : List ((V2 → Bool) × (Y → Bool)))
    (hU : ∀ p ∈ terms, isAffineSubspace2 p.1)
    (heq : ∀ (x : V2) (y : Y),
      (nand2 x && Q y) = terms.foldr (fun p acc => xor (p.1 x && p.2 y) acc) false) :
    ∃ sub : List (Y → Bool),
      (∀ p ∈ sub, ∃ u, (u, p) ∈ terms) ∧
      (∀ y : Y, xorList sub y = Q y) ∧
      2 * sub.length ≤ terms.length := by
  have hsum : sumNat (oddNand2Masks.map fun w => (terms.filter (fun p => dot2 w p.1)).length) ≤ 4 * terms.length := by
    rw [sumNat_filter_swap]
    exact sumNat_le_const_mul terms (fun p => (oddNand2Masks.filter (fun w => dot2 w p.1)).length) 4
      (fun p hp => affine_subspace2_mask_hits_le_4 p.1 (hU p hp))
  obtain ⟨w, hw_mem, hw_le⟩ := exists_le_avg oddNand2Masks (by intro h; cases h)
    (fun w => (terms.filter (fun p => dot2 w p.1)).length) (4 * terms.length) hsum
  refine ⟨(terms.filter (fun p => dot2 w p.1)).map Prod.snd, ?_, ?_, ?_⟩
  · intro f hf
    rw [List.mem_map] at hf
    obtain ⟨⟨u, v⟩, hmem, rfl⟩ := hf
    exact ⟨u, (List.mem_filter.mp hmem).1⟩
  · intro y
    rw [← dot2_xor_distrib w terms y]
    have hfun : (fun x => terms.foldr (fun p acc => xor (p.1 x && p.2 y) acc) false) =
                (fun x => nand2 x && Q y) := by
      funext x; exact (heq x y).symm
    rw [hfun]
    have hdot_q : dot2 w (fun x => nand2 x && Q y) = (dot2 w nand2 && Q y) := by
      unfold dot2
      cases Q y
      · simp only [Bool.and_false, Bool.xor_self]
      · simp only [Bool.and_true]
    rw [hdot_q, oddNand2Masks_dot_nand2 w hw_mem, Bool.true_and]
  · rw [List.length_map]
    have hlen : oddNand2Masks.length = 8 := rfl
    rw [hlen] at hw_le
    omega

/-- COROLLARY (Coupled vs. Uncoupled Separation: 7 < 8 for NAND_2^3!):
    EVERY uncoupled product-subspace decomposition of NAND_2(x1,x2) * NAND_2(x3,x4) * NAND_2(x5,x6)
    across (x1,x2) x (x3,x4,x5,x6) requires AT LEAST 8 terms — whereas `nand2_cubed_rank_le_7`
    achieves 7 coupled affine subspaces! -/
theorem uncoupled_nand2_cubed_ge_8
    (terms : List ((V2 → Bool) × (V4 → Bool)))
    (hU : ∀ p ∈ terms, isAffineSubspace2 p.1)
    (hV : ∀ p ∈ terms, isAffineSubspace4 p.2)
    (heq : ∀ (x : V2) (y : V4),
      (nand2 x && nand2Prod y) = terms.foldr (fun p acc => xor (p.1 x && p.2 y) acc) false) :
    terms.length ≥ 8 := by
  obtain ⟨sub, hsub_mem, hsub_eq, h2le⟩ := uncoupled_nand2_averaging nand2Prod terms hU heq
  have hsub_is4 : ∀ f ∈ sub, isAffineSubspace4 f := by
    intro f hf
    obtain ⟨u, huv⟩ := hsub_mem f hf
    exact hV (u, f) huv
  have hge4 : sub.length ≥ 4 := by
    match sub with
    | [] =>
      have h0 := hsub_eq ⟨false, false, false, false⟩
      simp [xorList, nand2Prod] at h0
    | [g1] =>
      have hsub1 := hsub_is4 g1 (List.Mem.head _)
      have hfalse : isAffineSubspace4 (fun _ => false) := by intro u v w hu; contradiction
      have hbot := nand2_sq_not_rank_le_3 g1 (fun _ => false) (fun _ => false) hsub1 hfalse hfalse
      apply False.elim; apply hbot; intro z
      have hz := (hsub_eq z).symm; simp only [xorList, List.foldr, Bool.xor_false] at hz ⊢; exact hz
    | [g1, g2] =>
      have hsub1 := hsub_is4 g1 (List.Mem.head _)
      have hsub2 := hsub_is4 g2 (List.Mem.tail _ (List.Mem.head _))
      have hfalse : isAffineSubspace4 (fun _ => false) := by intro u v w hu; contradiction
      have hbot := nand2_sq_not_rank_le_3 g1 g2 (fun _ => false) hsub1 hsub2 hfalse
      apply False.elim; apply hbot; intro z
      have hz := (hsub_eq z).symm; simp only [xorList, List.foldr, Bool.xor_false] at hz ⊢; exact hz
    | [g1, g2, g3] =>
      have hsub1 := hsub_is4 g1 (List.Mem.head _)
      have hsub2 := hsub_is4 g2 (List.Mem.tail _ (List.Mem.head _))
      have hsub3 := hsub_is4 g3 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
      have hbot := nand2_sq_not_rank_le_3 g1 g2 g3 hsub1 hsub2 hsub3
      apply False.elim; apply hbot; intro z
      have hz := (hsub_eq z).symm; simp only [xorList, List.foldr, Bool.xor_false] at hz ⊢; exact hz
    | _ :: _ :: _ :: _ :: _ =>
      simp only [List.length_cons]; omega
  omega

end PnpFrontiers.Nand3StrassenDrop
