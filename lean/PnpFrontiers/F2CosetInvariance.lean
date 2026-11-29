/-
  F2CosetInvariance.lean

  Formalizes:
  1. Char-2 Affine Invariance of the Boolean ideal I_Bool = <x_i^2 + x_i>:
     In any commutative ring of characteristic 2 (x + x = 0), the Boolean-ideal
     generator map B(x) = x^2 + x is ADDITIVE: B(a + b) = B(a) + B(b), and
     invariant under +1: B(1 + a) = B(a). By induction, B(sum x_i) = sum B(x_i).
  2. Experiment 1 Witness A (Direct-Sum Additivity Failure for Const-Free Functions):
     OR_2(x1,x2) xor OR_2(y1,y2) collapses to (!x1 && !x2) xor (!y1 && !y2),
     giving phi_bar = 2 < 2 + 2.
  3. Experiment 1 Witness B (MAJ_3(x1,x2,x3)*x4 Formal Identity over F_2[x]):
     Over any Char2CommRing (without using x_i^2 = x_i!),
     x1^2 * x4 + (x2 + x1)*(x3 + x1)*x4 = x1*x2*x4 + x1*x3*x4 + x2*x3*x4.
  4. Experiment 2 Witness (Mini Gap-MCSP N=8 Affine Sample Basis I* = {0,1,2,4}):
     Every affine 3-variable Boolean function is uniquely recovered from its 4 values
     at (000, 001, 010, 100).
-/

namespace PnpFrontiers.F2CosetInvariance

/-! ## 1. Char-2 Ring and Affine Invariance of I_Bool = <x^2 + x> -/

class Char2CommRing (R : Type) where
  zero : R
  one  : R
  add  : R → R → R
  mul  : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm  : ∀ a b : R, add a b = add b a
  zero_add  : ∀ a : R, add zero a = a
  add_self  : ∀ a : R, add a a = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm  : ∀ a b : R, mul a b = mul b a
  one_mul   : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)

section Char2Algebra

variable {R : Type} [C2 : Char2CommRing R]

local notation "𝟘" => (Char2CommRing.zero (R := R))
local notation "𝟙" => (Char2CommRing.one (R := R))
local infixl:65 " +₂ " => Char2CommRing.add
local infixl:70 " *₂ " => Char2CommRing.mul

def boolGen (x : R) : R := (x *₂ x) +₂ x

theorem add_zero₂ (a : R) : a +₂ 𝟘 = a := by
  rw [C2.add_comm, C2.zero_add]

theorem right_distrib₂ (a b c : R) : (a +₂ b) *₂ c = (a *₂ c) +₂ (b *₂ c) := by
  rw [C2.mul_comm, C2.left_distrib, C2.mul_comm c a, C2.mul_comm c b]

theorem mul_zero₂ (a : R) : a *₂ 𝟘 = 𝟘 := by
  have h1 : (a *₂ 𝟘) +₂ (a *₂ 𝟘) = a *₂ (𝟘 +₂ 𝟘) := (C2.left_distrib a 𝟘 𝟘).symm
  rw [C2.zero_add] at h1
  have h2 := congrArg (fun x => x +₂ (a *₂ 𝟘)) h1
  dsimp only at h2
  rw [C2.add_assoc, C2.add_self, add_zero₂] at h2
  exact h2

theorem zero_mul₂ (a : R) : 𝟘 *₂ a = 𝟘 := by
  rw [C2.mul_comm]; exact mul_zero₂ a

theorem boolGen_one : boolGen (𝟙 : R) = 𝟘 := by
  simp [boolGen, C2.one_mul, C2.add_self]

theorem boolGen_add (a b : R) : boolGen (a +₂ b) = boolGen a +₂ boolGen b := by
  have hsq : (a +₂ b) *₂ (a +₂ b) = (a *₂ a) +₂ (b *₂ b) := by
    rw [right_distrib₂, C2.left_distrib, C2.left_distrib]
    have hcross : (a *₂ b) +₂ (b *₂ a) = 𝟘 := by
      rw [C2.mul_comm b a, C2.add_self]
    calc ((a *₂ a) +₂ (a *₂ b)) +₂ ((b *₂ a) +₂ (b *₂ b))
      _ = (a *₂ a) +₂ ((a *₂ b) +₂ ((b *₂ a) +₂ (b *₂ b))) := C2.add_assoc _ _ _
      _ = (a *₂ a) +₂ (((a *₂ b) +₂ (b *₂ a)) +₂ (b *₂ b)) := by rw [← C2.add_assoc (a *₂ b) (b *₂ a) (b *₂ b)]
      _ = (a *₂ a) +₂ (𝟘 +₂ (b *₂ b)) := by rw [hcross]
      _ = (a *₂ a) +₂ (b *₂ b) := by rw [C2.zero_add]
  unfold boolGen
  rw [hsq]
  calc ((a *₂ a) +₂ (b *₂ b)) +₂ (a +₂ b)
    _ = (a *₂ a) +₂ ((b *₂ b) +₂ (a +₂ b)) := C2.add_assoc _ _ _
    _ = (a *₂ a) +₂ (((b *₂ b) +₂ a) +₂ b) := by rw [← C2.add_assoc (b *₂ b) a b]
    _ = (a *₂ a) +₂ ((a +₂ (b *₂ b)) +₂ b) := by rw [C2.add_comm (b *₂ b) a]
    _ = (a *₂ a) +₂ (a +₂ ((b *₂ b) +₂ b)) := by rw [C2.add_assoc a (b *₂ b) b]
    _ = ((a *₂ a) +₂ a) +₂ ((b *₂ b) +₂ b) := (C2.add_assoc _ _ _).symm

theorem boolGen_one_add (a : R) : boolGen (𝟙 +₂ a) = boolGen a := by
  rw [boolGen_add, boolGen_one, C2.zero_add]

def sumList : List R → R
  | []      => 𝟘
  | x :: xs => x +₂ sumList xs

theorem boolGen_sumList (xs : List R) :
    boolGen (sumList xs) = sumList (xs.map boolGen) := by
  induction xs with
  | nil =>
    simp [sumList, boolGen, mul_zero₂, C2.zero_add]
  | cons x rest ih =>
    simp [sumList, boolGen_add, ih]

/-- Experiment 1 Witness B (MAJ_3 * x4 Formal Identity):
    Over any Char2CommRing (NO x_i^2 = x_i reduction!),
      (x1 * x1 * x4) + ((x2 + x1) * (x3 + x1) * x4) = x1*x2*x4 + x1*x3*x4 + x2*x3*x4. -/
theorem maj3_x4_formal_rank2 (x1 x2 x3 x4 : R) :
    ((x1 *₂ x1) *₂ x4) +₂ (((x2 +₂ x1) *₂ (x3 +₂ x1)) *₂ x4) =
      (((x1 *₂ x2) *₂ x4) +₂ ((x1 *₂ x3) *₂ x4)) +₂ ((x2 *₂ x3) *₂ x4) := by
  have h_prod : (x2 +₂ x1) *₂ (x3 +₂ x1) =
      ((x1 *₂ x2) +₂ (x1 *₂ x3)) +₂ ((x2 *₂ x3) +₂ (x1 *₂ x1)) := by
    rw [right_distrib₂, C2.left_distrib, C2.left_distrib, C2.mul_comm x2 x1]
    calc ((x2 *₂ x3) +₂ (x1 *₂ x2)) +₂ ((x1 *₂ x3) +₂ (x1 *₂ x1))
      _ = (x2 *₂ x3) +₂ ((x1 *₂ x2) +₂ ((x1 *₂ x3) +₂ (x1 *₂ x1))) := C2.add_assoc _ _ _
      _ = (x2 *₂ x3) +₂ (((x1 *₂ x2) +₂ (x1 *₂ x3)) +₂ (x1 *₂ x1)) := by rw [← C2.add_assoc (x1 *₂ x2)]
      _ = ((x2 *₂ x3) +₂ ((x1 *₂ x2) +₂ (x1 *₂ x3))) +₂ (x1 *₂ x1) := (C2.add_assoc _ _ _).symm
      _ = (((x1 *₂ x2) +₂ (x1 *₂ x3)) +₂ (x2 *₂ x3)) +₂ (x1 *₂ x1) := by rw [C2.add_comm (x2 *₂ x3)]
      _ = ((x1 *₂ x2) +₂ (x1 *₂ x3)) +₂ ((x2 *₂ x3) +₂ (x1 *₂ x1)) := C2.add_assoc _ _ _
  rw [h_prod, right_distrib₂, right_distrib₂, right_distrib₂]
  have h_cancel : ∀ p q : R, p +₂ (q +₂ p) = q := by
    intro p q
    calc p +₂ (q +₂ p)
      _ = p +₂ (p +₂ q) := by rw [C2.add_comm q p]
      _ = (p +₂ p) +₂ q := (C2.add_assoc p p q).symm
      _ = 𝟘 +₂ q := by rw [C2.add_self]
      _ = q := C2.zero_add q
  rw [← C2.add_assoc (((x1 *₂ x2) *₂ x4) +₂ ((x1 *₂ x3) *₂ x4)) ((x2 *₂ x3) *₂ x4) ((x1 *₂ x1) *₂ x4)]
  exact h_cancel ((x1 *₂ x1) *₂ x4) ((((x1 *₂ x2) *₂ x4) +₂ ((x1 *₂ x3) *₂ x4)) +₂ ((x2 *₂ x3) *₂ x4))

end Char2Algebra

/-! ## 2. Experiment 1 Witness A: Direct-Sum Additivity Failure on n=4 -/

def or2 (a b : Bool) : Bool := xor (xor a b) (a && b)

/-- Constant-free direct sum OR_2(x1,x2) xor OR_2(y1,y2) collapses to a sum of TWO
    affine-subspace indicators (!x1 && !x2) xor (!y1 && !y2), giving phi_bar = 2 < 2 + 2. -/
theorem exp1_direct_sum_additivity_drop :
    ∀ x1 x2 y1 y2 : Bool,
      xor (or2 x1 x2) (or2 y1 y2) = xor (!x1 && !x2) (!y1 && !y2) := by
  decide

/-! ## 3. Experiment 2 Witness: Mini Gap-MCSP N=8 Affine Sample Basis I* = {0,1,2,4} -/

def evalAffine3 (c0 c1 c2 c3 x1 x2 x3 : Bool) : Bool :=
  xor (xor c0 (c1 && x1)) (xor (c2 && x2) (c3 && x3))

/-- On n = 3 (N = 8 bits), every affine function is uniquely recovered from its 4 values
    at the affine basis I* = {000, 001, 010, 100} (Stage-1 oracle has ANF degree 0!). -/
theorem exp2_affine_sample_basis_recovery :
    ∀ c0 c1 c2 c3 : Bool,
      let v000 := evalAffine3 c0 c1 c2 c3 false false false
      let v001 := evalAffine3 c0 c1 c2 c3 false false true
      let v010 := evalAffine3 c0 c1 c2 c3 false true  false
      let v100 := evalAffine3 c0 c1 c2 c3 true  false false
      (v000 = c0) ∧ (xor v100 v000 = c1) ∧ (xor v010 v000 = c2) ∧ (xor v001 v000 = c3) := by
  decide

end PnpFrontiers.F2CosetInvariance
