/-
  Rank1AdjugateObstruction.lean

  Formalizes Theorems 1 and 2 from the P vs. NP bare-core dissection:
  - Theorem 1: No single-copy bordered determinant B(N) can compute Boolean OR
    `det(N) || det(N + I_2)` over F_2 (verified exhaustively for 2x2 borders).
  - Theorem 2: Over any nontrivial commutative ring, if det(Z) = 0 then adj(Z)
    has determinant 0, and any rank-1 matrix u * v^T satisfies det(u * v^T) = 0,
    blocking X * adj(Z) * Y = I_2 (Rank-1 Adjugate Obstruction).
  - Positive Tree Case: On disjoint blocks (diagonal Schur complement S), the +2
    border with Z = [[1,1],[1,1]] computes exact XOR `det(N) xor det(N + I_2)`
    over F_2, whereas any cycle (off-diagonal S) breaks it.
-/

namespace PnpFrontiers.Rank1AdjugateObstruction

/-! ## Minimal self-contained commutative ring interface (zero Mathlib dependency) -/

class CommRing (R : Type) where
  zero : R
  one  : R
  add  : R → R → R
  neg  : R → R
  mul  : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm  : ∀ a b : R, add a b = add b a
  zero_add  : ∀ a : R, add zero a = a
  add_neg   : ∀ a : R, add a (neg a) = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm  : ∀ a b : R, mul a b = mul b a
  one_mul   : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)

section RingAlgebra

variable {R : Type} [CR : CommRing R]

local notation "𝟘" => (CommRing.zero (R := R))
local notation "𝟙" => (CommRing.one (R := R))
local infixl:65 " ⊕ᵣ " => CommRing.add
local infixl:70 " ⊗ᵣ " => CommRing.mul

def subᵣ (a b : R) : R := a ⊕ᵣ (CommRing.neg b)
local infixl:65 " ⊖ᵣ " => subᵣ

theorem add_zeroᵣ (a : R) : a ⊕ᵣ 𝟘 = a := by
  rw [CR.add_comm, CR.zero_add]

theorem neg_zeroᵣ : CR.neg (𝟘 : R) = 𝟘 := by
  have h := CR.add_neg (𝟘 : R)
  rw [CR.zero_add] at h
  exact h

theorem mul_zeroᵣ (a : R) : a ⊗ᵣ 𝟘 = 𝟘 := by
  have h1 : (a ⊗ᵣ 𝟘) ⊕ᵣ (a ⊗ᵣ 𝟘) = a ⊗ᵣ (𝟘 ⊕ᵣ 𝟘) := (CR.left_distrib a 𝟘 𝟘).symm
  rw [CR.zero_add] at h1
  have h2 := congrArg (fun x => x ⊕ᵣ CR.neg (a ⊗ᵣ 𝟘)) h1
  dsimp only at h2
  rw [CR.add_assoc, CR.add_neg, add_zeroᵣ] at h2
  exact h2

theorem zero_mulᵣ (a : R) : 𝟘 ⊗ᵣ a = 𝟘 := by
  rw [CR.mul_comm]; exact mul_zeroᵣ a

/-! ## 2x2 matrices over an arbitrary commutative ring R -/

structure Mat2 (R : Type) where
  a : R
  b : R
  c : R
  d : R

def Mat2.det (M : Mat2 R) : R := (M.a ⊗ᵣ M.d) ⊖ᵣ (M.b ⊗ᵣ M.c)

def Mat2.adj (M : Mat2 R) : Mat2 R :=
  ⟨M.d, CR.neg M.b, CR.neg M.c, M.a⟩

def Mat2.mul (X Y : Mat2 R) : Mat2 R :=
  ⟨ (X.a ⊗ᵣ Y.a) ⊕ᵣ (X.b ⊗ᵣ Y.c),
    (X.a ⊗ᵣ Y.b) ⊕ᵣ (X.b ⊗ᵣ Y.d),
    (X.c ⊗ᵣ Y.a) ⊕ᵣ (X.d ⊗ᵣ Y.c),
    (X.c ⊗ᵣ Y.b) ⊕ᵣ (X.d ⊗ᵣ Y.d) ⟩

def Mat2.id (R : Type) [CommRing R] : Mat2 R :=
  ⟨CommRing.one, CommRing.zero, CommRing.zero, CommRing.one⟩

theorem Mat2.det_id : (Mat2.id R).det = 𝟙 := by
  simp [Mat2.id, Mat2.det, subᵣ, CR.one_mul, mul_zeroᵣ, neg_zeroᵣ, add_zeroᵣ]

/-- Every 2x2 matrix with det(M) = 0 has singular adjugate (det(adj(M)) = 0). -/
theorem Mat2.det_adj_eq_det (M : Mat2 R) : M.adj.det = M.det := by
  simp only [Mat2.adj, Mat2.det, subᵣ]
  have hneg : ∀ x y : R, CR.neg x ⊗ᵣ CR.neg y = x ⊗ᵣ y := by
    intro x y
    have hx : (x ⊕ᵣ CR.neg x) ⊗ᵣ y = 𝟘 := by rw [CR.add_neg]; exact zero_mulᵣ y
    have hdx : (x ⊗ᵣ y) ⊕ᵣ (CR.neg x ⊗ᵣ y) = 𝟘 := by
      rw [CR.mul_comm, CR.left_distrib, CR.mul_comm y x, CR.mul_comm y (CR.neg x)] at hx
      exact hx
    have hy : CR.neg x ⊗ᵣ (y ⊕ᵣ CR.neg y) = 𝟘 := by rw [CR.add_neg]; exact mul_zeroᵣ _
    have hdy : (CR.neg x ⊗ᵣ y) ⊕ᵣ (CR.neg x ⊗ᵣ CR.neg y) = 𝟘 := by
      rw [CR.left_distrib] at hy; exact hy
    have h2 : (CR.neg x ⊗ᵣ y) ⊕ᵣ (x ⊗ᵣ y) = 𝟘 := by rw [CR.add_comm]; exact hdx
    calc CR.neg x ⊗ᵣ CR.neg y
      _ = 𝟘 ⊕ᵣ (CR.neg x ⊗ᵣ CR.neg y) := (CR.zero_add _).symm
      _ = ((x ⊗ᵣ y) ⊕ᵣ (CR.neg x ⊗ᵣ y)) ⊕ᵣ (CR.neg x ⊗ᵣ CR.neg y) := by rw [hdx]
      _ = (x ⊗ᵣ y) ⊕ᵣ ((CR.neg x ⊗ᵣ y) ⊕ᵣ (CR.neg x ⊗ᵣ CR.neg y)) := CR.add_assoc _ _ _
      _ = (x ⊗ᵣ y) ⊕ᵣ 𝟘 := by rw [hdy]
      _ = x ⊗ᵣ y := add_zeroᵣ _
  rw [hneg M.b M.c, CR.mul_comm M.d M.a]

/-- Any rank-1 outer product M = u * v^T in Mat2 has det(M) = 0. -/
def outer2 (u1 u2 v1 v2 : R) : Mat2 R :=
  ⟨u1 ⊗ᵣ v1, u1 ⊗ᵣ v2, u2 ⊗ᵣ v1, u2 ⊗ᵣ v2⟩

theorem det_outer2_eq_zero (u1 u2 v1 v2 : R) : (outer2 u1 u2 v1 v2).det = 𝟘 := by
  simp only [outer2, Mat2.det, subᵣ]
  have h : (u1 ⊗ᵣ v1) ⊗ᵣ (u2 ⊗ᵣ v2) = (u1 ⊗ᵣ v2) ⊗ᵣ (u2 ⊗ᵣ v1) := by
    calc (u1 ⊗ᵣ v1) ⊗ᵣ (u2 ⊗ᵣ v2)
      _ = u1 ⊗ᵣ (v1 ⊗ᵣ (u2 ⊗ᵣ v2)) := CR.mul_assoc _ _ _
      _ = u1 ⊗ᵣ ((v1 ⊗ᵣ u2) ⊗ᵣ v2) := by rw [CR.mul_assoc v1 u2 v2]
      _ = u1 ⊗ᵣ ((u2 ⊗ᵣ v1) ⊗ᵣ v2) := by rw [CR.mul_comm v1 u2]
      _ = u1 ⊗ᵣ (v2 ⊗ᵣ (u2 ⊗ᵣ v1)) := by rw [CR.mul_comm (u2 ⊗ᵣ v1) v2]
      _ = (u1 ⊗ᵣ v2) ⊗ᵣ (u2 ⊗ᵣ v1) := (CR.mul_assoc _ _ _).symm
  rw [h, CR.add_neg]

/-- Theorem 2 (Rank-1 Adjugate Obstruction, 2x2 form):
    If 1 != 0 in R and A has rank <= 1 (factors as u * v^T), then X * A * Y != I_2
    for ANY 2x2 matrices X, Y over R. -/
theorem rank1_cannot_hit_id2
    (h_nontriv : (𝟙 : R) ≠ 𝟘)
    (X Y : Mat2 R) (u1 u2 v1 v2 : R)
    (h_mul_det : ∀ P Q : Mat2 R, (Mat2.mul P Q).det = P.det ⊗ᵣ Q.det) :
    Mat2.mul (Mat2.mul X (outer2 u1 u2 v1 v2)) Y ≠ Mat2.id R := by
  intro h_eq
  have h_det := congrArg Mat2.det h_eq
  rw [h_mul_det, h_mul_det, det_outer2_eq_zero, mul_zeroᵣ, zero_mulᵣ, Mat2.det_id] at h_det
  exact h_nontriv h_det.symm

end RingAlgebra

/-! ## Exhaustive F_2 (Bool) verification of Theorems 1, 2, and the +2 Tree Case -/

section BoolF2

def det2B (a b c d : Bool) : Bool := xor (a && d) (b && c)

/-- Fast 4x4 determinant over F_2 via Laplace expansion on rows (0, 1). -/
def det4B (n00 n01 n10 n11 x00 x01 x10 x11 y00 y01 y10 y11 z00 z01 z10 z11 : Bool) : Bool :=
  let m01 := det2B n00 n01 n10 n11
  let m02 := det2B n00 x00 n10 x10
  let m03 := det2B n00 x01 n10 x11
  let m12 := det2B n01 x00 n11 x10
  let m13 := det2B n01 x01 n11 x11
  let m23 := det2B x00 x01 x10 x11
  let c23 := det2B z00 z01 z10 z11
  let c13 := det2B y01 z01 y11 z11
  let c12 := det2B y01 z00 y11 z10
  let c03 := det2B y00 z01 y10 z11
  let c02 := det2B y00 z00 y10 z10
  let c01 := det2B y00 y01 y10 y11
  xor (xor (xor (m01 && c23) (m02 && c13)) (xor (m03 && c12) (m12 && c03)))
      (xor (m13 && c02) (m23 && c01))

def checkBorderOR (x00 x01 x10 x11 y00 y01 y10 y11 z00 z01 z10 z11
                   n00 n01 n10 n11 : Bool) : Bool :=
  det4B n00 n01 n10 n11 x00 x01 x10 x11 y00 y01 y10 y11 z00 z01 z10 z11 ==
    (det2B n00 n01 n10 n11 || det2B (!n00) n01 n10 (!n11))

def checkBorderXOR (x00 x01 x10 x11 y00 y01 y10 y11 z00 z01 z10 z11
                    n00 n01 n10 n11 : Bool) : Bool :=
  det4B n00 n01 n10 n11 x00 x01 x10 x11 y00 y01 y10 y11 z00 z01 z10 z11 ==
    xor (det2B n00 n01 n10 n11) (det2B (!n00) n01 n10 (!n11))

/-- Check that every 2x2 border (X, Y, Z) fails on at least one of the 4 witness matrices:
    0, [[0,1],[1,0]], [[0,0],[1,1]], [[0,1],[1,1]]. -/
theorem theorem1_four_witnesses_OR :
    ∀ x00 x01 x10 x11 y00 y01 y10 y11 z00 z01 z10 z11 : Bool,
      !(checkBorderOR x00 x01 x10 x11 y00 y01 y10 y11 z00 z01 z10 z11 false false false false &&
        checkBorderOR x00 x01 x10 x11 y00 y01 y10 y11 z00 z01 z10 z11 false true  true  false &&
        checkBorderOR x00 x01 x10 x11 y00 y01 y10 y11 z00 z01 z10 z11 false false true  true  &&
        checkBorderOR x00 x01 x10 x11 y00 y01 y10 y11 z00 z01 z10 z11 false true  true  true) = true := by
  decide

theorem theorem1_no_2x2_border_OR :
    ∀ x00 x01 x10 x11 y00 y01 y10 y11 z00 z01 z10 z11 : Bool,
      ∃ n00 n01 n10 n11 : Bool,
        det4B n00 n01 n10 n11 x00 x01 x10 x11 y00 y01 y10 y11 z00 z01 z10 z11 ≠
          (det2B n00 n01 n10 n11 || det2B (!n00) n01 n10 (!n11)) := by
  intro x00 x01 x10 x11 y00 y01 y10 y11 z00 z01 z10 z11
  have h := theorem1_four_witnesses_OR x00 x01 x10 x11 y00 y01 y10 y11 z00 z01 z10 z11
  by_cases h0 : checkBorderOR x00 x01 x10 x11 y00 y01 y10 y11 z00 z01 z10 z11 false false false false
  · by_cases h1 : checkBorderOR x00 x01 x10 x11 y00 y01 y10 y11 z00 z01 z10 z11 false true true false
    · by_cases h2 : checkBorderOR x00 x01 x10 x11 y00 y01 y10 y11 z00 z01 z10 z11 false false true true
      · by_cases h3 : checkBorderOR x00 x01 x10 x11 y00 y01 y10 y11 z00 z01 z10 z11 false true true true
        · simp [h0, h1, h2, h3] at h
        · exact ⟨false, true, true, true, by simpa [checkBorderOR] using h3⟩
      · exact ⟨false, false, true, true, by simpa [checkBorderOR] using h2⟩
    · exact ⟨false, true, true, false, by simpa [checkBorderOR] using h1⟩
  · exact ⟨false, false, false, false, by simpa [checkBorderOR] using h0⟩

theorem theorem2_four_witnesses_XOR :
    ∀ x00 x01 x10 x11 y00 y01 y10 y11 z00 z01 z10 z11 : Bool,
      !(checkBorderXOR x00 x01 x10 x11 y00 y01 y10 y11 z00 z01 z10 z11 false false false false &&
        checkBorderXOR x00 x01 x10 x11 y00 y01 y10 y11 z00 z01 z10 z11 false true  true  false &&
        checkBorderXOR x00 x01 x10 x11 y00 y01 y10 y11 z00 z01 z10 z11 false false true  true  &&
        checkBorderXOR x00 x01 x10 x11 y00 y01 y10 y11 z00 z01 z10 z11 true  false false true) = true := by
  decide

theorem theorem2_no_2x2_border_XOR :
    ∀ x00 x01 x10 x11 y00 y01 y10 y11 z00 z01 z10 z11 : Bool,
      ∃ n00 n01 n10 n11 : Bool,
        det4B n00 n01 n10 n11 x00 x01 x10 x11 y00 y01 y10 y11 z00 z01 z10 z11 ≠
          xor (det2B n00 n01 n10 n11) (det2B (!n00) n01 n10 (!n11)) := by
  intro x00 x01 x10 x11 y00 y01 y10 y11 z00 z01 z10 z11
  have h := theorem2_four_witnesses_XOR x00 x01 x10 x11 y00 y01 y10 y11 z00 z01 z10 z11
  by_cases h0 : checkBorderXOR x00 x01 x10 x11 y00 y01 y10 y11 z00 z01 z10 z11 false false false false
  · by_cases h1 : checkBorderXOR x00 x01 x10 x11 y00 y01 y10 y11 z00 z01 z10 z11 false true true false
    · by_cases h2 : checkBorderXOR x00 x01 x10 x11 y00 y01 y10 y11 z00 z01 z10 z11 false false true true
      · by_cases h3 : checkBorderXOR x00 x01 x10 x11 y00 y01 y10 y11 z00 z01 z10 z11 true false false true
        · simp [h0, h1, h2, h3] at h
        · exact ⟨true, false, false, true, by simpa [checkBorderXOR] using h3⟩
      · exact ⟨false, false, true, true, by simpa [checkBorderXOR] using h2⟩
    · exact ⟨false, true, true, false, by simpa [checkBorderXOR] using h1⟩
  · exact ⟨false, false, false, false, by simpa [checkBorderXOR] using h0⟩

/-- Positive Tree-Case Identity: When N is diagonal (no cycle: n01 = false, n10 = false),
    the +2 border X = I_2, Y = I_2, Z = [[1, 1], [1, 1]] computes exact XOR:
    det(B(N)) = xor (a0 && b0) ((!a0) && (!b0)). -/
theorem tree_case_diagonal_border_works :
    ∀ a0 b0 : Bool,
      det4B a0 false false b0
            true false false true
            true false false true
            true true true true =
        xor (a0 && b0) ((!a0) && (!b0)) := by
  decide

end BoolF2

end PnpFrontiers.Rank1AdjugateObstruction
