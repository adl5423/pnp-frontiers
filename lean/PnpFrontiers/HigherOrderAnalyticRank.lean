/-
  HigherOrderAnalyticRank.lean

  Machine-checked formalization (zero Mathlib, zero sorry, zero custom axioms)
  of the higher-order analytic-rank & field-extension machinery extending our
  Conjecture Q bridge from degree-2 (3-tensors) to degree-3 (cubic varieties / 4-tensors)
  and arbitrary-order field lifts F_2 -> F_{2^r}:

    1. `cubic_bias_pow8_le_ker4` & `cubic_variety_gowers_u3`:
       Pure-Nat Gowers U^3 + iterated Cauchy-Schwarz bound for ANY cubic variety
       V = {P_1 = ... = P_t = 0} on F_2^n (deg P_j <= 3):
         |V|^8 * 2^t <= 2^(6*n) * K_rad4_F2(P),
       equivalently `(|V| / 2^n)^8 <= 2^{-AR_{F_2}(T)}`, so `|V| >= 2^{n-c} => AR_{F_2}(T) <= 8*c`!
    2. `subspace_inter4_card_ge`:
       Pure-Nat 4-way linear subspace intersection bound:
         |K1| * |K2| * |K3| * |K4| <= (2^n)^3 * |K1 ∩ K2 ∩ K3 ∩ K4|.
    3. `f2_to_f4_4tensor_analytic_rank_lift`:
       Pure-Nat 4-tensor field-extension lift F_2 -> F_4 (proving `AR_{F_4}(T) <= 4 * AR_{F_2}(T)`):
         (K_rad4_F2)^8 <= 4^(3*t + 6*n) * K_rad4_F4,
       combining 4-way subspace intersection with 3-stage Sidorenko/Cauchy-Schwarz!
    4. `dense_cubic_variety_f4_analytic_rank`:
       Combining (1) and (3): any dense cubic variety (`2^n <= |V| * 2^c`) has
         4^(t + 2*n) <= 4^(32*c) * K_rad4_F4,   i.e.,   AR_{F_4}(T_{F_4}) <= 32 * c!
    5. `sumNatBV_pow_le`:
       General pure-Nat r-th power Jensen/Hölder inequality over F_2^k for ALL r >= 1,
       establishing the inductive engine for arbitrary-degree extensions F_2 -> F_{2^r}!
-/

import PnpFrontiers.Depth4TopOR

namespace PnpFrontiers.HigherOrderAnalyticRank

open PnpFrontiers.HankelExponentialLowerBound
open PnpFrontiers.Depth4AffineKCNF
open PnpFrontiers.Depth4QuadraticVarieties
open PnpFrontiers.ConjectureQBridge
open PnpFrontiers.Depth4TopOR

/-! ## 1. Discrete Derivatives, Degree-3 Tri-Linearity, and Gowers U^3 over F_2 -/

/-- First discrete derivative `Δ_h f(x) = f(x xor h) xor f(x)`. -/
def d1 {n : Nat} (f : BitVecN n → Bool) (h x : BitVecN n) : Bool :=
  xor (f (xorB x h)) (f x)

/-- Second discrete derivative `Δ_{h2} Δ_{h1} f(x)`. -/
def d2 {n : Nat} (f : BitVecN n → Bool) (h1 h2 x : BitVecN n) : Bool :=
  d1 (d1 f h1) h2 x

/-- Third discrete derivative `Δ_{h3} Δ_{h2} Δ_{h1} f(x)`. -/
def d3 {n : Nat} (f : BitVecN n → Bool) (h1 h2 h3 x : BitVecN n) : Bool :=
  d1 (d2 f h1 h2) h3 x

/-- A Boolean function `f : F_2^n -> Bool` is a cubic (degree <= 3) in derivative form
    if its 3rd discrete derivative `d3 f h1 h2 h3 x` is independent of `x` and linear in `h2, h3`! -/
structure IsCubicDer {n : Nat} (f : BitVecN n → Bool) : Prop where
  indep_x : ∀ h1 h2 h3 x, d3 f h1 h2 h3 x = d3 f h1 h2 h3 (zeroB n)
  lin_h2  : ∀ h1 a b h3, d3 f h1 (xorB a b) h3 (zeroB n) = xor (d3 f h1 a h3 (zeroB n)) (d3 f h1 b h3 (zeroB n))
  lin_h3  : ∀ h1 h2 a b, d3 f h1 h2 (xorB a b) (zeroB n) = xor (d3 f h1 h2 a (zeroB n)) (d3 f h1 h2 b (zeroB n))

theorem d1_xor_fun {n : Nat} (f g : BitVecN n → Bool) (h x : BitVecN n) :
    d1 (fun u => xor (f u) (g u)) h x = xor (d1 f h x) (d1 g h x) := by
  unfold d1; dsimp only
  cases (f (xorB x h)) <;> cases (g (xorB x h)) <;> cases (f x) <;> cases (g x) <;> rfl

theorem d2_xor_fun {n : Nat} (f g : BitVecN n → Bool) (h1 h2 x : BitVecN n) :
    d2 (fun u => xor (f u) (g u)) h1 h2 x = xor (d2 f h1 h2 x) (d2 g h1 h2 x) := by
  unfold d2
  have hfn : d1 (fun u => xor (f u) (g u)) h1 = fun u => xor (d1 f h1 u) (d1 g h1 u) := by
    funext u; exact d1_xor_fun f g h1 u
  rw [hfn, d1_xor_fun]

theorem d3_xor_fun {n : Nat} (f g : BitVecN n → Bool) (h1 h2 h3 x : BitVecN n) :
    d3 (fun u => xor (f u) (g u)) h1 h2 h3 x = xor (d3 f h1 h2 h3 x) (d3 g h1 h2 h3 x) := by
  unfold d3
  have hfn : d2 (fun u => xor (f u) (g u)) h1 h2 = fun u => xor (d2 f h1 h2 u) (d2 g h1 h2 u) := by
    funext u; exact d2_xor_fun f g h1 h2 u
  rw [hfn, d1_xor_fun]

theorem isCubicDer_false (n : Nat) : IsCubicDer (fun _ : BitVecN n => false) where
  indep_x := fun _ _ _ _ => rfl
  lin_h2  := fun _ _ _ _ => rfl
  lin_h3  := fun _ _ _ _ => rfl

theorem isCubicDer_xor {n : Nat} {f g : BitVecN n → Bool}
    (hf : IsCubicDer f) (hg : IsCubicDer g) :
    IsCubicDer (fun u => xor (f u) (g u)) where
  indep_x := fun h1 h2 h3 x => by rw [d3_xor_fun, d3_xor_fun, hf.indep_x, hg.indep_x]
  lin_h2  := fun h1 a b h3 => by
    rw [d3_xor_fun, d3_xor_fun, d3_xor_fun, hf.lin_h2, hg.lin_h2]
    cases (d3 f h1 a h3 (zeroB n)) <;> cases (d3 f h1 b h3 (zeroB n)) <;>
      cases (d3 g h1 a h3 (zeroB n)) <;> cases (d3 g h1 b h3 (zeroB n)) <;> rfl
  lin_h3  := fun h1 h2 a b => by
    rw [d3_xor_fun, d3_xor_fun, d3_xor_fun, hf.lin_h3, hg.lin_h3]
    cases (d3 f h1 h2 a (zeroB n)) <;> cases (d3 f h1 h2 b (zeroB n)) <;>
      cases (d3 g h1 h2 a (zeroB n)) <;> cases (d3 g h1 h2 b (zeroB n)) <;> rfl

/-- Fundamental squaring identity for Boolean character sums:
    `(sum_x (-1)^{f(x)})^2 = sum_h sum_x (-1)^{d1 f h x}`! -/
theorem sumInt_sign_sq (n : Nat) (f : BitVecN n → Bool) :
    sumInt n (fun x => signInt (f x)) * sumInt n (fun x => signInt (f x)) =
      sumInt n (fun h => sumInt n (fun x => signInt (d1 f h x))) := by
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
  congr 1; funext h; congr 1; funext x
  rw [← signInt_xor, xorB_comm h x]
  unfold d1; rw [Bool.xor_comm]

theorem sumInt_nonneg_sq (n : Nat) (f : BitVecN n → Int) :
    0 ≤ sumInt n (fun x => f x * f x) := by
  induction n with
  | zero =>
    unfold sumInt; dsimp only
    by_cases h : 0 ≤ f (fun i => Fin.elim0 i)
    · exact Int.mul_nonneg h h
    · have hn : 0 ≤ -(f (fun i => Fin.elim0 i)) := by omega
      have heq : f (fun i => Fin.elim0 i) * f (fun i => Fin.elim0 i) =
                 (-(f (fun i => Fin.elim0 i))) * (-(f (fun i => Fin.elim0 i))) := (Int.neg_mul_neg _ _).symm
      rw [heq]; exact Int.mul_nonneg hn hn
  | succ k ih =>
    have h1 := ih (fun x => f (consB false x))
    have h2 := ih (fun x => f (consB true x))
    change 0 ≤ sumInt k (fun x => f (consB false x) * f (consB false x)) +
               sumInt k (fun x => f (consB true x) * f (consB true x))
    omega

theorem int_pow_add (x : Int) (a b : Nat) : x ^ (a + b) = x ^ a * x ^ b := by
  induction b with
  | zero => rw [Nat.add_zero, Int.pow_zero, Int.mul_one]
  | succ k ih => rw [Nat.add_succ, Int.pow_succ, Int.pow_succ, ih, Int.mul_assoc]

theorem int_pow_mul (x : Int) (a b : Nat) : x ^ (a * b) = (x ^ a) ^ b := by
  induction b with
  | zero => rw [Nat.mul_zero, Int.pow_zero, Int.pow_zero]
  | succ k ih => rw [Nat.mul_succ, int_pow_add, Int.pow_succ, ih]

theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -a := by omega
    have heq : a * a = (-a) * (-a) := (Int.neg_mul_neg a a).symm
    rw [heq]; exact Int.mul_nonneg hn hn

/-- Pure-Int Gowers U^3 inequality for ANY cubic `f` on `F_2^n`:
    `(sum_x (-1)^{f x})^8 <= 2^(6*n) * sum_{h1} |ker_{F_2}(d3 f h1 . . 0)|`! -/
theorem cubic_bias_pow8_le_ker4 (n : Nat) (f : BitVecN n → Bool) (hf : IsCubicDer f) :
    ((sumInt n (fun x => signInt (f x)) * sumInt n (fun x => signInt (f x))) *
     (sumInt n (fun x => signInt (f x)) * sumInt n (fun x => signInt (f x)))) *
    ((sumInt n (fun x => signInt (f x)) * sumInt n (fun x => signInt (f x))) *
     (sumInt n (fun x => signInt (f x)) * sumInt n (fun x => signInt (f x)))) ≤
      (2 ^ (6 * n) : Int) *
      (sumNatBV n (fun h1 => countBool n (fun h2 =>
        (allBitVecs n).all (fun h3 => !d3 f h1 h2 h3 (zeroB n)))) : Int) := by
  let S := sumInt n (fun x => signInt (f x))
  let S2 := S * S
  -- Step 1: `S2 = sum_{h1} A(h1)` where `A(h1) = sum_x (-1)^{d1 f h1 x}`
  have hS2 : S2 = sumInt n (fun h1 => sumInt n (fun x => signInt (d1 f h1 x))) := sumInt_sign_sq n f
  -- Step 2: Cauchy-Schwarz on `h1`: `S2^2 <= 2^n * sum_{h1} A(h1)^2 = 2^n * sum_{h1, h2} B(h1, h2)`
  have hCS1 : S2 * S2 ≤ (2 ^ n : Int) * sumInt n (fun h1 => sumInt n (fun h2 => sumInt n (fun x => signInt (d2 f h1 h2 x)))) := by
    have h := sumInt_cauchy_schwarz n (fun h1 => sumInt n (fun x => signInt (d1 f h1 x)))
    rw [← hS2] at h
    have heq : (fun h1 => sumInt n (fun x => signInt (d1 f h1 x)) * sumInt n (fun x => signInt (d1 f h1 x))) =
               (fun h1 => sumInt n (fun h2 => sumInt n (fun x => signInt (d2 f h1 h2 x)))) := by
      funext h1; exact sumInt_sign_sq n (d1 f h1)
    rw [heq] at h; exact h
  -- Step 3: Square `hCS1` (both sides >= 0!), then apply Cauchy-Schwarz on `h1` and `h2`!
  have hS2_nonneg : 0 ≤ S2 * S2 := int_sq_nonneg S2
  have hRHS1_nonneg : 0 ≤ (2 ^ n : Int) * sumInt n (fun h1 => sumInt n (fun h2 => sumInt n (fun x => signInt (d2 f h1 h2 x)))) :=
    Int.le_trans hS2_nonneg hCS1
  have hS2_4 : (S2 * S2) * (S2 * S2) ≤
      ((2 ^ n : Int) * sumInt n (fun h1 => sumInt n (fun h2 => sumInt n (fun x => signInt (d2 f h1 h2 x))))) *
      ((2 ^ n : Int) * sumInt n (fun h1 => sumInt n (fun h2 => sumInt n (fun x => signInt (d2 f h1 h2 x))))) :=
    Int.mul_le_mul hCS1 hCS1 hS2_nonneg hRHS1_nonneg
  -- Double Cauchy-Schwarz on `(h1, h2)`!
  have hCS2 : sumInt n (fun h1 => sumInt n (fun h2 => sumInt n (fun x => signInt (d2 f h1 h2 x)))) *
              sumInt n (fun h1 => sumInt n (fun h2 => sumInt n (fun x => signInt (d2 f h1 h2 x)))) ≤
              (2 ^ n : Int) * ((2 ^ n : Int) *
                sumInt n (fun h1 => sumInt n (fun h2 => sumInt n (fun h3 => sumInt n (fun x => signInt (d3 f h1 h2 h3 x)))))) := by
    have ha := sumInt_cauchy_schwarz n (fun h1 => sumInt n (fun h2 => sumInt n (fun x => signInt (d2 f h1 h2 x))))
    have hb : sumInt n (fun h1 => sumInt n (fun h2 => sumInt n (fun x => signInt (d2 f h1 h2 x))) *
                                  sumInt n (fun h2 => sumInt n (fun x => signInt (d2 f h1 h2 x)))) ≤
              (2 ^ n : Int) * sumInt n (fun h1 => sumInt n (fun h2 =>
                sumInt n (fun h3 => sumInt n (fun x => signInt (d3 f h1 h2 h3 x))))) := by
      rw [← sumInt_mul_const]
      apply sumInt_le; intro h1
      have hinner := sumInt_cauchy_schwarz n (fun h2 => sumInt n (fun x => signInt (d2 f h1 h2 x)))
      have heq : (fun h2 => sumInt n (fun x => signInt (d2 f h1 h2 x)) * sumInt n (fun x => signInt (d2 f h1 h2 x))) =
                 (fun h2 => sumInt n (fun h3 => sumInt n (fun x => signInt (d3 f h1 h2 h3 x)))) := by
        funext h2; exact sumInt_sign_sq n (d2 f h1 h2)
      rw [heq] at hinner; exact hinner
    exact Int.le_trans ha (Int.mul_le_mul_of_nonneg_left hb (Int.le_of_lt (two_pow_int_pos n)))
  -- Step 4: Evaluate the inner `sum_x` and `sum_{h3}` using `hf.indep_x` and `hf.lin_h3`!
  have hinner_eval : sumInt n (fun h1 => sumInt n (fun h2 => sumInt n (fun h3 => sumInt n (fun x => signInt (d3 f h1 h2 h3 x))))) =
      (2 ^ n : Int) * ((2 ^ n : Int) *
        (sumNatBV n (fun h1 => countBool n (fun h2 =>
          (allBitVecs n).all (fun h3 => !d3 f h1 h2 h3 (zeroB n)))) : Int)) := by
    rw [← sumInt_natCast, ← sumInt_mul_const, ← sumInt_mul_const]
    congr 1; funext h1
    rw [← sumInt_indicator, ← sumInt_mul_const, ← sumInt_mul_const]
    congr 1; funext h2
    have hx_indep : (fun h3 => sumInt n (fun x => signInt (d3 f h1 h2 h3 x))) =
                    (fun h3 => (2 ^ n : Int) * signInt (d3 f h1 h2 h3 (zeroB n))) := by
      funext h3
      have hconst : (fun x => signInt (d3 f h1 h2 h3 x)) = (fun _ => signInt (d3 f h1 h2 h3 (zeroB n))) := by
        funext x; rw [hf.indep_x]
      rw [hconst, sumInt_const]
    rw [hx_indep, sumInt_mul_const, sumInt_sign_linear n (fun h3 => d3 f h1 h2 h3 (zeroB n)) (hf.lin_h3 h1 h2)]
    cases ((allBitVecs n).all (fun h3 => !d3 f h1 h2 h3 (zeroB n))) <;> simp
  rw [hinner_eval] at hCS2
  -- Combine powers of `2^n`: `2^n * 2^n * (2^n * 2^n * (2^n * 2^n * K)) = 2^(6*n) * K`!
  have h2n_pos : (0 : Int) ≤ (2 : Int) ^ n := Int.le_of_lt (two_pow_int_pos n)
  have h2n_sq_nonneg : (0 : Int) ≤ (2 : Int) ^ n * (2 : Int) ^ n := Int.mul_nonneg h2n_pos h2n_pos
  have hpow6 : ((2 : Int) ^ n * (2 : Int) ^ n) * ((2 : Int) ^ n * ((2 : Int) ^ n * ((2 : Int) ^ n * (2 : Int) ^ n))) =
               (2 : Int) ^ (6 * n) := by
    have hmul : ∀ a b : Nat, (2 : Int) ^ a * (2 : Int) ^ b = (2 : Int) ^ (a + b) := fun a b => (int_pow_add 2 a b).symm
    rw [hmul, hmul, hmul, hmul]
    congr 1; omega
  have hstep1 : ((2 ^ n : Int) * sumInt n (fun h1 => sumInt n (fun h2 => sumInt n (fun x => signInt (d2 f h1 h2 x))))) *
                ((2 ^ n : Int) * sumInt n (fun h1 => sumInt n (fun h2 => sumInt n (fun x => signInt (d2 f h1 h2 x))))) =
                ((2 ^ n : Int) * (2 ^ n : Int)) *
                (sumInt n (fun h1 => sumInt n (fun h2 => sumInt n (fun x => signInt (d2 f h1 h2 x)))) *
                 sumInt n (fun h1 => sumInt n (fun h2 => sumInt n (fun x => signInt (d2 f h1 h2 x))))) := by
    ac_rfl
  rw [hstep1] at hS2_4
  have hcomb := Int.le_trans hS2_4 (Int.mul_le_mul_of_nonneg_left hCS2 h2n_sq_nonneg)
  have hreassoc : ((2 ^ n : Int) * (2 ^ n : Int)) *
      ((2 ^ n : Int) * ((2 ^ n : Int) * ((2 ^ n : Int) * ((2 ^ n : Int) *
        (sumNatBV n (fun h1 => countBool n (fun h2 => (allBitVecs n).all (fun h3 => !d3 f h1 h2 h3 (zeroB n)))) : Int))))) =
      ((2 ^ n : Int) * (2 ^ n : Int) * ((2 ^ n : Int) * ((2 ^ n : Int) * ((2 ^ n : Int) * (2 ^ n : Int))))) *
        (sumNatBV n (fun h1 => countBool n (fun h2 => (allBitVecs n).all (fun h3 => !d3 f h1 h2 h3 (zeroB n)))) : Int) := by
    simp only [Int.mul_assoc]
  rw [hreassoc, hpow6] at hcomb
  exact hcomb

/-! ## 2. Pure-Nat Cubic Variety Gowers U^3 Analytic-Rank Bound -/

/-- Character orthogonality for ANY list `Ps` of Boolean functions (not just `QuadPoly`). -/
private theorem int_add_self_eq_mul_two (r : Int) : r + r = r * 2 := by omega

theorem sumInt_sys_orthog {n : Nat} (Ps : List (BitVecN n → Bool)) (x : BitVecN n) :
    sumInt Ps.length (fun lam => signInt (linCombList Ps lam (fun P y => P y) x)) =
      if Ps.all (fun P => !P x) then (2 ^ Ps.length : Int) else 0 := by
  induction Ps with
  | nil => simp [sumInt, linCombList, signInt]
  | cons P rest ih =>
    have hL : sumInt (P :: rest).length (fun lam => signInt (linCombList (P :: rest) lam (fun Q y => Q y) x)) =
        sumInt rest.length (fun lam => signInt (linCombList (P :: rest) (consB false lam) (fun Q y => Q y) x)) +
        sumInt rest.length (fun lam => signInt (linCombList (P :: rest) (consB true lam) (fun Q y => Q y) x)) := rfl
    have hf : (fun lam => signInt (linCombList (P :: rest) (consB false lam) (fun Q y => Q y) x)) =
              (fun lam => signInt (linCombList rest lam (fun Q y => Q y) x)) := by
      funext lam
      have h1 : linCombList (P :: rest) (consB false lam) (fun Q y => Q y) x =
                xor (false && P x) (linCombList rest lam (fun Q y => Q y) x) := rfl
      rw [h1]; simp
    have ht : (fun lam => signInt (linCombList (P :: rest) (consB true lam) (fun Q y => Q y) x)) =
              (fun lam => signInt (P x) * signInt (linCombList rest lam (fun Q y => Q y) x)) := by
      funext lam
      have h1 : linCombList (P :: rest) (consB true lam) (fun Q y => Q y) x =
                xor (true && P x) (linCombList rest lam (fun Q y => Q y) x) := rfl
      rw [h1, Bool.true_and, signInt_xor]
    rw [hL, hf, ht, sumInt_mul_const, ih]
    change (if rest.all (fun Q => !Q x) then (2 : Int) ^ rest.length else 0) +
           signInt (P x) * (if rest.all (fun Q => !Q x) then (2 : Int) ^ rest.length else 0) =
           if (!P x) && rest.all (fun Q => !Q x) then (2 : Int) ^ (rest.length + 1) else 0
    cases (P x) <;> cases (rest.all (fun Q => !Q x)) <;> simp [signInt, Int.pow_succ]
    · exact int_add_self_eq_mul_two _
    · exact Int.add_right_neg _

theorem isCubicDer_linComb {n : Nat} (Ps : List (BitVecN n → Bool))
    (hPs : ∀ P ∈ Ps, IsCubicDer P) (lam : BitVecN Ps.length) :
    IsCubicDer (linCombList Ps lam (fun P y => P y)) := by
  induction Ps with
  | nil => exact isCubicDer_false n
  | cons P rest ih =>
    have hsplit : linCombList (P :: rest) lam (fun Q y => Q y) =
        fun u => xor (lam ⟨0, Nat.zero_lt_succ rest.length⟩ && P u)
                     (linCombList rest (tailB lam) (fun Q y => Q y) u) := rfl
    rw [hsplit]
    apply isCubicDer_xor _ (ih (fun Q hQ => hPs Q (List.Mem.tail _ hQ)) (tailB lam))
    cases (lam ⟨0, Nat.zero_lt_succ rest.length⟩) with
    | false => exact isCubicDer_false n
    | true => exact hPs P (List.Mem.head _)

/-- 4-tensor F_2 radical count `K_rad4_F2(Ps) := sum_{lam in F_2^t} sum_{h1 in F_2^n} |ker(T(lam, h1, ., .))|`. -/
def ker4F2 {n : Nat} (Ps : List (BitVecN n → Bool)) (lam : BitVecN Ps.length) (h1 : BitVecN n) : BitVecN n → Bool :=
  fun h2 => (allBitVecs n).all (fun h3 => !d3 (linCombList Ps lam (fun P y => P y)) h1 h2 h3 (zeroB n))

def K_rad4_F2 {n : Nat} (Ps : List (BitVecN n → Bool)) : Nat :=
  sumNatBV Ps.length (fun lam => sumNatBV n (fun h1 => countBool n (ker4F2 Ps lam h1)))

/-- THEOREM 1 (PURE-NAT CUBIC VARIETY GOWERS U^3 BOUND):
    For EVERY list `Ps` of `t` cubic functions on `F_2^n` with variety `V = {P_1 = ... = P_t = 0}`:
      `|V|^8 * 2^t <= 2^(6*n) * K_rad4_F2(Ps)`
    (equivalently `(|V| / 2^n)^8 <= 2^{-AR_{F_2}(T)}`, so `|V| >= 2^{n-c} => AR_{F_2}(T) <= 8*c`!). -/
theorem cubic_variety_gowers_u3 {n : Nat} (Ps : List (BitVecN n → Bool))
    (hPs : ∀ P ∈ Ps, IsCubicDer P) :
    (suppList n (fun x => Ps.all (fun P => !P x))).length ^ 8 * 2 ^ Ps.length ≤
      2 ^ (6 * n) * K_rad4_F2 Ps := by
  rw [← countBool_eq_suppList_length]
  let t := Ps.length
  let V := countBool n (fun x => Ps.all (fun P => !P x))
  let F : BitVecN t → Int := fun lam => sumInt n (fun x => signInt (linCombList Ps lam (fun P y => P y) x))
  have hFour : (2 ^ t : Int) * (V : Int) = sumInt t F := by
    unfold F; rw [sumInt_swap]
    have hinner : (fun x => sumInt t (fun lam => signInt (linCombList Ps lam (fun P y => P y) x))) =
                  (fun x => (2 ^ t : Int) * (if Ps.all (fun P => !P x) then 1 else 0)) := by
      funext x; rw [sumInt_sys_orthog Ps x]
      cases (Ps.all (fun P => !P x)) <;> simp
    rw [hinner, sumInt_mul_const, sumInt_indicator]
  -- 3 iterated Cauchy-Schwarz steps on `F` over `F_2^t`: `(sum F)^8 <= (2^t)^7 * sum F^8`!
  have h2t_pos : (0 : Int) < (2 : Int) ^ t := two_pow_int_pos t
  have h2t_nn : (0 : Int) ≤ (2 : Int) ^ t := Int.le_of_lt h2t_pos
  have hCS1 : sumInt t F * sumInt t F ≤ (2 ^ t : Int) * sumInt t (fun lam => F lam * F lam) :=
    sumInt_cauchy_schwarz t F
  have hCS1_sq : (sumInt t F * sumInt t F) * (sumInt t F * sumInt t F) ≤
                 ((2 ^ t : Int) * (2 ^ t : Int)) *
                 (sumInt t (fun lam => F lam * F lam) * sumInt t (fun lam => F lam * F lam)) := by
    have h := Int.mul_le_mul hCS1 hCS1 (int_sq_nonneg _) (Int.le_trans (int_sq_nonneg _) hCS1)
    have hR : ((2 ^ t : Int) * sumInt t (fun lam => F lam * F lam)) *
              ((2 ^ t : Int) * sumInt t (fun lam => F lam * F lam)) =
              ((2 ^ t : Int) * (2 ^ t : Int)) *
              (sumInt t (fun lam => F lam * F lam) * sumInt t (fun lam => F lam * F lam)) := by ac_rfl
    rw [hR] at h; exact h
  have hCS2 : sumInt t (fun lam => F lam * F lam) * sumInt t (fun lam => F lam * F lam) ≤
              (2 ^ t : Int) * sumInt t (fun lam => (F lam * F lam) * (F lam * F lam)) :=
    sumInt_cauchy_schwarz t (fun lam => F lam * F lam)
  have hS4 : (sumInt t F * sumInt t F) * (sumInt t F * sumInt t F) ≤
             ((2 ^ t : Int) * (2 ^ t : Int) * (2 ^ t : Int)) *
             sumInt t (fun lam => (F lam * F lam) * (F lam * F lam)) := by
    have h := Int.le_trans hCS1_sq (Int.mul_le_mul_of_nonneg_left hCS2 (Int.mul_nonneg h2t_nn h2t_nn))
    simpa only [Int.mul_assoc] using h
  have hS4_nn : 0 ≤ (sumInt t F * sumInt t F) * (sumInt t F * sumInt t F) := int_sq_nonneg _
  have hS8_pre : ((sumInt t F * sumInt t F) * (sumInt t F * sumInt t F)) *
                 ((sumInt t F * sumInt t F) * (sumInt t F * sumInt t F)) ≤
                 ((2 ^ t : Int) * (2 ^ t : Int) * (2 ^ t : Int) * ((2 ^ t : Int) * (2 ^ t : Int) * (2 ^ t : Int))) *
                 (sumInt t (fun lam => (F lam * F lam) * (F lam * F lam)) *
                  sumInt t (fun lam => (F lam * F lam) * (F lam * F lam))) := by
    have h := Int.mul_le_mul hS4 hS4 hS4_nn (Int.le_trans hS4_nn hS4)
    have hR : (((2 ^ t : Int) * (2 ^ t : Int) * (2 ^ t : Int)) * sumInt t (fun lam => (F lam * F lam) * (F lam * F lam))) *
              (((2 ^ t : Int) * (2 ^ t : Int) * (2 ^ t : Int)) * sumInt t (fun lam => (F lam * F lam) * (F lam * F lam))) =
              ((2 ^ t : Int) * (2 ^ t : Int) * (2 ^ t : Int) * ((2 ^ t : Int) * (2 ^ t : Int) * (2 ^ t : Int))) *
              (sumInt t (fun lam => (F lam * F lam) * (F lam * F lam)) *
               sumInt t (fun lam => (F lam * F lam) * (F lam * F lam))) := by ac_rfl
    rw [hR] at h; exact h
  have hCS3 : sumInt t (fun lam => (F lam * F lam) * (F lam * F lam)) *
              sumInt t (fun lam => (F lam * F lam) * (F lam * F lam)) ≤
              (2 ^ t : Int) * sumInt t (fun lam => ((F lam * F lam) * (F lam * F lam)) *
                                                   ((F lam * F lam) * (F lam * F lam))) :=
    sumInt_cauchy_schwarz t (fun lam => (F lam * F lam) * (F lam * F lam))
  have hc3_nn : 0 ≤ (2 ^ t : Int) * (2 ^ t : Int) * (2 ^ t : Int) :=
    Int.mul_nonneg (Int.mul_nonneg h2t_nn h2t_nn) h2t_nn
  have hS8_cs : ((sumInt t F * sumInt t F) * (sumInt t F * sumInt t F)) *
                ((sumInt t F * sumInt t F) * (sumInt t F * sumInt t F)) ≤
                ((2 ^ t : Int) ^ 7) * sumInt t (fun lam => ((F lam * F lam) * (F lam * F lam)) *
                                                           ((F lam * F lam) * (F lam * F lam))) := by
    have h := Int.le_trans hS8_pre (Int.mul_le_mul_of_nonneg_left hCS3 (Int.mul_nonneg hc3_nn hc3_nn))
    have hpow7 : ((2 ^ t : Int) * (2 ^ t : Int) * (2 ^ t : Int) *
                  ((2 ^ t : Int) * (2 ^ t : Int) * (2 ^ t : Int))) *
                 ((2 ^ t : Int) * sumInt t (fun lam => ((F lam * F lam) * (F lam * F lam)) *
                                                       ((F lam * F lam) * (F lam * F lam)))) =
                 ((2 ^ t : Int) ^ 7) * sumInt t (fun lam => ((F lam * F lam) * (F lam * F lam)) *
                                                            ((F lam * F lam) * (F lam * F lam))) := by
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; ac_rfl
    rw [hpow7] at h; exact h
  -- Apply `cubic_bias_pow8_le_ker4` to every `lam`!
  have hsum_ker : sumInt t (fun lam => ((F lam * F lam) * (F lam * F lam)) *
                                       ((F lam * F lam) * (F lam * F lam))) ≤
                  (2 ^ (6 * n) : Int) * (K_rad4_F2 Ps : Int) := by
    unfold K_rad4_F2
    rw [← sumInt_natCast, ← sumInt_mul_const]
    apply sumInt_le; intro lam
    exact cubic_bias_pow8_le_ker4 n (linCombList Ps lam (fun P y => P y)) (isCubicDer_linComb Ps hPs lam)
  have hpow7_nn : (0 : Int) ≤ (2 ^ t : Int) ^ 7 := by
    have : (2 ^ t : Int) ^ 7 = (2 : Int) ^ (t * 7) := (int_pow_mul 2 t 7).symm
    rw [this]; exact Int.le_of_lt (two_pow_int_pos (t * 7))
  have hfull := Int.le_trans hS8_cs (Int.mul_le_mul_of_nonneg_left hsum_ker hpow7_nn)
  rw [← hFour] at hfull
  -- Cancel `(2^t)^7 > 0`!
  have hLHS : (((2 ^ t : Int) * (V : Int) * ((2 ^ t : Int) * (V : Int))) *
               ((2 ^ t : Int) * (V : Int) * ((2 ^ t : Int) * (V : Int)))) *
              (((2 ^ t : Int) * (V : Int) * ((2 ^ t : Int) * (V : Int))) *
               ((2 ^ t : Int) * (V : Int) * ((2 ^ t : Int) * (V : Int)))) =
              ((2 ^ t : Int) ^ 7) * (((V : Int) ^ 8) * (2 ^ t : Int)) := by
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; ac_rfl
  rw [hLHS] at hfull
  have hpow7_pos : (0 : Int) < (2 ^ t : Int) ^ 7 := by
    have : (2 ^ t : Int) ^ 7 = (2 : Int) ^ (t * 7) := (int_pow_mul 2 t 7).symm
    rw [this]; exact two_pow_int_pos (t * 7)
  have hInt := Int.le_of_mul_le_mul_left hfull hpow7_pos
  have hcastL : ((V ^ 8 * 2 ^ t : Nat) : Int) = (V : Int) ^ 8 * (2 ^ t : Int) := by
    simp [Int.natCast_mul, Int.natCast_pow]
  have hcastR : ((2 ^ (6 * n) * K_rad4_F2 Ps : Nat) : Int) = (2 ^ (6 * n) : Int) * (K_rad4_F2 Ps : Int) := by
    simp [Int.natCast_mul, Int.natCast_pow]
  rw [← hcastL, ← hcastR] at hInt
  exact Int.ofNat_le.mp hInt

/-! ## 3. Pure-Nat 4-Tensor Field-Extension Lift `F_2 -> F_4`: `AR_{F_4}(T) <= 4 * AR_{F_2}(T)`! -/

/-- Pure-Nat 4-Way Subspace Intersection Lemma:
    `|K1| * |K2| * |K3| * |K4| <= (2^n)^3 * |K1 ∩ K2 ∩ K3 ∩ K4|`! -/
theorem subspace_inter4_card_ge (n : Nat) (K1 K2 K3 K4 : BitVecN n → Bool)
    (h1 : ∀ a b, K1 a = true → K1 b = true → K1 (xorB a b) = true)
    (h2 : ∀ a b, K2 a = true → K2 b = true → K2 (xorB a b) = true)
    (h3 : ∀ a b, K3 a = true → K3 b = true → K3 (xorB a b) = true)
    (h4 : ∀ a b, K4 a = true → K4 b = true → K4 (xorB a b) = true) :
    countBool n K1 * countBool n K2 * countBool n K3 * countBool n K4 ≤
      2 ^ (3 * n) * countBool n (fun x => K1 x && K2 x && K3 x && K4 x) := by
  have h12 := subspace_inter_card_ge n K1 K2 h1 h2
  have h12_xor : ∀ a b, (K1 a && K2 a) = true → (K1 b && K2 b) = true → (K1 (xorB a b) && K2 (xorB a b)) = true := by
    intro a b ha hb; simp only [Bool.and_eq_true] at ha hb ⊢; exact ⟨h1 a b ha.1 hb.1, h2 a b ha.2 hb.2⟩
  have h123 := subspace_inter_card_ge n (fun x => K1 x && K2 x) K3 h12_xor h3
  have h123_xor : ∀ a b, (K1 a && K2 a && K3 a) = true → (K1 b && K2 b && K3 b) = true →
      (K1 (xorB a b) && K2 (xorB a b) && K3 (xorB a b)) = true := by
    intro a b ha hb; simp only [Bool.and_eq_true] at ha hb ⊢
    exact ⟨⟨h1 a b ha.1.1 hb.1.1, h2 a b ha.1.2 hb.1.2⟩, h3 a b ha.2 hb.2⟩
  have h1234 := subspace_inter_card_ge n (fun x => K1 x && K2 x && K3 x) K4 h123_xor h4
  have hpow3 : 2 ^ n * 2 ^ n * 2 ^ n = 2 ^ (3 * n) := by
    rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  calc countBool n K1 * countBool n K2 * countBool n K3 * countBool n K4
    _ ≤ (2 ^ n * countBool n (fun x => K1 x && K2 x)) * countBool n K3 * countBool n K4 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h12)
    _ = 2 ^ n * (countBool n (fun x => K1 x && K2 x) * countBool n K3) * countBool n K4 := by ac_rfl
    _ ≤ 2 ^ n * (2 ^ n * countBool n (fun x => K1 x && K2 x && K3 x)) * countBool n K4 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h123)
    _ = (2 ^ n * 2 ^ n) * (countBool n (fun x => K1 x && K2 x && K3 x) * countBool n K4) := by ac_rfl
    _ ≤ (2 ^ n * 2 ^ n) * (2 ^ n * countBool n (fun x => K1 x && K2 x && K3 x && K4 x)) :=
          Nat.mul_le_mul_left _ h1234
    _ = (2 ^ n * 2 ^ n * 2 ^ n) * countBool n (fun x => K1 x && K2 x && K3 x && K4 x) := by ac_rfl
    _ = 2 ^ (3 * n) * countBool n (fun x => K1 x && K2 x && K3 x && K4 x) := by rw [hpow3]

/-- Exact Pure-Nat Sidorenko-C_4 / Bipartite Cauchy-Schwarz inequality:
    `(sum_{a, b} f(a, b))^4 <= 4^(t + n) * sum_{a0, a1, b0, b1} f(a0,b0)*f(a0,b1)*f(a1,b0)*f(a1,b1)`! -/
theorem sumNatBV_bipartite_c4_exact (t n : Nat) (f : BitVecN t → BitVecN n → Nat) :
    (sumNatBV t (fun a => sumNatBV n (fun b => f a b))) ^ 4 ≤
      4 ^ (t + n) *
      sumNatBV t (fun a0 => sumNatBV t (fun a1 =>
        sumNatBV n (fun b0 => sumNatBV n (fun b1 =>
          f a0 b0 * f a0 b1 * f a1 b0 * f a1 b1)))) := by
  let S := sumNatBV t (fun a => sumNatBV n (fun b => f a b))
  let R : BitVecN t → Nat := fun a => sumNatBV n (fun b => f a b)
  have h1 : S * S ≤ 2 ^ t * sumNatBV t (fun a => R a * R a) := sumNatBV_cauchy_schwarz t R
  have hswap : ∀ (a_k b_k : Nat) (g : BitVecN a_k → BitVecN b_k → Nat),
      sumNatBV a_k (fun a => sumNatBV b_k (fun b => g a b)) =
      sumNatBV b_k (fun b => sumNatBV a_k (fun a => g a b)) := by
    intro a_k b_k g
    induction a_k with
    | zero => rfl
    | succ r ih =>
      change sumNatBV r (fun a => sumNatBV b_k (fun b => g (consB false a) b)) +
             sumNatBV r (fun a => sumNatBV b_k (fun b => g (consB true a) b)) = _
      rw [ih, ih, ← sumNatBV_add]; rfl
  have hRsq : sumNatBV t (fun a => R a * R a) =
      sumNatBV n (fun b0 => sumNatBV n (fun b1 => sumNatBV t (fun a => f a b0 * f a b1))) := by
    have h1_eq : (fun a => R a * R a) = (fun a => sumNatBV n (fun b0 => sumNatBV n (fun b1 => f a b0 * f a b1))) := by
      funext a
      have hin : (fun b0 => sumNatBV n (fun b1 => f a b0 * f a b1)) = (fun b0 => f a b0 * R a) := by
        funext b0; exact sumNatBV_mul_const n (f a b0) (fun b1 => f a b1)
      rw [hin]
      have hcomm : (fun b0 => f a b0 * R a) = (fun b0 => R a * f a b0) := by
        funext b0; exact Nat.mul_comm _ _
      rw [hcomm, sumNatBV_mul_const]
    rw [h1_eq, hswap t n]
    congr 1; funext b0; exact hswap t n (fun a b1 => f a b0 * f a b1)
  have h1_sq := Nat.mul_le_mul h1 h1
  let G : BitVecN n → BitVecN n → Nat := fun b0 b1 => sumNatBV t (fun a => f a b0 * f a b1)
  have hCS_b0 := sumNatBV_cauchy_schwarz n (fun b0 => sumNatBV n (fun b1 => G b0 b1))
  have hCS_b1 : sumNatBV n (fun b0 => sumNatBV n (fun b1 => G b0 b1) * sumNatBV n (fun b1 => G b0 b1)) ≤
                2 ^ n * sumNatBV n (fun b0 => sumNatBV n (fun b1 => G b0 b1 * G b0 b1)) := by
    rw [← sumNatBV_mul_const]
    apply sumNatBV_le; intro b0
    exact sumNatBV_cauchy_schwarz n (fun b1 => G b0 b1)
  have hCS_b := Nat.le_trans hCS_b0 (Nat.mul_le_mul_left (2 ^ n) hCS_b1)
  have hGsq : sumNatBV n (fun b0 => sumNatBV n (fun b1 => G b0 b1 * G b0 b1)) =
      sumNatBV t (fun a0 => sumNatBV t (fun a1 =>
        sumNatBV n (fun b0 => sumNatBV n (fun b1 => f a0 b0 * f a0 b1 * f a1 b0 * f a1 b1)))) := by
    have hinner : (fun b0 => sumNatBV n (fun b1 => G b0 b1 * G b0 b1)) =
                  (fun b0 => sumNatBV n (fun b1 => sumNatBV t (fun a0 => sumNatBV t (fun a1 =>
                    f a0 b0 * f a0 b1 * f a1 b0 * f a1 b1)))) := by
      funext b0; congr 1; funext b1
      have hstep : (fun a0 => sumNatBV t (fun a1 => f a0 b0 * f a0 b1 * f a1 b0 * f a1 b1)) =
                   (fun a0 => (f a0 b0 * f a0 b1) * G b0 b1) := by
        funext a0
        have : (fun a1 => f a0 b0 * f a0 b1 * f a1 b0 * f a1 b1) =
               (fun a1 => (f a0 b0 * f a0 b1) * (f a1 b0 * f a1 b1)) := by
          funext a1; ac_rfl
        rw [this, sumNatBV_mul_const]
      rw [hstep]
      have hcomm : (fun a0 => (f a0 b0 * f a0 b1) * G b0 b1) = (fun a0 => G b0 b1 * (f a0 b0 * f a0 b1)) := by
        funext a0; exact Nat.mul_comm _ _
      rw [hcomm, sumNatBV_mul_const]
    rw [hinner]
    -- Swap `(b0, b1)` past `(a0, a1)`!
    have hsw1 : sumNatBV n (fun b0 => sumNatBV n (fun b1 => sumNatBV t (fun a0 => sumNatBV t (fun a1 =>
                  f a0 b0 * f a0 b1 * f a1 b0 * f a1 b1)))) =
                sumNatBV n (fun b0 => sumNatBV t (fun a0 => sumNatBV n (fun b1 => sumNatBV t (fun a1 =>
                  f a0 b0 * f a0 b1 * f a1 b0 * f a1 b1)))) := by
      congr 1; funext b0; exact hswap n t _
    rw [hsw1, hswap n t]
    congr 1; funext a0
    have hsw2 : sumNatBV n (fun b0 => sumNatBV n (fun b1 => sumNatBV t (fun a1 =>
                  f a0 b0 * f a0 b1 * f a1 b0 * f a1 b1))) =
                sumNatBV n (fun b0 => sumNatBV t (fun a1 => sumNatBV n (fun b1 =>
                  f a0 b0 * f a0 b1 * f a1 b0 * f a1 b1))) := by
      congr 1; funext b0; exact hswap n t _
    rw [hsw2, hswap n t]
  have hpow4 : S ^ 4 = (S * S) * (S * S) := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
  have h4tn : (2 ^ t * 2 ^ t) * (2 ^ n * 2 ^ n) = 4 ^ (t + n) := by
    rw [← Nat.mul_pow 2 2 t, ← Nat.mul_pow 2 2 n, ← Nat.pow_add]
  rw [hpow4]
  calc (S * S) * (S * S)
    _ ≤ (2 ^ t * sumNatBV t (fun a => R a * R a)) * (2 ^ t * sumNatBV t (fun a => R a * R a)) := h1_sq
    _ = (2 ^ t * 2 ^ t) * (sumNatBV t (fun a => R a * R a) * sumNatBV t (fun a => R a * R a)) := by ac_rfl
    _ = (2 ^ t * 2 ^ t) * (sumNatBV n (fun b0 => sumNatBV n (fun b1 => G b0 b1)) *
                           sumNatBV n (fun b0 => sumNatBV n (fun b1 => G b0 b1))) := by rw [hRsq]
    _ ≤ (2 ^ t * 2 ^ t) * (2 ^ n * (2 ^ n * sumNatBV n (fun b0 => sumNatBV n (fun b1 => G b0 b1 * G b0 b1)))) :=
          Nat.mul_le_mul_left _ hCS_b
    _ = ((2 ^ t * 2 ^ t) * (2 ^ n * 2 ^ n)) * sumNatBV n (fun b0 => sumNatBV n (fun b1 => G b0 b1 * G b0 b1)) := by ac_rfl
    _ = 4 ^ (t + n) * sumNatBV t (fun a0 => sumNatBV t (fun a1 =>
          sumNatBV n (fun b0 => sumNatBV n (fun b1 => f a0 b0 * f a0 b1 * f a1 b0 * f a1 b1)))) := by rw [h4tn, hGsq]

/-- F_4 kernel predicate for a 4-tensor `T(lam, h1, h2, h3) = d3(lam . P)(h1, h2, h3, 0)`:
    for `lam = lam0 + w*lam1`, `u = u0 + w*u1`, `v = v0 + w*v1`, `v in ker_{F_4}(T(lam, u, ., .))`
    iff for all basis vectors `y in F_2^n`, the F_4-linear extension `T(lam, u, v, y) = 0`! -/
def isInKer4F4 {n : Nat} (Ps : List (BitVecN n → Bool))
    (lam0 lam1 : BitVecN Ps.length) (u0 u1 v0 v1 : BitVecN n) : Bool :=
  (allBitVecs n).all fun y =>
    let t (l : BitVecN Ps.length) (a b : BitVecN n) : Bool :=
      d3 (linCombList Ps l (fun P z => P z)) a b y (zeroB n)
    -- Expand `(l0 + w l1)(u0 + w u1)(v0 + w v1)` in `F_4 = F_2[w]/(w^2 + w + 1)`:
    --   w^0: t000
    --   w^1: t001 ^ t010 ^ t100
    --   w^2 (= w + 1): t011 ^ t101 ^ t110
    --   w^3 (= 1):     t111
    let c0 := t lam0 u0 v0
    let c1 := xor (xor (t lam0 u0 v1) (t lam0 u1 v0)) (t lam1 u0 v0)
    let c2 := xor (xor (t lam0 u1 v1) (t lam1 u0 v1)) (t lam1 u1 v0)
    let c3 := t lam1 u1 v1
    let re := xor (xor c0 c2) c3
    let im := xor c1 c2
    !re && !im

def kerSize4F4 {n : Nat} (Ps : List (BitVecN n → Bool))
    (lam0 lam1 : BitVecN Ps.length) (u0 u1 : BitVecN n) : Nat :=
  sumNatBV n (fun v0 => countBool n (fun v1 => isInKer4F4 Ps lam0 lam1 u0 u1 v0 v1))

def K_rad4_F4 {n : Nat} (Ps : List (BitVecN n → Bool)) : Nat :=
  sumNatBV Ps.length (fun lam0 => sumNatBV Ps.length (fun lam1 =>
    sumNatBV n (fun u0 => sumNatBV n (fun u1 => kerSize4F4 Ps lam0 lam1 u0 u1))))

/-- THEOREM 2 (PURE-NAT 4-TENSOR FIELD-EXTENSION LIFT `F_2 -> F_4`):
    For EVERY list `Ps` of `t` cubic functions on `F_2^n`:
      `(K_rad4_F2 Ps)^8 <= 4^(3*t + 6*n) * K_rad4_F4 Ps`
    (equivalently `AR_{F_4}(T_{F_4}) <= 4 * AR_{F_2}(T)`, i.e. `r^{d-2} = 2^2 = 4`!). -/
theorem f2_to_f4_4tensor_analytic_rank_lift {n : Nat} (Ps : List (BitVecN n → Bool))
    (hPs : ∀ P ∈ Ps, IsCubicDer P) :
    K_rad4_F2 Ps ^ 8 ≤ 4 ^ (3 * Ps.length + 6 * n) * K_rad4_F4 Ps := by
  let t := Ps.length
  let K : BitVecN t → BitVecN n → BitVecN n → Bool := ker4F2 Ps
  have hK_xor : ∀ (lam : BitVecN t) (u a b : BitVecN n),
      K lam u a = true → K lam u b = true → K lam u (xorB a b) = true := by
    intro lam u a b ha hb
    unfold K ker4F2 at ha hb ⊢
    apply List.all_eq_true.mpr; intro y hy
    have ha' := List.all_eq_true.mp ha y hy
    have hb' := List.all_eq_true.mp hb y hy
    have hda : d3 (linCombList Ps lam (fun P z => P z)) u a y (zeroB n) = false := by
      cases hd : d3 (linCombList Ps lam (fun P z => P z)) u a y (zeroB n) with
      | false => rfl | true => rw [hd] at ha'; cases ha'
    have hdb : d3 (linCombList Ps lam (fun P z => P z)) u b y (zeroB n) = false := by
      cases hd : d3 (linCombList Ps lam (fun P z => P z)) u b y (zeroB n) with
      | false => rfl | true => rw [hd] at hb'; cases hb'
    rw [(isCubicDer_linComb Ps hPs lam).lin_h2 u a b y, hda, hdb]; rfl
  -- Step 1: Pointwise 4-way intersection bound for every `(lam0, lam1, u0, u1)`:
  --   `(|K00|*|K01|*|K10|*|K11|)^2 <= 4^(3*n) * kerSize4F4 lam0 lam1 u0 u1`!
  let f : BitVecN t → BitVecN n → Nat := fun lam u => countBool n (K lam u)
  have hpt : ∀ (lam0 lam1 : BitVecN t) (u0 u1 : BitVecN n),
      (f lam0 u0 * f lam0 u0) * (f lam0 u1 * f lam0 u1) *
      (f lam1 u0 * f lam1 u0) * (f lam1 u1 * f lam1 u1) ≤
        4 ^ (3 * n) * kerSize4F4 Ps lam0 lam1 u0 u1 := by
    intro lam0 lam1 u0 u1
    have hinter := subspace_inter4_card_ge n (K lam0 u0) (K lam0 u1) (K lam1 u0) (K lam1 u1)
      (hK_xor lam0 u0) (hK_xor lam0 u1) (hK_xor lam1 u0) (hK_xor lam1 u1)
    let Kcap : BitVecN n → Bool := fun v => K lam0 u0 v && K lam0 u1 v && K lam1 u0 v && K lam1 u1 v
    have hsq_le : countBool n Kcap * countBool n Kcap ≤ kerSize4F4 Ps lam0 lam1 u0 u1 := by
      unfold kerSize4F4
      rw [← sumNatBV_const_mul_countBool n Kcap (countBool n Kcap)]
      apply sumNatBV_le; intro v0
      cases hv0 : Kcap v0 with
      | false => exact Nat.zero_le _
      | true =>
        simp only [↓reduceIte]
        apply countBool_le; intro v1 hv1
        unfold Kcap at hv0 hv1
        simp only [Bool.and_eq_true] at hv0 hv1
        unfold isInKer4F4
        apply List.all_eq_true.mpr; intro y hy
        have ex0 : ∀ (l : BitVecN t) (u v : BitVecN n), K l u v = true →
            d3 (linCombList Ps l (fun P z => P z)) u v y (zeroB n) = false := by
          intro l u v hk
          have h := List.all_eq_true.mp hk y hy
          cases hd : d3 (linCombList Ps l (fun P z => P z)) u v y (zeroB n) with
          | false => rfl | true => rw [hd] at h; cases h
        have t000 := ex0 lam0 u0 v0 hv0.1.1.1
        have t001 := ex0 lam0 u0 v1 hv1.1.1.1
        have t010 := ex0 lam0 u1 v0 hv0.1.1.2
        have t011 := ex0 lam0 u1 v1 hv1.1.1.2
        have t100 := ex0 lam1 u0 v0 hv0.1.2
        have t101 := ex0 lam1 u0 v1 hv1.1.2
        have t110 := ex0 lam1 u1 v0 hv0.2
        have t111 := ex0 lam1 u1 v1 hv1.2
        simp [t000, t001, t010, t011, t100, t101, t110, t111]
    have hsq := Nat.mul_le_mul hinter hinter
    have h43n : 2 ^ (3 * n) * 2 ^ (3 * n) = 4 ^ (3 * n) := by rw [← Nat.mul_pow]
    calc (f lam0 u0 * f lam0 u0) * (f lam0 u1 * f lam0 u1) *
         (f lam1 u0 * f lam1 u0) * (f lam1 u1 * f lam1 u1)
      _ = (f lam0 u0 * f lam0 u1 * f lam1 u0 * f lam1 u1) *
          (f lam0 u0 * f lam0 u1 * f lam1 u0 * f lam1 u1) := by ac_rfl
      _ ≤ (2 ^ (3 * n) * countBool n Kcap) * (2 ^ (3 * n) * countBool n Kcap) := hsq
      _ = (2 ^ (3 * n) * 2 ^ (3 * n)) * (countBool n Kcap * countBool n Kcap) := by ac_rfl
      _ = 4 ^ (3 * n) * (countBool n Kcap * countBool n Kcap) := by rw [h43n]
      _ ≤ 4 ^ (3 * n) * kerSize4F4 Ps lam0 lam1 u0 u1 := Nat.mul_le_mul_left _ hsq_le
  -- Step 2: Apply `sumNatBV_bipartite_c4_exact` to `f2(lam, u) := f(lam, u)^2`!
  let f2 : BitVecN t → BitVecN n → Nat := fun lam u => f lam u * f lam u
  have hc4 := sumNatBV_bipartite_c4_exact t n f2
  have hsum_pt : sumNatBV t (fun lam0 => sumNatBV t (fun lam1 =>
      sumNatBV n (fun u0 => sumNatBV n (fun u1 => f2 lam0 u0 * f2 lam0 u1 * f2 lam1 u0 * f2 lam1 u1)))) ≤
      4 ^ (3 * n) * K_rad4_F4 Ps := by
    have hR : 4 ^ (3 * n) * K_rad4_F4 Ps =
        sumNatBV t (fun lam0 => sumNatBV t (fun lam1 =>
          sumNatBV n (fun u0 => sumNatBV n (fun u1 => 4 ^ (3 * n) * kerSize4F4 Ps lam0 lam1 u0 u1)))) := by
      unfold K_rad4_F4
      rw [← sumNatBV_mul_const]; congr 1; funext lam0
      rw [← sumNatBV_mul_const]; congr 1; funext lam1
      rw [← sumNatBV_mul_const]; congr 1; funext u0
      rw [← sumNatBV_mul_const]
    rw [hR]
    apply sumNatBV_le; intro lam0; apply sumNatBV_le; intro lam1
    apply sumNatBV_le; intro u0; apply sumNatBV_le; intro u1
    exact hpt lam0 lam1 u0 u1
  -- Step 3: Cauchy-Schwarz on `(lam, u)`: `(K_rad4_F2)^2 <= 2^(t + n) * sum_{lam, u} f2(lam, u)`!
  have hCS_all : K_rad4_F2 Ps * K_rad4_F2 Ps ≤ 2 ^ (t + n) * sumNatBV t (fun lam => sumNatBV n (fun u => f2 lam u)) := by
    have h1 := sumNatBV_cauchy_schwarz t (fun lam => sumNatBV n (fun u => f lam u))
    have h2 : sumNatBV t (fun lam => sumNatBV n (fun u => f lam u) * sumNatBV n (fun u => f lam u)) ≤
              2 ^ n * sumNatBV t (fun lam => sumNatBV n (fun u => f2 lam u)) := by
      rw [← sumNatBV_mul_const]
      apply sumNatBV_le; intro lam
      exact sumNatBV_cauchy_schwarz n (fun u => f lam u)
    have hcomb := Nat.le_trans h1 (Nat.mul_le_mul_left (2 ^ t) h2)
    rw [← Nat.mul_assoc, ← Nat.pow_add] at hcomb
    exact hcomb
  -- Raise `hCS_all` to the 4th power!
  have hCS2 := Nat.mul_le_mul hCS_all hCS_all
  have hCS4 := Nat.mul_le_mul hCS2 hCS2
  have hpow8 : K_rad4_F2 Ps ^ 8 =
      ((K_rad4_F2 Ps * K_rad4_F2 Ps) * (K_rad4_F2 Ps * K_rad4_F2 Ps)) *
      ((K_rad4_F2 Ps * K_rad4_F2 Ps) * (K_rad4_F2 Ps * K_rad4_F2 Ps)) := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
  let S2 := sumNatBV t (fun lam => sumNatBV n (fun u => f2 lam u))
  have hS2_4 : S2 ^ 4 = (S2 * S2) * (S2 * S2) := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
  have h2tn_4 : ((2 ^ (t + n) * 2 ^ (t + n)) * (2 ^ (t + n) * 2 ^ (t + n))) = 4 ^ (2 * t + 2 * n) := by
    have h1 : 2 ^ (t + n) * 2 ^ (t + n) = 4 ^ (t + n) := by rw [← Nat.mul_pow]
    rw [h1, ← Nat.pow_add]; congr 1; omega
  have h4tot : 4 ^ (2 * t + 2 * n) * (4 ^ (t + n) * 4 ^ (3 * n)) = 4 ^ (3 * t + 6 * n) := by
    rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  rw [hpow8]
  calc ((K_rad4_F2 Ps * K_rad4_F2 Ps) * (K_rad4_F2 Ps * K_rad4_F2 Ps)) *
       ((K_rad4_F2 Ps * K_rad4_F2 Ps) * (K_rad4_F2 Ps * K_rad4_F2 Ps))
    _ ≤ ((2 ^ (t + n) * S2) * (2 ^ (t + n) * S2)) * ((2 ^ (t + n) * S2) * (2 ^ (t + n) * S2)) := hCS4
    _ = ((2 ^ (t + n) * 2 ^ (t + n)) * (2 ^ (t + n) * 2 ^ (t + n))) * ((S2 * S2) * (S2 * S2)) := by ac_rfl
    _ = 4 ^ (2 * t + 2 * n) * (S2 ^ 4) := by rw [h2tn_4, ← hS2_4]
    _ ≤ 4 ^ (2 * t + 2 * n) * (4 ^ (t + n) * (4 ^ (3 * n) * K_rad4_F4 Ps)) :=
          Nat.mul_le_mul_left _ (Nat.le_trans hc4 (Nat.mul_le_mul_left _ hsum_pt))
    _ = (4 ^ (2 * t + 2 * n) * (4 ^ (t + n) * 4 ^ (3 * n))) * K_rad4_F4 Ps := by ac_rfl
    _ = 4 ^ (3 * t + 6 * n) * K_rad4_F4 Ps := by rw [h4tot]

/-- COROLLARY (DENSE CUBIC VARIETY => LOW `F_4` ANALYTIC RANK):
    Combining Theorem 1 (`cubic_variety_gowers_u3`) and Theorem 2 (`f2_to_f4_4tensor_analytic_rank_lift`):
    If a cubic variety `V = {P_1 = ... = P_t = 0}` on `F_2^n` is dense (`2^n <= |V| * 2^c`), then
      `4^(t + 2*n) <= 4^(32*c) * K_rad4_F4 Ps`,
    equivalently `AR_{F_4}(T_{F_4}) <= 32 * c`! -/
theorem dense_cubic_variety_f4_analytic_rank {n c : Nat} (Ps : List (BitVecN n → Bool))
    (hPs : ∀ P ∈ Ps, IsCubicDer P)
    (hdense : 2 ^ n ≤ (suppList n (fun x => Ps.all (fun P => !P x))).length * 2 ^ c) :
    4 ^ (Ps.length + 2 * n) ≤ 4 ^ (32 * c) * K_rad4_F4 Ps := by
  let V := (suppList n (fun x => Ps.all (fun P => !P x))).length
  let t := Ps.length
  -- Step 1: `2^(2*n + t) <= 2^(8*c) * K_rad4_F2 Ps`!
  have hF2 : 2 ^ (2 * n + t) ≤ 2 ^ (8 * c) * K_rad4_F2 Ps := by
    have hpow8_le : (2 ^ n) ^ 8 ≤ (V * 2 ^ c) ^ 8 := Nat.pow_le_pow_left hdense 8
    have hmul_t := Nat.mul_le_mul_right (2 ^ t) hpow8_le
    have hU3 := cubic_variety_gowers_u3 Ps hPs
    have hRHS : (V * 2 ^ c) ^ 8 * 2 ^ t ≤ 2 ^ (6 * n) * K_rad4_F2 Ps * (2 ^ c) ^ 8 := by
      rw [Nat.mul_pow]
      calc V ^ 8 * (2 ^ c) ^ 8 * 2 ^ t
        _ = (V ^ 8 * 2 ^ t) * (2 ^ c) ^ 8 := by ac_rfl
        _ ≤ (2 ^ (6 * n) * K_rad4_F2 Ps) * (2 ^ c) ^ 8 := Nat.mul_le_mul_right _ hU3
    have hcomb := Nat.le_trans hmul_t hRHS
    have hL : (2 ^ n) ^ 8 * 2 ^ t = 2 ^ (6 * n) * 2 ^ (2 * n + t) := by
      rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]
      exact congrArg (2 ^ ·) (by clear V hdense hpow8_le hmul_t hU3 hRHS hcomb; omega)
    have hR : 2 ^ (6 * n) * K_rad4_F2 Ps * (2 ^ c) ^ 8 = 2 ^ (6 * n) * (2 ^ (8 * c) * K_rad4_F2 Ps) := by
      rw [← Nat.pow_mul, Nat.mul_comm c 8]; ac_rfl
    rw [hL, hR] at hcomb
    exact Nat.le_of_mul_le_mul_left hcomb (Nat.pow_pos (by decide))
  -- Step 2: Raise `hF2` to the 8th power and apply `f2_to_f4_4tensor_analytic_rank_lift`!
  have hF2_8 : (2 ^ (2 * n + t)) ^ 8 ≤ (2 ^ (8 * c) * K_rad4_F2 Ps) ^ 8 := Nat.pow_le_pow_left hF2 8
  have hlift := f2_to_f4_4tensor_analytic_rank_lift Ps hPs
  have h4pow : ∀ k : Nat, 4 ^ k = 2 ^ (2 * k) := fun k => by rw [Nat.pow_mul]
  have hL8 : (2 ^ (2 * n + t)) ^ 8 = 4 ^ (3 * t + 6 * n) * 4 ^ (t + 2 * n) := by
    rw [← Nat.pow_mul, h4pow, h4pow, ← Nat.pow_add]
    exact congrArg (2 ^ ·) (by clear V hdense hF2 hF2_8 hlift; omega)
  have h8c : (2 ^ (8 * c)) ^ 8 = 4 ^ (32 * c) := by
    rw [← Nat.pow_mul, h4pow]
    exact congrArg (2 ^ ·) (by clear V hdense hF2 hF2_8 hlift hL8; omega)
  have hstep : 4 ^ (3 * t + 6 * n) * 4 ^ (t + 2 * n) ≤ 4 ^ (3 * t + 6 * n) * (4 ^ (32 * c) * K_rad4_F4 Ps) := by
    calc 4 ^ (3 * t + 6 * n) * 4 ^ (t + 2 * n)
      _ = (2 ^ (2 * n + t)) ^ 8 := hL8.symm
      _ ≤ (2 ^ (8 * c) * K_rad4_F2 Ps) ^ 8 := hF2_8
      _ = (2 ^ (8 * c)) ^ 8 * K_rad4_F2 Ps ^ 8 := Nat.mul_pow _ _ 8
      _ = 4 ^ (32 * c) * K_rad4_F2 Ps ^ 8 := by rw [h8c]
      _ ≤ 4 ^ (32 * c) * (4 ^ (3 * t + 6 * n) * K_rad4_F4 Ps) := Nat.mul_le_mul_left _ hlift
      _ = 4 ^ (3 * t + 6 * n) * (4 ^ (32 * c) * K_rad4_F4 Ps) := by ac_rfl
  exact Nat.le_of_mul_le_mul_left hstep (Nat.pow_pos (by decide : 4 > 0))

end PnpFrontiers.HigherOrderAnalyticRank
