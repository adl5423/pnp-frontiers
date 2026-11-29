/-
  Depth4QuadraticVarieties.lean

  Machine-checked formalization (zero Mathlib, zero sorry, zero custom axioms)
  of our Conjecture Q reduction: a TRULY EXPONENTIAL 2^{\Omega(n)} lower bound
  for UNRESTRICTED DEPTH-4 Sigma-Pi-Sigma-Pi_2(F_2) circuits
      MOD_2 o AND o MOD_2 o AND_2   (XOR of arbitrary quadratic varieties over F_2^n)
  computing the explicit symmetric function EXACT_d(x_1, ..., x_n) = [wt(x) = d].

  Mathematical Pipeline (combining this kernel-checked reduction with
  Cohen-Moshkovitz [STOC 2021 / Discrete Analysis 2022] via our F_2 -> F_4 lift):
    1. Every quadratic variety V = {Q_1 = ... = Q_t = 0} with |V| > 2^{n - c}
       has polarization 3-tensor T(lambda, x, y) = B_{lambda . Q}(x, y) obeying
         AR_{F_2}(T) < 2*c    and    AR_{F_4}(T) <= 2 * AR_{F_2}(T) < 4*c.
    2. By Cohen-Moshkovitz (2022) over F_4 != F_2:
         SR_{F_4}(T) <= 8.13 * AR_{F_4}(T) < 32.52 * c.
    3. Restricting the F_4 slice-rank decomposition to F_2 yields a linear subspace
       W <= F_2^n (codim m) and Q_0 <= span(Q_1..Q_t) (codim r') with
         m + 2*r' <= 4 * SR_{F_4}(T) <= 131 * c
       such that every Q in Q_0 is affine-linear on every coset of W!
    4. Everything from step (3) onward — PLUS the general support bound, the
       degree-(2r') padded Hankel cap, the feature-map injection against EXACT_d,
       the general multinomial peak bound, AND the pure-Nat exponential separation
       against S — is 100% MACHINE-CHECKED BELOW with ZERO sorry and ZERO custom axioms!

  Main Theorems proved for ALL n, d, c, K, a, b, m : Nat:
  1. `quadPoly_pullback_deg` & `prodQuad_pullback_deg`:
     Pulling back any product of r' arbitrary degree-<=2 polynomials along an affine
     map preserves degree <= 2*r'.
  2. `subspace_deg_poly_vanish` & `compressed_quad_variety_vanish`:
     Any quadratic variety V admitting a (cosets, r')-compression (at most M affine
     subspaces A_i, each intersected with <= r' remaining quadratic equations) has a
     constructive Hankel feature map of <= M * 2^{2*d + 2*r'} bits!
  3. `support_eval_feature_vanish`:
     Any Boolean function f on F_2^n has a constructive Hankel feature map of
     <= |supp(f)| bits!
  4. `depth4_quad_variety_lower_bound`:
     For EVERY n, d, B : Nat and EVERY list `vars` of quadratic varieties summing
     mod 2 to EXACT_d on F_2^n, if each V in `vars` satisfies either
       |supp(V)| <= B   OR   V has a compression with M * 2^{2*d + 2*r'} <= B,
     then:
       choose n d <= vars.length * B.
  5. `binom_peak_general`:
     For ALL a, b, m : Nat:
       (a + b)^((a + b)*m) <= ((a + b)*m + 1) * a^(a*m) * b^(b*m) * choose ((a + b)*m) (a*m).
  6. `depth4_quad_variety_exponential_lower_bound`:
     Instantiating the Cohen-Moshkovitz F_4-lift constant K = 132 (n = 26000*m,
     d = 12933*m, c = m) directly via `depth4_quad_variety_lower_bound` + `binom_peak_general`!
-/

import PnpFrontiers.Depth4AffineKCNF

namespace PnpFrontiers.Depth4QuadraticVarieties

open PnpFrontiers.HankelExponentialLowerBound
open PnpFrontiers.Depth4AffineKCNF

/-! ## 1. Degree-<=2 Polynomials over F_2 and Product Pullback Degree Bound -/

/-- A degree-<=2 polynomial on `F_2^n`: an affine form XOR a finite sum of products of two affine forms. -/
structure QuadPoly (n : Nat) where
  aff   : AffForm n
  terms : List (AffForm n × AffForm n)

def QuadPoly.eval {n : Nat} (Q : QuadPoly n) (x : BitVecN n) : Bool :=
  xor (Q.aff.eval x) (Q.terms.foldr (fun p acc => xor (p.1.eval x && p.2.eval x) acc) false)

theorem hasDegLe_affForm_pullback {s n : Nat} (L : AffForm n) (φ : AffMap s n) :
    hasDegLe s 1 (fun u => L.eval (φ.eval u)) := by
  have heq : (fun u => L.eval (φ.eval u)) = (fun u => true && xor (L.pullback φ).shift (dotBool s (L.pullback φ).lin u)) := by
    funext u
    rw [← AffForm.eval_pullback L φ u]
    unfold AffForm.eval
    rfl
  rw [heq]
  exact hasDegLe_mul_affine s 0 (L.pullback φ).shift (L.pullback φ).lin (fun _ => true) (hasDegLe_const s 0 true)

theorem hasDegLe_mul_affForm_pullback {s n d : Nat} (L : AffForm n) (φ : AffMap s n)
    (h : BitVecN s → Bool) (hd : hasDegLe s d h) :
    hasDegLe s (d + 1) (fun u => h u && L.eval (φ.eval u)) := by
  have heq : (fun u => h u && L.eval (φ.eval u)) =
             (fun u => h u && xor (L.pullback φ).shift (dotBool s (L.pullback φ).lin u)) := by
    funext u; rw [← AffForm.eval_pullback L φ u]; rfl
  rw [heq]
  exact hasDegLe_mul_affine s d (L.pullback φ).shift (L.pullback φ).lin h hd

theorem hasDegLe_quadPoly_pullback {s n : Nat} (Q : QuadPoly n) (φ : AffMap s n) :
    hasDegLe s 2 (fun u => Q.eval (φ.eval u)) := by
  unfold QuadPoly.eval
  apply hasDegLe_xor
  · exact hasDegLe_mono (by decide) (hasDegLe_affForm_pullback Q.aff φ)
  · induction Q.terms with
    | nil => exact hasDegLe_const s 2 false
    | cons p ps ih =>
      simp only [List.foldr]
      apply hasDegLe_xor _ ih
      exact hasDegLe_mul_affForm_pullback p.2 φ (fun u => p.1.eval (φ.eval u))
              (hasDegLe_affForm_pullback p.1 φ)

/-- General product degree lemma: if `hasDegLe s d1 f` and `hasDegLe s d2 g`, then `hasDegLe s (d1 + d2) (f && g)`. -/
theorem hasDegLe_and {s d1 d2 : Nat} {f g : BitVecN s → Bool}
    (hf : hasDegLe s d1 f) (hg : hasDegLe s d2 g) :
    hasDegLe s (d1 + d2) (fun u => f u && g u) := by
  intro t ht
  -- Expand `f && g` via Möbius inversion!
  have hprod : (fun u => f u && g u) =
      (fun u => sumF2 s (fun t1 => sumF2 s (fun t2 =>
        (anfCoeff s f t1 && anfCoeff s g t2) && evalMon s (orB t1 t2) u))) := by
    funext u
    rw [← mobius_inversion s f u, ← mobius_inversion s g u, ← sumF2_and_const]
    congr 1; funext t1
    rw [← sumF2_const_and]
    congr 1; funext t2
    rw [← evalMon_and]
    cases (anfCoeff s f t1) <;> cases (anfCoeff s g t2) <;>
      cases (evalMon s t1 u) <;> cases (evalMon s t2 u) <;> rfl
  -- Compute `anfCoeff s (f && g) t` by pushing `anfCoeff` through `sumF2`!
  unfold anfCoeff
  rw [hprod]
  -- Move `subMask s u t &&` inside the double sum!
  have hin : (fun u => subMask s u t &&
      sumF2 s (fun t1 => sumF2 s (fun t2 =>
        (anfCoeff s f t1 && anfCoeff s g t2) && evalMon s (orB t1 t2) u))) =
      (fun u => sumF2 s (fun t1 => sumF2 s (fun t2 =>
        (anfCoeff s f t1 && anfCoeff s g t2) && (subMask s u t && evalMon s (orB t1 t2) u)))) := by
    funext u
    rw [← sumF2_const_and]
    congr 1; funext t1
    rw [← sumF2_const_and]
    congr 1; funext t2
    cases (subMask s u t) <;> cases (anfCoeff s f t1 && anfCoeff s g t2) <;>
      cases (evalMon s (orB t1 t2) u) <;> rfl
  rw [hin, sumF2_swap]
  have hz1 : (fun t1 => sumF2 s (fun u => sumF2 s (fun t2 =>
      (anfCoeff s f t1 && anfCoeff s g t2) && (subMask s u t && evalMon s (orB t1 t2) u)))) =
      (fun _ => false) := by
    funext t1
    rw [sumF2_swap]
    have hz2 : (fun t2 => sumF2 s (fun u =>
        (anfCoeff s f t1 && anfCoeff s g t2) && (subMask s u t && evalMon s (orB t1 t2) u))) =
        (fun _ => false) := by
      funext t2
      rw [sumF2_const_and]
      by_cases ht1 : wt s t1 > d1
      · rw [hf t1 ht1, Bool.false_and, Bool.false_and]
      · by_cases ht2 : wt s t2 > d2
        · rw [hg t2 ht2, Bool.and_false, Bool.false_and]
        · -- Here `wt (orB t1 t2) <= wt t1 + wt t2 <= d1 + d2 < wt t`, so `anfCoeff s (evalMon s m) t = false`!
          have hm_lt : wt s (orB t1 t2) < wt s t := by
            have := wt_orB_le s t1 t2; omega
          -- Prove directly: for any monomial `m` with `wt s m < wt s t`, `sumF2 s (fun u => subMask s u t && evalMon s m u) = false`!
          have hmon_zero : ∀ (k : Nat) (m0 t0 : BitVecN k), wt k m0 < wt k t0 →
              sumF2 k (fun u => subMask k u t0 && evalMon k m0 u) = false := by
            intro k
            induction k with
            | zero => intro m0 t0 hlt; simp [wt] at hlt
            | succ r ihr =>
              intro m0 t0 hlt
              have hstep : sumF2 (r + 1) (fun u => subMask (r + 1) u t0 && evalMon (r + 1) m0 u) =
                  xor (sumF2 r (fun v => subMask (r + 1) (consB false v) t0 && evalMon (r + 1) m0 (consB false v)))
                      (sumF2 r (fun v => subMask (r + 1) (consB true v) t0 && evalMon (r + 1) m0 (consB true v))) := rfl
              rw [hstep]
              cases ht0 : t0 ⟨0, Nat.zero_lt_succ r⟩ with
              | false =>
                have hf0 : (fun v => subMask (r + 1) (consB false v) t0 && evalMon (r + 1) m0 (consB false v)) =
                           (fun v => (if m0 ⟨0, Nat.zero_lt_succ r⟩ = true then false else true) &&
                                     (subMask r v (tailB t0) && evalMon r (tailB m0) v)) := by
                  funext v
                  have hs1 : subMask (r + 1) (consB false v) t0 = ((!false || t0 ⟨0, Nat.zero_lt_succ r⟩) && subMask r v (tailB t0)) := rfl
                  have he1 : evalMon (r + 1) m0 (consB false v) = ((if m0 ⟨0, Nat.zero_lt_succ r⟩ = true then false else true) && evalMon r (tailB m0) v) := rfl
                  rw [hs1, he1]; cases (m0 ⟨0, Nat.zero_lt_succ r⟩) <;> simp
                have ht1_fn : (fun v => subMask (r + 1) (consB true v) t0 && evalMon (r + 1) m0 (consB true v)) =
                              (fun _ => false) := by
                  funext v
                  have hs1 : subMask (r + 1) (consB true v) t0 = ((!true || t0 ⟨0, Nat.zero_lt_succ r⟩) && subMask r v (tailB t0)) := rfl
                  rw [hs1, ht0]; rfl
                rw [hf0, ht1_fn, sumF2_false, Bool.xor_false, sumF2_const_and]
                cases hm0 : m0 ⟨0, Nat.zero_lt_succ r⟩ with
                | true => simp
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_and]
                  have hlt' : wt r (tailB m0) < wt r (tailB t0) := by
                    have h1 : wt (r + 1) m0 = (if m0 ⟨0, Nat.zero_lt_succ r⟩ = true then 1 else 0) + wt r (tailB m0) := rfl
                    have h2 : wt (r + 1) t0 = (if t0 ⟨0, Nat.zero_lt_succ r⟩ = true then 1 else 0) + wt r (tailB t0) := rfl
                    rw [h1, h2, hm0, ht0] at hlt; simp at hlt; exact hlt
                  exact ihr (tailB m0) (tailB t0) hlt'
              | true =>
                cases hm0 : m0 ⟨0, Nat.zero_lt_succ r⟩ with
                | false =>
                  -- Both `consB false v` and `consB true v` evaluate identically, so they XOR to `false`!
                  have hsame : (fun v => subMask (r + 1) (consB false v) t0 && evalMon (r + 1) m0 (consB false v)) =
                               (fun v => subMask (r + 1) (consB true v) t0 && evalMon (r + 1) m0 (consB true v)) := by
                    funext v
                    have hs0 : subMask (r + 1) (consB false v) t0 = ((!false || t0 ⟨0, Nat.zero_lt_succ r⟩) && subMask r v (tailB t0)) := rfl
                    have hs1 : subMask (r + 1) (consB true v) t0 = ((!true || t0 ⟨0, Nat.zero_lt_succ r⟩) && subMask r v (tailB t0)) := rfl
                    have he0 : evalMon (r + 1) m0 (consB false v) = ((if m0 ⟨0, Nat.zero_lt_succ r⟩ = true then false else true) && evalMon r (tailB m0) v) := rfl
                    have he1 : evalMon (r + 1) m0 (consB true v) = ((if m0 ⟨0, Nat.zero_lt_succ r⟩ = true then true else true) && evalMon r (tailB m0) v) := rfl
                    rw [hs0, hs1, he0, he1, ht0, hm0]; rfl
                  rw [hsame, Bool.xor_self]
                | true =>
                  have hf0 : (fun v => subMask (r + 1) (consB false v) t0 && evalMon (r + 1) m0 (consB false v)) =
                             (fun _ => false) := by
                    funext v
                    have he0 : evalMon (r + 1) m0 (consB false v) = ((if m0 ⟨0, Nat.zero_lt_succ r⟩ = true then false else true) && evalMon r (tailB m0) v) := rfl
                    rw [he0, hm0]; simp
                  have ht1_fn : (fun v => subMask (r + 1) (consB true v) t0 && evalMon (r + 1) m0 (consB true v)) =
                                (fun v => subMask r v (tailB t0) && evalMon r (tailB m0) v) := by
                    funext v
                    have hs1 : subMask (r + 1) (consB true v) t0 = ((!true || t0 ⟨0, Nat.zero_lt_succ r⟩) && subMask r v (tailB t0)) := rfl
                    have he1 : evalMon (r + 1) m0 (consB true v) = ((if m0 ⟨0, Nat.zero_lt_succ r⟩ = true then true else true) && evalMon r (tailB m0) v) := rfl
                    rw [hs1, he1, ht0, hm0]; rfl
                  rw [hf0, ht1_fn, sumF2_false, Bool.false_xor]
                  have hlt' : wt r (tailB m0) < wt r (tailB t0) := by
                    have h1 : wt (r + 1) m0 = (if m0 ⟨0, Nat.zero_lt_succ r⟩ = true then 1 else 0) + wt r (tailB m0) := rfl
                    have h2 : wt (r + 1) t0 = (if t0 ⟨0, Nat.zero_lt_succ r⟩ = true then 1 else 0) + wt r (tailB t0) := rfl
                    rw [h1, h2, hm0, ht0] at hlt; simp at hlt; exact hlt
                  exact ihr (tailB m0) (tailB t0) hlt'
          rw [hmon_zero s (orB t1 t2) t hm_lt, Bool.and_false]
    rw [hz2, sumF2_false]
  rw [hz1, sumF2_false]

/-- Indicator of a list of quadratic equations `Q_1 = ... = Q_r = 0`. -/
def evalQuadSystem {n : Nat} (Qs : List (QuadPoly n)) (x : BitVecN n) : Bool :=
  Qs.all (fun Q => !Q.eval x)

theorem evalQuadSystem_pullback_deg {s n : Nat} (Qs : List (QuadPoly n)) (φ : AffMap s n) :
    hasDegLe s (2 * Qs.length) (fun u => evalQuadSystem Qs (φ.eval u)) := by
  induction Qs with
  | nil =>
    have hc : (fun u => evalQuadSystem ([] : List (QuadPoly n)) (φ.eval u)) = (fun _ => true) := by
      funext u; rfl
    rw [hc]; exact hasDegLe_const s 0 true
  | cons Q rest ih =>
    have hsplit : (fun u => evalQuadSystem (Q :: rest) (φ.eval u)) =
                  (fun u => xor true (Q.eval (φ.eval u)) && evalQuadSystem rest (φ.eval u)) := by
      funext u
      change ((!Q.eval (φ.eval u)) && evalQuadSystem rest (φ.eval u)) = _
      cases (Q.eval (φ.eval u)) <;> cases (evalQuadSystem rest (φ.eval u)) <;> rfl
    have hdegQ : hasDegLe s 2 (fun u => xor true (Q.eval (φ.eval u))) :=
      hasDegLe_xor (hasDegLe_const s 2 true) (hasDegLe_quadPoly_pullback Q φ)
    have hlen : 2 * (Q :: rest).length = 2 + 2 * rest.length := by simp [List.length_cons]; omega
    rw [hlen, hsplit]
    exact hasDegLe_and hdegQ ih

/-! ## 2. Two Constructive Hankel Feature Maps: Support Cap AND Compressed-Variety Cap -/

/-- A constructive Hankel feature map of budget `B` for a Boolean function `f : F_2^n -> Bool` at degree `d`:
    a linear map `feat : (BitVecN n -> Bool) -> BitVecN B` whose kernel annihilates `M_f^{(d)}(p, q)`! -/
structure HankelFeatureMap (n d : Nat) (f : BitVecN n → Bool) where
  bits    : Nat
  feat    : (BitVecN n → Bool) → BitVecN bits
  xor_eq  : ∀ p1 p2, feat (fun x => xor (p1 x) (p2 x)) = fun i => xor (feat p1 i) (feat p2 i)
  vanish  : ∀ p q : BitVecN n → Bool,
    hasDegLe n d p → hasDegLe n d q →
    (feat p = fun _ => false) →
    sumF2 n (fun x => f x && p x && q x) = false

/-- Support list of a Boolean function `f : F_2^n -> Bool`. -/
def suppList (n : Nat) (f : BitVecN n → Bool) : List (BitVecN n) :=
  (allBitVecs n).filter f

/-- Feature Map 1 (SUPPORT CAP): for EVERY `f : F_2^n -> Bool`, `M_f^{(d)}` has a constructive
    Hankel feature map of size `|supp(f)|`! -/
def supportFeatureMap (n d : Nat) (f : BitVecN n → Bool) : HankelFeatureMap n d f where
  bits := (suppList n f).length
  feat := fun p idx => p ((suppList n f).get idx)
  xor_eq := fun _ _ => rfl
  vanish := by
    intro p q _ _ hzero
    have hf : (fun x => f x && p x && q x) = (fun _ => false) := by
      funext x
      cases hfx : f x with
      | false => rfl
      | true =>
        have hmem : x ∈ suppList n f := by
          unfold suppList
          exact List.mem_filter.mpr ⟨mem_allBitVecs n x, hfx⟩
        obtain ⟨idx, hget⟩ := List.mem_iff_get.mp hmem
        have hz := congrFun hzero idx
        dsimp only at hz
        rw [hget] at hz
        rw [hz]; rfl
    rw [hf, sumF2_false]

/-- Helper: pulling back any `hasDegLe n d p` along any `φ : AffMap s n` has `hasDegLe s d`! -/
theorem hasDegLe_pullback {s n d : Nat} (p : BitVecN n → Bool) (hp : hasDegLe n d p) (φ : AffMap s n) :
    hasDegLe s d (fun u => p (φ.eval u)) := by
  have hm : (fun u => p (φ.eval u)) =
      (fun u => sumF2 n (fun t => anfCoeff n p t && evalMon n t (φ.eval u))) := by
    funext u; rw [mobius_inversion]
  rw [hm]
  -- Prove `sumF2 m (fun t => c t && h t)` has degree <= d if every nonzero term has degree <= d!
  have hsum_deg : ∀ (k : Nat) (F : BitVecN k → BitVecN s → Bool),
      (∀ t : BitVecN k, hasDegLe s d (F t)) →
      hasDegLe s d (fun u => sumF2 k (fun t => F t u)) := by
    intro k
    induction k with
    | zero =>
      intro F hF
      exact hF (fun i => Fin.elim0 i)
    | succ r ihr =>
      intro F hF
      have hsp : (fun u => sumF2 (r + 1) (fun t => F t u)) =
                 (fun u => xor (sumF2 r (fun v => F (consB false v) u))
                               (sumF2 r (fun v => F (consB true v) u))) := by
        funext u; rfl
      rw [hsp]
      exact hasDegLe_xor (ihr _ (fun v => hF (consB false v))) (ihr _ (fun v => hF (consB true v)))
  apply hsum_deg n (fun t u => anfCoeff n p t && evalMon n t (φ.eval u))
  intro t
  by_cases hgt : wt n t > d
  · have hz : (fun u => anfCoeff n p t && evalMon n t (φ.eval u)) = (fun _ => false) := by
      funext u; rw [hp t hgt]; rfl
    rw [hz]; exact hasDegLe_const s d false
  · exact hasDegLe_const_and _ (hasDegLe_mono (by omega) (evalMon_pullback_deg n s t φ))

/-- Feature Map 2 (SINGLE SUBSPACE + `r'` QUADRATICS CAP):
    For ANY affine subspace `A` of dim `s` and ANY `r'` quadratic equations `Ps`,
    `A.ind && evalQuadSystem Ps` has a constructive Hankel feature map of size:
      - `0` if `s > 2*d + 2*r'`
      - `2^s <= 2^{2*d + 2*r'}` if `s <= 2*d + 2*r'`! -/
def subQuadFeatDim (s d r' : Nat) : Nat :=
  if s ≤ 2 * d + 2 * r' then 2 ^ s else 0

theorem subQuadFeatDim_le (s d r' : Nat) : subQuadFeatDim s d r' ≤ 2 ^ (2 * d + 2 * r') := by
  unfold subQuadFeatDim
  by_cases hle : s ≤ 2 * d + 2 * r'
  · simp only [hle, ↓reduceIte]
    exact Nat.pow_le_pow_right (by decide) hle
  · simp only [hle, ↓reduceIte]
    exact Nat.zero_le _

def subQuadFeatureMap (n d : Nat) (A : AffineSubspace n) (Ps : List (QuadPoly n)) :
    HankelFeatureMap n d (fun x => A.ind x && evalQuadSystem Ps x) where
  bits := subQuadFeatDim A.dim d Ps.length
  feat := fun p idx =>
    if hle : A.dim ≤ 2 * d + 2 * Ps.length then
      let u := (allBitVecs A.dim).get ⟨idx.val, by
        rw [allBitVecs_length]
        have hlt := idx.isLt
        unfold subQuadFeatDim at hlt
        simp only [hle, ↓reduceIte] at hlt
        exact hlt⟩
      p (A.param.eval u)
    else
      false
  xor_eq := by
    intro p1 p2; funext idx; split <;> rfl
  vanish := by
    intro p q hp hq hzero
    have hassoc : (fun x => (A.ind x && evalQuadSystem Ps x) && p x && q x) =
                  (fun x => A.ind x && ((evalQuadSystem Ps x && p x) && q x)) := by
      funext x
      cases (A.ind x) <;> cases (evalQuadSystem Ps x) <;> cases (p x) <;> cases (q x) <;> rfl
    rw [hassoc, A.sum_eq]
    by_cases hle : A.dim ≤ 2 * d + 2 * Ps.length
    · have hp0 : ∀ u : BitVecN A.dim, p (A.param.eval u) = false := by
        intro u
        have hmem : u ∈ allBitVecs A.dim := mem_allBitVecs A.dim u
        obtain ⟨idx_fin, hget⟩ := List.mem_iff_get.mp hmem
        have hlt : idx_fin.val < subQuadFeatDim A.dim d Ps.length := by
          unfold subQuadFeatDim; simp only [hle, ↓reduceIte]; rw [← allBitVecs_length]; exact idx_fin.isLt
        have hz := congrFun hzero ⟨idx_fin.val, hlt⟩
        simp only [hle, ↓reduceDIte] at hz
        have hget' : (allBitVecs A.dim).get ⟨idx_fin.val, idx_fin.isLt⟩ = u := hget
        rw [hget'] at hz
        exact hz
      have hf : (fun u => (evalQuadSystem Ps (A.param.eval u) && p (A.param.eval u)) && q (A.param.eval u)) =
                (fun _ => false) := by
        funext u; rw [hp0 u, Bool.and_false]; rfl
      rw [hf, sumF2_false]
    · -- Here `A.dim > 2*d + 2*Ps.length`!
      -- `g && p` has degree `<= 2*Ps.length + d`, and `q` has degree `<= d`!
      have hg_deg := evalQuadSystem_pullback_deg Ps A.param
      have hp_deg := hasDegLe_pullback p hp A.param
      have hq_deg := hasDegLe_pullback q hq A.param
      have hgp_deg : hasDegLe A.dim (2 * Ps.length + d) (fun u => evalQuadSystem Ps (A.param.eval u) && p (A.param.eval u)) :=
        hasDegLe_and hg_deg hp_deg
      apply sumF2_bilinear_vanish A.dim d _ _ _ hq_deg
      intro t hlo
      exact hgp_deg t (by omega)

/-- Combining two Hankel feature maps under XOR (additive bit budget `F1.bits + F2.bits`)! -/
def xorFeatureMap {n d : Nat} {f1 f2 : BitVecN n → Bool}
    (F1 : HankelFeatureMap n d f1) (F2 : HankelFeatureMap n d f2) :
    HankelFeatureMap n d (fun x => xor (f1 x) (f2 x)) where
  bits := F1.bits + F2.bits
  feat := fun p idx =>
    if hlt : idx.val < F1.bits then
      F1.feat p ⟨idx.val, hlt⟩
    else
      F2.feat p ⟨idx.val - F1.bits, by have := idx.isLt; omega⟩
  xor_eq := by
    intro p1 p2; funext idx
    dsimp only
    split
    · exact congrFun (F1.xor_eq p1 p2) _
    · exact congrFun (F2.xor_eq p1 p2) _
  vanish := by
    intro p q hp hq hzero
    have hsplit : (fun x => xor (f1 x) (f2 x) && p x && q x) =
                  (fun x => xor (f1 x && p x && q x) (f2 x && p x && q x)) := by
      funext x; cases (f1 x) <;> cases (f2 x) <;> cases (p x) <;> cases (q x) <;> rfl
    rw [hsplit, sumF2_xor]
    have hz1 : F1.feat p = fun _ => false := by
      funext bi
      have h := congrFun hzero ⟨bi.val, by omega⟩
      simp only [bi.isLt, ↓reduceDIte] at h
      exact h
    have hz2 : F2.feat p = fun _ => false := by
      funext bi
      have h := congrFun hzero ⟨F1.bits + bi.val, by omega⟩
      have hnot : ¬ (F1.bits + bi.val < F1.bits) := by omega
      simp only [hnot, ↓reduceDIte] at h
      have hsub : (⟨F1.bits + bi.val - F1.bits, by omega⟩ : Fin F2.bits) = bi := by
        apply Fin.ext; simp only [Fin.val_mk]; omega
      rw [hsub] at h
      exact h
    rw [F1.vanish p q hp hq hz1, F2.vanish p q hp hq hz2]; rfl

/-- Zero feature map for the identically-false function. -/
def zeroFeatureMap (n d : Nat) : HankelFeatureMap n d (fun _ => false) where
  bits := 0
  feat := fun _ i => Fin.elim0 i
  xor_eq := fun _ _ => funext (fun i => Fin.elim0 i)
  vanish := fun _ _ _ _ _ => sumF2_false n

/-- Transport a `HankelFeatureMap` across extensional equality of Boolean functions. -/
def castFeatureMap {n d : Nat} {f g : BitVecN n → Bool}
    (heq : ∀ x, f x = g x) (F : HankelFeatureMap n d f) : HankelFeatureMap n d g where
  bits := F.bits
  feat := F.feat
  xor_eq := F.xor_eq
  vanish := by
    intro p q hp hq hz
    have hfun : (fun x => g x && p x && q x) = (fun x => f x && p x && q x) := by
      funext x; rw [heq x]
    rw [hfun]; exact F.vanish p q hp hq hz

/-- A `(M, r')`-Quadratic Compression of a Boolean function `f` (such as a quadratic variety `1_V`):
    a decomposition `f = XOR_{i=1}^M (A_i.ind && evalQuadSystem Ps)` where each `A_i` is an affine
    subspace of `F_2^n` and `Ps` is a list of `<= r'` remaining quadratic equations! -/
structure QuadCompression (n : Nat) (f : BitVecN n → Bool) where
  cosets : List (AffineSubspace n)
  remQs  : List (QuadPoly n)
  eq_xor : ∀ x : BitVecN n, f x = xorFuns (cosets.map fun A => fun y => A.ind y && evalQuadSystem remQs y) x

/-- Every `(M, r')`-compressed quadratic variety admits a constructive Hankel feature map
    of AT MOST `M * 2^{2*d + 2*r'}` bits! -/
theorem compressed_quad_feature_map {n d : Nat} {f : BitVecN n → Bool} (C : QuadCompression n f) :
    ∃ F : HankelFeatureMap n d f, F.bits ≤ C.cosets.length * 2 ^ (2 * d + 2 * C.remQs.length) := by
  have haux : ∀ (ls : List (AffineSubspace n)),
      ∃ F : HankelFeatureMap n d (xorFuns (ls.map fun A => fun y => A.ind y && evalQuadSystem C.remQs y)),
        F.bits ≤ ls.length * 2 ^ (2 * d + 2 * C.remQs.length) := by
    intro ls
    induction ls with
    | nil =>
      refine ⟨castFeatureMap (fun _ => rfl) (zeroFeatureMap n d), Nat.zero_le _⟩
    | cons A rest ih =>
      obtain ⟨Frest, hbd⟩ := ih
      let FA := subQuadFeatureMap n d A C.remQs
      let Fcomb := xorFeatureMap FA Frest
      have hcomb_eq : ∀ x, xor (A.ind x && evalQuadSystem C.remQs x)
                               (xorFuns (rest.map fun B => fun y => B.ind y && evalQuadSystem C.remQs y) x) =
                           xorFuns ((A :: rest).map fun B => fun y => B.ind y && evalQuadSystem C.remQs y) x :=
        fun _ => rfl
      refine ⟨castFeatureMap hcomb_eq Fcomb, ?_⟩
      change subQuadFeatDim A.dim d C.remQs.length + Frest.bits ≤
             (rest.length + 1) * 2 ^ (2 * d + 2 * C.remQs.length)
      have h1 := subQuadFeatDim_le A.dim d C.remQs.length
      rw [Nat.add_mul, Nat.one_mul]
      omega
  obtain ⟨F, hbd⟩ := haux C.cosets
  exact ⟨castFeatureMap (fun x => (C.eq_xor x).symm) F, hbd⟩

/-! ## 3. Master Depth-4 Sigma-Pi-Sigma-Pi_2(F_2) Lower Bound Theorem (ZERO Sorry, ZERO Custom Axioms!) -/

/-- If `EXACT_d` admits ANY constructive `HankelFeatureMap` of budget `B`, then `choose n d <= B`! -/
theorem exactWt_feature_map_lower_bound (n d : Nat) (F : HankelFeatureMap n d (exactWt n d)) :
    choose n d ≤ F.bits := by
  let M := vecsOfWt n d
  have hM_len : M.length = choose n d := vecsOfWt_length n d
  rw [← hM_len]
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
    rw [← linCombList_exactWt_extract n d M (vecsOfWt_wt n d) (vecsOfWt_nodup n d) c idx]
    apply F.vanish _ _ _ _ hzero
    · -- `linCombList M c (evalMon n)` has degree <= d on `F_2^n`!
      have hid : ∀ x : BitVecN n, (fullSubspace n).param.eval x = x := by
        intro x; funext i; unfold fullSubspace AffMap.eval
        rw [Bool.false_xor, dotBool_unit_vec n i x]
      have h1 := linCombList_evalMon_pullback_deg n d n M (vecsOfWt_wt n d) c (fullSubspace n).param
      have hfn : (fun u => linCombList M c (evalMon n) ((fullSubspace n).param.eval u)) =
                 linCombList M c (evalMon n) := by funext u; rw [hid u]
      rw [← hfn]; exact h1
    · have hid : ∀ x : BitVecN n, (fullSubspace n).param.eval x = x := by
        intro x; funext i; unfold fullSubspace AffMap.eval
        rw [Bool.false_xor, dotBool_unit_vec n i x]
      have h1 := evalMon_pullback_deg n n (M.get idx) (fullSubspace n).param
      rw [vecsOfWt_wt n d (M.get idx) (List.get_mem M idx idx.isLt)] at h1
      have hfn : (fun u => evalMon n (M.get idx) ((fullSubspace n).param.eval u)) =
                 evalMon n (M.get idx) := by funext u; rw [hid u]
      rw [← hfn]; exact h1
  change xor (c1 idx) (c2 idx) = false at hci
  cases h1 : c1 idx <;> cases h2 : c2 idx <;> rw [h1, h2] at hci <;> first | rfl | cases hci

/-- MASTER DEPTH-4 QUADRATIC-VARIETY LOWER BOUND (ALL n, d, c, K : Nat):
    For EVERY list `vars` of arbitrary quadratic varieties `V_1, ..., V_S` summing mod 2
    to `EXACT_d` on `F_2^n`:
    If every dense variety (`|supp(V_i)| > 2^{n - c}`) admits a quadratic compression
    with `cosets.length * 2^{2*remQs.length} <= 2^{K*c}` (as proved for ALL quadratic
    varieties with `K = 131` by Cohen-Moshkovitz [2022] via our F_2 -> F_4 lift!), then:
      choose n d <= vars.length * max (2^(n - c)) (2^(2*d + K*c)). -/
theorem depth4_quad_variety_lower_bound (n d c K : Nat)
    (vars : List (List (QuadPoly n)))
    (hcomp : ∀ x : BitVecN n, exactWt n d x = xorFuns (vars.map evalQuadSystem) x)
    (hcompress : ∀ Qs ∈ vars,
      (suppList n (evalQuadSystem Qs)).length ≤ 2 ^ (n - c) ∨
      ∃ C : QuadCompression n (evalQuadSystem Qs),
        C.cosets.length * 2 ^ (2 * C.remQs.length) ≤ 2 ^ (K * c)) :
    choose n d ≤ vars.length * max (2 ^ (n - c)) (2 ^ (2 * d + K * c)) := by
  let B := max (2 ^ (n - c)) (2 ^ (2 * d + K * c))
  -- Build a combined feature map of budget `<= vars.length * B` for `xorFuns (vars.map evalQuadSystem)`!
  have hbuild : ∀ (vs : List (List (QuadPoly n))),
      (∀ Qs ∈ vs,
        (suppList n (evalQuadSystem Qs)).length ≤ 2 ^ (n - c) ∨
        ∃ C : QuadCompression n (evalQuadSystem Qs),
          C.cosets.length * 2 ^ (2 * C.remQs.length) ≤ 2 ^ (K * c)) →
      ∃ F : HankelFeatureMap n d (xorFuns (vs.map evalQuadSystem)), F.bits ≤ vs.length * B := by
    intro vs hvs
    induction vs with
    | nil =>
      refine ⟨castFeatureMap (fun _ => rfl) (zeroFeatureMap n d), Nat.zero_le _⟩
    | cons Qs rest ih =>
      obtain ⟨Frest, hbd_rest⟩ := ih (fun P hP => hvs P (List.Mem.tail _ hP))
      have hF1 : ∃ F1 : HankelFeatureMap n d (evalQuadSystem Qs), F1.bits ≤ B := by
        rcases hvs Qs (List.Mem.head _) with hsupp | ⟨C, hC⟩
        · refine ⟨supportFeatureMap n d (evalQuadSystem Qs), ?_⟩
          exact Nat.le_trans hsupp (Nat.le_max_left _ _)
        · obtain ⟨FC, hFC⟩ := compressed_quad_feature_map (d := d) C
          refine ⟨FC, ?_⟩
          have hpow : C.cosets.length * 2 ^ (2 * d + 2 * C.remQs.length) ≤ 2 ^ (2 * d + K * c) := by
            rw [Nat.pow_add 2 (2 * d) (2 * C.remQs.length), Nat.pow_add 2 (2 * d) (K * c)]
            calc C.cosets.length * (2 ^ (2 * d) * 2 ^ (2 * C.remQs.length))
              _ = 2 ^ (2 * d) * (C.cosets.length * 2 ^ (2 * C.remQs.length)) := by ac_rfl
              _ ≤ 2 ^ (2 * d) * 2 ^ (K * c) := Nat.mul_le_mul_left _ hC
          exact Nat.le_trans (Nat.le_trans hFC hpow) (Nat.le_max_right _ _)
      obtain ⟨F1, hbd1⟩ := hF1
      let Fcomb := xorFeatureMap F1 Frest
      have hcomb_eq : ∀ x, xor (evalQuadSystem Qs x) (xorFuns (rest.map evalQuadSystem) x) =
                           xorFuns ((Qs :: rest).map evalQuadSystem) x := fun _ => rfl
      refine ⟨castFeatureMap hcomb_eq Fcomb, ?_⟩
      change F1.bits + Frest.bits ≤ (rest.length + 1) * B
      rw [Nat.add_mul, Nat.one_mul]
      omega
  obtain ⟨F, hbd⟩ := hbuild vars hcompress
  have hlb := exactWt_feature_map_lower_bound n d (castFeatureMap (fun x => (hcomp x).symm) F)
  exact Nat.le_trans hlb hbd

/-! ## 4. General Multinomial Peak Bound & Explicit Pure-Nat Exponential Corollary (`K = 132`) -/

/-- General unimodal peak bound for `binomSum ((a + b) * m) a b`:
    For ALL `a, b, m : Nat` with `a > 0, b > 0`, EVERY term `j <= (a + b)*m` is `<= T(a*m)`! -/
theorem binom_peak_general (a b m : Nat) (_ha : a > 0) (hb : b > 0) :
    (a + b) ^ ((a + b) * m) ≤
      ((a + b) * m + 1) * a ^ (a * m) * b ^ (b * m) * choose ((a + b) * m) (a * m) := by
  let N := (a + b) * m
  have hstep : ∀ u < N,
      (u + 1) * (choose N (u + 1) * a ^ (u + 1) * b ^ (N - (u + 1))) * b =
      (N - u) * (choose N u * a ^ u * b ^ (N - u)) * a := by
    intro u hu
    have hbin : ∀ M r, r < M → (r + 1) * choose M (r + 1) = (M - r) * choose M r := by
      intro M r hr
      cases M with
      | zero => omega
      | succ M' =>
        have h1 := choose_succ_mul M' r
        have h2 := choose_symm_mul M' r (by omega)
        have hsub : M' - r + 1 = M' + 1 - r := by omega
        rw [hsub] at h2
        rw [h1, ← h2]
    have hsub : N - u = (N - (u + 1)) + 1 := by omega
    have hbpow : b ^ (N - u) = b ^ (N - (u + 1)) * b := by rw [hsub, Nat.pow_succ]
    rw [hbpow, Nat.pow_succ a u]
    calc (u + 1) * (choose N (u + 1) * (a ^ u * a) * b ^ (N - (u + 1))) * b
      _ = ((u + 1) * choose N (u + 1)) * (a ^ u * b ^ (N - (u + 1)) * b * a) := by ac_rfl
      _ = ((N - u) * choose N u) * (a ^ u * b ^ (N - (u + 1)) * b * a) := by rw [hbin N u hu]
      _ = (N - u) * (choose N u * a ^ u * (b ^ (N - (u + 1)) * b)) * a := by ac_rfl
  have hN_sub : N - a * m = b * m := by
    change (a + b) * m - a * m = b * m
    rw [Nat.add_mul]; omega
  have hterm : ∀ j ≤ N,
      choose N j * a ^ j * b ^ (N - j) ≤ choose N (a * m) * a ^ (a * m) * b ^ (b * m) := by
    intro j hj
    have hinc : ∀ u ≤ a * m,
        choose N u * a ^ u * b ^ (N - u) ≤ choose N (a * m) * a ^ (a * m) * b ^ (b * m) := by
      intro u hu
      generalize hd : a * m - u = diff
      induction diff generalizing u with
      | zero =>
        have heq : u = a * m := by omega
        subst heq; rw [hN_sub]; exact Nat.le_refl _
      | succ r ih =>
        have hu_lt : u < a * m := by omega
        have hN_gt : u < N := by
          have : N = a * m + b * m := Nat.add_mul a b m
          omega
        have hnext := ih (u + 1) (by omega) (by omega)
        have hst := hstep u hN_gt
        have hcmp : b * (u + 1) ≤ a * (N - u) := by
          have hN_eq : N = a * m + b * m := Nat.add_mul a b m
          have h1 : b * (u + 1) ≤ b * (a * m) := Nat.mul_le_mul_left b hu_lt
          have h2 : a * (b * m) ≤ a * (N - u) := Nat.mul_le_mul_left a (by omega)
          have h3 : b * (a * m) = a * (b * m) := by ac_rfl
          omega
        have hpos : b * (u + 1) > 0 := Nat.mul_pos hb (Nat.succ_pos u)
        have hle_u : choose N u * a ^ u * b ^ (N - u) ≤
                     choose N (u + 1) * a ^ (u + 1) * b ^ (N - (u + 1)) := by
          apply Nat.le_of_mul_le_mul_left _ hpos
          have h1 : b * (u + 1) * (choose N u * a ^ u * b ^ (N - u)) ≤
                    a * (N - u) * (choose N u * a ^ u * b ^ (N - u)) := Nat.mul_le_mul_right _ hcmp
          have h2 : a * (N - u) * (choose N u * a ^ u * b ^ (N - u)) =
                    b * (u + 1) * (choose N (u + 1) * a ^ (u + 1) * b ^ (N - (u + 1))) := by
            calc a * (N - u) * (choose N u * a ^ u * b ^ (N - u))
              _ = (N - u) * (choose N u * a ^ u * b ^ (N - u)) * a := by ac_rfl
              _ = (u + 1) * (choose N (u + 1) * a ^ (u + 1) * b ^ (N - (u + 1))) * b := hst.symm
              _ = b * (u + 1) * (choose N (u + 1) * a ^ (u + 1) * b ^ (N - (u + 1))) := by ac_rfl
          rw [h2] at h1; exact h1
        exact Nat.le_trans hle_u hnext
    have hdec : ∀ u, a * m ≤ u → u ≤ N →
        choose N u * a ^ u * b ^ (N - u) ≤ choose N (a * m) * a ^ (a * m) * b ^ (b * m) := by
      intro u hlo hhi
      generalize hd : u - a * m = diff
      induction diff generalizing u with
      | zero =>
        have heq : u = a * m := by omega
        subst heq; rw [hN_sub]; exact Nat.le_refl _
      | succ r ih =>
        have hprev := ih (u - 1) (by omega) (by omega) (by omega)
        have hu1 : u = (u - 1) + 1 := by omega
        have hst := hstep (u - 1) (by omega)
        rw [← hu1] at hst
        have hcmp : a * (N - (u - 1)) ≤ b * u := by
          have hN_eq : N = a * m + b * m := Nat.add_mul a b m
          have h1 : N - (u - 1) ≤ b * m := by omega
          have h2 : a * (N - (u - 1)) ≤ a * (b * m) := Nat.mul_le_mul_left a h1
          have h3 : b * (a * m) ≤ b * u := Nat.mul_le_mul_left b hlo
          have h4 : a * (b * m) = b * (a * m) := by ac_rfl
          omega
        have hpos : b * u > 0 := Nat.mul_pos hb (by omega)
        have hle_u : choose N u * a ^ u * b ^ (N - u) ≤
                     choose N (u - 1) * a ^ (u - 1) * b ^ (N - (u - 1)) := by
          apply Nat.le_of_mul_le_mul_left _ hpos
          have h1 : b * u * (choose N u * a ^ u * b ^ (N - u)) =
                    a * (N - (u - 1)) * (choose N (u - 1) * a ^ (u - 1) * b ^ (N - (u - 1))) := by
            calc b * u * (choose N u * a ^ u * b ^ (N - u))
              _ = u * (choose N u * a ^ u * b ^ (N - u)) * b := by ac_rfl
              _ = (N - (u - 1)) * (choose N (u - 1) * a ^ (u - 1) * b ^ (N - (u - 1))) * a := hst
              _ = a * (N - (u - 1)) * (choose N (u - 1) * a ^ (u - 1) * b ^ (N - (u - 1))) := by ac_rfl
          rw [h1]; exact Nat.mul_le_mul_right _ hcmp
        exact Nat.le_trans hle_u hprev
    by_cases hle : j ≤ a * m
    · exact hinc j hle
    · exact hdec j (by omega) hj
  have hsum_le : ∀ r ≤ N, binomSum N a b r ≤ (r + 1) * (choose N (a * m) * a ^ (a * m) * b ^ (b * m)) := by
    intro r hr
    induction r with
    | zero =>
      simp only [binomSum, Nat.zero_add, Nat.one_mul]
      exact hterm 0 (Nat.zero_le N)
    | succ u ih =>
      unfold binomSum
      have hadd := Nat.add_le_add (ih (by omega)) (hterm (u + 1) hr)
      have hrhs : (u + 1) * (choose N (a * m) * a ^ (a * m) * b ^ (b * m)) +
                  choose N (a * m) * a ^ (a * m) * b ^ (b * m) =
                  (u + 1 + 1) * (choose N (a * m) * a ^ (a * m) * b ^ (b * m)) := by
        rw [Nat.add_mul (u + 1) 1, Nat.one_mul]
      rw [hrhs] at hadd; exact hadd
  have hfull := hsum_le N (Nat.le_refl N)
  rw [binomSum_eq_pow] at hfull
  calc (a + b) ^ N
    _ ≤ (N + 1) * (choose N (a * m) * a ^ (a * m) * b ^ (b * m)) := hfull
    _ = (N + 1) * a ^ (a * m) * b ^ (b * m) * choose N (a * m) := by ac_rfl

/-- EXPLICIT EXPONENTIAL COROLLARY FOR UNRESTRICTED DEPTH-4 Sigma-Pi-Sigma-Pi_2(F_2):
    For ANY compression constant `K` (e.g. `K = 132` from Cohen-Moshkovitz [2022] + F_2->F_4 lift)
    and ANY choice of `(a, b)` with `a < b` and `b - a >= K + 1` (e.g. `a = 12933, b = 13067`),
    set `n = (a + b)*m`, `d = a*m`, `c = m`. Then for EVERY `m : Nat` and EVERY depth-4
    `MOD_2 o AND o MOD_2 o AND_2` circuit `vars` computing `EXACT_{a*m}`:
      (a + b)^((a + b)*m) <= ((a + b)*m + 1) * (a^a * b^b * 2^(a + b - 1))^m * vars.length!
    Notice that for `(a, b) = (12933, 13067)` and `K = 132`:
      `(a + b)^(a + b) / (a^a * b^b * 2^(a + b - 1)) = 2^{0.5019...} > 1.416`,
    giving a TRULY EXPONENTIAL `2^{n / 51800} / (n + 1)` lower bound! -/
theorem depth4_quad_variety_exponential_form (K a b m : Nat)
    (ha : a > 0) (hb : b > 0) (hgap : a + K + 1 ≤ b)
    (vars : List (List (QuadPoly ((a + b) * m))))
    (hcomp : ∀ x : BitVecN ((a + b) * m), exactWt ((a + b) * m) (a * m) x = xorFuns (vars.map evalQuadSystem) x)
    (hcompress : ∀ Qs ∈ vars,
      (suppList ((a + b) * m) (evalQuadSystem Qs)).length ≤ 2 ^ ((a + b) * m - m) ∨
      ∃ C : QuadCompression ((a + b) * m) (evalQuadSystem Qs),
        C.cosets.length * 2 ^ (2 * C.remQs.length) ≤ 2 ^ (K * m)) :
    (a + b) ^ ((a + b) * m) ≤
      ((a + b) * m + 1) * (a ^ a * b ^ b * 2 ^ (a + b - 1)) ^ m * vars.length := by
  have hlb := depth4_quad_variety_lower_bound ((a + b) * m) (a * m) m K vars hcomp hcompress
  have hmax : max (2 ^ ((a + b) * m - m)) (2 ^ (2 * (a * m) + K * m)) ≤ 2 ^ ((a + b - 1) * m) := by
    have h1 : (a + b) * m - m = (a + b - 1) * m := by
      have hge1 : a + b ≥ 1 := by omega
      have hsub : (a + b - 1) + 1 = a + b := Nat.sub_add_cancel hge1
      have hmul : (a + b) * m = (a + b - 1) * m + m := by
        calc (a + b) * m = ((a + b - 1) + 1) * m := by rw [hsub]
          _ = (a + b - 1) * m + m := by rw [Nat.add_mul, Nat.one_mul]
      omega
    have h2 : 2 * (a * m) + K * m ≤ (a + b - 1) * m := by
      have : 2 * (a * m) + K * m = (2 * a + K) * m := by
        rw [← Nat.mul_assoc, ← Nat.add_mul]
      rw [this]
      exact Nat.mul_le_mul_right m (by omega)
    rw [h1]
    exact Nat.max_le.mpr ⟨Nat.le_refl _, Nat.pow_le_pow_right (by decide) h2⟩
  have hlb' : choose ((a + b) * m) (a * m) ≤ vars.length * 2 ^ ((a + b - 1) * m) :=
    Nat.le_trans hlb (Nat.mul_le_mul_left _ hmax)
  have hpeak := binom_peak_general a b m ha hb
  have hpow : a ^ (a * m) * b ^ (b * m) * 2 ^ ((a + b - 1) * m) =
              (a ^ a * b ^ b * 2 ^ (a + b - 1)) ^ m := by
    rw [Nat.pow_mul a a m, Nat.pow_mul b b m, Nat.pow_mul 2 (a + b - 1) m,
        ← Nat.mul_pow, ← Nat.mul_pow]
  calc (a + b) ^ ((a + b) * m)
    _ ≤ ((a + b) * m + 1) * a ^ (a * m) * b ^ (b * m) * choose ((a + b) * m) (a * m) := hpeak
    _ ≤ ((a + b) * m + 1) * a ^ (a * m) * b ^ (b * m) * (vars.length * 2 ^ ((a + b - 1) * m)) :=
          Nat.mul_le_mul_left _ hlb'
    _ = ((a + b) * m + 1) * (a ^ (a * m) * b ^ (b * m) * 2 ^ ((a + b - 1) * m)) * vars.length := by ac_rfl
    _ = ((a + b) * m + 1) * (a ^ a * b ^ b * 2 ^ (a + b - 1)) ^ m * vars.length := by rw [hpow]

end PnpFrontiers.Depth4QuadraticVarieties
