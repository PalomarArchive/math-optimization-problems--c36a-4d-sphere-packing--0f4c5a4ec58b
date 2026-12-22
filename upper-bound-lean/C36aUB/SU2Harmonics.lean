module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
import C36aUB.Cert.SinEvalP3Data


@[expose] public section

noncomputable section

namespace SpherePacking4DC36a

open scoped BigOperators Matrix ComplexConjugate
open Polynomial

def homChebU : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, _, _, _ => 1
  | 1, _, _, g => 2 * g
  | l + 2, u, v, g => 2 * g * homChebU (l + 1) u v g - u * v * homChebU l u v g

def homChebUC : ℕ → ℂ → ℂ → ℂ
  | 0, _, _ => 1
  | 1, tr, _ => tr
  | l + 2, tr, dt => tr * homChebUC (l + 1) tr dt - dt * homChebUC l tr dt

theorem homChebUC_ofReal (l : ℕ) (u v g : ℝ) :
    homChebUC l (2 * (g : ℂ)) ((u : ℂ) * (v : ℂ)) = (homChebU l u v g : ℂ) := by
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    match l with
    | 0 => simp [homChebUC, homChebU]
    | 1 => simp [homChebUC, homChebU]
    | n + 2 =>
      simp only [homChebUC, homChebU, ih (n + 1) (by omega), ih n (by omega)]
      push_cast
      ring

def su2Mat (x : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let a : ℂ := (x 0 : ℂ) + Complex.I * (x 1 : ℂ)
  let b : ℂ := (x 2 : ℂ) + Complex.I * (x 3 : ℂ)
  Matrix.of ![![a, b], ![-star b, star a]]

def dot4 (x y : Fin 4 → ℝ) : ℝ :=
  x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3

def normSq4 (x : Fin 4 → ℝ) : ℝ := dot4 x x

theorem su2Mat_det (x : Fin 4 → ℝ) : (su2Mat x).det = (normSq4 x : ℂ) := by
  simp only [su2Mat, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, normSq4, dot4]
  simp only [star_add, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring_nf
  simp [Complex.I_sq]
  ring

theorem su2Mat_mul_conjTranspose_det (x y : Fin 4 → ℝ) :
    (su2Mat x * (su2Mat y)ᴴ).det = (normSq4 x : ℂ) * (normSq4 y : ℂ) := by
  rw [Matrix.det_mul, Matrix.det_conjTranspose, su2Mat_det, su2Mat_det]
  simp

theorem su2Mat_mul_conjTranspose_trace (x y : Fin 4 → ℝ) :
    (su2Mat x * (su2Mat y)ᴴ).trace = 2 * (dot4 x y : ℂ) := by
  simp only [su2Mat, Matrix.trace_fin_two, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, dot4]
  simp only [star_add, star_mul, star_neg, Complex.star_def, Complex.conj_ofReal,
    Complex.conj_I]
  push_cast
  ring_nf
  simp [Complex.I_sq]
  ring

def symPoly (l : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) (k : ℕ) : ℂ[X] :=
  (C (A 0 0) * X + C (A 1 0)) ^ k * (C (A 0 1) * X + C (A 1 1)) ^ (l - k)

def symPow (l : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin (l + 1)) (Fin (l + 1)) ℂ :=
  fun j k => (symPoly l A k.val).coeff j.val

def symWeight (l k : ℕ) : ℝ :=
  ((Nat.factorial k * Nat.factorial (l - k) : ℕ) : ℝ)

theorem symWeight_pos (l k : ℕ) : 0 < symWeight l k := by
  unfold symWeight
  positivity

theorem sum_pow_eq_homChebUC (l : ℕ) (lam mu : ℂ) :
    (∑ k ∈ Finset.range (l + 1), lam ^ k * mu ^ (l - k)) =
      homChebUC l (lam + mu) (lam * mu) := by
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    match l with
    | 0 => simp [homChebUC]
    | 1 =>
      simp [homChebUC, Finset.sum_range_succ]
      ring
    | n + 2 =>
      rw [homChebUC, ← ih (n + 1) (by omega), ← ih n (by omega)]
      have hL : (∑ k ∈ Finset.range (n + 3), lam ^ k * mu ^ (n + 2 - k)) =
          mu ^ (n + 2) + ∑ k ∈ Finset.range (n + 2), lam ^ (k + 1) * mu ^ (n + 1 - k) := by
        rw [Finset.sum_range_succ']
        simp only [pow_zero, one_mul, Nat.sub_zero, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        have : n + 2 - (k + 1) = n + 1 - k := by omega
        rw [this]
      have hM : (lam + mu) * (∑ k ∈ Finset.range (n + 2), lam ^ k * mu ^ (n + 1 - k)) =
          (∑ k ∈ Finset.range (n + 2), lam ^ (k + 1) * mu ^ (n + 1 - k)) +
          (mu ^ (n + 2) + ∑ k ∈ Finset.range (n + 1), lam ^ (k + 1) * mu ^ (n + 1 - k)) := by
        rw [Finset.mul_sum]
        have h1 : (∑ k ∈ Finset.range (n + 2), (lam + mu) * (lam ^ k * mu ^ (n + 1 - k))) =
            (∑ k ∈ Finset.range (n + 2), lam ^ (k + 1) * mu ^ (n + 1 - k)) +
            (∑ k ∈ Finset.range (n + 2), lam ^ k * mu ^ (n + 2 - k)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [Finset.mem_range] at hk
          have hsub : n + 2 - k = (n + 1 - k) + 1 := by omega
          rw [hsub, pow_succ, pow_succ]
          ring
        rw [h1]
        congr 1
        rw [Finset.sum_range_succ']
        simp only [pow_zero, one_mul, Nat.sub_zero, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        have : n + 2 - (k + 1) = n + 1 - k := by omega
        rw [this]
      have hT : lam * mu * (∑ k ∈ Finset.range (n + 1), lam ^ k * mu ^ (n - k)) =
          ∑ k ∈ Finset.range (n + 1), lam ^ (k + 1) * mu ^ (n + 1 - k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        have hsub : n + 1 - k = (n - k) + 1 := by omega
        rw [hsub, pow_succ, pow_succ]
        ring
      rw [hL, hM, hT]
      ring

def homEval (d : ℕ) (U V : ℂ[X]) (p : ℂ[X]) : ℂ[X] :=
  ∑ r ∈ Finset.range (d + 1), C (p.coeff r) * U ^ r * V ^ (d - r)

theorem homEval_linear (a b : ℂ) (U V : ℂ[X]) :
    homEval 1 U V (C a * X + C b) = C a * U + C b * V := by
  simp only [homEval, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  simp [Polynomial.coeff_X, Polynomial.coeff_C]
  ring

theorem homEval_one (U V : ℂ[X]) : homEval 0 U V 1 = 1 := by
  simp [homEval]

theorem homEval_mul (d₁ d₂ : ℕ) (U V p q : ℂ[X])
    (hp : p.natDegree ≤ d₁) (hq : q.natDegree ≤ d₂) :
    homEval (d₁ + d₂) U V (p * q) = homEval d₁ U V p * homEval d₂ U V q := by
  unfold homEval
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hterm : ∀ r₁ ∈ Finset.range (d₁ + 1), ∀ r₂ ∈ Finset.range (d₂ + 1),
      (C (p.coeff r₁) * U ^ r₁ * V ^ (d₁ - r₁)) * (C (q.coeff r₂) * U ^ r₂ * V ^ (d₂ - r₂)) =
      C (p.coeff r₁ * q.coeff r₂) * U ^ (r₁ + r₂) * V ^ (d₁ + d₂ - (r₁ + r₂)) := by
    intro r₁ h₁ r₂ h₂
    rw [Finset.mem_range] at h₁ h₂
    have hsub : d₁ + d₂ - (r₁ + r₂) = (d₁ - r₁) + (d₂ - r₂) := by omega
    rw [hsub, pow_add, pow_add, map_mul]
    ring
  have hRHS : (∑ r₁ ∈ Finset.range (d₁ + 1), ∑ r₂ ∈ Finset.range (d₂ + 1),
      (C (p.coeff r₁) * U ^ r₁ * V ^ (d₁ - r₁)) * (C (q.coeff r₂) * U ^ r₂ * V ^ (d₂ - r₂))) =
      ∑ r₁ ∈ Finset.range (d₁ + 1), ∑ r₂ ∈ Finset.range (d₂ + 1),
      C (p.coeff r₁ * q.coeff r₂) * U ^ (r₁ + r₂) * V ^ (d₁ + d₂ - (r₁ + r₂)) := by
    refine Finset.sum_congr rfl fun r₁ h₁ => Finset.sum_congr rfl fun r₂ h₂ => hterm r₁ h₁ r₂ h₂
  rw [hRHS]
  have hLHS : ∀ r ∈ Finset.range (d₁ + d₂ + 1),
      C ((p * q).coeff r) * U ^ r * V ^ (d₁ + d₂ - r) =
      ∑ x ∈ Finset.antidiagonal r,
        C (p.coeff x.1 * q.coeff x.2) * U ^ (x.1 + x.2) * V ^ (d₁ + d₂ - (x.1 + x.2)) := by
    intro r _
    rw [Polynomial.coeff_mul, map_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    rw [hx]
  rw [Finset.sum_congr rfl hLHS, ← Finset.sum_product']
  have hSig : (∑ r ∈ Finset.range (d₁ + d₂ + 1), ∑ x ∈ Finset.antidiagonal r,
      C (p.coeff x.1 * q.coeff x.2) * U ^ (x.1 + x.2) * V ^ (d₁ + d₂ - (x.1 + x.2))) =
      ∑ s ∈ (Finset.range (d₁ + d₂ + 1)).sigma Finset.antidiagonal,
        C (p.coeff s.2.1 * q.coeff s.2.2) * U ^ (s.2.1 + s.2.2) * V ^ (d₁ + d₂ - (s.2.1 + s.2.2)) := by
    rw [Finset.sum_sigma]
  rw [hSig]
  symm
  let f : ℕ × ℕ → Σ _ : ℕ, ℕ × ℕ := fun x => ⟨x.1 + x.2, x⟩
  have h_inj : ∀ x ∈ Finset.range (d₁ + 1) ×ˢ Finset.range (d₂ + 1),
      ∀ y ∈ Finset.range (d₁ + 1) ×ˢ Finset.range (d₂ + 1), f x = f y → x = y := by
    intro x _ y _ hxy
    exact congrArg Sigma.snd hxy
  rw [← Finset.sum_image (f := fun s : Σ _ : ℕ, ℕ × ℕ =>
      C (p.coeff s.2.1 * q.coeff s.2.2) * U ^ (s.2.1 + s.2.2) * V ^ (d₁ + d₂ - (s.2.1 + s.2.2))) h_inj]
  refine Finset.sum_subset ?_ ?_
  · intro s hs
    rcases Finset.mem_image.mp hs with ⟨x, hx, rfl⟩
    simp only [Finset.mem_product, Finset.mem_range] at hx
    simp only [f, Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal]
    exact ⟨by omega, trivial⟩
  · intro s hs hnot
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hs
    have hgt : d₁ < s.2.1 ∨ d₂ < s.2.2 := by
      by_contra hle
      push Not at hle
      apply hnot
      refine Finset.mem_image.mpr ⟨s.2, ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_range]; omega
      · ext <;> simp [f, hs.2]
    rcases hgt with h1 | h2
    · have hp0 : p.coeff s.2.1 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp h1)
      simp [hp0]
    · have hq0 : q.coeff s.2.2 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq h2)
      simp [hq0]

theorem natDegree_linear_le (a b : ℂ) : (C a * X + C b).natDegree ≤ 1 :=
  le_trans (Polynomial.natDegree_add_le _ _)
    (max_le (le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)) (by simp))

theorem natDegree_linear_pow_le (a b : ℂ) (k : ℕ) :
    ((C a * X + C b) ^ k).natDegree ≤ k := by
  calc
    ((C a * X + C b) ^ k).natDegree ≤ k * (C a * X + C b).natDegree :=
      Polynomial.natDegree_pow_le
    _ ≤ k * 1 := Nat.mul_le_mul_left k (natDegree_linear_le a b)
    _ = k := mul_one k

theorem homEval_linear_pow (a b : ℂ) (U V : ℂ[X]) (k : ℕ) :
    homEval k U V ((C a * X + C b) ^ k) = (C a * U + C b * V) ^ k := by
  induction k with
  | zero => simp [homEval_one]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    rw [homEval_mul k 1 U V _ _ (natDegree_linear_pow_le a b k) (natDegree_linear_le a b)]
    rw [ih, homEval_linear]

theorem homEval_symPoly (l k : ℕ) (hk : k ≤ l) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    homEval l (C (A 0 0) * X + C (A 1 0)) (C (A 0 1) * X + C (A 1 1)) (symPoly l B k) =
      symPoly l (A * B) k := by
  let U : ℂ[X] := C (A 0 0) * X + C (A 1 0)
  let V : ℂ[X] := C (A 0 1) * X + C (A 1 1)
  have hkl : k + (l - k) = l := Nat.add_sub_of_le hk
  have h1 : homEval (k + (l - k)) U V (symPoly l B k) =
      (C (B 0 0) * U + C (B 1 0) * V) ^ k * (C (B 0 1) * U + C (B 1 1) * V) ^ (l - k) := by
    unfold symPoly
    rw [homEval_mul k (l - k) U V _ _
      (natDegree_linear_pow_le _ _ k) (natDegree_linear_pow_le _ _ (l - k))]
    rw [homEval_linear_pow, homEval_linear_pow]
  rw [hkl] at h1
  rw [h1]
  unfold symPoly
  have hcol0 : C (B 0 0) * U + C (B 1 0) * V = C ((A * B) 0 0) * X + C ((A * B) 1 0) := by
    simp only [U, V, Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul]
    ring
  have hcol1 : C (B 0 1) * U + C (B 1 1) * V = C ((A * B) 0 1) * X + C ((A * B) 1 1) := by
    simp only [U, V, Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul]
    ring
  rw [hcol0, hcol1]

theorem symPow_mul (l : ℕ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    symPow l (A * B) = symPow l A * symPow l B := by
  ext j k
  simp only [symPow, Matrix.mul_apply]
  rw [← homEval_symPoly l k.val (Nat.le_of_lt_succ k.isLt) A B]
  unfold homEval
  rw [← Polynomial.lcoeff_apply, map_sum, Fin.sum_univ_eq_sum_range
    (fun r => (symPoly l A r).coeff j.val * (symPoly l B k.val).coeff r)]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Polynomial.lcoeff_apply, mul_assoc, Polynomial.coeff_C_mul]
  unfold symPoly
  ring

theorem symPow_one (l : ℕ) : symPow l (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  ext j k
  simp [symPow, symPoly, Matrix.one_apply, Polynomial.coeff_X_pow, Fin.ext_iff, eq_comm]

theorem symPow_upperTri_trace (l : ℕ) (lam w mu : ℂ) :
    (symPow l (Matrix.of ![![lam, w], ![0, mu]])).trace = homChebUC l (lam + mu) (lam * mu) := by
  rw [← sum_pow_eq_homChebUC]
  have hdiag : ∀ k : Fin (l + 1),
      symPow l (Matrix.of ![![lam, w], ![0, mu]]) k k = lam ^ k.val * mu ^ (l - k.val) := by
    intro k
    simp only [symPow, symPoly, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have h1 : (C lam * X + C (0 : ℂ)) ^ k.val = C (lam ^ k.val) * X ^ k.val := by
      simp [mul_pow, ← map_pow]
    rw [h1, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    simp only [le_refl, ↓reduceIte, Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, mul_zero, zero_add]
  simp only [Matrix.trace, Matrix.diag]
  simp_rw [hdiag]
  rw [Fin.sum_univ_eq_sum_range (fun k => lam ^ k * mu ^ (l - k))]

theorem trace_symPow_eq_homChebUC (l : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    (symPow l U).trace = homChebUC l U.trace U.det := by
  set p := U 0 0
  set q := U 0 1
  set r := U 1 0
  set s := U 1 1
  have hU : U = Matrix.of ![![p, q], ![r, s]] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have htr : U.trace = p + s := Matrix.trace_fin_two U
  have hdet : U.det = p * s - q * r := Matrix.det_fin_two U
  by_cases hr : r = 0
  · rw [htr, hdet, hU, hr, symPow_upperTri_trace]
    ring_nf
  · have hpoly_deg : (X ^ 2 - C ((p + s) ^ 2 - 4 * (p * s - q * r)) : ℂ[X]).degree ≠ 0 := by
      rw [Polynomial.degree_X_pow_sub_C (by norm_num : 0 < 2)]
      decide
    obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_root _ hpoly_deg
    rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero] at hδ
    set lam : ℂ := (p + s + δ) / 2
    set mu : ℂ := (p + s - δ) / 2
    have hlm_add : lam + mu = p + s := by simp only [lam, mu]; ring
    have hlm_mul : lam * mu = p * s - q * r := by
      simp only [lam, mu]
      linear_combination -hδ / 4
    let P : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![lam - s, 1], ![r, 0]]
    let Pinv : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, r⁻¹], ![1, -(lam - s) * r⁻¹]]
    have hPPinv : P * Pinv = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [P, Pinv, Matrix.mul_apply, Fin.sum_univ_two, hr]; ring
    have hsim : Pinv * U * P = Matrix.of ![![lam, 1], ![0, mu]] := by
      have hlam_root : (p - lam) * (lam - s) + q * r = 0 := by
        linear_combination hlm_mul - lam * hlm_add
      have hr_inv : r⁻¹ * r = 1 := inv_mul_cancel₀ hr
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [P, Pinv, hU, Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination lam * hr_inv
      · exact hr_inv
      · linear_combination hlam_root - (lam - s) * lam * hr_inv
      · linear_combination -hlm_add - (lam - s) * hr_inv
    have htr_sim : (symPow l (Pinv * U * P)).trace = (symPow l U).trace := by
      rw [symPow_mul, symPow_mul, Matrix.trace_mul_cycle, ← symPow_mul, hPPinv, symPow_one, one_mul]
    rw [← htr_sim, hsim, symPow_upperTri_trace, hlm_add, hlm_mul, htr, hdet]

private lemma coeff_linear_pow (a c : ℂ) (k r : ℕ) :
    ((C a * X + C c) ^ k).coeff r =
      if r ≤ k then (k.choose r : ℂ) * a ^ r * c ^ (k - r) else 0 := by
  rw [add_pow]
  have hsum :
      (∑ m ∈ Finset.range (k + 1), (C a * X) ^ m * C c ^ (k - m) * (k.choose m : ℂ[X])).coeff r =
        ∑ m ∈ Finset.range (k + 1), ((C a * X) ^ m * C c ^ (k - m) * (k.choose m : ℂ[X])).coeff r := by
    rw [← Polynomial.lcoeff_apply, map_sum]
    rfl
  rw [hsum]
  have hterm : ∀ m ∈ Finset.range (k + 1),
      ((C a * X) ^ m * C c ^ (k - m) * (k.choose m : ℂ[X])).coeff r =
        if m = r then (k.choose r : ℂ) * a ^ r * c ^ (k - r) else 0 := by
    intro m _
    have hpoly : (C a * X) ^ m * C c ^ (k - m) * (k.choose m : ℂ[X]) =
        C ((k.choose m : ℂ) * a ^ m * c ^ (k - m)) * X ^ m := by
      rw [mul_pow, ← C_pow, ← C_pow, ← C_eq_natCast]
      simp only [map_mul]
      ring
    rw [hpoly, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hmr : m = r
    · subst hmr; simp
    · have hrm : r ≠ m := Ne.symm hmr
      simp [hmr, hrm]
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_iff]

private lemma choose_sym_weight_nat {l j k r : ℕ}
    (hj : j ≤ l) (hk : k ≤ l) (hrj : r ≤ j) (hrk : r ≤ k) (hjk : j + k ≤ l + r) :
    j.factorial * (l - j).factorial * (k.choose r * (l - k).choose (j - r)) =
      k.factorial * (l - k).factorial * (j.choose r * (l - j).choose (k - r)) := by
  have hrem : l - k - (j - r) = l - j - (k - r) := by omega
  have hpos : 0 < r.factorial * (k - r).factorial * (j - r).factorial *
      (l - k - (j - r)).factorial := by
    positivity
  apply Nat.eq_of_mul_eq_mul_right hpos
  have h1 : k.choose r * r.factorial * (k - r).factorial = k.factorial :=
    Nat.choose_mul_factorial_mul_factorial hrk
  have h2 : (l - k).choose (j - r) * (j - r).factorial * (l - k - (j - r)).factorial =
      (l - k).factorial :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  have h3 : j.choose r * r.factorial * (j - r).factorial = j.factorial :=
    Nat.choose_mul_factorial_mul_factorial hrj
  have h4 : (l - j).choose (k - r) * (k - r).factorial * (l - j - (k - r)).factorial =
      (l - j).factorial :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  calc
    j.factorial * (l - j).factorial * (k.choose r * (l - k).choose (j - r)) *
        (r.factorial * (k - r).factorial * (j - r).factorial * (l - k - (j - r)).factorial)
      = j.factorial * (l - j).factorial *
          (k.choose r * r.factorial * (k - r).factorial) *
          ((l - k).choose (j - r) * (j - r).factorial * (l - k - (j - r)).factorial) := by ring
    _ = j.factorial * (l - j).factorial * k.factorial * (l - k).factorial := by rw [h1, h2]
    _ = k.factorial * (l - k).factorial *
          (j.choose r * r.factorial * (j - r).factorial) *
          ((l - j).choose (k - r) * (k - r).factorial * (l - j - (k - r)).factorial) := by
            rw [h3, h4]; ring
    _ = k.factorial * (l - k).factorial * (j.choose r * (l - j).choose (k - r)) *
        (r.factorial * (k - r).factorial * (j - r).factorial * (l - k - (j - r)).factorial) := by
          rw [← hrem]; ring

private lemma symPow_eq_sum (l : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) (j k : Fin (l + 1)) :
    symPow l A j k =
      ∑ r ∈ Finset.range (l + 1),
        if r ≤ j.val ∧ r ≤ k.val ∧ j.val + k.val ≤ l + r then
          (k.val.choose r * (l - k.val).choose (j.val - r) : ℂ) *
            A 0 0 ^ r * A 1 0 ^ (k.val - r) *
            A 0 1 ^ (j.val - r) * A 1 1 ^ (l - k.val - (j.val - r))
        else 0 := by
  simp only [symPow, symPoly, Polynomial.coeff_mul]
  have hanti := Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun r s => ((C (A 0 0) * X + C (A 1 0)) ^ k.val).coeff r *
      ((C (A 0 1) * X + C (A 1 1)) ^ (l - k.val)).coeff s) j.val
  rw [hanti]
  have hj_le : j.val + 1 ≤ l + 1 := Nat.succ_le_succ (Nat.le_of_lt_succ j.isLt)
  rw [← Finset.sum_subset (Finset.range_mono hj_le)]
  · apply Finset.sum_congr rfl
    intro r hr
    have hrj : r ≤ j.val := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
    have hk_le : k.val ≤ l := Nat.le_of_lt_succ k.isLt
    rw [coeff_linear_pow, coeff_linear_pow]
    by_cases hcond : r ≤ k.val ∧ j.val - r ≤ l - k.val
    · have hcond2 : r ≤ j.val ∧ r ≤ k.val ∧ j.val + k.val ≤ l + r := ⟨hrj, hcond.1, by omega⟩
      simp only [hcond.1, hcond.2, hcond2, and_self, ↓reduceIte]
      ring
    · have hcond2 : ¬(r ≤ j.val ∧ r ≤ k.val ∧ j.val + k.val ≤ l + r) := by omega
      simp only [hcond2, ↓reduceIte]
      by_cases h1 : r ≤ k.val
      · have h2 : ¬(j.val - r ≤ l - k.val) := fun h => hcond ⟨h1, h⟩
        simp only [h1, h2, ↓reduceIte, mul_zero]
      · simp only [h1, ↓reduceIte, zero_mul]
  · intro r _ hnot
    have hrj : ¬(r ≤ j.val) := by
      simp only [Finset.mem_range, Nat.lt_succ_iff] at hnot
      exact hnot
    have hfalse : ¬(r ≤ j.val ∧ r ≤ k.val ∧ j.val + k.val ≤ l + r) := fun h => hrj h.1
    simp only [hfalse, ↓reduceIte]

theorem symPow_conjTranspose (l : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) (j k : Fin (l + 1)) :
    (symWeight l k.val : ℂ) * symPow l Aᴴ k j =
      (symWeight l j.val : ℂ) * star (symPow l A j k) := by
  rw [symPow_eq_sum l Aᴴ k j, symPow_eq_sum l A j k, star_sum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  have hj_le : j.val ≤ l := Nat.le_of_lt_succ j.isLt
  have hk_le : k.val ≤ l := Nat.le_of_lt_succ k.isLt
  by_cases h : r ≤ j.val ∧ r ≤ k.val ∧ j.val + k.val ≤ l + r
  · have hswap : r ≤ k.val ∧ r ≤ j.val ∧ k.val + j.val ≤ l + r := ⟨h.2.1, h.1, by omega⟩
    simp only [hswap, h, and_self, ↓reduceIte]
    have hrem : l - j.val - (k.val - r) = l - k.val - (j.val - r) := by omega
    have hw := choose_sym_weight_nat hj_le hk_le h.1 h.2.1 h.2.2
    have hwC : (symWeight l j.val : ℂ) * (k.val.choose r * (l - k.val).choose (j.val - r) : ℂ) =
        (symWeight l k.val : ℂ) * (j.val.choose r * (l - j.val).choose (k.val - r) : ℂ) := by
      unfold symWeight
      exact_mod_cast hw
    simp only [Matrix.conjTranspose_apply, star_mul, star_pow, star_natCast, hrem]
    calc
      (symWeight l k.val : ℂ) *
          ((j.val.choose r * (l - j.val).choose (k.val - r) : ℂ) *
            star (A 0 0) ^ r * star (A 0 1) ^ (j.val - r) *
            star (A 1 0) ^ (k.val - r) * star (A 1 1) ^ (l - k.val - (j.val - r)))
        = ((symWeight l k.val : ℂ) *
            (j.val.choose r * (l - j.val).choose (k.val - r) : ℂ)) *
          (star (A 0 0) ^ r * star (A 1 0) ^ (k.val - r) *
            star (A 0 1) ^ (j.val - r) * star (A 1 1) ^ (l - k.val - (j.val - r))) := by ring
      _ = ((symWeight l j.val : ℂ) *
            (k.val.choose r * (l - k.val).choose (j.val - r) : ℂ)) *
          (star (A 0 0) ^ r * star (A 1 0) ^ (k.val - r) *
            star (A 0 1) ^ (j.val - r) * star (A 1 1) ^ (l - k.val - (j.val - r))) := by rw [← hwC]
      _ = (symWeight l j.val : ℂ) *
          (star (A 1 1) ^ (l - k.val - (j.val - r)) *
            (star (A 0 1) ^ (j.val - r) *
              (star (A 1 0) ^ (k.val - r) *
                (star (A 0 0) ^ r *
                  (((l - k.val).choose (j.val - r) : ℂ) * (k.val.choose r : ℂ)))))) := by ring
  · have hswap : ¬(r ≤ k.val ∧ r ≤ j.val ∧ k.val + j.val ≤ l + r) := fun hs =>
      h ⟨hs.2.1, hs.1, by omega⟩
    simp only [hswap, h, ↓reduceIte, star_zero, mul_zero]

theorem homChebU_eq_weighted_gram (l : ℕ) (x y : Fin 4 → ℝ) :
    (homChebU l (normSq4 x) (normSq4 y) (dot4 x y) : ℂ) =
      ∑ j : Fin (l + 1), ∑ k : Fin (l + 1),
        ((symWeight l j.val / symWeight l k.val : ℝ) : ℂ) *
          symPow l (su2Mat x) j k * star (symPow l (su2Mat y) j k) := by
  rw [← homChebUC_ofReal, ← su2Mat_mul_conjTranspose_trace x y,
    ← su2Mat_mul_conjTranspose_det x y, ← trace_symPow_eq_homChebUC,
    symPow_mul, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  have hwk : (symWeight l k.val : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (symWeight_pos l k.val))
  have hct := symPow_conjTranspose l (su2Mat y) j k
  have hentry : symPow l (su2Mat y)ᴴ k j =
      ((symWeight l j.val / symWeight l k.val : ℝ) : ℂ) * star (symPow l (su2Mat y) j k) := by
    apply mul_left_cancel₀ hwk
    rw [hct]
    push_cast
    field_simp [hwk]
  rw [hentry]
  ring

theorem homChebU_posDef {ι : Type*} (s : Finset ι) (l : ℕ)
    (x : ι → Fin 4 → ℝ) (c : ι → ℝ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s,
      c i * c j * homChebU l (normSq4 (x i)) (normSq4 (x j)) (dot4 (x i) (x j)) := by
  have hC :
      ((∑ i ∈ s, ∑ j ∈ s,
        c i * c j * homChebU l (normSq4 (x i)) (normSq4 (x j)) (dot4 (x i) (x j)) : ℝ) : ℂ) =
      ∑ a : Fin (l + 1), ∑ b : Fin (l + 1),
        ((symWeight l a.val / symWeight l b.val : ℝ) : ℂ) *
          ((∑ i ∈ s, (c i : ℂ) * symPow l (su2Mat (x i)) a b) *
            star (∑ j ∈ s, (c j : ℂ) * symPow l (su2Mat (x j)) a b)) := by
    have hstep1 :
        ((∑ i ∈ s, ∑ j ∈ s,
          c i * c j * homChebU l (normSq4 (x i)) (normSq4 (x j)) (dot4 (x i) (x j)) : ℝ) : ℂ) =
        ∑ i ∈ s, ∑ j ∈ s, ∑ a : Fin (l + 1), ∑ b : Fin (l + 1),
          ((symWeight l a.val / symWeight l b.val : ℝ) : ℂ) *
            (((c i : ℂ) * symPow l (su2Mat (x i)) a b) *
              star ((c j : ℂ) * symPow l (su2Mat (x j)) a b)) := by
      push_cast
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      rw [homChebU_eq_weighted_gram, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro b _
      simp only [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.ofReal_div]
      ring
    have hstep2 :
        (∑ a : Fin (l + 1), ∑ b : Fin (l + 1),
          ((symWeight l a.val / symWeight l b.val : ℝ) : ℂ) *
            ((∑ i ∈ s, (c i : ℂ) * symPow l (su2Mat (x i)) a b) *
              star (∑ j ∈ s, (c j : ℂ) * symPow l (su2Mat (x j)) a b))) =
        ∑ a : Fin (l + 1), ∑ b : Fin (l + 1), ∑ i ∈ s, ∑ j ∈ s,
          ((symWeight l a.val / symWeight l b.val : ℝ) : ℂ) *
            (((c i : ℂ) * symPow l (su2Mat (x i)) a b) *
              star ((c j : ℂ) * symPow l (su2Mat (x j)) a b)) := by
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      rw [star_sum, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum, Finset.mul_sum]
    rw [hstep1, hstep2]
    calc
      (∑ i ∈ s, ∑ j ∈ s, ∑ a : Fin (l + 1), ∑ b : Fin (l + 1),
          ((symWeight l a.val / symWeight l b.val : ℝ) : ℂ) *
            (((c i : ℂ) * symPow l (su2Mat (x i)) a b) *
              star ((c j : ℂ) * symPow l (su2Mat (x j)) a b)))
        = ∑ p ∈ s ×ˢ s, ∑ q ∈ (Finset.univ : Finset (Fin (l + 1))) ×ˢ Finset.univ,
            ((symWeight l q.1.val / symWeight l q.2.val : ℝ) : ℂ) *
              (((c p.1 : ℂ) * symPow l (su2Mat (x p.1)) q.1 q.2) *
                star ((c p.2 : ℂ) * symPow l (su2Mat (x p.2)) q.1 q.2)) := by
            simp only [Finset.sum_product]
      _ = ∑ q ∈ (Finset.univ : Finset (Fin (l + 1))) ×ˢ Finset.univ, ∑ p ∈ s ×ˢ s,
            ((symWeight l q.1.val / symWeight l q.2.val : ℝ) : ℂ) *
              (((c p.1 : ℂ) * symPow l (su2Mat (x p.1)) q.1 q.2) *
                star ((c p.2 : ℂ) * symPow l (su2Mat (x p.2)) q.1 q.2)) := Finset.sum_comm
      _ = ∑ a : Fin (l + 1), ∑ b : Fin (l + 1), ∑ i ∈ s, ∑ j ∈ s,
            ((symWeight l a.val / symWeight l b.val : ℝ) : ℂ) *
              (((c i : ℂ) * symPow l (su2Mat (x i)) a b) *
                star ((c j : ℂ) * symPow l (su2Mat (x j)) a b)) := by
            simp only [Finset.sum_product]
  have hRe := congrArg Complex.re hC
  rw [Complex.ofReal_re] at hRe
  rw [hRe]
  simp only [Complex.re_sum]
  apply Finset.sum_nonneg; intro a _
  apply Finset.sum_nonneg; intro b _
  set z : ℂ := ∑ i ∈ s, (c i : ℂ) * symPow l (su2Mat (x i)) a b
  have hz : ((symWeight l a.val / symWeight l b.val : ℝ) : ℂ) * (z * star z) =
      (((symWeight l a.val / symWeight l b.val) * Complex.normSq z : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_mul]
  rw [hz, Complex.ofReal_re]
  exact mul_nonneg (div_nonneg (le_of_lt (symWeight_pos l a.val))
    (le_of_lt (symWeight_pos l b.val))) (Complex.normSq_nonneg z)

end SpherePacking4DC36a

end
