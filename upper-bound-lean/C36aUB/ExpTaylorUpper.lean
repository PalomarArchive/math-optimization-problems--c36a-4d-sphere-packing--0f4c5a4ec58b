module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
import C36aUB.Cert.SinEvalP3Data


@[expose] public section

noncomputable section

namespace SpherePacking4DC36a

open scoped BigOperators

def altExp (m : ℕ) (y : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), (-y) ^ k / (k.factorial : ℝ)

def posExp (M : ℕ) (a : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (M + 1), a ^ k / (k.factorial : ℝ)

theorem altExp_zero_arg (m : ℕ) : altExp m 0 = 1 := by
  unfold altExp
  rw [Finset.sum_range_succ']
  simp

theorem posExp_pos (M : ℕ) {a : ℝ} (ha : 0 ≤ a) : 0 < posExp M a := by
  unfold posExp
  rw [Finset.sum_range_succ']
  have hrest : 0 ≤ ∑ k ∈ Finset.range M, a ^ (k + 1) / ((k + 1).factorial : ℝ) :=
    Finset.sum_nonneg (fun k _ => by positivity)
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
  linarith

theorem hasDerivAt_altExp (m : ℕ) (y : ℝ) :
    HasDerivAt (altExp (m + 1)) (-altExp m y) y := by
  have hterm : ∀ k ∈ Finset.range (m + 2),
      HasDerivAt (fun t : ℝ => (-t) ^ k / (k.factorial : ℝ))
        (if k = 0 then 0 else -((-y) ^ (k - 1) / ((k - 1).factorial : ℝ))) y := by
    intro k _
    cases k with
    | zero =>
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, ↓reduceIte]
      exact hasDerivAt_const y (1 : ℝ)
    | succ k' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hneg : HasDerivAt (fun t : ℝ => -t) (-1) y := (hasDerivAt_id y).neg
      have hpow : HasDerivAt (fun t : ℝ => (-t) ^ (k' + 1))
          (((k' + 1 : ℕ) : ℝ) * (-y) ^ k' * (-1)) y := hneg.pow (k' + 1)
      have hdiv := hpow.div_const (((k' + 1).factorial : ℝ))
      convert hdiv using 1
      rw [Nat.factorial_succ, Nat.cast_mul]
      have hk1 : ((k' + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k')
      have hfk : (k'.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k')
      field_simp [hk1, hfk]
  have hsum := HasDerivAt.fun_sum hterm
  change HasDerivAt (fun t : ℝ => ∑ k ∈ Finset.range (m + 2), (-t) ^ k / (k.factorial : ℝ))
    (-altExp m y) y
  convert hsum using 1
  unfold altExp
  conv_rhs => rw [Finset.sum_range_succ']
  simp

private theorem altExp_pair_bounds (K : ℕ) :
    (∀ y : ℝ, 0 ≤ y → Real.exp (-y) ≤ altExp (2 * K) y) ∧
    (∀ y : ℝ, 0 ≤ y → altExp (2 * K + 1) y ≤ Real.exp (-y)) := by
  induction K with
  | zero =>
    constructor
    · intro y hy
      simp [altExp, Real.exp_le_one_iff, hy]
    · intro y _hy
      simp [altExp, Finset.sum_range_succ]
      have h1 := Real.add_one_le_exp (-y)
      linarith
  | succ K ih =>
    have heven : ∀ y : ℝ, 0 ≤ y → Real.exp (-y) ≤ altExp (2 * (K + 1)) y := by
      let g : ℝ → ℝ := fun t => altExp (2 * K + 2) t - Real.exp (-t)
      have hderiv : ∀ t : ℝ, HasDerivAt g (Real.exp (-t) - altExp (2 * K + 1) t) t := by
        intro t
        have h1 := hasDerivAt_altExp (2 * K + 1) t
        have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-t)) t := by
          have := ((hasDerivAt_id t).neg).exp
          simpa using this
        have hsub := h1.sub h2
        convert hsub using 1
        ring
      have hmono : MonotoneOn g (Set.Ici (0 : ℝ)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · exact (continuous_iff_continuousAt.mpr (fun t => (hderiv t).continuousAt)).continuousOn
        · exact fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Ici] at ht
          rw [(hderiv t).deriv]
          linarith [ih.2 t (le_of_lt ht)]
      intro y hy
      have h0 : g 0 = 0 := by simp [g, altExp_zero_arg]
      have hle : g 0 ≤ g y := hmono (le_refl (0 : ℝ)) hy hy
      rw [h0] at hle
      have : 2 * (K + 1) = 2 * K + 2 := by omega
      rw [this]
      linarith [show g y = altExp (2 * K + 2) y - Real.exp (-y) from rfl]
    refine ⟨heven, ?_⟩
    let g2 : ℝ → ℝ := fun t => Real.exp (-t) - altExp (2 * (K + 1) + 1) t
    have hderiv2 : ∀ t : ℝ, HasDerivAt g2 (altExp (2 * (K + 1)) t - Real.exp (-t)) t := by
      intro t
      have h1 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-t)) t := by
        have := ((hasDerivAt_id t).neg).exp
        simpa using this
      have h2 := hasDerivAt_altExp (2 * (K + 1)) t
      have hsub := h1.sub h2
      convert hsub using 1
      ring
    have hmono2 : MonotoneOn g2 (Set.Ici (0 : ℝ)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (continuous_iff_continuousAt.mpr (fun t => (hderiv2 t).continuousAt)).continuousOn
      · exact fun t _ => (hderiv2 t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        rw [(hderiv2 t).deriv]
        linarith [heven t (le_of_lt ht)]
    intro y hy
    have h0 : g2 0 = 0 := by simp [g2, altExp_zero_arg]
    have hle : g2 0 ≤ g2 y := hmono2 (le_refl (0 : ℝ)) hy hy
    rw [h0] at hle
    linarith [show g2 y = Real.exp (-y) - altExp (2 * (K + 1) + 1) y from rfl]

theorem exp_neg_le_altExp_even (K : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    Real.exp (-y) ≤ altExp (2 * K) y :=
  (altExp_pair_bounds K).1 y hy

theorem exp_neg_le_inv_posExp (M : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    Real.exp (-a) ≤ (posExp M a)⁻¹ := by
  rw [Real.exp_neg]
  have hsum : posExp M a ≤ Real.exp a := Real.sum_le_exp_of_nonneg ha (M + 1)
  exact inv_anti₀ (posExp_pos M ha) hsum

theorem exp_neg_half_le (M K : ℕ) {s_a s : ℝ} (hsa : 0 ≤ s_a) (hle : s_a ≤ s) :
    Real.exp (-s / 2) ≤ (posExp M (s_a / 2))⁻¹ * altExp (2 * K) ((s - s_a) / 2) := by
  have hsplit : Real.exp (-s / 2) = Real.exp (-(s_a / 2)) * Real.exp (-((s - s_a) / 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hsplit]
  exact mul_le_mul
    (exp_neg_le_inv_posExp M (by linarith))
    (exp_neg_le_altExp_even K (by linarith))
    (le_of_lt (Real.exp_pos _))
    (le_of_lt (inv_pos.mpr (posExp_pos M (by linarith))))

end SpherePacking4DC36a

end
