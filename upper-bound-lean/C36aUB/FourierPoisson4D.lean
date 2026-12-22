module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
import C36aUB.Cert.SinEvalP3Data


@[expose] public section

noncomputable section

namespace SpherePacking4DC36a

open scoped BigOperators
open Polynomial

def risingChoose (A : ℝ) : ℕ → ℝ
  | 0 => 1
  | m + 1 => risingChoose A m * (A + (m : ℝ)) / ((m + 1 : ℕ) : ℝ)

theorem risingChoose_succ_mul (A : ℝ) (m : ℕ) :
    ((m + 1 : ℕ) : ℝ) * risingChoose A (m + 1) = (A + (m : ℝ)) * risingChoose A m := by
  rw [risingChoose]
  have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  field_simp [hne]

theorem risingChoose_vandermonde (A B : ℝ) (m : ℕ) :
    (∑ u ∈ Finset.range (m + 1), risingChoose A u * risingChoose B (m - u)) =
      risingChoose (A + B) m := by
  induction m with
  | zero => simp [risingChoose]
  | succ m ih =>
    have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    apply mul_left_cancel₀ hne
    rw [risingChoose_succ_mul, ← ih, Finset.mul_sum, Finset.mul_sum]
    have hsplit :
        (∑ u ∈ Finset.range (m + 2),
            ((m + 1 : ℕ) : ℝ) * (risingChoose A u * risingChoose B (m + 1 - u))) =
          (∑ u ∈ Finset.range (m + 2),
              ((u : ℝ) * risingChoose A u) * risingChoose B (m + 1 - u)) +
          (∑ u ∈ Finset.range (m + 2),
              risingChoose A u * (((m + 1 - u : ℕ) : ℝ) * risingChoose B (m + 1 - u))) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro u hu
      have hule : u ≤ m + 1 := Nat.le_of_lt_succ (Finset.mem_range.mp hu)
      have hcast : ((m + 1 - u : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) - (u : ℝ) := by
        rw [Nat.cast_sub hule]
      rw [hcast]
      ring
    have hsum1 :
        (∑ u ∈ Finset.range (m + 2),
            ((u : ℝ) * risingChoose A u) * risingChoose B (m + 1 - u)) =
          ∑ v ∈ Finset.range (m + 1),
            (A + (v : ℝ)) * (risingChoose A v * risingChoose B (m - v)) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero]
      apply Finset.sum_congr rfl
      intro v _
      have hsub : m + 1 - (v + 1) = m - v := by omega
      rw [hsub, risingChoose_succ_mul]
      ring
    have hsum2 :
        (∑ u ∈ Finset.range (m + 2),
            risingChoose A u * (((m + 1 - u : ℕ) : ℝ) * risingChoose B (m + 1 - u))) =
          ∑ v ∈ Finset.range (m + 1),
            (B + ((m - v : ℕ) : ℝ)) * (risingChoose A v * risingChoose B (m - v)) := by
      rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero]
      apply Finset.sum_congr rfl
      intro v hv
      have hvle : v ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hv)
      have hsub : m + 1 - v = (m - v) + 1 := by omega
      rw [hsub, risingChoose_succ_mul]
      ring
    rw [hsplit, hsum1, hsum2, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v hv
    have hvle : v ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hv)
    have hcast : ((m - v : ℕ) : ℝ) = (m : ℝ) - (v : ℝ) := Nat.cast_sub hvle
    rw [hcast]
    ring

def laguerre (α : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1),
    (-1 : ℝ) ^ j * risingChoose (α + (j : ℝ) + 1) (k - j) * t ^ j / (j.factorial : ℝ)

theorem laguerre_zero (α t : ℝ) : laguerre α 0 t = 1 := by
  simp [laguerre, risingChoose]

theorem laguerre_one (α t : ℝ) : laguerre α 1 t = 1 + α - t := by
  simp [laguerre, Finset.sum_range_succ, risingChoose]
  ring

theorem laguerre_add (α β : ℝ) (k : ℕ) (x y : ℝ) :
    laguerre (α + β + 1) k (x + y) =
      ∑ a ∈ Finset.range (k + 1), laguerre α a x * laguerre β (k - a) y := by
  let T : Finset (ℕ × ℕ) := (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter (fun p => p.1 + p.2 ≤ k)
  have hLHS :
      laguerre (α + β + 1) k (x + y) =
        ∑ p ∈ T, (-1 : ℝ) ^ (p.1 + p.2) *
          risingChoose (α + β + (p.1 + p.2 : ℕ) + 2) (k - (p.1 + p.2)) *
          (x ^ p.1 / (p.1.factorial : ℝ)) * (y ^ p.2 / (p.2.factorial : ℝ)) := by
    unfold laguerre
    have hbin : ∀ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ j * risingChoose (α + β + 1 + (j : ℝ) + 1) (k - j) * (x + y) ^ j / (j.factorial : ℝ) =
          ∑ r ∈ Finset.range (j + 1),
            (-1 : ℝ) ^ (r + (j - r)) *
              risingChoose (α + β + ((r + (j - r) : ℕ) : ℝ) + 2) (k - (r + (j - r))) *
              (x ^ r / (r.factorial : ℝ)) * (y ^ (j - r) / ((j - r).factorial : ℝ)) := by
      intro j _
      rw [add_pow, Finset.mul_sum]
      simp only [div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r hr
      have hrj : r ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
      have hsum_eq : r + (j - r) = j := Nat.add_sub_of_le hrj
      rw [hsum_eq]
      have hfac : (j.choose r : ℝ) * (r.factorial : ℝ) * ((j - r).factorial : ℝ) = (j.factorial : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hrj
      have hj0 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      have hr0 : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
      have hsr0 : ((j - r).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j - r))
      rw [show α + β + 1 + (j : ℝ) + 1 = α + β + (j : ℝ) + 2 by ring]
      have hcoeff_eq :
          (j.choose r : ℝ) / (j.factorial : ℝ) =
            1 / ((r.factorial : ℝ) * ((j - r).factorial : ℝ)) := by
        field_simp [hj0, hr0, hsr0]
        linarith [hfac]
      calc
        (-1 : ℝ) ^ j * risingChoose (α + β + (j : ℝ) + 2) (k - j) *
            (x ^ r * y ^ (j - r) * (j.choose r : ℝ)) * (j.factorial : ℝ)⁻¹
          = (-1 : ℝ) ^ j * risingChoose (α + β + (j : ℝ) + 2) (k - j) * x ^ r * y ^ (j - r) *
              ((j.choose r : ℝ) / (j.factorial : ℝ)) := by ring
        _ = (-1 : ℝ) ^ j * risingChoose (α + β + (j : ℝ) + 2) (k - j) * x ^ r * y ^ (j - r) *
              (1 / ((r.factorial : ℝ) * ((j - r).factorial : ℝ))) := by rw [hcoeff_eq]
        _ = (-1 : ℝ) ^ j * risingChoose (α + β + (j : ℝ) + 2) (k - j) *
              (x ^ r / (r.factorial : ℝ)) * (y ^ (j - r) / ((j - r).factorial : ℝ)) := by ring
    rw [Finset.sum_congr rfl hbin]
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun q _ => (q.2, q.1 - q.2)) ?_ ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_range] at hq
      simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      refine ⟨⟨by omega, by omega⟩, by omega⟩
    · intro q₁ hq₁ q₂ hq₂ heq
      simp only [Finset.mem_sigma, Finset.mem_range] at hq₁ hq₂
      simp only [Prod.mk.injEq] at heq
      have h1 : q₁.1 = q₂.1 := by omega
      exact Sigma.ext h1 (heq_of_eq heq.1)
    · intro p hp
      simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      refine ⟨⟨p.1 + p.2, p.1⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_range]
        exact ⟨by omega, by omega⟩
      · simp
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_range] at hq
      rfl
  have hRHS :
      (∑ a ∈ Finset.range (k + 1), laguerre α a x * laguerre β (k - a) y) =
        ∑ p ∈ T, (-1 : ℝ) ^ (p.1 + p.2) *
          (∑ u ∈ Finset.range (k - (p.1 + p.2) + 1),
            risingChoose (α + (p.1 : ℝ) + 1) u *
              risingChoose (β + (p.2 : ℝ) + 1) (k - (p.1 + p.2) - u)) *
          (x ^ p.1 / (p.1.factorial : ℝ)) * (y ^ p.2 / (p.2.factorial : ℝ)) := by
    have hstep1 :
        (∑ a ∈ Finset.range (k + 1), laguerre α a x * laguerre β (k - a) y) =
          ∑ a ∈ Finset.range (k + 1), ∑ r ∈ Finset.range (a + 1), ∑ s ∈ Finset.range (k - a + 1),
            ((-1 : ℝ) ^ (r + s) *
              (risingChoose (α + (r : ℝ) + 1) (a - r) *
                risingChoose (β + (s : ℝ) + 1) (k - a - s)) *
              (x ^ r / (r.factorial : ℝ)) * (y ^ s / (s.factorial : ℝ))) := by
      apply Finset.sum_congr rfl; intro a _
      unfold laguerre
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro r _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro s _
      rw [pow_add]
      ring
    rw [hstep1]
    let S1 : Finset ((ℕ × ℕ) × ℕ) :=
      ((Finset.range (k + 1) ×ˢ Finset.range (k + 1)) ×ˢ Finset.range (k + 1)).filter
        (fun q => q.1.2 ≤ q.1.1 ∧ q.2 ≤ k - q.1.1)
    have hL :
        (∑ a ∈ Finset.range (k + 1), ∑ r ∈ Finset.range (a + 1), ∑ s ∈ Finset.range (k - a + 1),
            ((-1 : ℝ) ^ (r + s) *
              (risingChoose (α + (r : ℝ) + 1) (a - r) *
                risingChoose (β + (s : ℝ) + 1) (k - a - s)) *
              (x ^ r / (r.factorial : ℝ)) * (y ^ s / (s.factorial : ℝ)))) =
          ∑ q ∈ S1,
            ((-1 : ℝ) ^ (q.1.2 + q.2) *
              (risingChoose (α + (q.1.2 : ℝ) + 1) (q.1.1 - q.1.2) *
                risingChoose (β + (q.2 : ℝ) + 1) (k - q.1.1 - q.2)) *
              (x ^ q.1.2 / (q.1.2.factorial : ℝ)) * (y ^ q.2 / (q.2.factorial : ℝ))) := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun q _ => ((q.1.1, q.1.2), q.2)) ?_ ?_ ?_ ?_
      · intro q hq
        simp only [Finset.mem_sigma, Finset.mem_range] at hq
        simp only [S1, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega, by omega⟩
      · intro q₁ _ q₂ _ heq
        simp only [Prod.mk.injEq] at heq
        rcases q₁ with ⟨⟨a₁, r₁⟩, s₁⟩
        rcases q₂ with ⟨⟨a₂, r₂⟩, s₂⟩
        simp only at heq
        rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩
        rfl
      · intro q hq
        simp only [S1, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
        refine ⟨⟨⟨q.1.1, q.1.2⟩, q.2⟩, ?_, rfl⟩
        simp only [Finset.mem_sigma, Finset.mem_range]
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    have hR :
        (∑ p ∈ T, (-1 : ℝ) ^ (p.1 + p.2) *
            (∑ u ∈ Finset.range (k - (p.1 + p.2) + 1),
              risingChoose (α + (p.1 : ℝ) + 1) u *
                risingChoose (β + (p.2 : ℝ) + 1) (k - (p.1 + p.2) - u)) *
            (x ^ p.1 / (p.1.factorial : ℝ)) * (y ^ p.2 / (p.2.factorial : ℝ))) =
          ∑ q ∈ S1,
            ((-1 : ℝ) ^ (q.1.2 + q.2) *
              (risingChoose (α + (q.1.2 : ℝ) + 1) (q.1.1 - q.1.2) *
                risingChoose (β + (q.2 : ℝ) + 1) (k - q.1.1 - q.2)) *
              (x ^ q.1.2 / (q.1.2.factorial : ℝ)) * (y ^ q.2 / (q.2.factorial : ℝ))) := by
      have hpush :
          (∑ p ∈ T, (-1 : ℝ) ^ (p.1 + p.2) *
              (∑ u ∈ Finset.range (k - (p.1 + p.2) + 1),
                risingChoose (α + (p.1 : ℝ) + 1) u *
                  risingChoose (β + (p.2 : ℝ) + 1) (k - (p.1 + p.2) - u)) *
              (x ^ p.1 / (p.1.factorial : ℝ)) * (y ^ p.2 / (p.2.factorial : ℝ))) =
            ∑ p ∈ T, ∑ u ∈ Finset.range (k - (p.1 + p.2) + 1),
              ((-1 : ℝ) ^ (p.1 + p.2) *
                (risingChoose (α + (p.1 : ℝ) + 1) u *
                  risingChoose (β + (p.2 : ℝ) + 1) (k - (p.1 + p.2) - u)) *
                (x ^ p.1 / (p.1.factorial : ℝ)) * (y ^ p.2 / (p.2.factorial : ℝ))) := by
        apply Finset.sum_congr rfl; intro p _
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      rw [hpush, Finset.sum_sigma']
      refine Finset.sum_bij (fun q _ => ((q.1.1 + q.2, q.1.1), q.1.2)) ?_ ?_ ?_ ?_
      · intro q hq
        simp only [Finset.mem_sigma, T, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
        simp only [S1, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega, by omega⟩
      · intro q₁ _ q₂ _ heq
        simp only [Prod.mk.injEq] at heq
        rcases q₁ with ⟨⟨r₁, s₁⟩, u₁⟩
        rcases q₂ with ⟨⟨r₂, s₂⟩, u₂⟩
        simp only at heq
        have hu : u₁ = u₂ := by omega
        subst hu
        rcases heq with ⟨⟨_, rfl⟩, rfl⟩
        rfl
      · intro q hq
        simp only [S1, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
        refine ⟨⟨(q.1.2, q.2), q.1.1 - q.1.2⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, T, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
        · ext <;> dsimp; omega
      · intro q hq
        simp only [Finset.mem_sigma, T, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
        have h1 : q.1.1 + q.2 - q.1.1 = q.2 := by omega
        have h2 : k - (q.1.1 + q.2) - q.1.2 = k - (q.1.1 + q.1.2) - q.2 := by omega
        rw [h1, h2]
    rw [hL, ← hR]
  rw [hLHS, hRHS]
  apply Finset.sum_congr rfl
  intro p _
  rw [risingChoose_vandermonde]
  have hcast : (α + (p.1 : ℝ) + 1) + (β + (p.2 : ℝ) + 1) = α + β + ((p.1 + p.2 : ℕ) : ℝ) + 2 := by
    push_cast; ring
  rw [hcast]

theorem laguerre_one_four_vars (k : ℕ) (t₀ t₁ t₂ t₃ : ℝ) :
    laguerre 1 k (t₀ + t₁ + t₂ + t₃) =
      ∑ p ∈ Finset.range (k + 1),
        ∑ a ∈ Finset.range (p + 1),
          ∑ c ∈ Finset.range (k - p + 1),
            laguerre (-(1 / 2 : ℝ)) a t₀ * laguerre (-(1 / 2 : ℝ)) (p - a) t₁ *
              laguerre (-(1 / 2 : ℝ)) c t₂ * laguerre (-(1 / 2 : ℝ)) (k - p - c) t₃ := by
  have h01 : (1 : ℝ) = (0 : ℝ) + (0 : ℝ) + 1 := by ring
  have hm : (0 : ℝ) = -(1 / 2 : ℝ) + -(1 / 2 : ℝ) + 1 := by ring
  rw [show t₀ + t₁ + t₂ + t₃ = (t₀ + t₁) + (t₂ + t₃) by ring, h01, laguerre_add]
  apply Finset.sum_congr rfl; intro p _
  rw [hm, laguerre_add, laguerre_add, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro c _
  ring

def hermitePoly : ℕ → Polynomial ℝ
  | 0 => 1
  | n + 1 => C (4 * Real.pi) * X * hermitePoly n - Polynomial.derivative (hermitePoly n)

theorem hermitePoly_deriv (n : ℕ) :
    Polynomial.derivative (hermitePoly (n + 1)) =
      C (4 * Real.pi * ((n + 1 : ℕ) : ℝ)) * hermitePoly n := by
  induction n with
  | zero =>
    simp [hermitePoly, Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X]
  | succ n ih =>
    have hdef : hermitePoly (n + 2) =
        C (4 * Real.pi) * X * hermitePoly (n + 1) - Polynomial.derivative (hermitePoly (n + 1)) := rfl
    rw [hdef, Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_mul,
      Polynomial.derivative_C, Polynomial.derivative_X, ih,
      Polynomial.derivative_mul, Polynomial.derivative_C]
    have hstep : hermitePoly (n + 1) =
        C (4 * Real.pi) * X * hermitePoly n - Polynomial.derivative (hermitePoly n) := rfl
    rw [hstep]
    simp only [zero_mul, zero_add, mul_one, Nat.cast_add, Nat.cast_one, map_mul, map_add, map_one]
    ring

theorem hermitePoly_succ_succ (n : ℕ) :
    hermitePoly (n + 2) =
      C (4 * Real.pi) * X * hermitePoly (n + 1) -
        C (4 * Real.pi * ((n + 1 : ℕ) : ℝ)) * hermitePoly n := by
  change C (4 * Real.pi) * X * hermitePoly (n + 1) - Polynomial.derivative (hermitePoly (n + 1)) = _
  rw [hermitePoly_deriv]

theorem laguerre_succ_succ (α : ℝ) (k : ℕ) (t : ℝ) :
    ((k + 2 : ℕ) : ℝ) * laguerre α (k + 2) t =
      (2 * (k : ℝ) + 3 + α - t) * laguerre α (k + 1) t -
        ((k : ℝ) + 1 + α) * laguerre α k t := by
  unfold laguerre
  have h1 :
      (2 * (k : ℝ) + 3 + α - t) *
        (∑ j ∈ Finset.range (k + 2),
          (-1 : ℝ) ^ j * risingChoose (α + (j : ℝ) + 1) (k + 1 - j) * t ^ j / (j.factorial : ℝ)) =
      (∑ j ∈ Finset.range (k + 2),
          (2 * (k : ℝ) + 3 + α) *
            ((-1 : ℝ) ^ j * risingChoose (α + (j : ℝ) + 1) (k + 1 - j) * t ^ j / (j.factorial : ℝ))) +
      (∑ j ∈ Finset.range (k + 2),
          (-1 : ℝ) ^ (j + 1) * ((j + 1 : ℕ) : ℝ) *
            risingChoose (α + (j : ℝ) + 1) (k + 1 - j) * t ^ (j + 1) / ((j + 1).factorial : ℝ)) := by
    rw [sub_mul, Finset.mul_sum, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl; intro j _
    rw [Nat.factorial_succ, Nat.cast_mul]
    have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
    have hfj : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    rw [pow_succ, pow_succ]
    field_simp [hj1, hfj]
  rw [Finset.mul_sum, h1, Finset.mul_sum]
  have hA :
      (∑ j ∈ Finset.range (k + 2),
          (2 * (k : ℝ) + 3 + α) *
            ((-1 : ℝ) ^ j * risingChoose (α + (j : ℝ) + 1) (k + 1 - j) * t ^ j / (j.factorial : ℝ))) =
        ∑ j ∈ Finset.range (k + 3),
          if j ≤ k + 1 then
            (2 * (k : ℝ) + 3 + α) *
              ((-1 : ℝ) ^ j * risingChoose (α + (j : ℝ) + 1) (k + 1 - j) * t ^ j / (j.factorial : ℝ))
          else 0 := by
    conv_rhs => rw [Finset.sum_range_succ]
    simp only [show ¬(k + 2 ≤ k + 1) by omega, ↓reduceIte, add_zero]
    apply Finset.sum_congr rfl; intro j hj
    have hle : j ≤ k + 1 := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    simp only [hle, ↓reduceIte]
  have hB :
      (∑ j ∈ Finset.range (k + 2),
          (-1 : ℝ) ^ (j + 1) * ((j + 1 : ℕ) : ℝ) *
            risingChoose (α + (j : ℝ) + 1) (k + 1 - j) * t ^ (j + 1) / ((j + 1).factorial : ℝ)) =
        ∑ j ∈ Finset.range (k + 3),
          if 1 ≤ j then
            (-1 : ℝ) ^ j * (j : ℝ) *
              risingChoose (α + ((j - 1 : ℕ) : ℝ) + 1) (k + 2 - j) * t ^ j / (j.factorial : ℝ)
          else 0 := by
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [show ¬(1 ≤ 0) by omega, ↓reduceIte, add_zero]
    apply Finset.sum_congr rfl; intro j _
    simp only [show 1 ≤ j + 1 by omega, ↓reduceIte, Nat.add_sub_cancel,
      show k + 2 - (j + 1) = k + 1 - j by omega]
  have hC :
      (∑ j ∈ Finset.range (k + 1),
          ((k : ℝ) + 1 + α) *
            ((-1 : ℝ) ^ j * risingChoose (α + (j : ℝ) + 1) (k - j) * t ^ j / (j.factorial : ℝ))) =
        ∑ j ∈ Finset.range (k + 3),
          if j ≤ k then
            ((k : ℝ) + 1 + α) *
              ((-1 : ℝ) ^ j * risingChoose (α + (j : ℝ) + 1) (k - j) * t ^ j / (j.factorial : ℝ))
          else 0 := by
    conv_rhs => rw [Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [show ¬(k + 2 ≤ k) by omega, show ¬(k + 1 ≤ k) by omega, ↓reduceIte, add_zero]
    apply Finset.sum_congr rfl; intro j hj
    have hle : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    simp only [hle, ↓reduceIte]
  rw [hA, hB, hC, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have hjle : j ≤ k + 2 := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  by_cases hj0 : j = 0
  · subst hj0
    simp only [Nat.zero_le, show ¬(1 ≤ 0) by omega, ↓reduceIte, Nat.sub_zero, Nat.cast_zero,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, add_zero, mul_one, one_mul]
    have h1r : ((k + 2 : ℕ) : ℝ) * risingChoose (α + 1) (k + 2) =
        (α + 1 + ((k + 1 : ℕ) : ℝ)) * risingChoose (α + 1) (k + 1) := risingChoose_succ_mul (α + 1) (k + 1)
    have h2r : ((k + 1 : ℕ) : ℝ) * risingChoose (α + 1) (k + 1) =
        (α + 1 + (k : ℝ)) * risingChoose (α + 1) k := risingChoose_succ_mul (α + 1) k
    push_cast at h1r h2r ⊢
    linear_combination h1r - h2r
  · have hj1 : 1 ≤ j := by omega
    by_cases hjk2 : j = k + 2
    · subst hjk2
      simp only [hj1, show ¬(k + 2 ≤ k + 1) by omega, show ¬(k + 2 ≤ k) by omega, ↓reduceIte,
        Nat.sub_self, zero_add, sub_zero, risingChoose]
      ring
    · by_cases hjk1 : j = k + 1
      · subst hjk1
        simp only [hj1, le_refl, show ¬(k + 1 ≤ k) by omega, ↓reduceIte, Nat.sub_self, sub_zero,
          show k + 2 - (k + 1) = 1 by omega, show k + 1 - 1 = k by omega]
        have hr1 : risingChoose (α + ((k + 1 : ℕ) : ℝ) + 1) 1 = α + (k : ℝ) + 2 := by
          simp [risingChoose]; ring
        have hr2 : risingChoose (α + (k : ℝ) + 1) 1 = α + (k : ℝ) + 1 := by
          simp [risingChoose]
        rw [hr1, hr2, show risingChoose (α + ((k + 1 : ℕ) : ℝ) + 1) 0 = 1 from rfl]
        push_cast
        ring
      · have hjk : j ≤ k := by omega
        have hjkp1 : j ≤ k + 1 := by omega
        simp only [hj1, hjk, hjkp1, ↓reduceIte]
        have hshift : ∀ (u : ℝ) (m : ℕ),
            ((m + 1 : ℕ) : ℝ) * risingChoose u (m + 1) = u * risingChoose (u + 1) m := by
          intro u m
          induction m with
          | zero => simp [risingChoose]
          | succ m ihm =>
            have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
            have h1 := risingChoose_succ_mul u (m + 1)
            have h2 := risingChoose_succ_mul (u + 1) m
            have : ((m + 1 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) * risingChoose u (m + 2)) =
                ((m + 1 : ℕ) : ℝ) * (u * risingChoose (u + 1) (m + 1)) := by
              rw [h1, ← mul_assoc, mul_comm ((m + 1 : ℕ) : ℝ), mul_assoc, ihm]
              push_cast at h2 ⊢
              linear_combination -u * h2
            exact mul_left_cancel₀ hne this
        have hm1 : k + 2 - j = (k + 1 - j) + 1 := by omega
        have hm2 : k + 1 - j = (k - j) + 1 := by omega
        have hjm1 : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by
          rw [Nat.cast_sub hj1]; push_cast; ring
        have hs1 := risingChoose_succ_mul (α + (j : ℝ) + 1) (k + 1 - j)
        have hs2 := risingChoose_succ_mul (α + (j : ℝ) + 1) (k - j)
        have hs3 := hshift (α + (j : ℝ)) (k + 1 - j)
        rw [← hm1] at hs1 hs3
        rw [← hm2] at hs2
        have hcj1 : ((k + 2 - j : ℕ) : ℝ) = (k : ℝ) + 2 - (j : ℝ) := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        have hcj2 : ((k + 1 - j : ℕ) : ℝ) = (k : ℝ) + 1 - (j : ℝ) := by
          rw [Nat.cast_sub hjkp1]; push_cast; ring
        have hcj3 : ((k - j : ℕ) : ℝ) = (k : ℝ) - (j : ℝ) := Nat.cast_sub hjk
        have hnz : (k : ℝ) + 2 - (j : ℝ) ≠ 0 := by
          have : (j : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hjk
          linarith
        have hmul_eq :
            ((k : ℝ) + 2 - (j : ℝ)) *
              (((k + 2 : ℕ) : ℝ) * risingChoose (α + (j : ℝ) + 1) (k + 2 - j)) =
            ((k : ℝ) + 2 - (j : ℝ)) *
              ((2 * (k : ℝ) + 3 + α) * risingChoose (α + (j : ℝ) + 1) (k + 1 - j) +
                (j : ℝ) * risingChoose (α + ((j - 1 : ℕ) : ℝ) + 1) (k + 2 - j) -
                ((k : ℝ) + 1 + α) * risingChoose (α + (j : ℝ) + 1) (k - j)) := by
          rw [add_assoc α ((j - 1 : ℕ) : ℝ) 1, hjm1]
          rw [hcj1, hcj2] at hs1
          rw [hcj2, hcj3] at hs2
          rw [hcj1] at hs3
          rw [show α + (j : ℝ) + 1 = (α + (j : ℝ)) + 1 by ring] at hs1 hs2 hs3 ⊢
          push_cast
          linear_combination ((k : ℝ) + 2) * hs1 - ((k : ℝ) + 2 - (j : ℝ)) * hs2 - (j : ℝ) * hs3
        have hcoeff := mul_left_cancel₀ hnz hmul_eq
        calc
          ((k + 2 : ℕ) : ℝ) *
              ((-1 : ℝ) ^ j * risingChoose (α + (j : ℝ) + 1) (k + 2 - j) * t ^ j / (j.factorial : ℝ))
            = ((-1 : ℝ) ^ j * t ^ j / (j.factorial : ℝ)) *
                (((k + 2 : ℕ) : ℝ) * risingChoose (α + (j : ℝ) + 1) (k + 2 - j)) := by ring
          _ = ((-1 : ℝ) ^ j * t ^ j / (j.factorial : ℝ)) *
                ((2 * (k : ℝ) + 3 + α) * risingChoose (α + (j : ℝ) + 1) (k + 1 - j) +
                  (j : ℝ) * risingChoose (α + ((j - 1 : ℕ) : ℝ) + 1) (k + 2 - j) -
                  ((k : ℝ) + 1 + α) * risingChoose (α + (j : ℝ) + 1) (k - j)) := by rw [hcoeff]
          _ = (2 * (k : ℝ) + 3 + α) *
                ((-1 : ℝ) ^ j * risingChoose (α + (j : ℝ) + 1) (k + 1 - j) * t ^ j / (j.factorial : ℝ)) +
              (-1 : ℝ) ^ j * (j : ℝ) *
                risingChoose (α + ((j - 1 : ℕ) : ℝ) + 1) (k + 2 - j) * t ^ j / (j.factorial : ℝ) -
              ((k : ℝ) + 1 + α) *
                ((-1 : ℝ) ^ j * risingChoose (α + (j : ℝ) + 1) (k - j) * t ^ j / (j.factorial : ℝ)) := by ring

theorem hermitePoly_even_eq_laguerre (a : ℕ) (x : ℝ) :
    (hermitePoly (2 * a)).eval x =
      (-1 : ℝ) ^ a * (8 * Real.pi) ^ a * (a.factorial : ℝ) *
        laguerre (-(1 / 2 : ℝ)) a (2 * Real.pi * x ^ 2) := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    match a with
    | 0 => simp [hermitePoly, laguerre_zero]
    | 1 =>
      simp only [show 2 * 1 = 2 by rfl, hermitePoly_succ_succ 0, laguerre_one]
      simp [hermitePoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      ring
    | n + 2 =>
      have h2 : 2 * (n + 2) = (2 * n + 2) + 2 := by omega
      have h1 : 2 * n + 2 = 2 * (n + 1) := by omega
      have h0 : 2 * n + 1 = (2 * n) + 1 := by omega
      have hrec2 := congrArg (Polynomial.eval x) (hermitePoly_succ_succ (2 * n + 2))
      have hrec1 := congrArg (Polynomial.eval x) (hermitePoly_succ_succ (2 * n + 1))
      have hrec0 := congrArg (Polynomial.eval x) (hermitePoly_succ_succ (2 * n))
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hrec2 hrec1 hrec0
      have hP : (hermitePoly (2 * (n + 2))).eval x =
          (16 * Real.pi ^ 2 * x ^ 2 - 4 * Real.pi * (4 * (n : ℝ) + 5)) * (hermitePoly (2 * (n + 1))).eval x -
            16 * Real.pi ^ 2 * (2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1) * (hermitePoly (2 * n)).eval x := by
        rw [h2, hrec2]
        rw [show 2 * n + 2 + 1 = (2 * n + 1) + 2 by omega, hrec1]
        rw [h1]
        have hstep : 4 * Real.pi * x * (hermitePoly (2 * n + 1)).eval x =
            (hermitePoly (2 * (n + 1))).eval x + 4 * Real.pi * ((2 * n + 1 : ℕ) : ℝ) * (hermitePoly (2 * n)).eval x := by
          rw [← h1]
          linarith [hrec0]
        push_cast at hstep ⊢
        linear_combination -(4 * Real.pi * (2 * (n : ℝ) + 2)) * hstep
      rw [hP, ih (n + 1) (by omega), ih n (by omega)]
      have hlag := laguerre_succ_succ (-(1 / 2 : ℝ)) n (2 * Real.pi * x ^ 2)
      rw [Nat.factorial_succ (n + 1), Nat.factorial_succ n, Nat.cast_mul, Nat.cast_mul]
      push_cast at hlag ⊢
      linear_combination -((-1 : ℝ) ^ n * (8 * Real.pi) ^ n * (n.factorial : ℝ) * (8 * Real.pi) ^ 2 * ((n : ℝ) + 1)) * hlag

end SpherePacking4DC36a

end
