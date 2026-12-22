module

public import C36aUB.ChebSOSCore
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
import C36aUB.LegendreS2PosDef


@[expose] public section

namespace SpherePacking4DC36a

abbrev IntTree : ℕ → Type
  | 0 => Int
  | k + 1 => IntTree k × IntTree k

def IntTree.zero : (k : ℕ) → IntTree k
  | 0 => 0
  | k + 1 => (IntTree.zero k, IntTree.zero k)

def IntTree.addAt : (k : ℕ) → IntTree k → ℕ → Int → IntTree k
  | 0, x, _, d => x + d
  | k + 1, p, idx, d =>
      if idx % 2 = 0 then (IntTree.addAt k p.1 (idx / 2) d, p.2)
      else (p.1, IntTree.addAt k p.2 (idx / 2) d)

def IntTree.constTerm : (k : ℕ) → IntTree k → Int
  | 0, x => x
  | k + 1, p => IntTree.constTerm k p.1

def IntTree.l1Nonzero : (k : ℕ) → IntTree k → Bool → Int
  | 0, _, true => 0
  | 0, x, false => x.natAbs
  | k + 1, p, skipZero => IntTree.l1Nonzero k p.1 skipZero + IntTree.l1Nonzero k p.2 false

def IntTree.eval : (k : ℕ) → IntTree k → (ℕ → ℝ) → ℝ
  | 0, x, f => (x : ℝ) * f 0
  | k + 1, p, f =>
      IntTree.eval k p.1 (fun j => f (2 * j)) + IntTree.eval k p.2 (fun j => f (2 * j + 1))

theorem IntTree.eval_zero (k : ℕ) (f : ℕ → ℝ) : IntTree.eval k (IntTree.zero k) f = 0 := by
  induction k generalizing f with
  | zero => simp [IntTree.zero, IntTree.eval]
  | succ k ih => simp [IntTree.zero, IntTree.eval, ih]

theorem IntTree.eval_addAt (k : ℕ) (t : IntTree k) (idx : ℕ) (hidx : idx < 2 ^ k)
    (d : Int) (f : ℕ → ℝ) :
    IntTree.eval k (IntTree.addAt k t idx d) f = IntTree.eval k t f + (d : ℝ) * f idx := by
  induction k generalizing idx f with
  | zero =>
    have h0 : idx = 0 := by simp only [pow_zero] at hidx; omega
    subst h0
    simp only [IntTree.addAt, IntTree.eval, Int.cast_add]
    ring
  | succ k ih =>
    have hhalf : idx / 2 < 2 ^ k := by
      rw [pow_succ] at hidx
      omega
    by_cases heven : idx % 2 = 0
    · simp only [IntTree.addAt, heven, ↓reduceIte, IntTree.eval]
      rw [ih t.1 (idx / 2) hhalf (fun j => f (2 * j))]
      have hidx_eq : 2 * (idx / 2) = idx := by omega
      rw [hidx_eq]
      ring
    · simp only [IntTree.addAt, heven, ↓reduceIte, IntTree.eval]
      rw [ih t.2 (idx / 2) hhalf (fun j => f (2 * j + 1))]
      have hidx_eq : 2 * (idx / 2) + 1 = idx := by omega
      rw [hidx_eq]
      ring

private theorem IntTree.eval_le_l1_all (k : ℕ) (t : IntTree k) (f : ℕ → ℝ)
    (hf : ∀ j : ℕ, |f j| ≤ 1) :
    IntTree.eval k t f ≤ (IntTree.l1Nonzero k t false : ℝ) := by
  induction k generalizing f with
  | zero =>
    simp only [IntTree.eval, IntTree.l1Nonzero, Int.cast_natCast]
    have habs : |(t : ℝ)| = (t.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have h1 : (t : ℝ) * f 0 ≤ |(t : ℝ) * f 0| := le_abs_self _
    have h2 : |(t : ℝ) * f 0| ≤ |(t : ℝ)| * 1 := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hf 0) (abs_nonneg _)
    linarith
  | succ k ih =>
    simp only [IntTree.eval, IntTree.l1Nonzero, Int.cast_add]
    have h1 := ih t.1 (fun j => f (2 * j)) (fun j => hf (2 * j))
    have h2 := ih t.2 (fun j => f (2 * j + 1)) (fun j => hf (2 * j + 1))
    linarith

theorem IntTree.eval_le_const_add_l1 (k : ℕ) (t : IntTree k) (f : ℕ → ℝ)
    (hf0 : f 0 = 1) (hf : ∀ j : ℕ, |f j| ≤ 1) :
    IntTree.eval k t f ≤ (IntTree.constTerm k t : ℝ) + (IntTree.l1Nonzero k t true : ℝ) := by
  induction k generalizing f with
  | zero =>
    simp only [IntTree.eval, IntTree.constTerm, IntTree.l1Nonzero, hf0, mul_one, Int.cast_zero,
      add_zero, le_refl]
  | succ k ih =>
    simp only [IntTree.eval, IntTree.constTerm, IntTree.l1Nonzero, Int.cast_add]
    have h1 := ih t.1 (fun j => f (2 * j)) (by simpa using hf0) (fun j => hf (2 * j))
    have h2 := IntTree.eval_le_l1_all k t.2 (fun j => f (2 * j + 1)) (fun j => hf (2 * j + 1))
    linarith

theorem IntTree.eval_le_zero_of_l1 (k : ℕ) (t : IntTree k)
    (hcheck : IntTree.constTerm k t + IntTree.l1Nonzero k t true ≤ 0)
    (f : ℕ → ℝ) (hf0 : f 0 = 1) (hf : ∀ j : ℕ, |f j| ≤ 1) :
    IntTree.eval k t f ≤ 0 := by
  have h1 := IntTree.eval_le_const_add_l1 k t f hf0 hf
  have h2 : (IntTree.constTerm k t : ℝ) + (IntTree.l1Nonzero k t true : ℝ) ≤ 0 := by
    have : ((IntTree.constTerm k t + IntTree.l1Nonzero k t true : Int) : ℝ) ≤ (0 : ℝ) := by
      exact_mod_cast hcheck
    simpa [Int.cast_add] using this
  linarith

theorem two_mul_chebT_mul_sym (a b : ℕ) (u : ℝ) :
    2 * chebT a u * chebT b u = chebT (a + b) u + chebT (if b ≤ a then a - b else b - a) u := by
  by_cases h : b ≤ a
  · simp only [h, ↓reduceIte]
    exact two_mul_chebT_mul h u
  · have hle : a ≤ b := by omega
    simp only [h, ↓reduceIte]
    rw [show 2 * chebT a u * chebT b u = 2 * chebT b u * chebT a u by ring,
      show a + b = b + a by omega]
    exact two_mul_chebT_mul hle u

end SpherePacking4DC36a
