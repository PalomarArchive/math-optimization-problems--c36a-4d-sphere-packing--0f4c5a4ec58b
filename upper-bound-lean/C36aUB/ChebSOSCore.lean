module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
import C36aUB.FourierPoisson4D


@[expose] public section

namespace SpherePacking4DC36a

open scoped BigOperators

def chebT : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, u => u
  | k + 2, u => 2 * u * chebT (k + 1) u - chebT k u

theorem chebT_cos (k : ℕ) (θ : ℝ) : chebT k (Real.cos θ) = Real.cos ((k : ℝ) * θ) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp [chebT]
    | 1 => simp [chebT]
    | n + 2 =>
      simp only [chebT, ih (n + 1) (by omega), ih n (by omega)]
      have h1 : (((n + 2 : ℕ) : ℝ)) * θ = (((n + 1 : ℕ) : ℝ)) * θ + θ := by push_cast; ring
      have h2 : (((n : ℕ) : ℝ)) * θ = (((n + 1 : ℕ) : ℝ)) * θ - θ := by push_cast; ring
      rw [h1, h2, Real.cos_add, Real.cos_sub]
      ring

theorem abs_chebT_le_one (k : ℕ) {u : ℝ} (hlo : -1 ≤ u) (hhi : u ≤ 1) :
    |chebT k u| ≤ 1 := by
  have hcos : Real.cos (Real.arccos u) = u := Real.cos_arccos hlo hhi
  rw [← hcos, chebT_cos]
  exact Real.abs_cos_le_one _

theorem two_mul_chebT_mul {a b : ℕ} (hba : b ≤ a) (u : ℝ) :
    2 * chebT a u * chebT b u = chebT (a + b) u + chebT (a - b) u := by
  induction b using Nat.strong_induction_on generalizing a with
  | ind b ih =>
    match b with
    | 0 => simp [chebT]; ring
    | 1 =>
      obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      simp only [chebT, Nat.add_sub_cancel]
      ring
    | m + 2 =>
      have h1 : m + 1 ≤ a := by omega
      have h2 : m ≤ a := by omega
      have h3 : m + 1 ≤ a + 1 := by omega
      have h4 : m ≤ a := by omega
      have ih1 := ih (m + 1) (by omega) h1
      have ih2 := ih m (by omega) h2
      have hstep : chebT (a + (m + 2)) u =
          2 * u * chebT (a + (m + 1)) u - chebT (a + m) u := by
        rw [show a + (m + 2) = (a + m) + 2 by omega, show a + (m + 1) = (a + m) + 1 by omega]
        rfl
      have hstep_sub : chebT (a - m) u =
          2 * u * chebT (a - (m + 1)) u - chebT (a - (m + 2)) u := by
        rw [show a - m = (a - (m + 2)) + 2 by omega, show a - (m + 1) = (a - (m + 2)) + 1 by omega]
        rfl
      have hcheb_m2 : chebT (m + 2) u = 2 * u * chebT (m + 1) u - chebT m u := rfl
      rw [hcheb_m2, hstep]
      linear_combination 2 * u * ih1 - ih2 - hstep_sub

def dotListInt : List Int → List Int → Int → Int
  | x :: xs, y :: ys, acc => dotListInt xs ys (acc + x * y)
  | _, _, acc => acc

theorem dotListInt_eq_add (xs ys : List Int) (acc : Int) :
    dotListInt xs ys acc = acc + dotListInt xs ys 0 := by
  induction xs generalizing ys acc with
  | nil => simp [dotListInt]
  | cons x xs ih =>
    cases ys with
    | nil => simp [dotListInt]
    | cons y ys =>
      simp only [dotListInt, zero_add]
      rw [ih ys (acc + x * y), ih ys (x * y)]
      ring

theorem dotListInt_comm (xs ys : List Int) :
    dotListInt xs ys 0 = dotListInt ys xs 0 := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [dotListInt]
  | cons x xs ih =>
    cases ys with
    | nil => simp [dotListInt]
    | cons y ys =>
      simp only [dotListInt, zero_add]
      rw [dotListInt_eq_add xs ys (x * y), dotListInt_eq_add ys xs (y * x), ih ys, Int.mul_comm]

def getInt (xs : List Int) (k : ℕ) : Int := xs.getD k 0

def checkRowMatch (r_i : List Int) : List (List Int) → List Int → Bool
  | [], [] => true
  | r_j :: lrest, q_ij :: qrest =>
    if dotListInt r_i r_j 0 == q_ij then checkRowMatch r_i lrest qrest else false
  | _, _ => false

def checkGramLLT (L Q : List (List Int)) : Bool :=
  let rec go : List (List Int) → List (List Int) → Bool
    | [], [] => true
    | r_i :: lrest, q_i :: qrest =>
      if checkRowMatch r_i L q_i then go lrest qrest else false
    | _, _ => false
  go L Q

def evalIntRow (xs : List Int) (v : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range xs.length, (getInt xs k : ℝ) * v k

theorem gram_LLT_nonneg (n m : ℕ) (L : Fin n → Fin m → ℝ) (v : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, v i * v j * (∑ k : Fin m, L i k * L j k) := by
  have h : (∑ i : Fin n, ∑ j : Fin n, v i * v j * (∑ k : Fin m, L i k * L j k)) =
      ∑ k : Fin m, (∑ i : Fin n, v i * L i k) ^ 2 := by
    trans (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin m, (v i * L i k) * (v j * L j k))
    · apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _
      ring
    · calc
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin m, (v i * L i k) * (v j * L j k))
          = ∑ p : Fin n × Fin n, ∑ k : Fin m, (v p.1 * L p.1 k) * (v p.2 * L p.2 k) := by
              simp only [Fintype.sum_prod_type]
        _ = ∑ k : Fin m, ∑ p : Fin n × Fin n, (v p.1 * L p.1 k) * (v p.2 * L p.2 k) :=
              Finset.sum_comm
        _ = ∑ k : Fin m, ∑ i : Fin n, ∑ j : Fin n, (v i * L i k) * (v j * L j k) := by
              apply Finset.sum_congr rfl; intro k _
              simp only [Fintype.sum_prod_type]
        _ = ∑ k : Fin m, (∑ i : Fin n, v i * L i k) ^ 2 := by
              apply Finset.sum_congr rfl; intro k _
              rw [sq, Finset.sum_mul]
              apply Finset.sum_congr rfl; intro i _
              rw [Finset.mul_sum]
  rw [h]
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

end SpherePacking4DC36a
