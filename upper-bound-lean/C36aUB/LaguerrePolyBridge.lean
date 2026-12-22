module

public import C36aUB.FourierPoisson4D
public import C36aUB.ExpTaylorUpper
public import C36aUB.Laguerre1DSOS
public import C36aUB.Cheb1Accum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring


@[expose] public section

namespace SpherePacking4DC36a

open scoped BigOperators

theorem evalPoly1D_cons (c : Int) (rest : List Int) (y : ℝ) :
    evalPoly1D (c :: rest) y = (c : ℝ) + y * evalPoly1D rest y := by
  unfold evalPoly1D
  simp only [List.length_cons, Finset.sum_range_succ', pow_zero, mul_one,
    getInt, List.getD_cons_zero, List.getD_cons_succ, Finset.mul_sum]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl; intro k _
  rw [pow_succ']
  ring

theorem evalPoly1D_nil (y : ℝ) : evalPoly1D [] y = 0 := by
  simp [evalPoly1D]

def addPolyInt : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: addPolyInt p q

theorem evalPoly1D_addPolyInt (p q : List Int) (y : ℝ) :
    evalPoly1D (addPolyInt p q) y = evalPoly1D p y + evalPoly1D q y := by
  induction p generalizing q with
  | nil => simp [addPolyInt, evalPoly1D_nil]
  | cons a prest ih =>
    cases q with
    | nil => simp [addPolyInt, evalPoly1D_nil]
    | cons b qrest =>
      simp only [addPolyInt, evalPoly1D_cons, ih, Int.cast_add]
      ring

def scalePolyInt (c : Int) : List Int → List Int
  | [] => []
  | a :: rest => (c * a) :: scalePolyInt c rest

theorem evalPoly1D_scalePolyInt (c : Int) (p : List Int) (y : ℝ) :
    evalPoly1D (scalePolyInt c p) y = (c : ℝ) * evalPoly1D p y := by
  induction p with
  | nil => simp [scalePolyInt, evalPoly1D_nil]
  | cons a rest ih =>
    simp only [scalePolyInt, evalPoly1D_cons, ih, Int.cast_mul]
    ring

def mulAffinePolyInt (a b : Int) (p : List Int) : List Int :=
  addPolyInt (scalePolyInt a p) (0 :: scalePolyInt b p)

theorem evalPoly1D_mulAffinePolyInt (a b : Int) (p : List Int) (y : ℝ) :
    evalPoly1D (mulAffinePolyInt a b p) y = ((a : ℝ) + (b : ℝ) * y) * evalPoly1D p y := by
  unfold mulAffinePolyInt
  rw [evalPoly1D_addPolyInt, evalPoly1D_scalePolyInt, evalPoly1D_cons, evalPoly1D_scalePolyInt]
  simp only [Int.cast_zero, zero_add]
  ring

def laguerre1IntPoly : ℕ → List Int
  | 0 => [1]
  | 1 => [2, -1]
  | k + 2 =>
    let p1 := laguerre1IntPoly (k + 1)
    let p0 := laguerre1IntPoly k
    addPolyInt
      (mulAffinePolyInt (2 * (k : Int) + 4) (-1) p1)
      (scalePolyInt (-(((k : Int) + 1) * ((k : Int) + 2))) p0)

theorem evalPoly1D_laguerre1IntPoly (k : ℕ) (t : ℝ) :
    evalPoly1D (laguerre1IntPoly k) t = (k.factorial : ℝ) * laguerre 1 k t := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp [laguerre1IntPoly, evalPoly1D_cons, evalPoly1D_nil, laguerre_zero]
    | 1 => simp [laguerre1IntPoly, evalPoly1D_cons, evalPoly1D_nil, laguerre_one]; ring
    | n + 2 =>
      simp only [laguerre1IntPoly, evalPoly1D_addPolyInt, evalPoly1D_mulAffinePolyInt,
        evalPoly1D_scalePolyInt, ih (n + 1) (by omega), ih n (by omega)]
      have hrec := laguerre_succ_succ 1 n t
      rw [Nat.factorial_succ (n + 1), Nat.factorial_succ n, Nat.cast_mul, Nat.cast_mul]
      push_cast at hrec ⊢
      linear_combination -((n.factorial : ℝ) * ((n : ℝ) + 1)) * hrec

def polyComposeAffine (a b d : Int) : List Int → List Int
  | [] => []
  | [c] => [c]
  | c :: rest =>
    addPolyInt [c * d ^ rest.length] (mulAffinePolyInt a b (polyComposeAffine a b d rest))

theorem evalPoly1D_polyComposeAffine (a b d : Int) (hd : (d : ℝ) ≠ 0) (p : List Int) (y : ℝ) :
    evalPoly1D (polyComposeAffine a b d p) y =
      (d : ℝ) ^ (p.length - 1) * evalPoly1D p (((a : ℝ) + (b : ℝ) * y) / (d : ℝ)) := by
  induction p with
  | nil => simp [polyComposeAffine, evalPoly1D_nil]
  | cons c rest ih =>
    cases rest with
    | nil => simp [polyComposeAffine, evalPoly1D_cons, evalPoly1D_nil]
    | cons c2 rest2 =>
      simp only [polyComposeAffine, evalPoly1D_addPolyInt, evalPoly1D_mulAffinePolyInt,
        evalPoly1D_cons, evalPoly1D_nil, ih, List.length_cons, Nat.add_sub_cancel,
        Int.cast_mul, Int.cast_pow, mul_zero, add_zero]
      have hpow : (d : ℝ) ^ (rest2.length + 1) = (d : ℝ) * (d : ℝ) ^ rest2.length := by
        rw [pow_succ']
      rw [hpow]
      field_simp [hd]

def laguerre1CombIntPolyGo (N : ℕ) : ℕ → List Int → List Int
  | _, [] => []
  | k, c :: rest =>
    let scale : Int := c * ((N.factorial / k.factorial : ℕ) : Int)
    addPolyInt (scalePolyInt scale (laguerre1IntPoly k)) (laguerre1CombIntPolyGo N (k + 1) rest)

theorem evalPoly1D_laguerre1CombIntPolyGo (N k0 : ℕ) (cs : List Int)
    (hle : k0 + cs.length ≤ N + 1) (t : ℝ) :
    evalPoly1D (laguerre1CombIntPolyGo N k0 cs) t =
      (N.factorial : ℝ) * ∑ j ∈ Finset.range cs.length,
        (getInt cs j : ℝ) * laguerre 1 (k0 + j) t := by
  induction cs generalizing k0 with
  | nil => simp [laguerre1CombIntPolyGo, evalPoly1D_nil]
  | cons c rest ih =>
    simp only [List.length_cons] at hle ⊢
    simp only [laguerre1CombIntPolyGo, evalPoly1D_addPolyInt, evalPoly1D_scalePolyInt,
      evalPoly1D_laguerre1IntPoly, ih (k0 + 1) (by omega), Finset.sum_range_succ',
      getInt, List.getD_cons_zero, List.getD_cons_succ, add_zero]
    have hshift :
        (∑ j ∈ Finset.range rest.length, (rest.getD j 0 : ℝ) * laguerre 1 (k0 + 1 + j) t) =
        ∑ j ∈ Finset.range rest.length, (rest.getD j 0 : ℝ) * laguerre 1 (k0 + (j + 1)) t := by
      apply Finset.sum_congr rfl; intro j _
      rw [show k0 + 1 + j = k0 + (j + 1) by omega]
    rw [hshift]
    have hdiv : k0.factorial ∣ N.factorial := Nat.factorial_dvd_factorial (by omega)
    have hfac_eq : ((N.factorial / k0.factorial : ℕ) : ℝ) * (k0.factorial : ℝ) = (N.factorial : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel hdiv
    simp only [Int.cast_mul, Int.cast_natCast]
    linear_combination (c : ℝ) * laguerre 1 k0 t * hfac_eq

def laguerre1CombIntPoly (N : ℕ) (cs : List Int) : List Int :=
  laguerre1CombIntPolyGo N 0 cs

theorem evalPoly1D_laguerre1CombIntPoly (N : ℕ) (cs : List Int) (hle : cs.length ≤ N + 1) (t : ℝ) :
    evalPoly1D (laguerre1CombIntPoly N cs) t =
      (N.factorial : ℝ) * ∑ k ∈ Finset.range cs.length, (getInt cs k : ℝ) * laguerre 1 k t := by
  unfold laguerre1CombIntPoly
  simpa using evalPoly1D_laguerre1CombIntPolyGo N 0 cs (by omega) t

def chebTIntPoly : ℕ → List Int
  | 0 => [1]
  | 1 => [0, 1]
  | k + 2 => addPolyInt (mulAffinePolyInt 0 2 (chebTIntPoly (k + 1))) (scalePolyInt (-1) (chebTIntPoly k))

theorem evalPoly1D_chebTIntPoly (k : ℕ) (z : ℝ) :
    evalPoly1D (chebTIntPoly k) z = chebT k z := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp [chebTIntPoly, evalPoly1D_cons, evalPoly1D_nil, chebT]
    | 1 => simp [chebTIntPoly, evalPoly1D_cons, evalPoly1D_nil, chebT]
    | n + 2 =>
      simp only [chebTIntPoly, chebT, evalPoly1D_addPolyInt, evalPoly1D_mulAffinePolyInt,
        evalPoly1D_scalePolyInt, ih (n + 1) (by omega), ih n (by omega)]
      push_cast; ring

def cheb1ToPolyInt : List (ℕ × Int) → List Int
  | [] => []
  | (k, c) :: rest => addPolyInt (scalePolyInt c (chebTIntPoly k)) (cheb1ToPolyInt rest)

theorem evalPoly1D_cheb1ToPolyInt (q : List (ℕ × Int)) (z : ℝ) :
    evalPoly1D (cheb1ToPolyInt q) z = evalCheb1List q z := by
  induction q with
  | nil => simp [cheb1ToPolyInt, evalPoly1D_nil, evalCheb1List]
  | cons hd rest ih =>
    rcases hd with ⟨k, c⟩
    simp only [cheb1ToPolyInt, evalCheb1List, evalPoly1D_addPolyInt, evalPoly1D_scalePolyInt,
      evalPoly1D_chebTIntPoly, ih]

def altExpIntPolyGo (M : ℕ) : ℕ → List Int
  | 0 => [(M.factorial : Int)]
  | k + 1 =>
    let coeff : Int := (if (k + 1) % 2 = 1 then -1 else 1) * ((M.factorial / (k + 1).factorial : ℕ) : Int)
    altExpIntPolyGo M k ++ [coeff]

private theorem evalPoly1D_append (p q : List Int) (y : ℝ) :
    evalPoly1D (p ++ q) y = evalPoly1D p y + y ^ p.length * evalPoly1D q y := by
  induction p with
  | nil => simp [evalPoly1D_nil]
  | cons c rest ih =>
    simp only [List.cons_append, evalPoly1D_cons, ih, List.length_cons, pow_succ']
    ring

private theorem altExpIntPolyGo_length (M m : ℕ) : (altExpIntPolyGo M m).length = m + 1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [altExpIntPolyGo, ih]

theorem evalPoly1D_altExpIntPoly (M : ℕ) (y : ℝ) :
    evalPoly1D (altExpIntPolyGo M M) y = (M.factorial : ℝ) * altExp M y := by
  suffices h : ∀ m ≤ M, evalPoly1D (altExpIntPolyGo M m) y =
      (M.factorial : ℝ) * ∑ k ∈ Finset.range (m + 1), (-y) ^ k / (k.factorial : ℝ) by
    exact h M (le_refl M)
  intro m hm
  induction m with
  | zero => simp [altExpIntPolyGo, evalPoly1D_cons, evalPoly1D_nil]
  | succ m ih =>
    simp only [altExpIntPolyGo, evalPoly1D_append, ih (by omega), altExpIntPolyGo_length,
      evalPoly1D_cons, evalPoly1D_nil, Finset.sum_range_succ, mul_add, mul_zero, add_zero]
    congr 1
    have hdiv : (m + 1).factorial ∣ M.factorial := Nat.factorial_dvd_factorial hm
    have hfac_eq : ((M.factorial / (m + 1).factorial : ℕ) : ℝ) * (((m + 1).factorial : ℕ) : ℝ) =
        (M.factorial : ℝ) := by exact_mod_cast Nat.div_mul_cancel hdiv
    have hfac_ne : (((m + 1).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
    have hsign : ((if (m + 1) % 2 = 1 then (-1 : Int) else 1 : Int) : ℝ) * y ^ (m + 1) = (-y) ^ (m + 1) := by
      rw [neg_pow]
      by_cases hodd : (m + 1) % 2 = 1
      · simp only [hodd, ↓reduceIte, Int.cast_neg, Int.cast_one]
        have h1 : (-1 : ℝ) ^ (m + 1) = -1 := by
          obtain ⟨q, hq⟩ : ∃ q, m + 1 = 2 * q + 1 := ⟨(m + 1) / 2, by omega⟩
          rw [hq, pow_succ, pow_mul]; norm_num
        rw [h1]
      · simp only [hodd, ↓reduceIte, Int.cast_one]
        have h1 : (-1 : ℝ) ^ (m + 1) = 1 := by
          obtain ⟨q, hq⟩ : ∃ q, m + 1 = 2 * q := ⟨(m + 1) / 2, by omega⟩
          rw [hq, pow_mul]; norm_num
        rw [h1]
    simp only [Int.cast_mul, Int.cast_natCast]
    field_simp [hfac_ne]
    have hcomb :
        (((if (m + 1) % 2 = 1 then (-1 : Int) else 1 : Int) : ℝ) * y ^ (m + 1)) *
          (((M.factorial / (m + 1).factorial : ℕ) : ℝ) * (((m + 1).factorial : ℕ) : ℝ)) =
        (M.factorial : ℝ) * (-y) ^ (m + 1) := by
      rw [hsign, hfac_eq]; ring
    rw [← hcomb]
    ring

def checkPolyEqInt (p q : List Int) : Bool :=
  let n := max p.length q.length
  (List.range n).all (fun k => decide (getInt p k = getInt q k))

theorem evalPoly1D_eq_of_checkPolyEqInt {p q : List Int} (h : checkPolyEqInt p q = true) (y : ℝ) :
    evalPoly1D p y = evalPoly1D q y := by
  unfold checkPolyEqInt at h
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  let n := max p.length q.length
  have hpad : ∀ (r : List Int), r.length ≤ n →
      evalPoly1D r y = ∑ k ∈ Finset.range n, (getInt r k : ℝ) * y ^ k := by
    intro r hr
    unfold evalPoly1D
    refine Finset.sum_subset (Finset.range_mono hr) ?_
    intro k _ hkr
    have hkge : r.length ≤ k := by simp only [Finset.mem_range] at hkr; omega
    have hget : getInt r k = 0 := by
      unfold getInt
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hkge, Option.getD_none]
    simp [hget]
  rw [hpad p (le_max_left _ _), hpad q (le_max_right _ _)]
  apply Finset.sum_congr rfl; intro k hk
  rw [h k (Finset.mem_range.mp hk)]

end SpherePacking4DC36a
