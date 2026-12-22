module

public import C36aUB.ChebSOSCore
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
import C36aUB.PeriodicReduction


@[expose] public section

namespace SpherePacking4DC36a

open scoped BigOperators

def dotWeightedInt : List Int → List Int → List Int → Int → Int
  | x :: xs, y :: ys, d :: ds, acc => dotWeightedInt xs ys ds (acc + d * x * y)
  | _, _, _, acc => acc

theorem dotWeightedInt_eq_add (xs ys ds : List Int) (acc : Int) :
    dotWeightedInt xs ys ds acc = acc + dotWeightedInt xs ys ds 0 := by
  induction xs generalizing ys ds acc with
  | nil => simp [dotWeightedInt]
  | cons x xs ih =>
    cases ys with
    | nil => simp [dotWeightedInt]
    | cons y ys =>
      cases ds with
      | nil => simp [dotWeightedInt]
      | cons d ds =>
        simp only [dotWeightedInt, zero_add]
        rw [ih ys ds (acc + d * x * y), ih ys ds (d * x * y)]
        ring

theorem dotWeightedInt_eq_sum (xs ys ds : List Int) (m : ℕ)
    (hx : xs.length ≤ m) (hy : ys.length ≤ m) (hd : ds.length ≤ m) :
    (dotWeightedInt xs ys ds 0 : ℝ) =
      ∑ k ∈ Finset.range m, (getInt ds k : ℝ) * (getInt xs k : ℝ) * (getInt ys k : ℝ) := by
  induction m generalizing xs ys ds with
  | zero =>
    have hx0 : xs = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hx)
    subst hx0; simp [dotWeightedInt]
  | succ m ih =>
    rw [Finset.sum_range_succ']
    cases xs with
    | nil =>
      simp only [dotWeightedInt, Int.cast_zero, getInt, List.getD_nil, mul_zero, zero_mul, add_zero]
      symm; apply Finset.sum_eq_zero; intro k _; simp
    | cons x xs' =>
      cases ys with
      | nil =>
        simp only [dotWeightedInt, Int.cast_zero, getInt, List.getD_nil, mul_zero, add_zero]
        symm; apply Finset.sum_eq_zero; intro k _; simp
      | cons y ys' =>
        cases ds with
        | nil =>
          simp only [dotWeightedInt, Int.cast_zero, getInt, List.getD_nil, zero_mul, add_zero]
          symm; apply Finset.sum_eq_zero; intro k _; simp
        | cons d ds' =>
          simp only [dotWeightedInt, zero_add]
          rw [dotWeightedInt_eq_add xs' ys' ds' (d * x * y), Int.cast_add, Int.cast_mul, Int.cast_mul]
          have hx' : xs'.length ≤ m := by simp only [List.length_cons] at hx; omega
          have hy' : ys'.length ≤ m := by simp only [List.length_cons] at hy; omega
          have hd' : ds'.length ≤ m := by simp only [List.length_cons] at hd; omega
          rw [ih xs' ys' ds' hx' hy' hd']
          simp only [getInt, List.getD_cons_zero, List.getD_cons_succ]
          ring

theorem gram_LDLT_nonneg (n m : ℕ) (D : Fin m → ℝ) (hD : ∀ k, 0 ≤ D k)
    (L : Fin n → Fin m → ℝ) (v : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, v i * v j * (∑ k : Fin m, D k * L i k * L j k) := by
  have h : (∑ i : Fin n, ∑ j : Fin n, v i * v j * (∑ k : Fin m, D k * L i k * L j k)) =
      ∑ k : Fin m, D k * (∑ i : Fin n, v i * L i k) ^ 2 := by
    trans (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin m, D k * ((v i * L i k) * (v j * L j k)))
    · apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _; ring
    · calc
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin m, D k * ((v i * L i k) * (v j * L j k)))
          = ∑ p : Fin n × Fin n, ∑ k : Fin m, D k * ((v p.1 * L p.1 k) * (v p.2 * L p.2 k)) := by
              simp only [Fintype.sum_prod_type]
        _ = ∑ k : Fin m, ∑ p : Fin n × Fin n, D k * ((v p.1 * L p.1 k) * (v p.2 * L p.2 k)) :=
              Finset.sum_comm
        _ = ∑ k : Fin m, D k * ∑ i : Fin n, ∑ j : Fin n, (v i * L i k) * (v j * L j k) := by
              apply Finset.sum_congr rfl; intro k _
              rw [Finset.mul_sum]
              simp only [Fintype.sum_prod_type]
              apply Finset.sum_congr rfl; intro i _
              rw [Finset.mul_sum]
        _ = ∑ k : Fin m, D k * (∑ i : Fin n, v i * L i k) ^ 2 := by
              apply Finset.sum_congr rfl; intro k _
              congr 1
              rw [sq, Finset.sum_mul]
              apply Finset.sum_congr rfl; intro i _
              rw [Finset.mul_sum]
  rw [h]
  exact Finset.sum_nonneg (fun k _ => mul_nonneg (hD k) (sq_nonneg _))

def evalPoly1D (p : List Int) (y : ℝ) : ℝ :=
  ∑ k ∈ Finset.range p.length, (getInt p k : ℝ) * y ^ k

def hankelSumInt (n : ℕ) (Q : List (List Int)) (k : ℕ) : Int :=
  ∑ i ∈ Finset.range n,
    if i ≤ k ∧ k - i < n then getInt (Q.getD i []) (k - i) else 0

theorem quadForm_pow_eq_hankel (n : ℕ) (Q : List (List Int)) (y : ℝ) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        y ^ i * y ^ j * (getInt (Q.getD i []) j : ℝ)) =
      ∑ k ∈ Finset.range (2 * n), (hankelSumInt n Q k : ℝ) * y ^ k := by
  have h1 :
      (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
          y ^ i * y ^ j * (getInt (Q.getD i []) j : ℝ)) =
        ∑ p ∈ Finset.range n ×ˢ Finset.range n,
          (getInt (Q.getD p.1 []) p.2 : ℝ) * y ^ (p.1 + p.2) := by
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [pow_add]; ring
  rw [h1]
  have h2 :
      (∑ k ∈ Finset.range (2 * n), (hankelSumInt n Q k : ℝ) * y ^ k) =
        ∑ k ∈ Finset.range (2 * n), ∑ i ∈ Finset.range n,
          if i ≤ k ∧ k - i < n then (getInt (Q.getD i []) (k - i) : ℝ) * y ^ k else 0 := by
    apply Finset.sum_congr rfl; intro k _
    unfold hankelSumInt
    push_cast
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    split_ifs <;> simp
  rw [h2, Finset.sum_comm]
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl; intro i hi
  have hin : i < n := Finset.mem_range.mp hi
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun j _ => i + j) ?_ ?_ ?_ ?_
  · intro j hj
    have hjn : j < n := Finset.mem_range.mp hj
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by omega, by omega⟩
  · intro j₁ _ j₂ _ heq; omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    refine ⟨k - i, Finset.mem_range.mpr hk.2.2, by omega⟩
  · intro j _
    simp only [Nat.add_sub_cancel_left]

theorem evalPoly1D_nonneg_of_stieltjes {n : ℕ} {p : List Int} {Q0 Q1 : List (List Int)}
    (hlen : p.length = 2 * n)
    (hmatch : ∀ k ∈ Finset.range (2 * n),
      getInt p k = hankelSumInt n Q0 k + (if k = 0 then 0 else hankelSumInt n Q1 (k - 1)))
    (hQ0 : ∀ y : ℝ, 0 ≤ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      y ^ i * y ^ j * (getInt (Q0.getD i []) j : ℝ))
    (hQ1 : ∀ y : ℝ, 0 ≤ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      y ^ i * y ^ j * (getInt (Q1.getD i []) j : ℝ))
    (htop1 : hankelSumInt n Q1 (2 * n - 1) = 0)
    {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ evalPoly1D p y := by
  have heq : evalPoly1D p y =
      (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, y ^ i * y ^ j * (getInt (Q0.getD i []) j : ℝ)) +
      y * (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, y ^ i * y ^ j * (getInt (Q1.getD i []) j : ℝ)) := by
    rw [quadForm_pow_eq_hankel, quadForm_pow_eq_hankel]
    unfold evalPoly1D
    rw [hlen]
    have hshift :
        y * (∑ k ∈ Finset.range (2 * n), (hankelSumInt n Q1 k : ℝ) * y ^ k) =
          ∑ k ∈ Finset.range (2 * n),
            (if k = 0 then (0 : ℝ) else (hankelSumInt n Q1 (k - 1) : ℝ)) * y ^ k := by
      cases n with
      | zero => simp
      | succ n' =>
        have h2n : 2 * (n' + 1) = (2 * n' + 1) + 1 := by omega
        rw [h2n, Finset.mul_sum]
        conv_lhs => rw [Finset.sum_range_succ]
        conv_rhs => rw [Finset.sum_range_succ']
        have htop' : hankelSumInt (n' + 1) Q1 (2 * n' + 1) = 0 := by
          simpa [show 2 * (n' + 1) - 1 = 2 * n' + 1 by omega] using htop1
        simp only [htop', Int.cast_zero, zero_mul, mul_zero, add_zero, ↓reduceIte,
          Nat.succ_ne_zero, Nat.add_sub_cancel]
        apply Finset.sum_congr rfl; intro k _
        rw [pow_succ]; ring
    rw [hshift, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k hk
    rw [hmatch k hk]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · simp only [hk0, ↓reduceIte, Int.cast_add]; ring
  rw [heq]
  exact add_nonneg (hQ0 y) (mul_nonneg hy (hQ1 y))

def checkRowMatchWeighted (S : Int) (D r_i : List Int) : List (List Int) → List Int → Bool
  | [], [] => true
  | r_j :: lrest, q_ij :: qrest =>
    if dotWeightedInt r_i r_j D 0 == S * q_ij then checkRowMatchWeighted S D r_i lrest qrest else false
  | _, _ => false

def checkGramLDLTGo (S : Int) (D : List Int) (L0 : List (List Int)) :
    List (List Int) → List (List Int) → Bool
  | [], [] => true
  | r_i :: lrest, q_i :: qrest =>
    if checkRowMatchWeighted S D r_i L0 q_i then checkGramLDLTGo S D L0 lrest qrest else false
  | _, _ => false

def checkGramLDLT (S : Int) (D : List Int) (L Q : List (List Int)) : Bool :=
  decide (0 < S) && D.all (fun d => decide (0 ≤ d)) &&
    L.all (fun r => decide (r.length ≤ D.length)) && checkGramLDLTGo S D L L Q

private lemma checkRowMatchWeighted_sound (S : Int) (D r_i : List Int)
    (L : List (List Int)) (q_i : List Int)
    (hok : checkRowMatchWeighted S D r_i L q_i = true) :
    L.length = q_i.length ∧
      ∀ j : ℕ, j < L.length → dotWeightedInt r_i (L.getD j []) D 0 = S * q_i.getD j 0 := by
  induction L generalizing q_i with
  | nil =>
    cases q_i with
    | nil => exact ⟨rfl, fun j hj => by simp at hj⟩
    | cons _ _ => simp [checkRowMatchWeighted] at hok
  | cons r_j lrest ih =>
    cases q_i with
    | nil => simp [checkRowMatchWeighted] at hok
    | cons q_ij qrest =>
      simp only [checkRowMatchWeighted] at hok
      split at hok
      · rename_i heq
        have heq' : dotWeightedInt r_i r_j D 0 = S * q_ij := beq_iff_eq.mp heq
        obtain ⟨hlen, hall⟩ := ih qrest hok
        refine ⟨by simp [hlen], fun j hj => ?_⟩
        cases j with
        | zero => simpa using heq'
        | succ j' =>
          simp only [List.length_cons] at hj
          exact hall j' (Nat.lt_of_succ_lt_succ hj)
      · simp at hok

private lemma checkGramLDLTGo_sound (S : Int) (D : List Int) (L0 L Q : List (List Int))
    (hok : checkGramLDLTGo S D L0 L Q = true) :
    L.length = Q.length ∧
      ∀ i : ℕ, i < L.length →
        L0.length = (Q.getD i []).length ∧
        ∀ j : ℕ, j < L0.length →
          dotWeightedInt (L.getD i []) (L0.getD j []) D 0 = S * (Q.getD i []).getD j 0 := by
  induction L generalizing Q with
  | nil =>
    cases Q with
    | nil => exact ⟨rfl, fun i hi => by simp at hi⟩
    | cons _ _ => simp [checkGramLDLTGo] at hok
  | cons r_i lrest ih =>
    cases Q with
    | nil => simp [checkGramLDLTGo] at hok
    | cons q_i qrest =>
      simp only [checkGramLDLTGo] at hok
      split at hok
      · rename_i hrow
        obtain ⟨hlen, hall⟩ := ih qrest hok
        refine ⟨by simp [hlen], fun i hi => ?_⟩
        cases i with
        | zero => simpa using checkRowMatchWeighted_sound S D r_i L0 q_i hrow
        | succ i' =>
          simp only [List.length_cons] at hi
          exact hall i' (Nat.lt_of_succ_lt_succ hi)
      · simp at hok

theorem quadForm_nonneg_of_checkGramLDLT (S : Int) (D : List Int) (L Q : List (List Int))
    (hok : checkGramLDLT S D L Q = true) (v : ℕ → ℝ) :
    0 ≤ ∑ i ∈ Finset.range L.length, ∑ j ∈ Finset.range L.length,
      v i * v j * (getInt (Q.getD i []) j : ℝ) := by
  unfold checkGramLDLT at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  rcases hok with ⟨⟨⟨hSpos, hDnn⟩, hLlen⟩, hgo⟩
  obtain ⟨_, hentries⟩ := checkGramLDLTGo_sound S D L L Q hgo
  have hrow : ∀ i : Fin L.length, (L.getD i.val []).length ≤ D.length := by
    intro i
    have hmem : L.getD i.val [] ∈ L := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt, Option.getD_some]
      exact List.getElem_mem i.isLt
    exact hLlen _ hmem
  have hD_cast : ∀ k : Fin D.length, (0 : ℝ) ≤ (getInt D k.val : ℝ) := by
    intro k
    have hmem : D.getD k.val 0 ∈ D := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem k.isLt, Option.getD_some]
      exact List.getElem_mem k.isLt
    exact_mod_cast (hDnn _ hmem)
  have hS_real : (0 : ℝ) < (S : ℝ) := Int.cast_pos.mpr hSpos
  have hmul :
      (S : ℝ) * (∑ i ∈ Finset.range L.length, ∑ j ∈ Finset.range L.length,
          v i * v j * (getInt (Q.getD i []) j : ℝ)) =
      ∑ i : Fin L.length, ∑ j : Fin L.length,
        v i.val * v j.val *
          (∑ k : Fin D.length,
            (getInt D k.val : ℝ) * (getInt (L.getD i.val []) k.val : ℝ) * (getInt (L.getD j.val []) k.val : ℝ)) := by
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl; intro j _
    have hq := (hentries i.val i.isLt).2 j.val j.isLt
    have hq' : (S : ℝ) * (getInt (Q.getD i.val []) j.val : ℝ) =
        (dotWeightedInt (L.getD i.val []) (L.getD j.val []) D 0 : ℝ) := by
      unfold getInt
      rw [hq, Int.cast_mul]
    rw [dotWeightedInt_eq_sum _ _ D D.length (hrow i) (hrow j) (le_refl _),
        ← Fin.sum_univ_eq_sum_range] at hq'
    calc
      (S : ℝ) * (v i.val * v j.val * (getInt (Q.getD i.val []) j.val : ℝ))
        = v i.val * v j.val * ((S : ℝ) * (getInt (Q.getD i.val []) j.val : ℝ)) := by ring
      _ = v i.val * v j.val *
            ∑ k : Fin D.length,
              (getInt D k.val : ℝ) * (getInt (L.getD i.val []) k.val : ℝ) *
                (getInt (L.getD j.val []) k.val : ℝ) := by rw [hq']
  have hnn : 0 ≤ (S : ℝ) * (∑ i ∈ Finset.range L.length, ∑ j ∈ Finset.range L.length,
      v i * v j * (getInt (Q.getD i []) j : ℝ)) := by
    rw [hmul]
    exact gram_LDLT_nonneg L.length D.length
      (fun k => (getInt D k.val : ℝ)) hD_cast
      (fun i k => (getInt (L.getD i.val []) k.val : ℝ))
      (fun i => v i.val)
  exact nonneg_of_mul_nonneg_right hnn hS_real

def hankelSumListGo (n : ℕ) (Q : List (List Int)) (k : ℕ) : ℕ → Int → Int
  | 0, acc => acc
  | i + 1, acc =>
    let term := if i ≤ k ∧ k - i < n then getInt (Q.getD i []) (k - i) else 0
    hankelSumListGo n Q k i (acc + term)

private lemma hankelSumListGo_eq (n : ℕ) (Q : List (List Int)) (k m : ℕ) (acc : Int) :
    hankelSumListGo n Q k m acc =
      acc + ∑ i ∈ Finset.range m, if i ≤ k ∧ k - i < n then getInt (Q.getD i []) (k - i) else 0 := by
  induction m generalizing acc with
  | zero => simp [hankelSumListGo]
  | succ m ih =>
    simp only [hankelSumListGo, Finset.sum_range_succ]
    rw [ih]
    ring

def hankelSumList (n : ℕ) (Q : List (List Int)) (k : ℕ) : Int :=
  hankelSumListGo n Q k n 0

theorem hankelSumList_eq_hankelSumInt (n : ℕ) (Q : List (List Int)) (k : ℕ) :
    hankelSumList n Q k = hankelSumInt n Q k := by
  unfold hankelSumList hankelSumInt
  rw [hankelSumListGo_eq, zero_add]

def checkStieltjesMatch (n : ℕ) (p : List Int) (Q0 Q1 : List (List Int)) : Bool :=
  decide (p.length = 2 * n) &&
    decide (hankelSumList n Q1 (2 * n - 1) = 0) &&
    (List.range (2 * n)).all (fun k =>
      decide (getInt p k = hankelSumList n Q0 k + (if k = 0 then 0 else hankelSumList n Q1 (k - 1))))

theorem evalPoly1D_nonneg_of_checkStieltjes (n : ℕ) (p : List Int)
    (S0 S1 : Int) (D0 D1 : List Int) (L0 L1 Q0 Q1 : List (List Int))
    (hL0 : L0.length = n) (hL1 : L1.length = n)
    (hmatch : checkStieltjesMatch n p Q0 Q1 = true)
    (hQ0 : checkGramLDLT S0 D0 L0 Q0 = true)
    (hQ1 : checkGramLDLT S1 D1 L1 Q1 = true)
    {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ evalPoly1D p y := by
  unfold checkStieltjesMatch at hmatch
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hmatch
  rcases hmatch with ⟨⟨hlen, htop1⟩, hall⟩
  rw [hankelSumList_eq_hankelSumInt] at htop1
  refine @evalPoly1D_nonneg_of_stieltjes n p Q0 Q1 hlen ?_ ?_ ?_ htop1 y hy
  · intro k hk
    have hk' := hall k (Finset.mem_range.mp hk)
    simpa only [hankelSumList_eq_hankelSumInt] using hk'
  · intro z
    have := quadForm_nonneg_of_checkGramLDLT S0 D0 L0 Q0 hQ0 (fun i => z ^ i)
    rwa [hL0] at this
  · intro z
    have := quadForm_nonneg_of_checkGramLDLT S1 D1 L1 Q1 hQ1 (fun i => z ^ i)
    rwa [hL1] at this

end SpherePacking4DC36a
