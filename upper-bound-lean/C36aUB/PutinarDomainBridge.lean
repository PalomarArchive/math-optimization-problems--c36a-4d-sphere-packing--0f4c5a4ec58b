module

public import C36aUB.ChebSOSCore
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
import C36aUB.HermiteFourier1D


@[expose] public section

namespace SpherePacking4DC36a

open scoped BigOperators

theorem abs_cheb3_le_one (a b c : ℕ) {u v t : ℝ}
    (hu1 : -1 ≤ u) (hu2 : u ≤ 1)
    (hv1 : -1 ≤ v) (hv2 : v ≤ 1)
    (ht1 : -1 ≤ t) (ht2 : t ≤ 1) :
    |chebT a u * chebT b v * chebT c t| ≤ 1 := by
  rw [abs_mul, abs_mul]
  have ha := abs_chebT_le_one a hu1 hu2
  have hb := abs_chebT_le_one b hv1 hv2
  have hc := abs_chebT_le_one c ht1 ht2
  have h1 : |chebT a u| * |chebT b v| ≤ 1 := by nlinarith [abs_nonneg (chebT a u), abs_nonneg (chebT b v)]
  nlinarith [abs_nonneg (chebT c t), mul_nonneg (abs_nonneg (chebT a u)) (abs_nonneg (chebT b v))]

def cheb3L1Int : List (ℕ × ℕ × ℕ × Int) → Int
  | [] => 0
  | (_, _, _, val) :: rest => val.natAbs + cheb3L1Int rest

def evalCheb3List (terms : List (ℕ × ℕ × ℕ × Int)) (u v t : ℝ) : ℝ :=
  match terms with
  | [] => 0
  | (a, b, c, val) :: rest =>
      (val : ℝ) * (chebT a u * chebT b v * chebT c t) + evalCheb3List rest u v t

theorem evalCheb3List_le_l1 (terms : List (ℕ × ℕ × ℕ × Int)) {u v t : ℝ}
    (hu1 : -1 ≤ u) (hu2 : u ≤ 1)
    (hv1 : -1 ≤ v) (hv2 : v ≤ 1)
    (ht1 : -1 ≤ t) (ht2 : t ≤ 1) :
    evalCheb3List terms u v t ≤ (cheb3L1Int terms : ℝ) := by
  induction terms with
  | nil => simp [evalCheb3List, cheb3L1Int]
  | cons hd rest ih =>
    rcases hd with ⟨a, b, c, val⟩
    simp only [evalCheb3List, cheb3L1Int, Int.cast_add, Int.cast_natCast]
    have hterm : (val : ℝ) * (chebT a u * chebT b v * chebT c t) ≤ (val.natAbs : ℝ) := by
      have habs : |(val : ℝ)| = (val.natAbs : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      have h1 : (val : ℝ) * (chebT a u * chebT b v * chebT c t) ≤
          |(val : ℝ) * (chebT a u * chebT b v * chebT c t)| := le_abs_self _
      have h2 : |(val : ℝ) * (chebT a u * chebT b v * chebT c t)| ≤ |(val : ℝ)| * 1 := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_cheb3_le_one a b c hu1 hu2 hv1 hv2 ht1 ht2) (abs_nonneg _)
      linarith
    linarith

theorem evalCheb3_le_zero_of_l1_margin (c₀ : Int) (terms : List (ℕ × ℕ × ℕ × Int))
    (hmargin : cheb3L1Int terms ≤ c₀) {u v t : ℝ}
    (hu1 : -1 ≤ u) (hu2 : u ≤ 1)
    (hv1 : -1 ≤ v) (hv2 : v ≤ 1)
    (ht1 : -1 ≤ t) (ht2 : t ≤ 1) :
    -(c₀ : ℝ) + evalCheb3List terms u v t ≤ 0 := by
  have h1 := evalCheb3List_le_l1 terms hu1 hu2 hv1 hv2 ht1 ht2
  have h2 : (cheb3L1Int terms : ℝ) ≤ (c₀ : ℝ) := Int.cast_le.mpr hmargin
  linarith

theorem dotListInt_eq_sum (xs ys : List Int) (m : ℕ) (hx : xs.length ≤ m) (hy : ys.length ≤ m) :
    (dotListInt xs ys 0 : ℝ) =
      ∑ k ∈ Finset.range m, (getInt xs k : ℝ) * (getInt ys k : ℝ) := by
  induction m generalizing xs ys with
  | zero =>
    have hx0 : xs = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hx)
    have hy0 : ys = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hy)
    subst hx0; subst hy0
    simp [dotListInt]
  | succ m ih =>
    rw [Finset.sum_range_succ']
    cases xs with
    | nil =>
      simp only [dotListInt, Int.cast_zero, getInt, List.getD_nil, zero_mul, add_zero]
      symm
      apply Finset.sum_eq_zero
      intro k _; simp
    | cons x xs' =>
      cases ys with
      | nil =>
        simp only [dotListInt, Int.cast_zero, getInt, List.getD_nil, mul_zero, add_zero]
        symm
        apply Finset.sum_eq_zero
        intro k _; simp
      | cons y ys' =>
        simp only [dotListInt, zero_add]
        rw [dotListInt_eq_add xs' ys' (x * y), Int.cast_add, Int.cast_mul]
        have hx' : xs'.length ≤ m := by simp only [List.length_cons] at hx; omega
        have hy' : ys'.length ≤ m := by simp only [List.length_cons] at hy; omega
        rw [ih xs' ys' hx' hy']
        simp only [getInt, List.getD_cons_zero, List.getD_cons_succ]
        ring

private lemma checkRowMatch_sound (r_i : List Int) (L : List (List Int)) (q_i : List Int)
    (hok : checkRowMatch r_i L q_i = true) :
    L.length = q_i.length ∧
      ∀ j : ℕ, j < L.length → dotListInt r_i (L.getD j []) 0 = q_i.getD j 0 := by
  induction L generalizing q_i with
  | nil =>
    cases q_i with
    | nil => exact ⟨rfl, fun j hj => by simp at hj⟩
    | cons _ _ => simp [checkRowMatch] at hok
  | cons r_j lrest ih =>
    cases q_i with
    | nil => simp [checkRowMatch] at hok
    | cons q_ij qrest =>
      simp only [checkRowMatch] at hok
      split at hok
      · rename_i heq
        have heq' : dotListInt r_i r_j 0 = q_ij := beq_iff_eq.mp heq
        obtain ⟨hlen, hall⟩ := ih qrest hok
        refine ⟨by simp [hlen], fun j hj => ?_⟩
        cases j with
        | zero => simpa using heq'
        | succ j' =>
          simp only [List.length_cons] at hj
          exact hall j' (Nat.lt_of_succ_lt_succ hj)
      · simp at hok

private lemma checkGramLLT_go_sound (L0 : List (List Int)) (L Q : List (List Int))
    (hok : checkGramLLT.go L0 L Q = true) :
    L.length = Q.length ∧
      ∀ i : ℕ, i < L.length →
        L0.length = (Q.getD i []).length ∧
        ∀ j : ℕ, j < L0.length →
          dotListInt (L.getD i []) (L0.getD j []) 0 = (Q.getD i []).getD j 0 := by
  induction L generalizing Q with
  | nil =>
    cases Q with
    | nil => exact ⟨rfl, fun i hi => by simp at hi⟩
    | cons _ _ => simp [checkGramLLT.go] at hok
  | cons r_i lrest ih =>
    cases Q with
    | nil => simp [checkGramLLT.go] at hok
    | cons q_i qrest =>
      simp only [checkGramLLT.go] at hok
      split at hok
      · rename_i hrow
        obtain ⟨hlen, hall⟩ := ih qrest hok
        refine ⟨by simp [hlen], fun i hi => ?_⟩
        cases i with
        | zero => simpa using checkRowMatch_sound r_i L0 q_i hrow
        | succ i' =>
          simp only [List.length_cons] at hi
          exact hall i' (Nat.lt_of_succ_lt_succ hi)
      · simp at hok

theorem checkGramLLT_go_append (L0 L1 L2 Q1 Q2 : List (List Int))
    (h1 : checkGramLLT.go L0 L1 Q1 = true)
    (h2 : checkGramLLT.go L0 L2 Q2 = true) :
    checkGramLLT.go L0 (L1 ++ L2) (Q1 ++ Q2) = true := by
  induction L1 generalizing Q1 with
  | nil =>
    cases Q1 with
    | nil => simpa using h2
    | cons _ _ => simp [checkGramLLT.go] at h1
  | cons r lrest ih =>
    cases Q1 with
    | nil => simp [checkGramLLT.go] at h1
    | cons q qrest =>
      simp only [List.cons_append, checkGramLLT.go] at h1 ⊢
      split at h1
      · rename_i hrow
        simp only [hrow, ↓reduceIte]
        exact ih qrest h1
      · simp at h1

def checkRowLens (L : List (List Int)) (m : ℕ) : Bool :=
  L.all (fun r => decide (r.length ≤ m))

theorem rowLens_of_checkRowLens (L : List (List Int)) (m : ℕ)
    (h : checkRowLens L m = true) : ∀ r ∈ L, r.length ≤ m := by
  intro r hr
  unfold checkRowLens at h
  rw [List.all_eq_true] at h
  exact of_decide_eq_true (h r hr)

theorem checkGramLLT_entry (L Q : List (List Int)) (hok : checkGramLLT L Q = true)
    {i j : ℕ} (hi : i < L.length) (hj : j < L.length) :
    dotListInt (L.getD i []) (L.getD j []) 0 = (Q.getD i []).getD j 0 :=
  ((checkGramLLT_go_sound L L Q hok).2 i hi).2 j hj

theorem quadForm_list_nonneg_of_checkGramLLT (L Q : List (List Int)) (m : ℕ)
    (hok : checkGramLLT L Q = true)
    (hrowlen : ∀ r ∈ L, r.length ≤ m) (v : ℕ → ℝ) :
    0 ≤ ∑ i ∈ Finset.range L.length, ∑ j ∈ Finset.range L.length,
      v i * v j * ((Q.getD i []).getD j 0 : ℝ) := by
  obtain ⟨_, hentries⟩ := checkGramLLT_go_sound L L Q hok
  have hrow : ∀ i : Fin L.length, (L.getD i.val []).length ≤ m := by
    intro i
    have hmem : L.getD i.val [] ∈ L := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt, Option.getD_some]
      exact List.getElem_mem i.isLt
    exact hrowlen _ hmem
  have hsum_eq :
      (∑ i ∈ Finset.range L.length, ∑ j ∈ Finset.range L.length,
          v i * v j * ((Q.getD i []).getD j 0 : ℝ)) =
      ∑ i : Fin L.length, ∑ j : Fin L.length,
        v i.val * v j.val *
          (∑ k : Fin m, (getInt (L.getD i.val []) k.val : ℝ) * (getInt (L.getD j.val []) k.val : ℝ)) := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl; intro i _
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl; intro j _
    have hq := (hentries i.val i.isLt).2 j.val j.isLt
    rw [← hq, dotListInt_eq_sum _ _ m (hrow i) (hrow j), ← Fin.sum_univ_eq_sum_range]
  rw [hsum_eq]
  exact gram_LLT_nonneg L.length m
    (fun i k => (getInt (L.getD i.val []) k.val : ℝ))
    (fun i => v i.val)

end SpherePacking4DC36a
