module

public import C36aUB.Cheb3Accum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring


@[expose] public section

namespace SpherePacking4DC36a

open scoped BigOperators

def IntTree.allZero : (k : ℕ) → IntTree k → Bool
  | 0, x => x == 0
  | k + 1, p => IntTree.allZero k p.1 && IntTree.allZero k p.2

theorem IntTree.eval_eq_zero_of_allZero (k : ℕ) (t : IntTree k)
    (h : IntTree.allZero k t = true) (f : ℕ → ℝ) :
    IntTree.eval k t f = 0 := by
  induction k generalizing f with
  | zero =>
    simp only [IntTree.allZero, beq_iff_eq] at h
    simp [IntTree.eval, h]
  | succ k ih =>
    simp only [IntTree.allZero, Bool.and_eq_true] at h
    simp only [IntTree.eval, ih t.1 h.1, ih t.2 h.2, add_zero]

def addTreeScaled (scale : Int) (src dst : IntTree 15) : IntTree 15 :=
  IntTree.foldLeaves 15 src 0 1 (fun idx val acc => IntTree.addAt 15 acc idx (scale * val)) dst

theorem eval_addTreeScaled (scale : Int) (src dst : IntTree 15) (u v t : ℝ) :
    IntTree.eval 15 (addTreeScaled scale src dst) (cheb3Basis u v t) =
      IntTree.eval 15 dst (cheb3Basis u v t) +
        (scale : ℝ) * IntTree.eval 15 src (cheb3Basis u v t) := by
  unfold addTreeScaled
  have hfold := IntTree.foldLeaves_additive 15 src 0 1
    (fun idx val acc => IntTree.addAt 15 acc idx (scale * val))
    (fun tr => IntTree.eval 15 tr (cheb3Basis u v t))
    (fun idx => (scale : ℝ) * cheb3Basis u v t idx)
    (by
      intro j hj val acc _
      have hidx : 0 + 1 * j = j := by omega
      rw [hidx, IntTree.eval_addAt 15 acc j hj, Int.cast_mul]
      ring)
    dst
  rw [hfold]
  have hmul_eval : ∀ (k : ℕ) (tr : IntTree k) (f : ℕ → ℝ) (c : ℝ),
      IntTree.eval k tr (fun j => c * f j) = c * IntTree.eval k tr f := by
    intro k tr f c
    induction k generalizing f with
    | zero => simp only [IntTree.eval]; ring
    | succ k ih => simp only [IntTree.eval, ih]; ring
  have hrew : (fun j : ℕ => (scale : ℝ) * cheb3Basis u v t (0 + 1 * j)) =
      (fun j : ℕ => (scale : ℝ) * cheb3Basis u v t j) := by
    funext j; rw [show 0 + 1 * j = j by omega]
  rw [hrew, hmul_eval]

def treeToCheb3List (src : IntTree 15) : List (ℕ × ℕ × ℕ × Int) :=
  IntTree.foldLeaves 15 src 0 1
    (fun idx val acc => (idx % 32, (idx / 32) % 32, idx / 1024, val) :: acc) []

theorem evalCheb3List_treeToCheb3List (src : IntTree 15) (u v t : ℝ) :
    evalCheb3List (treeToCheb3List src) u v t = IntTree.eval 15 src (cheb3Basis u v t) := by
  unfold treeToCheb3List
  have hfold := IntTree.foldLeaves_additive 15 src 0 1
    (fun idx val acc => (idx % 32, (idx / 32) % 32, idx / 1024, val) :: acc)
    (fun xs => evalCheb3List xs u v t)
    (fun idx => cheb3Basis u v t idx)
    (by
      intro j _ val acc _
      simp only [evalCheb3List, cheb3Basis]
      ring)
    []
  rw [hfold]
  have hrew : (fun j : ℕ => cheb3Basis u v t (0 + 1 * j)) = cheb3Basis u v t := by
    funext j; simp
  rw [hrew]
  simp only [evalCheb3List, zero_add]

def mulTreeByTree (t1 t2 dst : IntTree 15) : IntTree 15 :=
  mulTreeByCheb3Poly t2 (treeToCheb3List t1) dst

theorem eval_mulTreeByTree (t1 t2 dst : IntTree 15)
    (hsafe : IntTree.checkLeaves 15 t2 0 1 (cheb3MulSafePred (treeToCheb3List t1)) = true)
    (u v t : ℝ) :
    IntTree.eval 15 (mulTreeByTree t1 t2 dst) (cheb3Basis u v t) =
      IntTree.eval 15 dst (cheb3Basis u v t) +
        8 * IntTree.eval 15 t1 (cheb3Basis u v t) * IntTree.eval 15 t2 (cheb3Basis u v t) := by
  unfold mulTreeByTree
  rw [eval_mulTreeByCheb3Poly t2 (treeToCheb3List t1) hsafe dst u v t,
      evalCheb3List_treeToCheb3List]

def addBilinFormCheb3 (tr : IntTree 15) (Q : List (List Int))
    (b1 b2 : List (List (ℕ × ℕ × ℕ × Int))) : IntTree 15 :=
  addQuadFormCheb3Go b2 tr Q b1

private theorem eval_addBilinFormCheb3_aux (b2 : List (List (ℕ × ℕ × ℕ × Int)))
    (tr : IntTree 15) (Q : List (List Int)) (b1 : List (List (ℕ × ℕ × ℕ × Int)))
    (hlen : Q.length = b1.length)
    (hrowlen : ∀ q_i ∈ Q, q_i.length = b2.length)
    (hdeg : ∀ p_i ∈ b1, ∀ x ∈ p_i, ∀ p_j ∈ b2, ∀ y ∈ p_j,
      x.1 + y.1 < 32 ∧ x.2.1 + y.2.1 < 32 ∧ x.2.2.1 + y.2.2.1 < 32)
    (u v t : ℝ) :
    IntTree.eval 15 (addQuadFormCheb3Go b2 tr Q b1) (cheb3Basis u v t) =
      IntTree.eval 15 tr (cheb3Basis u v t) +
        8 * ∑ i ∈ Finset.range b1.length, ∑ j ∈ Finset.range b2.length,
          evalCheb3List (b1.getD i []) u v t * evalCheb3List (b2.getD j []) u v t *
            ((Q.getD i []).getD j 0 : ℝ) := by
  induction Q generalizing tr b1 with
  | nil =>
    cases b1 with
    | nil => simp [addQuadFormCheb3Go]
    | cons _ _ => simp at hlen
  | cons q_i qrest ih =>
    cases b1 with
    | nil => simp at hlen
    | cons p_i brest =>
      simp only [List.length_cons] at hlen ⊢
      have hlen' : qrest.length = brest.length := by omega
      have hqlen : q_i.length = b2.length := hrowlen q_i List.mem_cons_self
      have hrowlen' : ∀ qr ∈ qrest, qr.length = b2.length :=
        fun qr hqr => hrowlen qr (List.mem_cons_of_mem _ hqr)
      have hdeg_hd : ∀ x ∈ p_i, ∀ p_j ∈ b2, ∀ y ∈ p_j,
          x.1 + y.1 < 32 ∧ x.2.1 + y.2.1 < 32 ∧ x.2.2.1 + y.2.2.1 < 32 :=
        fun x hx p_j hpj y hy => hdeg p_i List.mem_cons_self x hx p_j hpj y hy
      have hdeg_tl : ∀ pi ∈ brest, ∀ x ∈ pi, ∀ p_j ∈ b2, ∀ y ∈ p_j,
          x.1 + y.1 < 32 ∧ x.2.1 + y.2.1 < 32 ∧ x.2.2.1 + y.2.2.1 < 32 :=
        fun pi hpi x hx p_j hpj y hy => hdeg pi (List.mem_cons_of_mem _ hpi) x hx p_j hpj y hy
      simp only [addQuadFormCheb3Go]
      have hrow_eval : ∀ (t0 : IntTree 15) (qi : List Int) (bs : List (List (ℕ × ℕ × ℕ × Int))),
          qi.length = bs.length →
          (∀ x ∈ p_i, ∀ pj ∈ bs, ∀ y ∈ pj, x.1 + y.1 < 32 ∧ x.2.1 + y.2.1 < 32 ∧ x.2.2.1 + y.2.2.1 < 32) →
          IntTree.eval 15 (addQuadRowCheb3 t0 p_i qi bs) (cheb3Basis u v t) =
            IntTree.eval 15 t0 (cheb3Basis u v t) +
              8 * ∑ j ∈ Finset.range bs.length,
                evalCheb3List p_i u v t * evalCheb3List (bs.getD j []) u v t * (qi.getD j 0 : ℝ) := by
        intro t0 qi bs hql hdl
        induction qi generalizing t0 bs with
        | nil => cases bs with | nil => simp [addQuadRowCheb3] | cons _ _ => simp at hql
        | cons qij qr ihr =>
          cases bs with
          | nil => simp at hql
          | cons pj br =>
            simp only [List.length_cons] at hql ⊢
            simp only [addQuadRowCheb3]
            rw [ihr _ br (by omega) (fun x hx p hp y hy => hdl x hx p (List.mem_cons_of_mem _ hp) y hy),
                Finset.sum_range_succ']
            simp only [List.getD_cons_zero, List.getD_cons_succ]
            by_cases hq0 : qij = 0
            · subst hq0; simp only [↓reduceIte, Int.cast_zero, mul_zero, add_zero]
            · simp only [hq0, ↓reduceIte]
              rw [eval_addCheb3ListProd8 _ _ _ (fun x hx y hy => hdl x hx pj List.mem_cons_self y hy)]
              ring
      rw [ih _ brest hlen' hrowlen' hdeg_tl, hrow_eval _ _ _ hqlen hdeg_hd, Finset.sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      ring

theorem eval_addBilinFormCheb3 (tr : IntTree 15) (Q : List (List Int))
    (b1 b2 : List (List (ℕ × ℕ × ℕ × Int)))
    (hlen : Q.length = b1.length)
    (hrowlen : ∀ q_i ∈ Q, q_i.length = b2.length)
    (hdeg : ∀ p_i ∈ b1, ∀ x ∈ p_i, ∀ p_j ∈ b2, ∀ y ∈ p_j,
      x.1 + y.1 < 32 ∧ x.2.1 + y.2.1 < 32 ∧ x.2.2.1 + y.2.2.1 < 32)
    (u v t : ℝ) :
    IntTree.eval 15 (addBilinFormCheb3 tr Q b1 b2) (cheb3Basis u v t) =
      IntTree.eval 15 tr (cheb3Basis u v t) +
        8 * ∑ i ∈ Finset.range b1.length, ∑ j ∈ Finset.range b2.length,
          evalCheb3List (b1.getD i []) u v t * evalCheb3List (b2.getD j []) u v t *
            ((Q.getD i []).getD j 0 : ℝ) :=
  eval_addBilinFormCheb3_aux b2 tr Q b1 hlen hrowlen hdeg u v t

def checkBilinShape (Q : List (List Int)) (m n : ℕ) : Bool :=
  decide (Q.length = m) && Q.all (fun row => decide (row.length = n))

theorem bilinShape_of_check (Q : List (List Int)) (m n : ℕ) (h : checkBilinShape Q m n = true) :
    Q.length = m ∧ ∀ q_i ∈ Q, q_i.length = n := by
  unfold checkBilinShape at h
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1, fun q hq => of_decide_eq_true (h.2 q hq)⟩

def checkListDeg32 (p : List (ℕ × ℕ × ℕ × Int)) : Bool :=
  p.all (fun x => decide (x.1 < 32 ∧ x.2.1 < 32 ∧ x.2.2.1 < 32))

theorem listDeg32_of_check (p : List (ℕ × ℕ × ℕ × Int)) (h : checkListDeg32 p = true) :
    ∀ x ∈ p, x.1 < 32 ∧ x.2.1 < 32 ∧ x.2.2.1 < 32 := by
  unfold checkListDeg32 at h
  rw [List.all_eq_true] at h
  intro x hx
  exact of_decide_eq_true (h x hx)

def checkBilinDeg (b1 b2 : List (List (ℕ × ℕ × ℕ × Int))) : Bool :=
  b1.all (fun p => p.all (fun x =>
    b2.all (fun q => q.all (fun y =>
      decide (x.1 + y.1 < 32 ∧ x.2.1 + y.2.1 < 32 ∧ x.2.2.1 + y.2.2.1 < 32)))))

theorem bilinDeg_of_check (b1 b2 : List (List (ℕ × ℕ × ℕ × Int))) (h : checkBilinDeg b1 b2 = true) :
    ∀ p_i ∈ b1, ∀ x ∈ p_i, ∀ p_j ∈ b2, ∀ y ∈ p_j,
      x.1 + y.1 < 32 ∧ x.2.1 + y.2.1 < 32 ∧ x.2.2.1 + y.2.2.1 < 32 := by
  unfold checkBilinDeg at h
  intro p_i hpi x hx p_j hpj y hy
  have h1 := List.all_eq_true.mp h p_i hpi
  have h2 := List.all_eq_true.mp h1 x hx
  have h3 := List.all_eq_true.mp h2 p_j hpj
  exact of_decide_eq_true (List.all_eq_true.mp h3 y hy)

theorem bilinForm_append_rows (Q1 Q2 : List (List Int))
    (b1 b2 basis : List (List (ℕ × ℕ × ℕ × Int)))
    (h1 : Q1.length = b1.length) (u v t : ℝ) :
    (∑ i ∈ Finset.range (b1 ++ b2).length, ∑ j ∈ Finset.range basis.length,
      evalCheb3List ((b1 ++ b2).getD i []) u v t * evalCheb3List (basis.getD j []) u v t *
        (((Q1 ++ Q2).getD i []).getD j 0 : ℝ)) =
    (∑ i ∈ Finset.range b1.length, ∑ j ∈ Finset.range basis.length,
      evalCheb3List (b1.getD i []) u v t * evalCheb3List (basis.getD j []) u v t *
        ((Q1.getD i []).getD j 0 : ℝ)) +
    (∑ i ∈ Finset.range b2.length, ∑ j ∈ Finset.range basis.length,
      evalCheb3List (b2.getD i []) u v t * evalCheb3List (basis.getD j []) u v t *
        ((Q2.getD i []).getD j 0 : ℝ)) := by
  rw [List.length_append, Finset.sum_range_add]
  congr 1
  · apply Finset.sum_congr rfl; intro i hi
    have hi1 : i < b1.length := Finset.mem_range.mp hi
    have hiq : i < Q1.length := by omega
    have hb_eq : (b1 ++ b2).getD i [] = b1.getD i [] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi1]
    have hq_eq : (Q1 ++ Q2).getD i [] = Q1.getD i [] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hiq]
    rw [hb_eq, hq_eq]
  · apply Finset.sum_congr rfl; intro i _
    have hb_eq : (b1 ++ b2).getD (b1.length + i) [] = b2.getD i [] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right b1.length i)]
    have hq_eq : (Q1 ++ Q2).getD (b1.length + i) [] = Q2.getD i [] := by
      rw [← h1]
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right Q1.length i)]
    rw [hb_eq, hq_eq]

end SpherePacking4DC36a
