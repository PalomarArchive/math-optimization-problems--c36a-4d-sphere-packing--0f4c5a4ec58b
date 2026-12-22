module

public import C36aUB.ProdTriePoly
public import C36aUB.Cheb3Accum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
import C36aUB.DomainGeom


@[expose] public section

namespace SpherePacking4DC36a

open scoped BigOperators

def evalCheb1List (p : List (ℕ × Int)) (u : ℝ) : ℝ :=
  match p with
  | [] => 0
  | (a, val) :: rest => (val : ℝ) * chebT a u + evalCheb1List rest u

def addCheb1Prod2 (tr : IntTree 6) (a b : ℕ) (val : Int) : IntTree 6 :=
  let tr := IntTree.addAt 6 tr (a + b) val
  IntTree.addAt 6 tr (natAbsDiff a b) val

theorem eval_addCheb1Prod2 (tr : IntTree 6) {a b : ℕ} (hab : a + b < 64)
    (val : Int) (u : ℝ) :
    IntTree.eval 6 (addCheb1Prod2 tr a b val) (fun j => chebT j u) =
      IntTree.eval 6 tr (fun j => chebT j u) + 2 * (val : ℝ) * chebT a u * chebT b u := by
  have hd : natAbsDiff a b < 64 := by unfold natAbsDiff; split_ifs <;> omega
  unfold addCheb1Prod2
  dsimp only
  rw [IntTree.eval_addAt 6 _ _ (by omega : natAbsDiff a b < 2 ^ 6),
      IntTree.eval_addAt 6 _ _ (by omega : a + b < 2 ^ 6)]
  have h2 := two_mul_chebT_mul_natAbsDiff a b u
  linear_combination -(val : ℝ) * h2

def addCheb1Scaled (tr : IntTree 6) (p : List (ℕ × Int)) (scale : Int) : IntTree 6 :=
  match p with
  | [] => tr
  | (a, val) :: rest => addCheb1Scaled (IntTree.addAt 6 tr a (scale * val)) rest scale

theorem eval_addCheb1Scaled (tr : IntTree 6) (p : List (ℕ × Int))
    (hp : ∀ x ∈ p, x.1 < 64) (scale : Int) (u : ℝ) :
    IntTree.eval 6 (addCheb1Scaled tr p scale) (fun j => chebT j u) =
      IntTree.eval 6 tr (fun j => chebT j u) + (scale : ℝ) * evalCheb1List p u := by
  induction p generalizing tr with
  | nil => simp [addCheb1Scaled, evalCheb1List]
  | cons hd rest ih =>
    rcases hd with ⟨a, val⟩
    have ha : a < 64 := hp (a, val) List.mem_cons_self
    have hrest : ∀ x ∈ rest, x.1 < 64 := fun x hx => hp x (List.mem_cons_of_mem _ hx)
    simp only [addCheb1Scaled, evalCheb1List]
    rw [ih _ hrest, IntTree.eval_addAt 6 _ _ (by omega : a < 2 ^ 6), Int.cast_mul]
    ring

def addCheb1TermListProd2 (a : ℕ) (val : Int) (tr : IntTree 6) : List (ℕ × Int) → IntTree 6
  | [] => tr
  | (b, v2) :: rest => addCheb1TermListProd2 a val (addCheb1Prod2 tr a b (val * v2)) rest

private theorem eval_addCheb1TermListProd2 (a : ℕ) (val : Int) (tr : IntTree 6)
    (g : List (ℕ × Int)) (hg : ∀ y ∈ g, a + y.1 < 64) (u : ℝ) :
    IntTree.eval 6 (addCheb1TermListProd2 a val tr g) (fun j => chebT j u) =
      IntTree.eval 6 tr (fun j => chebT j u) +
        2 * ((val : ℝ) * chebT a u) * evalCheb1List g u := by
  induction g generalizing tr with
  | nil => simp [addCheb1TermListProd2, evalCheb1List]
  | cons hd rest ih =>
    rcases hd with ⟨b, v2⟩
    have hb : a + b < 64 := hg (b, v2) List.mem_cons_self
    have hrest : ∀ y ∈ rest, a + y.1 < 64 := fun y hy => hg y (List.mem_cons_of_mem _ hy)
    simp only [addCheb1TermListProd2, evalCheb1List]
    rw [ih _ hrest, eval_addCheb1Prod2 _ hb, Int.cast_mul]
    ring

def mulTreeByCheb1Poly (src : IntTree 6) (g : List (ℕ × Int)) (dst : IntTree 6) : IntTree 6 :=
  IntTree.foldLeaves 6 src 0 1 (fun idx val acc => addCheb1TermListProd2 idx val acc g) dst

def cheb1MulSafePred (g : List (ℕ × Int)) (idx : ℕ) : Bool :=
  g.all (fun y => decide (idx + y.1 < 64))

theorem eval_mulTreeByCheb1Poly (src : IntTree 6) (g : List (ℕ × Int))
    (hsafe : IntTree.checkLeaves 6 src 0 1 (cheb1MulSafePred g) = true)
    (dst : IntTree 6) (u : ℝ) :
    IntTree.eval 6 (mulTreeByCheb1Poly src g dst) (fun j => chebT j u) =
      IntTree.eval 6 dst (fun j => chebT j u) +
        2 * evalCheb1List g u * IntTree.eval 6 src (fun j => chebT j u) := by
  unfold mulTreeByCheb1Poly
  have hfold := IntTree.foldLeaves_additive_pred 6 src 0 1 (cheb1MulSafePred g) hsafe
    (fun idx val acc => addCheb1TermListProd2 idx val acc g)
    (fun tr => IntTree.eval 6 tr (fun j => chebT j u))
    (fun idx => 2 * chebT idx u * evalCheb1List g u)
    (by
      intro j _ val acc _ hp
      have hidx : 0 + 1 * j = j := by omega
      rw [hidx] at hp ⊢
      have hg : ∀ y ∈ g, j + y.1 < 64 := by
        intro y hy
        unfold cheb1MulSafePred at hp
        rw [List.all_eq_true] at hp
        exact of_decide_eq_true (hp y hy)
      rw [eval_addCheb1TermListProd2 _ _ _ _ hg]
      ring)
    dst
  rw [hfold]
  have hmul_eval : ∀ (k : ℕ) (tr : IntTree k) (f : ℕ → ℝ) (c : ℝ),
      IntTree.eval k tr (fun j => c * f j) = c * IntTree.eval k tr f := by
    intro k tr f c
    induction k generalizing f with
    | zero => simp only [IntTree.eval]; ring
    | succ k ih => simp only [IntTree.eval, ih]; ring
  have hrew : (fun j : ℕ => 2 * chebT (0 + 1 * j) u * evalCheb1List g u) =
      (fun j : ℕ => (2 * evalCheb1List g u) * chebT j u) := by
    funext j; rw [show 0 + 1 * j = j by omega]; ring
  rw [hrew, hmul_eval]

def addQuadRowCheb1 (tr : IntTree 6) (i : ℕ) : ℕ → List Int → IntTree 6
  | _, [] => tr
  | j, q_ij :: qrest =>
      let tr' := if q_ij = 0 then tr else addCheb1Prod2 tr i j q_ij
      addQuadRowCheb1 tr' i (j + 1) qrest

def addQuadFormCheb1Go (tr : IntTree 6) : ℕ → List (List Int) → IntTree 6
  | _, [] => tr
  | i, q_i :: qrest => addQuadFormCheb1Go (addQuadRowCheb1 tr i 0 q_i) (i + 1) qrest

def addQuadFormCheb1 (tr : IntTree 6) (Q : List (List Int)) : IntTree 6 :=
  addQuadFormCheb1Go tr 0 Q

private theorem eval_addQuadRowCheb1 (tr : IntTree 6) (i j0 : ℕ) (q_i : List Int)
    (hdeg : i + j0 + q_i.length ≤ 64) (u : ℝ) :
    IntTree.eval 6 (addQuadRowCheb1 tr i j0 q_i) (fun k => chebT k u) =
      IntTree.eval 6 tr (fun k => chebT k u) +
        2 * ∑ j ∈ Finset.range q_i.length,
          chebT i u * chebT (j0 + j) u * (q_i.getD j 0 : ℝ) := by
  induction q_i generalizing tr j0 with
  | nil => simp [addQuadRowCheb1]
  | cons q_ij qrest ih =>
    simp only [List.length_cons] at hdeg ⊢
    simp only [addQuadRowCheb1]
    rw [ih _ (j0 + 1) (by omega), Finset.sum_range_succ']
    have hshift : (∑ j ∈ Finset.range qrest.length,
        chebT i u * chebT (j0 + 1 + j) u * (qrest.getD j 0 : ℝ)) =
      ∑ j ∈ Finset.range qrest.length,
        chebT i u * chebT (j0 + (j + 1)) u * (qrest.getD j 0 : ℝ) := by
      apply Finset.sum_congr rfl; intro j _
      rw [show j0 + 1 + j = j0 + (j + 1) by omega]
    rw [hshift]
    simp only [List.getD_cons_zero, List.getD_cons_succ, add_zero]
    by_cases hq0 : q_ij = 0
    · subst hq0; simp only [↓reduceIte, Int.cast_zero, mul_zero, add_zero]
    · simp only [hq0, ↓reduceIte]
      rw [eval_addCheb1Prod2 _ (by omega : i + j0 < 64)]
      ring

private theorem eval_addQuadFormCheb1Go (tr : IntTree 6) (i0 n : ℕ) (Q : List (List Int))
    (hrowlen : ∀ q_i ∈ Q, q_i.length = n)
    (hdeg : i0 + Q.length + n ≤ 64) (u : ℝ) :
    IntTree.eval 6 (addQuadFormCheb1Go tr i0 Q) (fun k => chebT k u) =
      IntTree.eval 6 tr (fun k => chebT k u) +
        2 * ∑ i ∈ Finset.range Q.length, ∑ j ∈ Finset.range n,
          chebT (i0 + i) u * chebT j u * ((Q.getD i []).getD j 0 : ℝ) := by
  induction Q generalizing tr i0 with
  | nil => simp [addQuadFormCheb1Go]
  | cons q_i qrest ih =>
    simp only [List.length_cons] at hdeg ⊢
    have hqlen : q_i.length = n := hrowlen q_i List.mem_cons_self
    have hrowlen' : ∀ qr ∈ qrest, qr.length = n := fun qr hqr => hrowlen qr (List.mem_cons_of_mem _ hqr)
    simp only [addQuadFormCheb1Go]
    rw [ih _ (i0 + 1) hrowlen' (by omega),
        eval_addQuadRowCheb1 _ i0 0 q_i (by omega), hqlen, Finset.sum_range_succ']
    have hshift :
        (∑ i ∈ Finset.range qrest.length, ∑ j ∈ Finset.range n,
          chebT (i0 + 1 + i) u * chebT j u * ((qrest.getD i []).getD j 0 : ℝ)) =
        ∑ i ∈ Finset.range qrest.length, ∑ j ∈ Finset.range n,
          chebT (i0 + (i + 1)) u * chebT j u * ((qrest.getD i []).getD j 0 : ℝ) := by
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      rw [show i0 + 1 + i = i0 + (i + 1) by omega]
    rw [hshift]
    simp only [List.getD_cons_zero, List.getD_cons_succ, zero_add, add_zero]
    ring

theorem eval_addQuadFormCheb1 (tr : IntTree 6) (Q : List (List Int)) (n : ℕ)
    (hlen : Q.length = n) (hrowlen : ∀ q_i ∈ Q, q_i.length = n)
    (hdeg : 2 * n ≤ 64) (u : ℝ) :
    IntTree.eval 6 (addQuadFormCheb1 tr Q) (fun k => chebT k u) =
      IntTree.eval 6 tr (fun k => chebT k u) +
        2 * ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
          chebT i u * chebT j u * ((Q.getD i []).getD j 0 : ℝ) := by
  unfold addQuadFormCheb1
  rw [eval_addQuadFormCheb1Go tr 0 n Q hrowlen (by omega) u, hlen]
  simp only [zero_add]

end SpherePacking4DC36a
