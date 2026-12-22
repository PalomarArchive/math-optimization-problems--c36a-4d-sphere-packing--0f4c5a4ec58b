module

public import C36aUB.ProdTriePoly
public import C36aUB.PutinarDomainBridge
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring


@[expose] public section

namespace SpherePacking4DC36a

open scoped BigOperators

def pack3 (a b c : ℕ) : ℕ := a + 32 * (b + 32 * c)

def cheb3Basis (u v t : ℝ) (idx : ℕ) : ℝ :=
  chebT (idx % 32) u * chebT ((idx / 32) % 32) v * chebT (idx / 1024) t

theorem cheb3Basis_zero (u v t : ℝ) : cheb3Basis u v t 0 = 1 := by
  simp [cheb3Basis, chebT]

theorem cheb3Basis_pack3 {a b c : ℕ} (ha : a < 32) (hb : b < 32) (u v t : ℝ) :
    cheb3Basis u v t (pack3 a b c) = chebT a u * chebT b v * chebT c t := by
  unfold cheb3Basis pack3
  have h1 : (a + 32 * (b + 32 * c)) % 32 = a := by omega
  have h2 : (a + 32 * (b + 32 * c)) / 32 % 32 = b := by omega
  have h3 : (a + 32 * (b + 32 * c)) / 1024 = c := by omega
  rw [h1, h2, h3]

theorem pack3_lt {a b c : ℕ} (ha : a < 32) (hb : b < 32) (hc : c < 32) :
    pack3 a b c < 2 ^ 15 := by
  unfold pack3; omega

theorem abs_cheb3Basis_le_one {u v t : ℝ}
    (hu1 : -1 ≤ u) (hu2 : u ≤ 1)
    (hv1 : -1 ≤ v) (hv2 : v ≤ 1)
    (ht1 : -1 ≤ t) (ht2 : t ≤ 1) (idx : ℕ) :
    |cheb3Basis u v t idx| ≤ 1 :=
  abs_cheb3_le_one _ _ _ hu1 hu2 hv1 hv2 ht1 ht2

def natAbsDiff (a b : ℕ) : ℕ := if b ≤ a then a - b else b - a

theorem two_mul_chebT_mul_natAbsDiff (a b : ℕ) (u : ℝ) :
    2 * chebT a u * chebT b u = chebT (a + b) u + chebT (natAbsDiff a b) u := by
  unfold natAbsDiff
  split_ifs with hba
  · exact two_mul_chebT_mul hba u
  · have hab : a ≤ b := by omega
    rw [show 2 * chebT a u * chebT b u = 2 * chebT b u * chebT a u by ring,
        two_mul_chebT_mul hab u, Nat.add_comm]

def addCheb3Prod8 (tr : IntTree 15) (a1 b1 c1 a2 b2 c2 : ℕ) (val : Int) : IntTree 15 :=
  let ap := a1 + a2; let am := natAbsDiff a1 a2
  let bp := b1 + b2; let bm := natAbsDiff b1 b2
  let cp := c1 + c2; let cm := natAbsDiff c1 c2
  let tr := IntTree.addAt 15 tr (pack3 ap bp cp) val
  let tr := IntTree.addAt 15 tr (pack3 ap bp cm) val
  let tr := IntTree.addAt 15 tr (pack3 ap bm cp) val
  let tr := IntTree.addAt 15 tr (pack3 ap bm cm) val
  let tr := IntTree.addAt 15 tr (pack3 am bp cp) val
  let tr := IntTree.addAt 15 tr (pack3 am bp cm) val
  let tr := IntTree.addAt 15 tr (pack3 am bm cp) val
  IntTree.addAt 15 tr (pack3 am bm cm) val

theorem eval_addCheb3Prod8 (tr : IntTree 15) {a1 b1 c1 a2 b2 c2 : ℕ}
    (ha : a1 + a2 < 32) (hb : b1 + b2 < 32) (hc : c1 + c2 < 32)
    (val : Int) (u v t : ℝ) :
    IntTree.eval 15 (addCheb3Prod8 tr a1 b1 c1 a2 b2 c2 val) (cheb3Basis u v t) =
      IntTree.eval 15 tr (cheb3Basis u v t) +
        8 * (val : ℝ) * (chebT a1 u * chebT b1 v * chebT c1 t) *
          (chebT a2 u * chebT b2 v * chebT c2 t) := by
  have ham : natAbsDiff a1 a2 < 32 := by unfold natAbsDiff; split_ifs <;> omega
  have hbm : natAbsDiff b1 b2 < 32 := by unfold natAbsDiff; split_ifs <;> omega
  have hcm : natAbsDiff c1 c2 < 32 := by unfold natAbsDiff; split_ifs <;> omega
  unfold addCheb3Prod8
  dsimp only
  rw [IntTree.eval_addAt 15 _ _ (pack3_lt ham hbm hcm),
      IntTree.eval_addAt 15 _ _ (pack3_lt ham hbm hc),
      IntTree.eval_addAt 15 _ _ (pack3_lt ham hb hcm),
      IntTree.eval_addAt 15 _ _ (pack3_lt ham hb hc),
      IntTree.eval_addAt 15 _ _ (pack3_lt ha hbm hcm),
      IntTree.eval_addAt 15 _ _ (pack3_lt ha hbm hc),
      IntTree.eval_addAt 15 _ _ (pack3_lt ha hb hcm),
      IntTree.eval_addAt 15 _ _ (pack3_lt ha hb hc)]
  rw [cheb3Basis_pack3 ha hb, cheb3Basis_pack3 ha hb,
      cheb3Basis_pack3 ha hbm, cheb3Basis_pack3 ha hbm,
      cheb3Basis_pack3 ham hb, cheb3Basis_pack3 ham hb,
      cheb3Basis_pack3 ham hbm, cheb3Basis_pack3 ham hbm]
  have hA := two_mul_chebT_mul_natAbsDiff a1 a2 u
  have hB := two_mul_chebT_mul_natAbsDiff b1 b2 v
  have hC := two_mul_chebT_mul_natAbsDiff c1 c2 t
  have hprod :
      (chebT (a1 + a2) u + chebT (natAbsDiff a1 a2) u) *
      (chebT (b1 + b2) v + chebT (natAbsDiff b1 b2) v) *
      (chebT (c1 + c2) t + chebT (natAbsDiff c1 c2) t) =
      8 * (chebT a1 u * chebT b1 v * chebT c1 t) * (chebT a2 u * chebT b2 v * chebT c2 t) := by
    rw [← hA, ← hB, ← hC]; ring
  linear_combination (val : ℝ) * hprod

def addCheb3Scaled (tr : IntTree 15) (p : List (ℕ × ℕ × ℕ × Int)) (scale : Int) : IntTree 15 :=
  match p with
  | [] => tr
  | (a, b, c, val) :: rest =>
      addCheb3Scaled (IntTree.addAt 15 tr (pack3 a b c) (scale * val)) rest scale

theorem eval_addCheb3Scaled (tr : IntTree 15) (p : List (ℕ × ℕ × ℕ × Int))
    (hp : ∀ x ∈ p, x.1 < 32 ∧ x.2.1 < 32 ∧ x.2.2.1 < 32) (scale : Int) (u v t : ℝ) :
    IntTree.eval 15 (addCheb3Scaled tr p scale) (cheb3Basis u v t) =
      IntTree.eval 15 tr (cheb3Basis u v t) + (scale : ℝ) * evalCheb3List p u v t := by
  induction p generalizing tr with
  | nil => simp [addCheb3Scaled, evalCheb3List]
  | cons hd rest ih =>
    rcases hd with ⟨a, b, c, val⟩
    have hhd := hp (a, b, c, val) List.mem_cons_self
    have hrest : ∀ x ∈ rest, x.1 < 32 ∧ x.2.1 < 32 ∧ x.2.2.1 < 32 :=
      fun x hx => hp x (List.mem_cons_of_mem _ hx)
    simp only [addCheb3Scaled, evalCheb3List]
    rw [ih _ hrest, IntTree.eval_addAt 15 _ _ (pack3_lt hhd.1 hhd.2.1 hhd.2.2),
        cheb3Basis_pack3 hhd.1 hhd.2.1, Int.cast_mul]
    ring

def addCheb3TermListProd8 (a1 b1 c1 : ℕ) (v1 scale : Int) (tr : IntTree 15) :
    List (ℕ × ℕ × ℕ × Int) → IntTree 15
  | [] => tr
  | (a2, b2, c2, v2) :: qrest =>
      addCheb3TermListProd8 a1 b1 c1 v1 scale
        (addCheb3Prod8 tr a1 b1 c1 a2 b2 c2 (scale * v1 * v2)) qrest

def addCheb3ListProd8 (tr : IntTree 15) (p q : List (ℕ × ℕ × ℕ × Int)) (scale : Int) : IntTree 15 :=
  match p with
  | [] => tr
  | (a1, b1, c1, v1) :: prest =>
      addCheb3ListProd8 (addCheb3TermListProd8 a1 b1 c1 v1 scale tr q) prest q scale

private theorem eval_addCheb3TermListProd8 (a1 b1 c1 : ℕ) (v1 scale : Int)
    (tr : IntTree 15) (q : List (ℕ × ℕ × ℕ × Int))
    (hq : ∀ y ∈ q, a1 + y.1 < 32 ∧ b1 + y.2.1 < 32 ∧ c1 + y.2.2.1 < 32) (u v t : ℝ) :
    IntTree.eval 15 (addCheb3TermListProd8 a1 b1 c1 v1 scale tr q) (cheb3Basis u v t) =
      IntTree.eval 15 tr (cheb3Basis u v t) +
        8 * (scale : ℝ) * ((v1 : ℝ) * (chebT a1 u * chebT b1 v * chebT c1 t)) *
          evalCheb3List q u v t := by
  induction q generalizing tr with
  | nil => simp [addCheb3TermListProd8, evalCheb3List]
  | cons hd qrest ih =>
    rcases hd with ⟨a2, b2, c2, v2⟩
    have hhd := hq (a2, b2, c2, v2) List.mem_cons_self
    have hrest : ∀ y ∈ qrest, a1 + y.1 < 32 ∧ b1 + y.2.1 < 32 ∧ c1 + y.2.2.1 < 32 :=
      fun y hy => hq y (List.mem_cons_of_mem _ hy)
    simp only [addCheb3TermListProd8, evalCheb3List]
    rw [ih _ hrest, eval_addCheb3Prod8 _ hhd.1 hhd.2.1 hhd.2.2, Int.cast_mul, Int.cast_mul]
    ring

theorem eval_addCheb3ListProd8 (tr : IntTree 15) (p q : List (ℕ × ℕ × ℕ × Int))
    (hpq : ∀ x ∈ p, ∀ y ∈ q, x.1 + y.1 < 32 ∧ x.2.1 + y.2.1 < 32 ∧ x.2.2.1 + y.2.2.1 < 32)
    (scale : Int) (u v t : ℝ) :
    IntTree.eval 15 (addCheb3ListProd8 tr p q scale) (cheb3Basis u v t) =
      IntTree.eval 15 tr (cheb3Basis u v t) +
        8 * (scale : ℝ) * evalCheb3List p u v t * evalCheb3List q u v t := by
  induction p generalizing tr with
  | nil => simp [addCheb3ListProd8, evalCheb3List]
  | cons hd prest ih =>
    rcases hd with ⟨a1, b1, c1, v1⟩
    have hhd : ∀ y ∈ q, a1 + y.1 < 32 ∧ b1 + y.2.1 < 32 ∧ c1 + y.2.2.1 < 32 :=
      fun y hy => hpq (a1, b1, c1, v1) List.mem_cons_self y hy
    have hrest : ∀ x ∈ prest, ∀ y ∈ q, x.1 + y.1 < 32 ∧ x.2.1 + y.2.1 < 32 ∧ x.2.2.1 + y.2.2.1 < 32 :=
      fun x hx y hy => hpq x (List.mem_cons_of_mem _ hx) y hy
    simp only [addCheb3ListProd8, evalCheb3List]
    rw [ih _ hrest, eval_addCheb3TermListProd8 _ _ _ _ _ _ _ hhd]
    ring

def IntTree.foldLeaves {α : Type} :
    (k : ℕ) → IntTree k → ℕ → ℕ → (ℕ → Int → α → α) → α → α
  | 0, x, base, _, step, acc => if x = 0 then acc else step base x acc
  | k + 1, p, base, stride, step, acc =>
      let acc1 := IntTree.foldLeaves k p.1 base (2 * stride) step acc
      IntTree.foldLeaves k p.2 (base + stride) (2 * stride) step acc1

theorem IntTree.foldLeaves_additive {α : Type} (k : ℕ) (t : IntTree k) (base stride : ℕ)
    (step : ℕ → Int → α → α) (evalA : α → ℝ) (H : ℕ → ℝ)
    (hstep : ∀ j < 2 ^ k, ∀ val acc, val ≠ 0 →
      evalA (step (base + stride * j) val acc) = evalA acc + (val : ℝ) * H (base + stride * j))
    (acc : α) :
    evalA (IntTree.foldLeaves k t base stride step acc) =
      evalA acc + IntTree.eval k t (fun j => H (base + stride * j)) := by
  induction k generalizing base stride acc with
  | zero =>
    simp only [IntTree.foldLeaves, IntTree.eval, mul_zero, add_zero]
    by_cases hx : t = 0
    · simp [hx]
    · simp only [hx, ↓reduceIte]
      simpa using hstep 0 (by omega) t acc hx
  | succ k ih =>
    simp only [IntTree.foldLeaves, IntTree.eval]
    have h1 : ∀ j < 2 ^ k, ∀ val a, val ≠ 0 →
        evalA (step (base + 2 * stride * j) val a) =
          evalA a + (val : ℝ) * H (base + 2 * stride * j) := by
      intro j hj val a hval
      have hidx : base + 2 * stride * j = base + stride * (2 * j) := by ring
      rw [hidx]
      exact hstep (2 * j) (by rw [pow_succ]; omega) val a hval
    have h2 : ∀ j < 2 ^ k, ∀ val a, val ≠ 0 →
        evalA (step (base + stride + 2 * stride * j) val a) =
          evalA a + (val : ℝ) * H (base + stride + 2 * stride * j) := by
      intro j hj val a hval
      have hidx : base + stride + 2 * stride * j = base + stride * (2 * j + 1) := by ring
      rw [hidx]
      exact hstep (2 * j + 1) (by rw [pow_succ]; omega) val a hval
    rw [ih t.2 (base + stride) (2 * stride) h2, ih t.1 base (2 * stride) h1]
    have he1 : IntTree.eval k t.1 (fun j => H (base + 2 * stride * j)) =
        IntTree.eval k t.1 (fun j => H (base + stride * (2 * j))) := by
      congr 1; funext j; congr 1; ring
    have he2 : IntTree.eval k t.2 (fun j => H (base + stride + 2 * stride * j)) =
        IntTree.eval k t.2 (fun j => H (base + stride * (2 * j + 1))) := by
      congr 1; funext j; congr 1; ring
    rw [he1, he2]
    ring

def IntTree.checkLeaves :
    (k : ℕ) → IntTree k → ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, x, base, _, pred => if x = 0 then true else pred base
  | k + 1, p, base, stride, pred =>
      IntTree.checkLeaves k p.1 base (2 * stride) pred &&
      IntTree.checkLeaves k p.2 (base + stride) (2 * stride) pred

theorem IntTree.foldLeaves_additive_pred {α : Type} (k : ℕ) (t : IntTree k) (base stride : ℕ)
    (pred : ℕ → Bool) (hcheck : IntTree.checkLeaves k t base stride pred = true)
    (step : ℕ → Int → α → α) (evalA : α → ℝ) (H : ℕ → ℝ)
    (hstep : ∀ j < 2 ^ k, ∀ val acc, val ≠ 0 → pred (base + stride * j) = true →
      evalA (step (base + stride * j) val acc) = evalA acc + (val : ℝ) * H (base + stride * j))
    (acc : α) :
    evalA (IntTree.foldLeaves k t base stride step acc) =
      evalA acc + IntTree.eval k t (fun j => H (base + stride * j)) := by
  induction k generalizing base stride acc with
  | zero =>
    simp only [IntTree.foldLeaves, IntTree.eval, mul_zero, add_zero]
    by_cases hx : t = 0
    · simp [hx]
    · simp only [hx, ↓reduceIte]
      simp only [IntTree.checkLeaves, hx, ↓reduceIte] at hcheck
      have h0 := hstep 0 (by omega) t acc hx (by simpa using hcheck)
      simpa using h0
  | succ k ih =>
    simp only [IntTree.checkLeaves, Bool.and_eq_true] at hcheck
    simp only [IntTree.foldLeaves, IntTree.eval]
    have h1 : ∀ j < 2 ^ k, ∀ val a, val ≠ 0 → pred (base + 2 * stride * j) = true →
        evalA (step (base + 2 * stride * j) val a) =
          evalA a + (val : ℝ) * H (base + 2 * stride * j) := by
      intro j hj val a hval hp
      have hidx : base + 2 * stride * j = base + stride * (2 * j) := by ring
      rw [hidx] at hp ⊢
      exact hstep (2 * j) (by rw [pow_succ]; omega) val a hval hp
    have h2 : ∀ j < 2 ^ k, ∀ val a, val ≠ 0 → pred (base + stride + 2 * stride * j) = true →
        evalA (step (base + stride + 2 * stride * j) val a) =
          evalA a + (val : ℝ) * H (base + stride + 2 * stride * j) := by
      intro j hj val a hval hp
      have hidx : base + stride + 2 * stride * j = base + stride * (2 * j + 1) := by ring
      rw [hidx] at hp ⊢
      exact hstep (2 * j + 1) (by rw [pow_succ]; omega) val a hval hp
    rw [ih t.2 (base + stride) (2 * stride) hcheck.2 h2, ih t.1 base (2 * stride) hcheck.1 h1]
    have he1 : IntTree.eval k t.1 (fun j => H (base + 2 * stride * j)) =
        IntTree.eval k t.1 (fun j => H (base + stride * (2 * j))) := by
      congr 1; funext j; congr 1; ring
    have he2 : IntTree.eval k t.2 (fun j => H (base + stride + 2 * stride * j)) =
        IntTree.eval k t.2 (fun j => H (base + stride * (2 * j + 1))) := by
      congr 1; funext j; congr 1; ring
    rw [he1, he2]
    ring

def mulTreeByCheb3Poly (src : IntTree 15) (g : List (ℕ × ℕ × ℕ × Int)) (dst : IntTree 15) : IntTree 15 :=
  IntTree.foldLeaves 15 src 0 1
    (fun idx val acc =>
      addCheb3TermListProd8 (idx % 32) ((idx / 32) % 32) (idx / 1024) val 1 acc g)
    dst

def cheb3MulSafePred (g : List (ℕ × ℕ × ℕ × Int)) (idx : ℕ) : Bool :=
  g.all (fun y => decide (idx % 32 + y.1 < 32 ∧ (idx / 32) % 32 + y.2.1 < 32 ∧ idx / 1024 + y.2.2.1 < 32))

theorem eval_mulTreeByCheb3Poly (src : IntTree 15) (g : List (ℕ × ℕ × ℕ × Int))
    (hsafe : IntTree.checkLeaves 15 src 0 1 (cheb3MulSafePred g) = true)
    (dst : IntTree 15) (u v t : ℝ) :
    IntTree.eval 15 (mulTreeByCheb3Poly src g dst) (cheb3Basis u v t) =
      IntTree.eval 15 dst (cheb3Basis u v t) +
        8 * evalCheb3List g u v t * IntTree.eval 15 src (cheb3Basis u v t) := by
  unfold mulTreeByCheb3Poly
  have hfold := IntTree.foldLeaves_additive_pred 15 src 0 1 (cheb3MulSafePred g) hsafe
    (fun idx val acc => addCheb3TermListProd8 (idx % 32) ((idx / 32) % 32) (idx / 1024) val 1 acc g)
    (fun tr => IntTree.eval 15 tr (cheb3Basis u v t))
    (fun idx => 8 * cheb3Basis u v t idx * evalCheb3List g u v t)
    (by
      intro j _ val acc _ hp
      have hidx : 0 + 1 * j = j := by omega
      rw [hidx] at hp ⊢
      have hq : ∀ y ∈ g, j % 32 + y.1 < 32 ∧ (j / 32) % 32 + y.2.1 < 32 ∧ j / 1024 + y.2.2.1 < 32 := by
        intro y hy
        unfold cheb3MulSafePred at hp
        rw [List.all_eq_true] at hp
        exact of_decide_eq_true (hp y hy)
      rw [eval_addCheb3TermListProd8 _ _ _ _ _ _ _ hq]
      unfold cheb3Basis
      push_cast
      ring)
    dst
  rw [hfold]
  have hmul_eval : ∀ (k : ℕ) (tr : IntTree k) (f : ℕ → ℝ) (c : ℝ),
      IntTree.eval k tr (fun j => c * f j) = c * IntTree.eval k tr f := by
    intro k tr f c
    induction k generalizing f with
    | zero => simp only [IntTree.eval]; ring
    | succ k ih =>
      simp only [IntTree.eval, ih]
      ring
  have hrew : (fun j : ℕ => 8 * cheb3Basis u v t (0 + 1 * j) * evalCheb3List g u v t) =
      (fun j : ℕ => (8 * evalCheb3List g u v t) * cheb3Basis u v t j) := by
    funext j
    rw [show 0 + 1 * j = j by omega]
    ring
  rw [hrew, hmul_eval]

def addQuadRowCheb3 (tr : IntTree 15) (p_i : List (ℕ × ℕ × ℕ × Int)) :
    List Int → List (List (ℕ × ℕ × ℕ × Int)) → IntTree 15
  | q_ij :: qrest, p_j :: brest =>
      let tr' := if q_ij = 0 then tr else addCheb3ListProd8 tr p_i p_j q_ij
      addQuadRowCheb3 tr' p_i qrest brest
  | _, _ => tr

def addQuadFormCheb3Go (basis : List (List (ℕ × ℕ × ℕ × Int))) (tacc : IntTree 15) :
    List (List Int) → List (List (ℕ × ℕ × ℕ × Int)) → IntTree 15
  | q_i :: qrest, p_i :: brest =>
      addQuadFormCheb3Go basis (addQuadRowCheb3 tacc p_i q_i basis) qrest brest
  | _, _ => tacc

def addQuadFormCheb3 (tr : IntTree 15) (Q : List (List Int))
    (basis : List (List (ℕ × ℕ × ℕ × Int))) : IntTree 15 :=
  addQuadFormCheb3Go basis tr Q basis

private theorem eval_addQuadRowCheb3 (tr : IntTree 15) (p_i : List (ℕ × ℕ × ℕ × Int))
    (q_i : List Int) (b : List (List (ℕ × ℕ × ℕ × Int)))
    (hlen : q_i.length = b.length)
    (hdeg : ∀ x ∈ p_i, ∀ p_j ∈ b, ∀ y ∈ p_j,
      x.1 + y.1 < 32 ∧ x.2.1 + y.2.1 < 32 ∧ x.2.2.1 + y.2.2.1 < 32)
    (u v t : ℝ) :
    IntTree.eval 15 (addQuadRowCheb3 tr p_i q_i b) (cheb3Basis u v t) =
      IntTree.eval 15 tr (cheb3Basis u v t) +
        8 * ∑ j ∈ Finset.range b.length,
          evalCheb3List p_i u v t * evalCheb3List (b.getD j []) u v t * (q_i.getD j 0 : ℝ) := by
  induction q_i generalizing tr b with
  | nil =>
    cases b with
    | nil => simp [addQuadRowCheb3]
    | cons _ _ => simp at hlen
  | cons q_ij qrest ih =>
    cases b with
    | nil => simp at hlen
    | cons p_j brest =>
      simp only [List.length_cons] at hlen ⊢
      have hlen' : qrest.length = brest.length := by omega
      have hdeg_hd : ∀ x ∈ p_i, ∀ y ∈ p_j,
          x.1 + y.1 < 32 ∧ x.2.1 + y.2.1 < 32 ∧ x.2.2.1 + y.2.2.1 < 32 :=
        fun x hx y hy => hdeg x hx p_j List.mem_cons_self y hy
      have hdeg_tl : ∀ x ∈ p_i, ∀ pj ∈ brest, ∀ y ∈ pj,
          x.1 + y.1 < 32 ∧ x.2.1 + y.2.1 < 32 ∧ x.2.2.1 + y.2.2.1 < 32 :=
        fun x hx pj hpj y hy => hdeg x hx pj (List.mem_cons_of_mem _ hpj) y hy
      simp only [addQuadRowCheb3]
      rw [ih _ brest hlen' hdeg_tl, Finset.sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      by_cases hq0 : q_ij = 0
      · subst hq0; simp only [↓reduceIte, Int.cast_zero, mul_zero, add_zero]
      · simp only [hq0, ↓reduceIte]
        rw [eval_addCheb3ListProd8 _ _ _ hdeg_hd]
        ring

private theorem eval_addQuadFormCheb3Go (basis : List (List (ℕ × ℕ × ℕ × Int)))
    (tr : IntTree 15) (Q : List (List Int)) (b : List (List (ℕ × ℕ × ℕ × Int)))
    (hlen : Q.length = b.length)
    (hrowlen : ∀ q_i ∈ Q, q_i.length = basis.length)
    (hdeg : ∀ p_i ∈ b, ∀ x ∈ p_i, ∀ p_j ∈ basis, ∀ y ∈ p_j,
      x.1 + y.1 < 32 ∧ x.2.1 + y.2.1 < 32 ∧ x.2.2.1 + y.2.2.1 < 32)
    (u v t : ℝ) :
    IntTree.eval 15 (addQuadFormCheb3Go basis tr Q b) (cheb3Basis u v t) =
      IntTree.eval 15 tr (cheb3Basis u v t) +
        8 * ∑ i ∈ Finset.range b.length, ∑ j ∈ Finset.range basis.length,
          evalCheb3List (b.getD i []) u v t * evalCheb3List (basis.getD j []) u v t *
            ((Q.getD i []).getD j 0 : ℝ) := by
  induction Q generalizing tr b with
  | nil =>
    cases b with
    | nil => simp [addQuadFormCheb3Go]
    | cons _ _ => simp at hlen
  | cons q_i qrest ih =>
    cases b with
    | nil => simp at hlen
    | cons p_i brest =>
      simp only [List.length_cons] at hlen ⊢
      have hlen' : qrest.length = brest.length := by omega
      have hqlen : q_i.length = basis.length := hrowlen q_i List.mem_cons_self
      have hrowlen' : ∀ qr ∈ qrest, qr.length = basis.length :=
        fun qr hqr => hrowlen qr (List.mem_cons_of_mem _ hqr)
      have hdeg_hd : ∀ x ∈ p_i, ∀ p_j ∈ basis, ∀ y ∈ p_j,
          x.1 + y.1 < 32 ∧ x.2.1 + y.2.1 < 32 ∧ x.2.2.1 + y.2.2.1 < 32 :=
        fun x hx p_j hpj y hy => hdeg p_i List.mem_cons_self x hx p_j hpj y hy
      have hdeg_tl : ∀ pi ∈ brest, ∀ x ∈ pi, ∀ p_j ∈ basis, ∀ y ∈ p_j,
          x.1 + y.1 < 32 ∧ x.2.1 + y.2.1 < 32 ∧ x.2.2.1 + y.2.2.1 < 32 :=
        fun pi hpi x hx p_j hpj y hy => hdeg pi (List.mem_cons_of_mem _ hpi) x hx p_j hpj y hy
      simp only [addQuadFormCheb3Go]
      rw [ih _ brest hlen' hrowlen' hdeg_tl, eval_addQuadRowCheb3 _ _ _ _ hqlen hdeg_hd,
        Finset.sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      ring

theorem eval_addQuadFormCheb3 (tr : IntTree 15) (Q : List (List Int))
    (basis : List (List (ℕ × ℕ × ℕ × Int)))
    (hlen : Q.length = basis.length)
    (hrowlen : ∀ q_i ∈ Q, q_i.length = basis.length)
    (hdeg : ∀ p_i ∈ basis, ∀ x ∈ p_i, ∀ p_j ∈ basis, ∀ y ∈ p_j,
      x.1 + y.1 < 32 ∧ x.2.1 + y.2.1 < 32 ∧ x.2.2.1 + y.2.2.1 < 32)
    (u v t : ℝ) :
    IntTree.eval 15 (addQuadFormCheb3 tr Q basis) (cheb3Basis u v t) =
      IntTree.eval 15 tr (cheb3Basis u v t) +
        8 * ∑ i ∈ Finset.range basis.length, ∑ j ∈ Finset.range basis.length,
          evalCheb3List (basis.getD i []) u v t * evalCheb3List (basis.getD j []) u v t *
            ((Q.getD i []).getD j 0 : ℝ) :=
  eval_addQuadFormCheb3Go basis tr Q basis hlen hrowlen hdeg u v t

def checkQuadShape (Q : List (List Int)) (n : ℕ) : Bool :=
  decide (Q.length = n) && Q.all (fun row => decide (row.length = n))

def checkBasisDeg16 (basis : List (List (ℕ × ℕ × ℕ × Int))) : Bool :=
  basis.all (fun p => p.all (fun x => decide (x.1 < 16 ∧ x.2.1 < 16 ∧ x.2.2.1 < 16)))

theorem quadShape_of_check (Q : List (List Int)) (n : ℕ) (h : checkQuadShape Q n = true) :
    Q.length = n ∧ ∀ q_i ∈ Q, q_i.length = n := by
  unfold checkQuadShape at h
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1, fun q hq => of_decide_eq_true (h.2 q hq)⟩

theorem basisDeg_of_check16 (basis : List (List (ℕ × ℕ × ℕ × Int)))
    (h : checkBasisDeg16 basis = true) :
    ∀ p_i ∈ basis, ∀ x ∈ p_i, ∀ p_j ∈ basis, ∀ y ∈ p_j,
      x.1 + y.1 < 32 ∧ x.2.1 + y.2.1 < 32 ∧ x.2.2.1 + y.2.2.1 < 32 := by
  unfold checkBasisDeg16 at h
  rw [List.all_eq_true] at h
  intro p_i hpi x hx p_j hpj y hy
  have h1 := of_decide_eq_true ((List.all_eq_true.mp (h p_i hpi)) x hx)
  have h2 := of_decide_eq_true ((List.all_eq_true.mp (h p_j hpj)) y hy)
  omega

end SpherePacking4DC36a
