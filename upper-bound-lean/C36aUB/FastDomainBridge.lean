module

public import C36aUB.MasterBound
public import C36aUB.Grid3Accum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
import C36aUB.Cert.Sin_sin_g0_sym_Data


@[expose] public section

namespace SpherePacking4DC36a

open scoped BigOperators


def checkListProdSafe13 (p q : List (ℕ × ℕ × ℕ × Int)) : Bool :=
  p.all (fun x => q.all (fun y => decide (x.1 + y.1 < 16 ∧ x.2.1 + y.2.1 < 16 ∧ x.2.2.1 + y.2.2.1 < 32)))

theorem listProdSafe13_of_check {p q : List (ℕ × ℕ × ℕ × Int)}
    (h : checkListProdSafe13 p q = true) :
    ∀ x ∈ p, ∀ y ∈ q, x.1 + y.1 < 16 ∧ x.2.1 + y.2.1 < 16 ∧ x.2.2.1 + y.2.2.1 < 32 := by
  unfold checkListProdSafe13 at h
  rw [List.all_eq_true] at h
  intro x hx y hy
  exact of_decide_eq_true ((List.all_eq_true.mp (h x hx)) y hy)

def checkListProdSafe15 (p q : List (ℕ × ℕ × ℕ × Int)) : Bool :=
  p.all (fun x => q.all (fun y => decide (x.1 + y.1 < 32 ∧ x.2.1 + y.2.1 < 32 ∧ x.2.2.1 + y.2.2.1 < 32)))

theorem listProdSafe15_of_check {p q : List (ℕ × ℕ × ℕ × Int)}
    (h : checkListProdSafe15 p q = true) :
    ∀ x ∈ p, ∀ y ∈ q, x.1 + y.1 < 32 ∧ x.2.1 + y.2.1 < 32 ∧ x.2.2.1 + y.2.2.1 < 32 := by
  unfold checkListProdSafe15 at h
  rw [List.all_eq_true] at h
  intro x hx y hy
  exact of_decide_eq_true ((List.all_eq_true.mp (h x hx)) y hy)

def checkScaledCheb3Deg13 : List (List (ℕ × ℕ × ℕ × Int) × Int) → Bool
  | [] => true
  | (p, _) :: rest => checkListDeg13 p && checkScaledCheb3Deg13 rest

def checkBilinDeg13 (b basis : List (List (ℕ × ℕ × ℕ × Int))) : Bool :=
  b.all (fun pi => basis.all (fun pj => checkListProdSafe13 pi pj))

theorem bilinDeg13_of_check (b basis : List (List (ℕ × ℕ × ℕ × Int)))
    (h : checkBilinDeg13 b basis = true) :
    ∀ pi ∈ b, ∀ x ∈ pi, ∀ pj ∈ basis, ∀ y ∈ pj,
      x.1 + y.1 < 16 ∧ x.2.1 + y.2.1 < 16 ∧ x.2.2.1 + y.2.2.1 < 32 := by
  unfold checkBilinDeg13 at h
  rw [List.all_eq_true] at h
  intro pi hpi x hx pj hpj y hy
  exact listProdSafe13_of_check ((List.all_eq_true.mp (h pi hpi)) pj hpj) x hx y hy

theorem evalGrid13_addLP_safe (g : Grid13) (p q : List (ℕ × ℕ × ℕ × Int))
    (hpq : ∀ x ∈ p, ∀ y ∈ q, x.1 + y.1 < 16 ∧ x.2.1 + y.2.1 < 16 ∧ x.2.2.1 + y.2.2.1 < 32)
    (scale : Int) (u v t : ℝ) :
    evalGrid13 (addG13LP g p q scale) u v t =
      evalGrid13 g u v t + 8 * (scale : ℝ) * evalCheb3List p u v t * evalCheb3List q u v t := by
  have hTL : ∀ (a1 b1 c1 : ℕ) (v1 : Int) (g0 : Grid13) (qs : List (ℕ × ℕ × ℕ × Int)),
      (∀ y ∈ qs, a1 + y.1 < 16 ∧ b1 + y.2.1 < 16 ∧ c1 + y.2.2.1 < 32) →
      evalGrid13 (addG13TL a1 b1 c1 v1 scale g0 qs) u v t =
        evalGrid13 g0 u v t +
          8 * (scale : ℝ) * ((v1 : ℝ) * (chebT a1 u * chebT b1 v * chebT c1 t)) * evalCheb3List qs u v t := by
    intro a1 b1 c1 v1 g0 qs hqs
    induction qs generalizing g0 with
    | nil => simp [addG13TL, evalCheb3List]
    | cons hd rest ih =>
      rcases hd with ⟨a2, b2, c2, v2⟩
      have hhd := hqs (a2, b2, c2, v2) List.mem_cons_self
      have hrest : ∀ y ∈ rest, a1 + y.1 < 16 ∧ b1 + y.2.1 < 16 ∧ c1 + y.2.2.1 < 32 :=
        fun y hy => hqs y (List.mem_cons_of_mem _ hy)
      simp only [addG13TL, evalCheb3List]
      rw [ih _ hrest, evalGrid13_addProd8 _ hhd.1 hhd.2.1 hhd.2.2, Int.cast_mul, Int.cast_mul]
      ring
  induction p generalizing g with
  | nil => simp [addG13LP, evalCheb3List]
  | cons hd rest ih =>
    rcases hd with ⟨a1, b1, c1, v1⟩
    have hhd : ∀ y ∈ q, a1 + y.1 < 16 ∧ b1 + y.2.1 < 16 ∧ c1 + y.2.2.1 < 32 :=
      fun y hy => hpq (a1, b1, c1, v1) List.mem_cons_self y hy
    have hrest : ∀ x ∈ rest, ∀ y ∈ q,
        x.1 + y.1 < 16 ∧ x.2.1 + y.2.1 < 16 ∧ x.2.2.1 + y.2.2.1 < 32 :=
      fun x hx y hy => hpq x (List.mem_cons_of_mem _ hx) y hy
    simp only [addG13LP, evalCheb3List]
    rw [ih _ hrest, hTL a1 b1 c1 v1 g q hhd]
    ring

theorem evalGrid15_addLP_safe (g : Grid15) (p q : List (ℕ × ℕ × ℕ × Int))
    (hpq : ∀ x ∈ p, ∀ y ∈ q, x.1 + y.1 < 32 ∧ x.2.1 + y.2.1 < 32 ∧ x.2.2.1 + y.2.2.1 < 32)
    (scale : Int) (u v t : ℝ) :
    evalGrid15 (addG15LP g p q scale) u v t =
      evalGrid15 g u v t + 8 * (scale : ℝ) * evalCheb3List p u v t * evalCheb3List q u v t := by
  have hTL : ∀ (a1 b1 c1 : ℕ) (v1 : Int) (g0 : Grid15) (qs : List (ℕ × ℕ × ℕ × Int)),
      (∀ y ∈ qs, a1 + y.1 < 32 ∧ b1 + y.2.1 < 32 ∧ c1 + y.2.2.1 < 32) →
      evalGrid15 (addG15TL a1 b1 c1 v1 scale g0 qs) u v t =
        evalGrid15 g0 u v t +
          8 * (scale : ℝ) * ((v1 : ℝ) * (chebT a1 u * chebT b1 v * chebT c1 t)) * evalCheb3List qs u v t := by
    intro a1 b1 c1 v1 g0 qs hqs
    induction qs generalizing g0 with
    | nil => simp [addG15TL, evalCheb3List]
    | cons hd rest ih =>
      rcases hd with ⟨a2, b2, c2, v2⟩
      have hhd := hqs (a2, b2, c2, v2) List.mem_cons_self
      have hrest : ∀ y ∈ rest, a1 + y.1 < 32 ∧ b1 + y.2.1 < 32 ∧ c1 + y.2.2.1 < 32 :=
        fun y hy => hqs y (List.mem_cons_of_mem _ hy)
      simp only [addG15TL, evalCheb3List]
      rw [ih _ hrest, evalGrid15_addProd8 _ hhd.1 hhd.2.1 hhd.2.2, Int.cast_mul, Int.cast_mul]
      ring
  induction p generalizing g with
  | nil => simp [addG15LP, evalCheb3List]
  | cons hd rest ih =>
    rcases hd with ⟨a1, b1, c1, v1⟩
    have hhd : ∀ y ∈ q, a1 + y.1 < 32 ∧ b1 + y.2.1 < 32 ∧ c1 + y.2.2.1 < 32 :=
      fun y hy => hpq (a1, b1, c1, v1) List.mem_cons_self y hy
    have hrest : ∀ x ∈ rest, ∀ y ∈ q,
        x.1 + y.1 < 32 ∧ x.2.1 + y.2.1 < 32 ∧ x.2.2.1 + y.2.2.1 < 32 :=
      fun x hx y hy => hpq x (List.mem_cons_of_mem _ hx) y hy
    simp only [addG15LP, evalCheb3List]
    rw [ih _ hrest, hTL a1 b1 c1 v1 g q hhd]
    ring


def accumScaledG13 : List (List (ℕ × ℕ × ℕ × Int) × Int) → Grid13 → Grid13
  | [], acc => acc
  | (p, c) :: rest, acc => accumScaledG13 rest (if c = 0 then acc else addG13Scaled acc p c)

theorem eval_accumScaledG13 (xs : List (List (ℕ × ℕ × ℕ × Int) × Int))
    (hxs : checkScaledCheb3Deg13 xs = true) (acc : Grid13) (u v t : ℝ) :
    evalGrid13 (accumScaledG13 xs acc) u v t =
      evalGrid13 acc u v t + evalScaledCheb3Sum xs u v t := by
  induction xs generalizing acc with
  | nil => simp [accumScaledG13, evalScaledCheb3Sum]
  | cons hd rest ih =>
    rcases hd with ⟨p, c⟩
    simp only [checkScaledCheb3Deg13, Bool.and_eq_true] at hxs
    simp only [accumScaledG13, evalScaledCheb3Sum]
    rw [ih hxs.2]
    by_cases hc : c = 0
    · subst hc; simp
    · simp only [hc, ↓reduceIte]
      rw [evalGrid13_addScaled _ p (listDeg13_of_check p hxs.1)]
      ring

def addBilinRowG13 (g : Grid13) (p_i : List (ℕ × ℕ × ℕ × Int)) :
    List Int → List (List (ℕ × ℕ × ℕ × Int)) → Grid13
  | q_ij :: qrest, p_j :: brest =>
      let g' := if q_ij = 0 then g else addG13LP g p_i p_j q_ij
      addBilinRowG13 g' p_i qrest brest
  | _, _ => g

def addBilinFormG13 (g : Grid13) :
    List (List Int) → List (List (ℕ × ℕ × ℕ × Int)) → List (List (ℕ × ℕ × ℕ × Int)) → Grid13
  | q_i :: qrest, p_i :: brest, basis =>
      addBilinFormG13 (addBilinRowG13 g p_i q_i basis) qrest brest basis
  | _, _, _ => g

private theorem eval_addBilinRowG13 (g : Grid13) (p_i : List (ℕ × ℕ × ℕ × Int))
    (q_i : List Int) (b : List (List (ℕ × ℕ × ℕ × Int)))
    (hlen : q_i.length = b.length)
    (hdeg : ∀ x ∈ p_i, ∀ p_j ∈ b, ∀ y ∈ p_j,
      x.1 + y.1 < 16 ∧ x.2.1 + y.2.1 < 16 ∧ x.2.2.1 + y.2.2.1 < 32)
    (u v t : ℝ) :
    evalGrid13 (addBilinRowG13 g p_i q_i b) u v t =
      evalGrid13 g u v t +
        8 * ∑ j ∈ Finset.range b.length,
          evalCheb3List p_i u v t * evalCheb3List (b.getD j []) u v t * (q_i.getD j 0 : ℝ) := by
  induction q_i generalizing g b with
  | nil =>
    cases b with
    | nil => simp [addBilinRowG13]
    | cons _ _ => simp at hlen
  | cons q_ij qrest ih =>
    cases b with
    | nil => simp at hlen
    | cons p_j brest =>
      simp only [List.length_cons] at hlen ⊢
      have hlen' : qrest.length = brest.length := by omega
      have hdeg_hd : ∀ x ∈ p_i, ∀ y ∈ p_j,
          x.1 + y.1 < 16 ∧ x.2.1 + y.2.1 < 16 ∧ x.2.2.1 + y.2.2.1 < 32 :=
        fun x hx y hy => hdeg x hx p_j List.mem_cons_self y hy
      have hdeg_tl : ∀ x ∈ p_i, ∀ pj ∈ brest, ∀ y ∈ pj,
          x.1 + y.1 < 16 ∧ x.2.1 + y.2.1 < 16 ∧ x.2.2.1 + y.2.2.1 < 32 :=
        fun x hx pj hpj y hy => hdeg x hx pj (List.mem_cons_of_mem _ hpj) y hy
      simp only [addBilinRowG13]
      rw [ih _ brest hlen' hdeg_tl, Finset.sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      by_cases hq0 : q_ij = 0
      · subst hq0; simp only [↓reduceIte, Int.cast_zero, mul_zero, add_zero]
      · simp only [hq0, ↓reduceIte]
        rw [evalGrid13_addLP_safe _ _ _ hdeg_hd]
        ring

theorem eval_addBilinFormG13 (g : Grid13) (Q : List (List Int))
    (b basis : List (List (ℕ × ℕ × ℕ × Int)))
    (hlen : Q.length = b.length)
    (hrowlen : ∀ q_i ∈ Q, q_i.length = basis.length)
    (hdeg : ∀ p_i ∈ b, ∀ x ∈ p_i, ∀ p_j ∈ basis, ∀ y ∈ p_j,
      x.1 + y.1 < 16 ∧ x.2.1 + y.2.1 < 16 ∧ x.2.2.1 + y.2.2.1 < 32)
    (u v t : ℝ) :
    evalGrid13 (addBilinFormG13 g Q b basis) u v t =
      evalGrid13 g u v t +
        8 * ∑ i ∈ Finset.range b.length, ∑ j ∈ Finset.range basis.length,
          evalCheb3List (b.getD i []) u v t * evalCheb3List (basis.getD j []) u v t *
            ((Q.getD i []).getD j 0 : ℝ) := by
  induction Q generalizing g b with
  | nil =>
    cases b with
    | nil => simp [addBilinFormG13]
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
          x.1 + y.1 < 16 ∧ x.2.1 + y.2.1 < 16 ∧ x.2.2.1 + y.2.2.1 < 32 :=
        fun x hx p_j hpj y hy => hdeg p_i List.mem_cons_self x hx p_j hpj y hy
      have hdeg_tl : ∀ pi ∈ brest, ∀ x ∈ pi, ∀ p_j ∈ basis, ∀ y ∈ p_j,
          x.1 + y.1 < 16 ∧ x.2.1 + y.2.1 < 16 ∧ x.2.2.1 + y.2.2.1 < 32 :=
        fun pi hpi x hx p_j hpj y hy => hdeg pi (List.mem_cons_of_mem _ hpi) x hx p_j hpj y hy
      simp only [addBilinFormG13]
      rw [ih _ brest hlen' hrowlen' hdeg_tl, eval_addBilinRowG13 _ _ _ _ hqlen hdeg_hd,
          Finset.sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      ring

def accumPutinar3G13 :
    List (List (ℕ × ℕ × ℕ × Int) × List (ℕ × ℕ × ℕ × Int) × Int) → Grid13 → Grid13
  | [], acc => acc
  | (g, s, w) :: rest, acc => accumPutinar3G13 rest (addG13LP acc g s w)

def checkPutinar3Safe13 :
    List (List (ℕ × ℕ × ℕ × Int) × List (ℕ × ℕ × ℕ × Int) × Int) → Bool
  | [] => true
  | (g, s, w) :: rest => decide (0 ≤ w) && checkListProdSafe13 g s && checkPutinar3Safe13 rest

theorem eval_accumPutinar3G13_nonneg
    (terms : List (List (ℕ × ℕ × ℕ × Int) × List (ℕ × ℕ × ℕ × Int) × Int))
    (hsafe : checkPutinar3Safe13 terms = true)
    (u v t : ℝ)
    (hnn : ∀ gs ∈ terms, 0 ≤ evalCheb3List gs.1 u v t ∧ 0 ≤ evalCheb3List gs.2.1 u v t)
    (acc : Grid13) :
    evalGrid13 acc u v t ≤ evalGrid13 (accumPutinar3G13 terms acc) u v t := by
  induction terms generalizing acc with
  | nil => simp [accumPutinar3G13]
  | cons hd rest ih =>
    rcases hd with ⟨g, s, w⟩
    simp only [checkPutinar3Safe13, Bool.and_eq_true, decide_eq_true_eq] at hsafe
    rcases hsafe with ⟨⟨hw_nn, hmul_safe⟩, hrest_safe⟩
    have hhd := hnn (g, s, w) List.mem_cons_self
    have hrest : ∀ gs ∈ rest, 0 ≤ evalCheb3List gs.1 u v t ∧ 0 ≤ evalCheb3List gs.2.1 u v t :=
      fun gs hgs => hnn gs (List.mem_cons_of_mem _ hgs)
    simp only [accumPutinar3G13]
    have hstep := ih hrest_safe hrest (addG13LP acc g s w)
    rw [evalGrid13_addLP_safe _ g s (listProdSafe13_of_check hmul_safe) w u v t] at hstep
    have hprod : 0 ≤ 8 * (w : ℝ) * evalCheb3List g u v t * evalCheb3List s u v t := by
      have hg := hhd.1; have hs := hhd.2
      have hw : (0 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw_nn
      positivity
    linarith

def putinar3ResidG13
    (terms : List (List (ℕ × ℕ × ℕ × Int) × List (ℕ × ℕ × ℕ × Int) × Int))
    (target : List (ℕ × ℕ × ℕ × Int)) (S_t c0 : Int)
    (rem : List (ℕ × ℕ × ℕ × Int)) : Grid13 :=
  let g0 := accumPutinar3G13 terms grid13Zero
  let g1 := addG13Scaled g0 target S_t
  let g2 := addG13Scaled g1 [(0, 0, 0, c0)] 1
  addG13Scaled g2 rem (-1)

theorem evalCheb3_le_zero_of_putinar_fast
    (terms : List (List (ℕ × ℕ × ℕ × Int) × List (ℕ × ℕ × ℕ × Int) × Int))
    (target : List (ℕ × ℕ × ℕ × Int)) (S_t c0 : Int) (hSt : 0 < S_t)
    (rem : List (ℕ × ℕ × ℕ × Int))
    (hsafe : checkPutinar3Safe13 terms = true)
    (ht_deg : checkListDeg13 target = true)
    (hr_deg : checkListDeg13 rem = true)
    (hmargin : cheb3L1Int rem ≤ c0)
    (hzero : grid13AllZero (putinar3ResidG13 terms target S_t c0 rem) = true)
    {u v t : ℝ} (hu1 : -1 ≤ u) (hu2 : u ≤ 1)
    (hv1 : -1 ≤ v) (hv2 : v ≤ 1)
    (ht1 : -1 ≤ t) (ht2 : t ≤ 1)
    (hnn : ∀ gs ∈ terms, 0 ≤ evalCheb3List gs.1 u v t ∧ 0 ≤ evalCheb3List gs.2.1 u v t) :
    evalCheb3List target u v t ≤ 0 := by
  have heval0 := evalGrid13_eq_zero_of_allZero _ hzero u v t
  unfold putinar3ResidG13 at heval0
  dsimp only at heval0
  have hc0_deg : ∀ x ∈ ([(0, 0, 0, c0)] : List (ℕ × ℕ × ℕ × Int)), x.1 < 16 ∧ x.2.1 < 16 ∧ x.2.2.1 < 32 := by
    intro x hx; simp only [List.mem_singleton] at hx; subst hx; simp
  rw [evalGrid13_addScaled _ rem (listDeg13_of_check rem hr_deg),
      evalGrid13_addScaled _ [(0, 0, 0, c0)] hc0_deg,
      evalGrid13_addScaled _ target (listDeg13_of_check target ht_deg)] at heval0
  simp only [evalCheb3List, chebT, Int.cast_one, Int.cast_neg, one_mul, mul_one, add_zero] at heval0
  have hput := eval_accumPutinar3G13_nonneg terms hsafe u v t hnn grid13Zero
  rw [evalGrid13_zero] at hput
  have hrem := evalCheb3_le_zero_of_l1_margin c0 rem hmargin hu1 hu2 hv1 hv2 ht1 ht2
  have hSt_pos : (0 : ℝ) < (S_t : ℝ) := Int.cast_pos.mpr hSt
  have hmul : (S_t : ℝ) * evalCheb3List target u v t ≤ 0 := by linarith
  exact nonpos_of_mul_nonpos_right hmul hSt_pos

def checkLinearPutinarSafe13 : List (List (ℕ × ℕ × ℕ × Int) × Int) → Bool
  | [] => true
  | (p, w) :: rest => decide (0 ≤ w) && checkListDeg13 p && checkLinearPutinarSafe13 rest

theorem eval_accumScaledG13_nonneg
    (terms : List (List (ℕ × ℕ × ℕ × Int) × Int))
    (hsafe : checkLinearPutinarSafe13 terms = true)
    (u v t : ℝ)
    (hnn : ∀ pw ∈ terms, 0 ≤ evalCheb3List pw.1 u v t)
    (acc : Grid13) :
    evalGrid13 acc u v t ≤ evalGrid13 (accumScaledG13 terms acc) u v t := by
  induction terms generalizing acc with
  | nil => simp [accumScaledG13]
  | cons hd rest ih =>
    rcases hd with ⟨p, w⟩
    simp only [checkLinearPutinarSafe13, Bool.and_eq_true, decide_eq_true_eq] at hsafe
    rcases hsafe with ⟨⟨hw_nn, hp_deg⟩, hrest_safe⟩
    have hhd := hnn (p, w) List.mem_cons_self
    have hrest : ∀ pw ∈ rest, 0 ≤ evalCheb3List pw.1 u v t :=
      fun pw hpw => hnn pw (List.mem_cons_of_mem _ hpw)
    simp only [accumScaledG13]
    have hstep := ih hrest_safe hrest (if w = 0 then acc else addG13Scaled acc p w)
    by_cases hw0 : w = 0
    · subst hw0; simp only [↓reduceIte] at hstep ⊢; exact hstep
    · simp only [hw0, ↓reduceIte] at hstep ⊢
      rw [evalGrid13_addScaled _ p (listDeg13_of_check p hp_deg) w u v t] at hstep
      have hprod : 0 ≤ (w : ℝ) * evalCheb3List p u v t := by
        have hw : (0 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw_nn
        positivity
      linarith

def linearPutinarResidG13
    (terms : List (List (ℕ × ℕ × ℕ × Int) × Int))
    (target : List (ℕ × ℕ × ℕ × Int)) (S_t c0 : Int)
    (rem : List (ℕ × ℕ × ℕ × Int)) : Grid13 :=
  let g0 := accumScaledG13 terms grid13Zero
  let g1 := addG13Scaled g0 target S_t
  let g2 := addG13Scaled g1 [(0, 0, 0, c0)] 1
  addG13Scaled g2 rem (-1)

theorem evalCheb3_le_zero_of_linear_putinar_g13
    (terms : List (List (ℕ × ℕ × ℕ × Int) × Int))
    (target : List (ℕ × ℕ × ℕ × Int)) (S_t c0 : Int) (hSt : 0 < S_t)
    (rem : List (ℕ × ℕ × ℕ × Int))
    (hsafe : checkLinearPutinarSafe13 terms = true)
    (ht_deg : checkListDeg13 target = true)
    (hr_deg : checkListDeg13 rem = true)
    (hmargin : cheb3L1Int rem ≤ c0)
    (hzero : grid13AllZero (linearPutinarResidG13 terms target S_t c0 rem) = true)
    {u v t : ℝ} (hu1 : -1 ≤ u) (hu2 : u ≤ 1)
    (hv1 : -1 ≤ v) (hv2 : v ≤ 1)
    (ht1 : -1 ≤ t) (ht2 : t ≤ 1)
    (hnn : ∀ pw ∈ terms, 0 ≤ evalCheb3List pw.1 u v t) :
    evalCheb3List target u v t ≤ 0 := by
  have heval0 := evalGrid13_eq_zero_of_allZero _ hzero u v t
  unfold linearPutinarResidG13 at heval0
  dsimp only at heval0
  have hc0_deg : ∀ x ∈ ([(0, 0, 0, c0)] : List (ℕ × ℕ × ℕ × Int)), x.1 < 16 ∧ x.2.1 < 16 ∧ x.2.2.1 < 32 := by
    intro x hx; simp only [List.mem_singleton] at hx; subst hx; simp
  rw [evalGrid13_addScaled _ rem (listDeg13_of_check rem hr_deg),
      evalGrid13_addScaled _ [(0, 0, 0, c0)] hc0_deg,
      evalGrid13_addScaled _ target (listDeg13_of_check target ht_deg)] at heval0
  simp only [evalCheb3List, chebT, Int.cast_one, Int.cast_neg, one_mul, mul_one, add_zero] at heval0
  have hput := eval_accumScaledG13_nonneg terms hsafe u v t hnn grid13Zero
  rw [evalGrid13_zero] at hput
  have hrem := evalCheb3_le_zero_of_l1_margin c0 rem hmargin hu1 hu2 hv1 hv2 ht1 ht2
  have hSt_pos : (0 : ℝ) < (S_t : ℝ) := Int.cast_pos.mpr hSt
  have hmul : (S_t : ℝ) * evalCheb3List target u v t ≤ 0 := by linarith
  exact nonpos_of_mul_nonpos_right hmul hSt_pos

theorem evalCheb3_prod_nonneg_g13
    (g p r : List (ℕ × ℕ × ℕ × Int))
    (hr : checkListDeg13 r = true)
    (hsafe : checkListProdSafe13 g p = true)
    (hzero : grid13AllZero (addG13Scaled (addG13LP grid13Zero g p 1) r (-1)) = true)
    {u v t : ℝ} (hg : 0 ≤ evalCheb3List g u v t) (hp : 0 ≤ evalCheb3List p u v t) :
    0 ≤ evalCheb3List r u v t := by
  have hz := evalGrid13_eq_zero_of_allZero _ hzero u v t
  rw [evalGrid13_addScaled _ r (listDeg13_of_check r hr),
      evalGrid13_addLP_safe _ g p (listProdSafe13_of_check hsafe) 1 u v t,
      evalGrid13_zero] at hz
  simp only [Int.cast_neg, Int.cast_one, mul_one, zero_add] at hz
  have h8 : 0 ≤ 8 * evalCheb3List g u v t * evalCheb3List p u v t := by positivity
  linarith

theorem evalCheb3_lincomb2_eq_fast
    (p q r : List (ℕ × ℕ × ℕ × Int)) (a b c : Int)
    (hp : checkListDeg13 p = true) (hq : checkListDeg13 q = true) (hr : checkListDeg13 r = true)
    (hzero : grid13AllZero
      (addG13Scaled (addG13Scaled (addG13Scaled grid13Zero p a) q b) r (-c)) = true)
    (u v t : ℝ) :
    (a : ℝ) * evalCheb3List p u v t + (b : ℝ) * evalCheb3List q u v t =
      (c : ℝ) * evalCheb3List r u v t := by
  have hz := evalGrid13_eq_zero_of_allZero _ hzero u v t
  rw [evalGrid13_addScaled _ r (listDeg13_of_check r hr),
      evalGrid13_addScaled _ q (listDeg13_of_check q hq),
      evalGrid13_addScaled _ p (listDeg13_of_check p hp),
      evalGrid13_zero] at hz
  simp only [Int.cast_neg, zero_add] at hz
  linarith

theorem evalCheb3_mul_eq_fast
    (g p r : List (ℕ × ℕ × ℕ × Int)) (c : Int)
    (_hp : checkListDeg13 p = true) (hr : checkListDeg13 r = true)
    (hsafe : checkListProdSafe13 g p = true)
    (hzero : grid13AllZero (addG13Scaled (addG13LP grid13Zero g p 1) r (-c)) = true)
    (u v t : ℝ) :
    8 * evalCheb3List g u v t * evalCheb3List p u v t = (c : ℝ) * evalCheb3List r u v t := by
  have hz := evalGrid13_eq_zero_of_allZero _ hzero u v t
  rw [evalGrid13_addScaled _ r (listDeg13_of_check r hr),
      evalGrid13_addLP_safe _ g p (listProdSafe13_of_check hsafe) 1 u v t,
      evalGrid13_zero] at hz
  simp only [Int.cast_neg, Int.cast_one, mul_one, zero_add] at hz
  linarith

theorem evalCheb3_mul_add_eq_fast
    (g p q r : List (ℕ × ℕ × ℕ × Int)) (a b c : Int)
    (_hp : checkListDeg13 p = true) (hq : checkListDeg13 q = true) (hr : checkListDeg13 r = true)
    (hsafe : checkListProdSafe13 g p = true)
    (hzero : grid13AllZero
      (addG13Scaled (addG13Scaled (addG13LP grid13Zero g p a) q b) r (-c)) = true)
    (u v t : ℝ) :
    8 * evalCheb3List g u v t * ((a : ℝ) * evalCheb3List p u v t) +
      (b : ℝ) * evalCheb3List q u v t = (c : ℝ) * evalCheb3List r u v t := by
  have hz := evalGrid13_eq_zero_of_allZero _ hzero u v t
  rw [evalGrid13_addScaled _ r (listDeg13_of_check r hr),
      evalGrid13_addScaled _ q (listDeg13_of_check q hq),
      evalGrid13_addLP_safe _ g p (listProdSafe13_of_check hsafe) a u v t,
      evalGrid13_zero] at hz
  simp only [Int.cast_neg, zero_add] at hz
  have hcomm : 8 * evalCheb3List g u v t * ((a : ℝ) * evalCheb3List p u v t) =
      8 * (a : ℝ) * evalCheb3List g u v t * evalCheb3List p u v t := by ring
  linarith

theorem evalCheb3_sum_eq_fast (xs : List (List (ℕ × ℕ × ℕ × Int) × Int))
    (r : List (ℕ × ℕ × ℕ × Int)) (c : Int)
    (hxs : checkScaledCheb3Deg13 xs = true) (hr : checkListDeg13 r = true)
    (hzero : grid13AllZero (addG13Scaled (accumScaledG13 xs grid13Zero) r (-c)) = true)
    (u v t : ℝ) :
    evalScaledCheb3Sum xs u v t = (c : ℝ) * evalCheb3List r u v t := by
  have hz := evalGrid13_eq_zero_of_allZero _ hzero u v t
  rw [evalGrid13_addScaled _ r (listDeg13_of_check r hr),
      eval_accumScaledG13 xs hxs, evalGrid13_zero] at hz
  simp only [Int.cast_neg, zero_add] at hz
  linarith

theorem eval_band_compress_3d_fast
    (Q_band : List (List Int)) (b_band basis : List (List (ℕ × ℕ × ℕ × Int)))
    (S_band : List (ℕ × ℕ × ℕ × Int))
    (hsh : checkBilinShape Q_band b_band.length basis.length = true)
    (hdeg : checkBilinDeg13 b_band basis = true)
    (hSdeg : checkListDeg13 S_band = true)
    (hzero : grid13AllZero
      (addG13Scaled (addBilinFormG13 grid13Zero Q_band b_band basis) S_band (-1)) = true)
    (u v t : ℝ) :
    8 * ∑ i ∈ Finset.range b_band.length, ∑ j ∈ Finset.range basis.length,
      evalCheb3List (b_band.getD i []) u v t * evalCheb3List (basis.getD j []) u v t *
        ((Q_band.getD i []).getD j 0 : ℝ) = evalCheb3List S_band u v t := by
  obtain ⟨hlen, hrlen⟩ := bilinShape_of_check Q_band b_band.length basis.length hsh
  have hz := evalGrid13_eq_zero_of_allZero _ hzero u v t
  rw [evalGrid13_addScaled _ S_band (listDeg13_of_check S_band hSdeg),
      eval_addBilinFormG13 _ Q_band b_band basis hlen hrlen (bilinDeg13_of_check b_band basis hdeg),
      evalGrid13_zero] at hz
  simp only [Int.cast_neg, Int.cast_one, zero_add] at hz
  linarith


def accumScaledG15 : List (List (ℕ × ℕ × ℕ × Int) × Int) → Grid15 → Grid15
  | [], acc => acc
  | (p, c) :: rest, acc => accumScaledG15 rest (if c = 0 then acc else addG15Scaled acc p c)

theorem eval_accumScaledG15 (xs : List (List (ℕ × ℕ × ℕ × Int) × Int))
    (hxs : checkScaledCheb3Deg32 xs = true) (acc : Grid15) (u v t : ℝ) :
    evalGrid15 (accumScaledG15 xs acc) u v t =
      evalGrid15 acc u v t + evalScaledCheb3Sum xs u v t := by
  induction xs generalizing acc with
  | nil => simp [accumScaledG15, evalScaledCheb3Sum]
  | cons hd rest ih =>
    rcases hd with ⟨p, c⟩
    simp only [checkScaledCheb3Deg32, Bool.and_eq_true] at hxs
    simp only [accumScaledG15, evalScaledCheb3Sum]
    rw [ih hxs.2]
    by_cases hc : c = 0
    · subst hc; simp
    · simp only [hc, ↓reduceIte]
      rw [evalGrid15_addScaled _ p (listDeg32_of_check p hxs.1)]
      ring

def addBilinRowG15 (g : Grid15) (p_i : List (ℕ × ℕ × ℕ × Int)) :
    List Int → List (List (ℕ × ℕ × ℕ × Int)) → Grid15
  | q_ij :: qrest, p_j :: brest =>
      let g' := if q_ij = 0 then g else addG15LP g p_i p_j q_ij
      addBilinRowG15 g' p_i qrest brest
  | _, _ => g

def addBilinFormG15 (g : Grid15) :
    List (List Int) → List (List (ℕ × ℕ × ℕ × Int)) → List (List (ℕ × ℕ × ℕ × Int)) → Grid15
  | q_i :: qrest, p_i :: brest, basis =>
      addBilinFormG15 (addBilinRowG15 g p_i q_i basis) qrest brest basis
  | _, _, _ => g

private theorem eval_addBilinRowG15 (g : Grid15) (p_i : List (ℕ × ℕ × ℕ × Int))
    (q_i : List Int) (b : List (List (ℕ × ℕ × ℕ × Int)))
    (hlen : q_i.length = b.length)
    (hdeg : ∀ x ∈ p_i, ∀ p_j ∈ b, ∀ y ∈ p_j,
      x.1 + y.1 < 32 ∧ x.2.1 + y.2.1 < 32 ∧ x.2.2.1 + y.2.2.1 < 32)
    (u v t : ℝ) :
    evalGrid15 (addBilinRowG15 g p_i q_i b) u v t =
      evalGrid15 g u v t +
        8 * ∑ j ∈ Finset.range b.length,
          evalCheb3List p_i u v t * evalCheb3List (b.getD j []) u v t * (q_i.getD j 0 : ℝ) := by
  induction q_i generalizing g b with
  | nil =>
    cases b with
    | nil => simp [addBilinRowG15]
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
      simp only [addBilinRowG15]
      rw [ih _ brest hlen' hdeg_tl, Finset.sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      by_cases hq0 : q_ij = 0
      · subst hq0; simp only [↓reduceIte, Int.cast_zero, mul_zero, add_zero]
      · simp only [hq0, ↓reduceIte]
        rw [evalGrid15_addLP_safe _ _ _ hdeg_hd]
        ring

theorem eval_addBilinFormG15 (g : Grid15) (Q : List (List Int))
    (b basis : List (List (ℕ × ℕ × ℕ × Int)))
    (hlen : Q.length = b.length)
    (hrowlen : ∀ q_i ∈ Q, q_i.length = basis.length)
    (hdeg : ∀ p_i ∈ b, ∀ x ∈ p_i, ∀ p_j ∈ basis, ∀ y ∈ p_j,
      x.1 + y.1 < 32 ∧ x.2.1 + y.2.1 < 32 ∧ x.2.2.1 + y.2.2.1 < 32)
    (u v t : ℝ) :
    evalGrid15 (addBilinFormG15 g Q b basis) u v t =
      evalGrid15 g u v t +
        8 * ∑ i ∈ Finset.range b.length, ∑ j ∈ Finset.range basis.length,
          evalCheb3List (b.getD i []) u v t * evalCheb3List (basis.getD j []) u v t *
            ((Q.getD i []).getD j 0 : ℝ) := by
  induction Q generalizing g b with
  | nil =>
    cases b with
    | nil => simp [addBilinFormG15]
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
      simp only [addBilinFormG15]
      rw [ih _ brest hlen' hrowlen' hdeg_tl, eval_addBilinRowG15 _ _ _ _ hqlen hdeg_hd,
          Finset.sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      ring

def checkLinearPutinarSafe15 : List (List (ℕ × ℕ × ℕ × Int) × Int) → Bool
  | [] => true
  | (p, w) :: rest => decide (0 ≤ w) && checkListDeg32 p && checkLinearPutinarSafe15 rest

theorem eval_accumScaledG15_nonneg
    (terms : List (List (ℕ × ℕ × ℕ × Int) × Int))
    (hsafe : checkLinearPutinarSafe15 terms = true)
    (u v t : ℝ)
    (hnn : ∀ pw ∈ terms, 0 ≤ evalCheb3List pw.1 u v t)
    (acc : Grid15) :
    evalGrid15 acc u v t ≤ evalGrid15 (accumScaledG15 terms acc) u v t := by
  induction terms generalizing acc with
  | nil => simp [accumScaledG15]
  | cons hd rest ih =>
    rcases hd with ⟨p, w⟩
    simp only [checkLinearPutinarSafe15, Bool.and_eq_true, decide_eq_true_eq] at hsafe
    rcases hsafe with ⟨⟨hw_nn, hp_deg⟩, hrest_safe⟩
    have hhd := hnn (p, w) List.mem_cons_self
    have hrest : ∀ pw ∈ rest, 0 ≤ evalCheb3List pw.1 u v t :=
      fun pw hpw => hnn pw (List.mem_cons_of_mem _ hpw)
    simp only [accumScaledG15]
    have hstep := ih hrest_safe hrest (if w = 0 then acc else addG15Scaled acc p w)
    by_cases hw0 : w = 0
    · subst hw0; simp only [↓reduceIte] at hstep ⊢; exact hstep
    · simp only [hw0, ↓reduceIte] at hstep ⊢
      rw [evalGrid15_addScaled _ p (listDeg32_of_check p hp_deg) w u v t] at hstep
      have hprod : 0 ≤ (w : ℝ) * evalCheb3List p u v t := by
        have hw : (0 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw_nn
        positivity
      linarith

def linearPutinarResidG15
    (terms : List (List (ℕ × ℕ × ℕ × Int) × Int))
    (target : List (ℕ × ℕ × ℕ × Int)) (S_t c0 : Int)
    (rem : List (ℕ × ℕ × ℕ × Int)) : Grid15 :=
  let g0 := accumScaledG15 terms grid15Zero
  let g1 := addG15Scaled g0 target S_t
  let g2 := addG15Scaled g1 [(0, 0, 0, c0)] 1
  addG15Scaled g2 rem (-1)

theorem evalCheb3_le_zero_of_linear_putinar_g15
    (terms : List (List (ℕ × ℕ × ℕ × Int) × Int))
    (target : List (ℕ × ℕ × ℕ × Int)) (S_t c0 : Int) (hSt : 0 < S_t)
    (rem : List (ℕ × ℕ × ℕ × Int))
    (hsafe : checkLinearPutinarSafe15 terms = true)
    (ht_deg : checkListDeg32 target = true)
    (hr_deg : checkListDeg32 rem = true)
    (hmargin : cheb3L1Int rem ≤ c0)
    (hzero : grid15AllZero (linearPutinarResidG15 terms target S_t c0 rem) = true)
    {u v t : ℝ} (hu1 : -1 ≤ u) (hu2 : u ≤ 1)
    (hv1 : -1 ≤ v) (hv2 : v ≤ 1)
    (ht1 : -1 ≤ t) (ht2 : t ≤ 1)
    (hnn : ∀ pw ∈ terms, 0 ≤ evalCheb3List pw.1 u v t) :
    evalCheb3List target u v t ≤ 0 := by
  have heval0 := evalGrid15_eq_zero_of_allZero _ hzero u v t
  unfold linearPutinarResidG15 at heval0
  dsimp only at heval0
  have hc0_deg : ∀ x ∈ ([(0, 0, 0, c0)] : List (ℕ × ℕ × ℕ × Int)), x.1 < 32 ∧ x.2.1 < 32 ∧ x.2.2.1 < 32 := by
    intro x hx; simp only [List.mem_singleton] at hx; subst hx; simp
  rw [evalGrid15_addScaled _ rem (listDeg32_of_check rem hr_deg),
      evalGrid15_addScaled _ [(0, 0, 0, c0)] hc0_deg,
      evalGrid15_addScaled _ target (listDeg32_of_check target ht_deg)] at heval0
  simp only [evalCheb3List, chebT, Int.cast_one, Int.cast_neg, one_mul, mul_one, add_zero] at heval0
  have hput := eval_accumScaledG15_nonneg terms hsafe u v t hnn grid15Zero
  rw [evalGrid15_zero] at hput
  have hrem := evalCheb3_le_zero_of_l1_margin c0 rem hmargin hu1 hu2 hv1 hv2 ht1 ht2
  have hSt_pos : (0 : ℝ) < (S_t : ℝ) := Int.cast_pos.mpr hSt
  have hmul : (S_t : ℝ) * evalCheb3List target u v t ≤ 0 := by linarith
  exact nonpos_of_mul_nonpos_right hmul hSt_pos

theorem evalCheb3_prod_nonneg_g15
    (g p r : List (ℕ × ℕ × ℕ × Int))
    (hr : checkListDeg32 r = true)
    (hsafe : checkListProdSafe15 g p = true)
    (hzero : grid15AllZero (addG15Scaled (addG15LP grid15Zero g p 1) r (-1)) = true)
    {u v t : ℝ} (hg : 0 ≤ evalCheb3List g u v t) (hp : 0 ≤ evalCheb3List p u v t) :
    0 ≤ evalCheb3List r u v t := by
  have hz := evalGrid15_eq_zero_of_allZero _ hzero u v t
  rw [evalGrid15_addScaled _ r (listDeg32_of_check r hr),
      evalGrid15_addLP_safe _ g p (listProdSafe15_of_check hsafe) 1 u v t,
      evalGrid15_zero] at hz
  simp only [Int.cast_neg, Int.cast_one, mul_one, zero_add] at hz
  have h8 : 0 ≤ 8 * evalCheb3List g u v t * evalCheb3List p u v t := by positivity
  linarith

theorem evalCheb3_lincomb2_eq_g15
    (p q r : List (ℕ × ℕ × ℕ × Int)) (a b c : Int)
    (hp : checkListDeg32 p = true) (hq : checkListDeg32 q = true) (hr : checkListDeg32 r = true)
    (hzero : grid15AllZero
      (addG15Scaled (addG15Scaled (addG15Scaled grid15Zero p a) q b) r (-c)) = true)
    (u v t : ℝ) :
    (a : ℝ) * evalCheb3List p u v t + (b : ℝ) * evalCheb3List q u v t =
      (c : ℝ) * evalCheb3List r u v t := by
  have hz := evalGrid15_eq_zero_of_allZero _ hzero u v t
  rw [evalGrid15_addScaled _ r (listDeg32_of_check r hr),
      evalGrid15_addScaled _ q (listDeg32_of_check q hq),
      evalGrid15_addScaled _ p (listDeg32_of_check p hp),
      evalGrid15_zero] at hz
  simp only [Int.cast_neg, zero_add] at hz
  linarith

theorem evalCheb3_mul_eq_g15
    (g p r : List (ℕ × ℕ × ℕ × Int)) (c : Int)
    (_hp : checkListDeg32 p = true) (hr : checkListDeg32 r = true)
    (hsafe : checkListProdSafe15 g p = true)
    (hzero : grid15AllZero (addG15Scaled (addG15LP grid15Zero g p 1) r (-c)) = true)
    (u v t : ℝ) :
    8 * evalCheb3List g u v t * evalCheb3List p u v t = (c : ℝ) * evalCheb3List r u v t := by
  have hz := evalGrid15_eq_zero_of_allZero _ hzero u v t
  rw [evalGrid15_addScaled _ r (listDeg32_of_check r hr),
      evalGrid15_addLP_safe _ g p (listProdSafe15_of_check hsafe) 1 u v t,
      evalGrid15_zero] at hz
  simp only [Int.cast_neg, Int.cast_one, mul_one, zero_add] at hz
  linarith

theorem evalCheb3_sum_eq_g15 (xs : List (List (ℕ × ℕ × ℕ × Int) × Int))
    (r : List (ℕ × ℕ × ℕ × Int)) (c : Int)
    (hxs : checkScaledCheb3Deg32 xs = true) (hr : checkListDeg32 r = true)
    (hzero : grid15AllZero (addG15Scaled (accumScaledG15 xs grid15Zero) r (-c)) = true)
    (u v t : ℝ) :
    evalScaledCheb3Sum xs u v t = (c : ℝ) * evalCheb3List r u v t := by
  have hz := evalGrid15_eq_zero_of_allZero _ hzero u v t
  rw [evalGrid15_addScaled _ r (listDeg32_of_check r hr),
      eval_accumScaledG15 xs hxs, evalGrid15_zero] at hz
  simp only [Int.cast_neg, zero_add] at hz
  linarith

theorem eval_band_compress_3d_g15
    (Q_band : List (List Int)) (b_band basis : List (List (ℕ × ℕ × ℕ × Int)))
    (S_band : List (ℕ × ℕ × ℕ × Int))
    (hsh : checkBilinShape Q_band b_band.length basis.length = true)
    (hdeg : checkBilinDeg b_band basis = true)
    (hSdeg : checkListDeg32 S_band = true)
    (hzero : grid15AllZero
      (addG15Scaled (addBilinFormG15 grid15Zero Q_band b_band basis) S_band (-1)) = true)
    (u v t : ℝ) :
    8 * ∑ i ∈ Finset.range b_band.length, ∑ j ∈ Finset.range basis.length,
      evalCheb3List (b_band.getD i []) u v t * evalCheb3List (basis.getD j []) u v t *
        ((Q_band.getD i []).getD j 0 : ℝ) = evalCheb3List S_band u v t := by
  obtain ⟨hlen, hrlen⟩ := bilinShape_of_check Q_band b_band.length basis.length hsh
  have hz := evalGrid15_eq_zero_of_allZero _ hzero u v t
  rw [evalGrid15_addScaled _ S_band (listDeg32_of_check S_band hSdeg),
      eval_addBilinFormG15 _ Q_band b_band basis hlen hrlen (bilinDeg_of_check b_band basis hdeg),
      evalGrid15_zero] at hz
  simp only [Int.cast_neg, Int.cast_one, zero_add] at hz
  linarith


theorem chebT_step (n : ℕ) (x : ℝ) :
    chebT (n + 2) x = 2 * x * chebT (n + 1) x - chebT n x := rfl

theorem homChebU_step (l : ℕ) (u v g : ℝ) :
    homChebU (l + 2) u v g = 2 * g * homChebU (l + 1) u v g - u * v * homChebU l u v g := rfl

theorem bvS_zero (c1 c2 t : ℝ) : bvS 0 c1 c2 t = 1 := rfl

theorem bvS_one (c1 c2 t : ℝ) : bvS 1 c1 c2 t = t - c1 * c2 := rfl

theorem bvS_step (k : ℕ) (c1 c2 t : ℝ) :
    bvS (k + 2) c1 c2 t =
      ((2 * (k : ℝ) + 3) * (t - c1 * c2) * bvS (k + 1) c1 c2 t -
        ((k : ℝ) + 1) * ((1 - c1 ^ 2) * (1 - c2 ^ 2)) * bvS k c1 c2 t) / ((k : ℝ) + 2) := by
  change homLeg3 (k + 2) (1 - c1 ^ 2) (1 - c2 ^ 2) (t - c1 * c2) = _
  rw [homLeg3]
  simp only [bvS]
  ring

end SpherePacking4DC36a
