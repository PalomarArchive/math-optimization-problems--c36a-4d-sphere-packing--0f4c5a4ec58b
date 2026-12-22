module

public import C36aUB.PoissonSum4D
public import C36aUB.PeriodicNeighborSum
public import C36aUB.DomainGeom
public import C36aUB.ExpTaylorUpper
public import C36aUB.PutinarDomainBridge
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring


@[expose] public section

noncomputable section

namespace SpherePacking4DC36a

open scoped BigOperators

theorem homChebU_diag (l : ℕ) (z : ℝ) :
    homChebU l z z z = ((l + 1 : ℕ) : ℝ) * z ^ l := by
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    match l with
    | 0 => simp [homChebU]
    | 1 => simp [homChebU]
    | n + 2 =>
      simp only [homChebU, ih (n + 1) (by omega), ih n (by omega)]
      push_cast; ring

theorem homChebU_zero_left (l : ℕ) (z : ℝ) :
    homChebU l 0 z 0 = if l = 0 then 1 else 0 := by
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    match l with
    | 0 => simp [homChebU]
    | 1 => simp [homChebU]
    | n + 2 =>
      simp only [homChebU, ih (n + 1) (by omega), ih n (by omega)]
      simp

theorem homChebU_symm (l : ℕ) (u v g : ℝ) : homChebU l u v g = homChebU l v u g := by
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    match l with
    | 0 => rfl
    | 1 => rfl
    | n + 2 =>
      simp only [homChebU, ih (n + 1) (by omega), ih n (by omega)]
      ring

theorem chebT_neg_one (k : ℕ) : chebT k (-1) = (-1 : ℝ) ^ k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp [chebT]
    | 1 => simp [chebT]
    | n + 2 =>
      simp only [chebT, ih (n + 1) (by omega), ih n (by omega), pow_succ]
      ring

def toFin4 (x : R4) : Fin 4 → ℝ := fun i => x i

theorem normSq4_toFin4 (x : R4) : normSq4 (toFin4 x) = ‖x‖ ^ 2 := by
  rw [norm_sq_R4_eq]
  unfold normSq4 dot4 toFin4
  ring

theorem dot4_toFin4_symm (x y : R4) : dot4 (toFin4 x) (toFin4 y) = dot4 (toFin4 y) (toFin4 x) := by
  unfold dot4; ring

theorem normSq4_sub_toFin4 (x y : R4) :
    ‖x - y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * dot4 (toFin4 x) (toFin4 y) := by
  rw [← normSq4_toFin4, ← normSq4_toFin4, ← normSq4_toFin4]
  unfold normSq4 dot4 toFin4
  simp only [PiLp.sub_apply]
  ring

def unitFin4 (u : R4) : Fin 4 → ℝ := fun i => u i / ‖u‖

theorem normSq4_unitFin4 {u : R4} (hu : 0 < ‖u‖) : normSq4 (unitFin4 u) = 1 := by
  have hne : ‖u‖ ≠ 0 := ne_of_gt hu
  have hsq := normSq4_toFin4 u
  unfold normSq4 dot4 toFin4 at hsq
  unfold normSq4 dot4 unitFin4
  field_simp [hne]
  linarith

theorem dot4_unitFin4 {u v : R4} (hu : 0 < ‖u‖) (hv : 0 < ‖v‖) :
    dot4 (unitFin4 u) (unitFin4 v) = dot4 (toFin4 u) (toFin4 v) / (‖u‖ * ‖v‖) := by
  have h1 : ‖u‖ ≠ 0 := ne_of_gt hu
  have h2 : ‖v‖ ≠ 0 := ne_of_gt hv
  unfold dot4 unitFin4 toFin4
  field_simp [h1, h2]

def shellW (u_tilde : ℝ) : ℝ :=
  ((1024 / 625 - u_tilde) / (399 / 625)) ^ 2

theorem shellW_nonneg (u_tilde : ℝ) : 0 ≤ shellW u_tilde := sq_nonneg _

def shellChi (u : R4) : ℝ :=
  shellW (‖u‖ ^ 2 / pifreeR0 ^ 2) * Real.exp (-Real.pi * ‖u‖ ^ 2)

theorem shellChi_nonneg (u : R4) : 0 ≤ shellChi u :=
  mul_nonneg (shellW_nonneg _) (le_of_lt (Real.exp_pos _))

def pifreeR : ℝ := (89 / 50 : ℝ) * pifreeR0
def pifreeR4 : ℝ := (32 / 25 : ℝ) * pifreeR0

theorem pifreeR_pos : 0 < pifreeR := by unfold pifreeR; have := pifreeR0_pos; positivity
theorem pifreeR4_pos : 0 < pifreeR4 := by unfold pifreeR4; have := pifreeR0_pos; positivity

theorem three_pt_psd_of_gramLLT
    (A_L A_Q : Fin 12 → List (List Int)) (A_m : Fin 12 → ℕ)
    (hA_ok : ∀ l : Fin 12, checkGramLLT (A_L l) (A_Q l) = true)
    (hA_len : ∀ l : Fin 12, (A_L l).length = 6 - l.val / 2)
    (hA_row : ∀ l : Fin 12, ∀ r ∈ A_L l, r.length ≤ A_m l)
    (D_A : ℝ) (hDA : 0 < D_A) (S_R : Finset R4) :
    let rad_x (x : R4) : ℝ := 2 * (‖x‖ ^ 2 / pifreeR ^ 2) - 1
    let A_eval (l : Fin 12) (a b : ℕ) : ℝ :=
      (((A_Q l).getD a []).getD b 0 : ℝ) / D_A ^ 2
    let F3_00 : ℝ :=
      ∑ a ∈ Finset.range 6, ∑ b ∈ Finset.range 6, (-1 : ℝ) ^ a * (-1 : ℝ) ^ b * A_eval 0 a b
    let F3_0u (u : R4) : ℝ :=
      Real.exp (-Real.pi * ‖u‖ ^ 2) *
        ∑ a ∈ Finset.range 6, ∑ b ∈ Finset.range 6, (-1 : ℝ) ^ a * chebT b (rad_x u) * A_eval 0 a b
    let F3_uv (u v : R4) : ℝ :=
      Real.exp (-Real.pi * (‖u‖ ^ 2 + ‖v‖ ^ 2)) *
        ∑ l : Fin 12,
          (∑ a ∈ Finset.range (6 - l.val / 2), ∑ b ∈ Finset.range (6 - l.val / 2),
            chebT a (rad_x u) * chebT b (rad_x v) * A_eval l a b) *
          homChebU l.val (‖u‖ ^ 2 / pifreeR ^ 2) (‖v‖ ^ 2 / pifreeR ^ 2)
            (dot4 (toFin4 u) (toFin4 v) / pifreeR ^ 2)
    0 ≤ F3_00 + 2 * (∑ u ∈ S_R, F3_0u u) + (∑ u ∈ S_R, F3_uv u u) +
      ∑ u ∈ S_R, ∑ v ∈ S_R.erase u, F3_uv u v := by
  intro rad_x A_eval F3_00 F3_0u F3_uv
  let s_opt : Finset (Option R4) := insert none (S_R.image some)
  let pt : Option R4 → Fin 4 → ℝ
    | none => fun _ => 0
    | some u => fun i => u i / pifreeR
  have hnorm_pt : ∀ x : Option R4, normSq4 (pt x) =
      match x with | none => 0 | some u => ‖u‖ ^ 2 / pifreeR ^ 2 := by
    intro x; cases x with
    | none => simp [pt, normSq4, dot4]
    | some u =>
      have hsq := normSq4_toFin4 u
      unfold normSq4 dot4 toFin4 at hsq
      unfold normSq4 dot4 pt
      have hRne : pifreeR ≠ 0 := ne_of_gt pifreeR_pos
      field_simp [hRne]; linarith
  have hdot_pt : ∀ x y : Option R4, dot4 (pt x) (pt y) =
      match x, y with
      | some u, some v => dot4 (toFin4 u) (toFin4 v) / pifreeR ^ 2
      | _, _ => 0 := by
    intro x y; cases x <;> cases y <;> simp [pt, dot4]
    dsimp only [pt, dot4, toFin4]
    have hRne : pifreeR ≠ 0 := ne_of_gt pifreeR_pos
    field_simp [hRne]
  have hterm_nn : ∀ l : Fin 12,
      0 ≤ ∑ x ∈ s_opt, ∑ y ∈ s_opt,
        (∑ a ∈ Finset.range (6 - l.val / 2), ∑ b ∈ Finset.range (6 - l.val / 2),
          ((match x with | none => (-1 : ℝ) ^ a | some u => Real.exp (-Real.pi * ‖u‖ ^ 2) * chebT a (rad_x u)) *
           (match y with | none => (-1 : ℝ) ^ b | some v => Real.exp (-Real.pi * ‖v‖ ^ 2) * chebT b (rad_x v)) *
           A_eval l a b)) *
        homChebU l.val (normSq4 (pt x)) (normSq4 (pt y)) (dot4 (pt x) (pt y)) := by
    intro l
    have hLlen := hA_len l
    let ml := 6 - l.val / 2
    let r := A_m l
    let Lmat : Fin ml → Fin r → ℝ :=
      fun a q => (getInt ((A_L l).getD a.val []) q.val : ℝ) / D_A
    let feat : Option R4 → Fin ml → ℝ := fun x a =>
      match x with
      | none => (-1 : ℝ) ^ a.val
      | some u => Real.exp (-Real.pi * ‖u‖ ^ 2) * chebT a.val (rad_x u)
    have hpsd := gram_homChebU_posDef s_opt l.val ml r Lmat feat pt
    have hQeq : ∀ (a b : Fin ml), (∑ q : Fin r, Lmat a q * Lmat b q) = A_eval l a.val b.val := by
      intro a b
      have hok_l := hA_ok l
      have ha_lt : a.val < (A_L l).length := by omega
      have hb_lt : b.val < (A_L l).length := by omega
      have hmem_a : (A_L l).getD a.val [] ∈ A_L l := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha_lt, Option.getD_some]
        exact List.getElem_mem ha_lt
      have hmem_b : (A_L l).getD b.val [] ∈ A_L l := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb_lt, Option.getD_some]
        exact List.getElem_mem hb_lt
      have hdot : dotListInt ((A_L l).getD a.val []) ((A_L l).getD b.val []) 0 =
          ((A_Q l).getD a.val []).getD b.val 0 := by
        exact checkGramLLT_entry (A_L l) (A_Q l) hok_l ha_lt hb_lt
      have hsum := dotListInt_eq_sum ((A_L l).getD a.val []) ((A_L l).getD b.val []) r
        (hA_row l _ hmem_a) (hA_row l _ hmem_b)
      rw [hdot, ← Fin.sum_univ_eq_sum_range] at hsum
      dsimp only [Lmat, A_eval]
      have hDAne : D_A ≠ 0 := ne_of_gt hDA
      calc
        (∑ q : Fin r, ((getInt ((A_L l).getD a.val []) q.val : ℝ) / D_A) *
            ((getInt ((A_L l).getD b.val []) q.val : ℝ) / D_A))
          = (∑ q : Fin r, (getInt ((A_L l).getD a.val []) q.val : ℝ) *
              (getInt ((A_L l).getD b.val []) q.val : ℝ)) / D_A ^ 2 := by
              rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro q _; ring
        _ = ((((A_Q l).getD a.val []).getD b.val 0 : Int) : ℝ) / D_A ^ 2 := by rw [← hsum]
    refine le_trans hpsd (le_of_eq ?_)
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro y _
    congr 1
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl; intro a _
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl; intro b _
    rw [hQeq a b]
  have hsum_all : 0 ≤ ∑ l : Fin 12, ∑ x ∈ s_opt, ∑ y ∈ s_opt,
      (∑ a ∈ Finset.range (6 - l.val / 2), ∑ b ∈ Finset.range (6 - l.val / 2),
        ((match x with | none => (-1 : ℝ) ^ a | some u => Real.exp (-Real.pi * ‖u‖ ^ 2) * chebT a (rad_x u)) *
         (match y with | none => (-1 : ℝ) ^ b | some v => Real.exp (-Real.pi * ‖v‖ ^ 2) * chebT b (rad_x v)) *
         A_eval l a b)) *
      homChebU l.val (normSq4 (pt x)) (normSq4 (pt y)) (dot4 (pt x) (pt y)) :=
    Finset.sum_nonneg (fun l _ => hterm_nn l)
  have hswap :
      (∑ l : Fin 12, ∑ x ∈ s_opt, ∑ y ∈ s_opt,
        (∑ a ∈ Finset.range (6 - l.val / 2), ∑ b ∈ Finset.range (6 - l.val / 2),
          ((match x with | none => (-1 : ℝ) ^ a | some u => Real.exp (-Real.pi * ‖u‖ ^ 2) * chebT a (rad_x u)) *
           (match y with | none => (-1 : ℝ) ^ b | some v => Real.exp (-Real.pi * ‖v‖ ^ 2) * chebT b (rad_x v)) *
           A_eval l a b)) *
        homChebU l.val (normSq4 (pt x)) (normSq4 (pt y)) (dot4 (pt x) (pt y))) =
      F3_00 + 2 * (∑ u ∈ S_R, F3_0u u) + (∑ u ∈ S_R, F3_uv u u) +
        ∑ u ∈ S_R, ∑ v ∈ S_R.erase u, F3_uv u v := by
    have hnone_nmem : (none : Option R4) ∉ S_R.image some := by simp
    let K : Option R4 → Option R4 → ℝ := fun x y =>
      ∑ l : Fin 12,
        (∑ a ∈ Finset.range (6 - l.val / 2), ∑ b ∈ Finset.range (6 - l.val / 2),
          ((match x with | none => (-1 : ℝ) ^ a | some u => Real.exp (-Real.pi * ‖u‖ ^ 2) * chebT a (rad_x u)) *
           (match y with | none => (-1 : ℝ) ^ b | some v => Real.exp (-Real.pi * ‖v‖ ^ 2) * chebT b (rad_x v)) *
           A_eval l a b)) *
        homChebU l.val (normSq4 (pt x)) (normSq4 (pt y)) (dot4 (pt x) (pt y))
    have hcomm :
        (∑ l : Fin 12, ∑ x ∈ s_opt, ∑ y ∈ s_opt,
          (∑ a ∈ Finset.range (6 - l.val / 2), ∑ b ∈ Finset.range (6 - l.val / 2),
            ((match x with | none => (-1 : ℝ) ^ a | some u => Real.exp (-Real.pi * ‖u‖ ^ 2) * chebT a (rad_x u)) *
             (match y with | none => (-1 : ℝ) ^ b | some v => Real.exp (-Real.pi * ‖v‖ ^ 2) * chebT b (rad_x v)) *
             A_eval l a b)) *
          homChebU l.val (normSq4 (pt x)) (normSq4 (pt y)) (dot4 (pt x) (pt y))) =
        ∑ x ∈ s_opt, ∑ y ∈ s_opt, K x y := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x _
      rw [Finset.sum_comm]
    rw [hcomm]
    simp only [s_opt, Finset.sum_insert hnone_nmem, Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
    have hK00 : K none none = F3_00 := by
      dsimp only [K, F3_00]
      rw [Fin.sum_univ_succ]
      have hrest0 : (∑ i : Fin 11,
          (∑ a ∈ Finset.range (6 - i.succ.val / 2), ∑ b ∈ Finset.range (6 - i.succ.val / 2),
            (-1 : ℝ) ^ a * (-1 : ℝ) ^ b * A_eval i.succ a b) *
          homChebU i.succ.val (normSq4 (pt none)) (normSq4 (pt none)) (dot4 (pt none) (pt none))) = 0 := by
        apply Finset.sum_eq_zero; intro i _
        rw [hnorm_pt none, hdot_pt none none, homChebU_zero_left]
        simp
      rw [hrest0, add_zero, hnorm_pt none, hdot_pt none none]
      simp [homChebU]
    have hK0u : ∀ u : R4, K none (some u) = F3_0u u := by
      intro u; dsimp only [K, F3_0u]
      rw [Fin.sum_univ_succ]
      have hrest0 : (∑ i : Fin 11,
          (∑ a ∈ Finset.range (6 - i.succ.val / 2), ∑ b ∈ Finset.range (6 - i.succ.val / 2),
            (-1 : ℝ) ^ a * (Real.exp (-Real.pi * ‖u‖ ^ 2) * chebT b (rad_x u)) * A_eval i.succ a b) *
          homChebU i.succ.val (normSq4 (pt none)) (normSq4 (pt (some u))) (dot4 (pt none) (pt (some u)))) = 0 := by
        apply Finset.sum_eq_zero; intro i _
        rw [hnorm_pt none, hnorm_pt (some u), hdot_pt none (some u), homChebU_zero_left]
        simp
      rw [hrest0, add_zero, hnorm_pt none, hnorm_pt (some u), hdot_pt none (some u)]
      simp only [Fin.val_zero, Nat.zero_div, Nat.sub_zero, homChebU, mul_one]
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _; ring
    have hKu0 : ∀ u : R4, K (some u) none = F3_0u u := by
      intro u; dsimp only [K, F3_0u]
      rw [Fin.sum_univ_succ]
      have hrest0 : (∑ i : Fin 11,
          (∑ a ∈ Finset.range (6 - i.succ.val / 2), ∑ b ∈ Finset.range (6 - i.succ.val / 2),
            (Real.exp (-Real.pi * ‖u‖ ^ 2) * chebT a (rad_x u)) * (-1 : ℝ) ^ b * A_eval i.succ a b) *
          homChebU i.succ.val (normSq4 (pt (some u))) (normSq4 (pt none)) (dot4 (pt (some u)) (pt none))) = 0 := by
        apply Finset.sum_eq_zero; intro i _
        rw [hnorm_pt (some u), hnorm_pt none, hdot_pt (some u) none, homChebU_symm, homChebU_zero_left]
        simp
      rw [hrest0, add_zero, hnorm_pt (some u), hnorm_pt none, hdot_pt (some u) none]
      simp only [Fin.val_zero, Nat.zero_div, Nat.sub_zero, homChebU, mul_one]
      have hsym0 : ∀ a < 6, ∀ b < 6, A_eval 0 a b = A_eval 0 b a := by
        intro a ha b hb
        dsimp only [A_eval]
        have hlen0 : (A_L 0).length = 6 := by simpa using hA_len 0
        have h1 := checkGramLLT_entry (A_L 0) (A_Q 0) (hA_ok 0) (i := a) (j := b) (by omega) (by omega)
        have h2 := checkGramLLT_entry (A_L 0) (A_Q 0) (hA_ok 0) (i := b) (j := a) (by omega) (by omega)
        rw [← h1, ← h2, dotListInt_comm]
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro a ha
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro b hb
      rw [hsym0 b (Finset.mem_range.mp hb) a (Finset.mem_range.mp ha)]
      ring
    have hKuv : ∀ u v : R4, K (some u) (some v) = F3_uv u v := by
      intro u v; dsimp only [K, F3_uv]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro l _
      rw [hnorm_pt (some u), hnorm_pt (some v), hdot_pt (some u) (some v)]
      have hexp : Real.exp (-Real.pi * (‖u‖ ^ 2 + ‖v‖ ^ 2)) =
          Real.exp (-Real.pi * ‖u‖ ^ 2) * Real.exp (-Real.pi * ‖v‖ ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp, ← mul_assoc, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro b _; ring
    simp_rw [hK00, hK0u, hKu0, hKuv]
    rw [Finset.sum_add_distrib]
    have hdiag : (∑ u ∈ S_R, ∑ v ∈ S_R, F3_uv u v) =
        (∑ u ∈ S_R, F3_uv u u) + ∑ u ∈ S_R, ∑ v ∈ S_R.erase u, F3_uv u v := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro u hu
      exact (Finset.add_sum_erase S_R (F3_uv u) hu).symm
    rw [hdiag]
    ring
  linarith

def bvChat (c : ℝ) : ℝ := (c - (-(625 / 4096 : ℝ))) / (3471 / 4096 : ℝ)

def bvKernel (F_Q : Fin 10 → List (List Int)) (D_F : ℝ) (u v w : R4) : ℝ :=
  let c1 := dot4 (unitFin4 u) (unitFin4 v)
  let c2 := dot4 (unitFin4 u) (unitFin4 w)
  let c3 := if v = w then 1 else dot4 (unitFin4 v) (unitFin4 w)
  let F_eval (k : Fin 10) (a b : ℕ) : ℝ := (((F_Q k).getD a []).getD b 0 : ℝ) / D_F ^ 2
  (∑ a ∈ Finset.range 10, ∑ b ∈ Finset.range 10,
      chebT a (bvChat c1) * chebT b (bvChat c2) * F_eval 0 (1 + a) (1 + b)) +
  ∑ k : Fin 9,
    (∑ a ∈ Finset.range (9 - k.val), ∑ b ∈ Finset.range (9 - k.val),
      chebT a (bvChat c1) * chebT b (bvChat c2) * F_eval k.succ a b) *
    bvS (k.val + 1) c1 c2 c3

def bvLin (F_Q : Fin 10 → List (List Int)) (D_F : ℝ) (u v : R4) : ℝ :=
  let c := dot4 (unitFin4 u) (unitFin4 v)
  ∑ a ∈ Finset.range 10, chebT a (bvChat c) * ((((F_Q 0).getD 0 []).getD (1 + a) 0 : ℝ) / D_F ^ 2)

theorem bvKernel_diag_symm (F_Q : Fin 10 → List (List Int)) (D_F : ℝ) (u v : R4) :
    bvKernel F_Q D_F u v v = bvKernel F_Q D_F v u u := by
  unfold bvKernel
  have hdot : dot4 (unitFin4 u) (unitFin4 v) = dot4 (unitFin4 v) (unitFin4 u) := by
    unfold dot4; ring
  simp only [↓reduceIte, hdot]

theorem bvKernel_diag_nonneg
    (F_L F_Q : Fin 10 → List (List Int)) (F_m : Fin 10 → ℕ)
    (hF_ok : ∀ k : Fin 10, checkGramLLT (F_L k) (F_Q k) = true)
    (hF_len : (F_L 0).length = 11 ∧ ∀ k : Fin 9, (F_L k.succ).length = 9 - k.val)
    (hF_row : ∀ k : Fin 10, ∀ r ∈ F_L k, r.length ≤ F_m k)
    (D_F : ℝ) (hDF : 0 < D_F) {u v : R4} (hu : 0 < ‖u‖) (hv : 0 < ‖v‖) :
    0 ≤ bvKernel F_Q D_F u v v := by
  unfold bvKernel
  simp only [↓reduceIte]
  set c := dot4 (unitFin4 u) (unitFin4 v)
  have hc_bds : -1 ≤ c ∧ c ≤ 1 := unit_dot4_bounds (normSq4_unitFin4 hu) (normSq4_unitFin4 hv)
  have hDF2 : 0 < D_F ^ 2 := by positivity
  have h0_nn : 0 ≤ ∑ a ∈ Finset.range 10, ∑ b ∈ Finset.range 10,
      chebT a (bvChat c) * chebT b (bvChat c) * ((((F_Q 0).getD (1 + a) []).getD (1 + b) 0 : ℝ) / D_F ^ 2) := by
    let w : ℕ → ℝ := fun i => if i = 0 then 0 else chebT (i - 1) (bvChat c)
    have hq := quadForm_list_nonneg_of_checkGramLLT (F_L 0) (F_Q 0) (F_m 0) (hF_ok 0) (hF_row 0) w
    rw [hF_len.1] at hq
    have heq :
        (∑ a ∈ Finset.range 10, ∑ b ∈ Finset.range 10,
          chebT a (bvChat c) * chebT b (bvChat c) * ((((F_Q 0).getD (1 + a) []).getD (1 + b) 0 : ℝ) / D_F ^ 2)) =
        (∑ i ∈ Finset.range 11, ∑ j ∈ Finset.range 11,
          w i * w j * (((F_Q 0).getD i []).getD j 0 : ℝ)) / D_F ^ 2 := by
      symm
      rw [Finset.sum_range_succ']
      simp only [w, ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero]
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_range_succ']
      simp only [Nat.succ_ne_zero, ↓reduceIte, mul_zero, zero_mul, add_zero, Nat.add_sub_cancel]
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl; intro b _
      rw [show a + 1 = 1 + a by omega, show b + 1 = 1 + b by omega]; ring
    rw [heq]
    exact div_nonneg hq (le_of_lt hDF2)
  have hk_nn : ∀ k : Fin 9,
      0 ≤ (∑ a ∈ Finset.range (9 - k.val), ∑ b ∈ Finset.range (9 - k.val),
        chebT a (bvChat c) * chebT b (bvChat c) * ((((F_Q k.succ).getD a []).getD b 0 : ℝ) / D_F ^ 2)) *
        bvS (k.val + 1) c c 1 := by
    intro k
    have hq := quadForm_list_nonneg_of_checkGramLLT (F_L k.succ) (F_Q k.succ) (F_m k.succ)
      (hF_ok k.succ) (hF_row k.succ) (fun a => chebT a (bvChat c))
    rw [hF_len.2 k] at hq
    have hdiv : (∑ a ∈ Finset.range (9 - k.val), ∑ b ∈ Finset.range (9 - k.val),
        chebT a (bvChat c) * chebT b (bvChat c) * ((((F_Q k.succ).getD a []).getD b 0 : ℝ) / D_F ^ 2)) =
        (∑ a ∈ Finset.range (9 - k.val), ∑ b ∈ Finset.range (9 - k.val),
          chebT a (bvChat c) * chebT b (bvChat c) * (((F_Q k.succ).getD a []).getD b 0 : ℝ)) / D_F ^ 2 := by
      rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro b _; ring
    rw [hdiv]
    exact mul_nonneg (div_nonneg hq (le_of_lt hDF2)) (bvS_diag_nonneg (k.val + 1) hc_bds.1 hc_bds.2)
  exact add_nonneg h0_nn (Finset.sum_nonneg (fun k _ => hk_nn k))

theorem four_pt_bv_psd_of_gramLLT
    (F_L F_Q : Fin 10 → List (List Int)) (F_m : Fin 10 → ℕ)
    (hF_ok : ∀ k : Fin 10, checkGramLLT (F_L k) (F_Q k) = true)
    (hF_len : (F_L 0).length = 11 ∧ ∀ k : Fin 9, (F_L k.succ).length = 9 - k.val)
    (hF_row : ∀ k : Fin 10, ∀ r ∈ F_L k, r.length ≤ F_m k)
    (D_F : ℝ) (hDF : 0 < D_F) (S_in : Finset R4)
    (hpos : ∀ x ∈ S_in, 0 < ‖x‖) {u : R4} (hu : u ∈ S_in) :
    0 ≤ ((((F_Q 0).getD 0 []).getD 0 0 : ℝ) / D_F ^ 2) +
      2 * (∑ v ∈ S_in.erase u, shellChi v * bvLin F_Q D_F u v) +
      ∑ v ∈ S_in.erase u, ∑ w ∈ S_in.erase u, shellChi v * shellChi w * bvKernel F_Q D_F u v w := by
  have hDF2 : 0 < D_F ^ 2 := by positivity
  let w0 : ℕ → ℝ := fun i =>
    if i = 0 then 1
    else ∑ v ∈ S_in.erase u, shellChi v * chebT (i - 1) (bvChat (dot4 (unitFin4 u) (unitFin4 v)))
  have hq0 := quadForm_list_nonneg_of_checkGramLLT (F_L 0) (F_Q 0) (F_m 0) (hF_ok 0) (hF_row 0) w0
  rw [hF_len.1] at hq0
  have hsym0 : ∀ a < 10, (((F_Q 0).getD (1 + a) []).getD 0 0 : ℝ) = (((F_Q 0).getD 0 []).getD (1 + a) 0 : ℝ) := by
    intro a ha
    have hlen0 : (F_L 0).length = 11 := hF_len.1
    have h1 := checkGramLLT_entry (F_L 0) (F_Q 0) (hF_ok 0) (i := 1 + a) (j := 0) (by omega) (by omega)
    have h2 := checkGramLLT_entry (F_L 0) (F_Q 0) (hF_ok 0) (i := 0) (j := 1 + a) (by omega) (by omega)
    rw [← h1, ← h2, dotListInt_comm]
  have hk0_eq :
      ((((F_Q 0).getD 0 []).getD 0 0 : ℝ) / D_F ^ 2) +
      2 * (∑ v ∈ S_in.erase u, shellChi v * bvLin F_Q D_F u v) +
      (∑ v ∈ S_in.erase u, ∑ w ∈ S_in.erase u, shellChi v * shellChi w *
        (∑ a ∈ Finset.range 10, ∑ b ∈ Finset.range 10,
          chebT a (bvChat (dot4 (unitFin4 u) (unitFin4 v))) *
          chebT b (bvChat (dot4 (unitFin4 u) (unitFin4 w))) *
          ((((F_Q 0).getD (1 + a) []).getD (1 + b) 0 : ℝ) / D_F ^ 2))) =
      (∑ i ∈ Finset.range 11, ∑ j ∈ Finset.range 11, w0 i * w0 j * (((F_Q 0).getD i []).getD j 0 : ℝ)) / D_F ^ 2 := by
    have hw0_zero : w0 0 = 1 := rfl
    rw [Finset.sum_range_succ']
    have hrow0 : (∑ j ∈ Finset.range 11, w0 0 * w0 j * (((F_Q 0).getD 0 []).getD j 0 : ℝ)) =
        (((F_Q 0).getD 0 []).getD 0 0 : ℝ) +
        ∑ a ∈ Finset.range 10, w0 (1 + a) * (((F_Q 0).getD 0 []).getD (1 + a) 0 : ℝ) := by
      rw [Finset.sum_range_succ', add_comm]
      simp only [hw0_zero, one_mul]
      refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun a _ => ?_)
      rw [show a + 1 = 1 + a by omega]
    have hrest :
        (∑ a ∈ Finset.range 10, ∑ j ∈ Finset.range 11, w0 (a + 1) * w0 j * (((F_Q 0).getD (a + 1) []).getD j 0 : ℝ)) =
        (∑ a ∈ Finset.range 10, w0 (1 + a) * (((F_Q 0).getD 0 []).getD (1 + a) 0 : ℝ)) +
        ∑ a ∈ Finset.range 10, ∑ b ∈ Finset.range 10,
          w0 (1 + a) * w0 (1 + b) * (((F_Q 0).getD (1 + a) []).getD (1 + b) 0 : ℝ) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro a ha
      rw [Finset.sum_range_succ', add_comm]
      refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun b _ => ?_)
      · rw [hw0_zero, mul_one, show a + 1 = 1 + a by omega, hsym0 a (Finset.mem_range.mp ha)]
      · rw [show a + 1 = 1 + a by omega, show b + 1 = 1 + b by omega]
    rw [hrow0, hrest]
    have hlin_eq :
        (∑ v ∈ S_in.erase u, shellChi v * bvLin F_Q D_F u v) =
        (∑ a ∈ Finset.range 10, w0 (1 + a) * (((F_Q 0).getD 0 []).getD (1 + a) 0 : ℝ)) / D_F ^ 2 := by
      unfold bvLin
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm, Finset.sum_div]
      apply Finset.sum_congr rfl; intro a _
      simp only [w0, show 1 + a ≠ 0 by omega, ↓reduceIte, Nat.add_sub_cancel_left]
      rw [Finset.sum_mul, Finset.sum_div]
      apply Finset.sum_congr rfl; intro v _; ring
    have hquad_eq :
        (∑ v ∈ S_in.erase u, ∑ w ∈ S_in.erase u, shellChi v * shellChi w *
          (∑ a ∈ Finset.range 10, ∑ b ∈ Finset.range 10,
            chebT a (bvChat (dot4 (unitFin4 u) (unitFin4 v))) *
            chebT b (bvChat (dot4 (unitFin4 u) (unitFin4 w))) *
            ((((F_Q 0).getD (1 + a) []).getD (1 + b) 0 : ℝ) / D_F ^ 2))) =
        (∑ a ∈ Finset.range 10, ∑ b ∈ Finset.range 10,
          w0 (1 + a) * w0 (1 + b) * (((F_Q 0).getD (1 + a) []).getD (1 + b) 0 : ℝ)) / D_F ^ 2 := by
      have h1 :
          (∑ a ∈ Finset.range 10, ∑ b ∈ Finset.range 10,
            w0 (1 + a) * w0 (1 + b) * (((F_Q 0).getD (1 + a) []).getD (1 + b) 0 : ℝ)) =
          ∑ a ∈ Finset.range 10, ∑ b ∈ Finset.range 10,
            ∑ v ∈ S_in.erase u, ∑ w ∈ S_in.erase u,
              shellChi v * shellChi w *
                (chebT a (bvChat (dot4 (unitFin4 u) (unitFin4 v))) *
                 chebT b (bvChat (dot4 (unitFin4 u) (unitFin4 w))) *
                 (((F_Q 0).getD (1 + a) []).getD (1 + b) 0 : ℝ)) := by
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro b _
        simp only [w0, show 1 + a ≠ 0 by omega, show 1 + b ≠ 0 by omega, ↓reduceIte, Nat.add_sub_cancel_left]
        rw [Finset.sum_mul, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro v _
        rw [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro w _; ring
      symm
      rw [h1]
      simp_rw [Finset.sum_div]
      trans (∑ a ∈ Finset.range 10, ∑ v ∈ S_in.erase u, ∑ b ∈ Finset.range 10, ∑ w ∈ S_in.erase u,
          shellChi v * shellChi w *
            (chebT a (bvChat (dot4 (unitFin4 u) (unitFin4 v))) *
             chebT b (bvChat (dot4 (unitFin4 u) (unitFin4 w))) *
             (((F_Q 0).getD (1 + a) []).getD (1 + b) 0 : ℝ)) / D_F ^ 2)
      · apply Finset.sum_congr rfl; intro a _
        exact Finset.sum_comm
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro v _
        trans (∑ a ∈ Finset.range 10, ∑ w ∈ S_in.erase u, ∑ b ∈ Finset.range 10,
            shellChi v * shellChi w *
              (chebT a (bvChat (dot4 (unitFin4 u) (unitFin4 v))) *
               chebT b (bvChat (dot4 (unitFin4 u) (unitFin4 w))) *
               (((F_Q 0).getD (1 + a) []).getD (1 + b) 0 : ℝ)) / D_F ^ 2)
        · apply Finset.sum_congr rfl; intro a _
          exact Finset.sum_comm
        · rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro w _
          simp_rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro a _
          apply Finset.sum_congr rfl; intro b _; ring
    rw [hlin_eq, hquad_eq]
    ring
  have hk_nn : ∀ k : Fin 9,
      0 ≤ ∑ v ∈ S_in.erase u, ∑ w ∈ S_in.erase u, shellChi v * shellChi w *
        ((∑ a ∈ Finset.range (9 - k.val), ∑ b ∈ Finset.range (9 - k.val),
          chebT a (bvChat (dot4 (unitFin4 u) (unitFin4 v))) *
          chebT b (bvChat (dot4 (unitFin4 u) (unitFin4 w))) *
          ((((F_Q k.succ).getD a []).getD b 0 : ℝ) / D_F ^ 2)) *
        bvS (k.val + 1) (dot4 (unitFin4 u) (unitFin4 v)) (dot4 (unitFin4 u) (unitFin4 w))
          (if v = w then 1 else dot4 (unitFin4 v) (unitFin4 w))) := by
    intro k
    let mk := 9 - k.val
    let r := F_m k.succ
    let Lmat : Fin mk → Fin r → ℝ :=
      fun a q => (getInt ((F_L k.succ).getD a.val []) q.val : ℝ) / D_F
    let feat : R4 → Fin mk → ℝ :=
      fun v a => shellChi v * chebT a.val (bvChat (dot4 (unitFin4 u) (unitFin4 v)))
    have hpsd := gram_bvS_posDef (S_in.erase u) (k := k.val + 1) (by omega) mk r Lmat feat
      (unitFin4 u) (normSq4_unitFin4 (hpos u hu)) unitFin4
      (fun v hv => normSq4_unitFin4 (hpos v (Finset.mem_of_mem_erase hv)))
    have hQeq : ∀ (a b : Fin mk), (∑ q : Fin r, Lmat a q * Lmat b q) =
        ((((F_Q k.succ).getD a.val []).getD b.val 0 : ℝ) / D_F ^ 2) := by
      intro a b
      have ha_lt : a.val < (F_L k.succ).length := by rw [hF_len.2 k]; exact a.isLt
      have hb_lt : b.val < (F_L k.succ).length := by rw [hF_len.2 k]; exact b.isLt
      have hmem_a : (F_L k.succ).getD a.val [] ∈ F_L k.succ := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha_lt, Option.getD_some]
        exact List.getElem_mem ha_lt
      have hmem_b : (F_L k.succ).getD b.val [] ∈ F_L k.succ := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb_lt, Option.getD_some]
        exact List.getElem_mem hb_lt
      have hdot := checkGramLLT_entry (F_L k.succ) (F_Q k.succ) (hF_ok k.succ) ha_lt hb_lt
      have hsum := dotListInt_eq_sum ((F_L k.succ).getD a.val []) ((F_L k.succ).getD b.val []) r
        (hF_row k.succ _ hmem_a) (hF_row k.succ _ hmem_b)
      rw [hdot, ← Fin.sum_univ_eq_sum_range] at hsum
      dsimp only [Lmat]
      calc
        (∑ q : Fin r, ((getInt ((F_L k.succ).getD a.val []) q.val : ℝ) / D_F) *
            ((getInt ((F_L k.succ).getD b.val []) q.val : ℝ) / D_F))
          = (∑ q : Fin r, (getInt ((F_L k.succ).getD a.val []) q.val : ℝ) *
              (getInt ((F_L k.succ).getD b.val []) q.val : ℝ)) / D_F ^ 2 := by
              rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro q _; ring
        _ = ((((F_Q k.succ).getD a.val []).getD b.val 0 : Int) : ℝ) / D_F ^ 2 := by rw [← hsum]
    refine le_trans hpsd (le_of_eq ?_)
    apply Finset.sum_congr rfl; intro v hv
    apply Finset.sum_congr rfl; intro w _
    have hite : dot4 (unitFin4 v) (unitFin4 w) = if v = w then 1 else dot4 (unitFin4 v) (unitFin4 w) := by
      split_ifs with hvw
      · subst hvw; exact normSq4_unitFin4 (hpos v (Finset.mem_of_mem_erase hv))
      · rfl
    rw [← hite, ← mul_assoc]
    congr 1
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl; intro b _
    rw [hQeq a b]; dsimp only [feat]; ring
  have hsplit_K :
      (∑ v ∈ S_in.erase u, ∑ w ∈ S_in.erase u, shellChi v * shellChi w * bvKernel F_Q D_F u v w) =
      (∑ v ∈ S_in.erase u, ∑ w ∈ S_in.erase u, shellChi v * shellChi w *
        (∑ a ∈ Finset.range 10, ∑ b ∈ Finset.range 10,
          chebT a (bvChat (dot4 (unitFin4 u) (unitFin4 v))) *
          chebT b (bvChat (dot4 (unitFin4 u) (unitFin4 w))) *
          ((((F_Q 0).getD (1 + a) []).getD (1 + b) 0 : ℝ) / D_F ^ 2))) +
      ∑ k : Fin 9, ∑ v ∈ S_in.erase u, ∑ w ∈ S_in.erase u, shellChi v * shellChi w *
        ((∑ a ∈ Finset.range (9 - k.val), ∑ b ∈ Finset.range (9 - k.val),
          chebT a (bvChat (dot4 (unitFin4 u) (unitFin4 v))) *
          chebT b (bvChat (dot4 (unitFin4 u) (unitFin4 w))) *
          ((((F_Q k.succ).getD a []).getD b 0 : ℝ) / D_F ^ 2)) *
        bvS (k.val + 1) (dot4 (unitFin4 u) (unitFin4 v)) (dot4 (unitFin4 u) (unitFin4 w))
          (if v = w then 1 else dot4 (unitFin4 v) (unitFin4 w))) := by
    unfold bvKernel
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    simp_rw [Finset.mul_sum]
    trans (∑ v ∈ S_in.erase u, ∑ k : Fin 9, ∑ w ∈ S_in.erase u, shellChi v * shellChi w *
      ((∑ a ∈ Finset.range (9 - k.val), ∑ b ∈ Finset.range (9 - k.val),
        chebT a (bvChat (dot4 (unitFin4 u) (unitFin4 v))) *
        chebT b (bvChat (dot4 (unitFin4 u) (unitFin4 w))) *
        ((((F_Q k.succ).getD a []).getD b 0 : ℝ) / D_F ^ 2)) *
      bvS (k.val + 1) (dot4 (unitFin4 u) (unitFin4 v)) (dot4 (unitFin4 u) (unitFin4 w))
        (if v = w then 1 else dot4 (unitFin4 v) (unitFin4 w))))
    · apply Finset.sum_congr rfl; intro v _
      exact Finset.sum_comm
    · exact Finset.sum_comm
  have h0_nn : 0 ≤ (∑ i ∈ Finset.range 11, ∑ j ∈ Finset.range 11,
      w0 i * w0 j * (((F_Q 0).getD i []).getD j 0 : ℝ)) / D_F ^ 2 :=
    div_nonneg hq0 (le_of_lt hDF2)
  have hrest_nn : 0 ≤ ∑ k : Fin 9, ∑ v ∈ S_in.erase u, ∑ w ∈ S_in.erase u, shellChi v * shellChi w *
        ((∑ a ∈ Finset.range (9 - k.val), ∑ b ∈ Finset.range (9 - k.val),
          chebT a (bvChat (dot4 (unitFin4 u) (unitFin4 v))) *
          chebT b (bvChat (dot4 (unitFin4 u) (unitFin4 w))) *
          ((((F_Q k.succ).getD a []).getD b 0 : ℝ) / D_F ^ 2)) *
        bvS (k.val + 1) (dot4 (unitFin4 u) (unitFin4 v)) (dot4 (unitFin4 u) (unitFin4 w))
          (if v = w then 1 else dot4 (unitFin4 v) (unitFin4 w))) :=
    Finset.sum_nonneg (fun k _ => hk_nn k)
  linarith [hsplit_K, hk0_eq]

private lemma master_c2_bound
    (cs : List ℝ) (A_Q : Fin 12 → List (List Int)) (D_A : ℝ)
    (F_Q : Fin 10 → List (List Int)) (D_F : ℝ)
    (hC2_seg0 : ∀ u_tilde : ℝ, 1 ≤ u_tilde → u_tilde ≤ 1024 / 625 →
      (∑ k ∈ Finset.range cs.length, cs.getD k 0 * laguerre 1 k (9 * u_tilde)) +
      2 * (∑ a ∈ Finset.range 6, ∑ b ∈ Finset.range 6,
            (-1 : ℝ) ^ a * chebT b (2 * u_tilde / (7921 / 2500) - 1) *
              ((((A_Q 0).getD a []).getD b 0 : ℝ) / D_A ^ 2)) +
      Real.exp (-(9 / 2 : ℝ) * u_tilde) *
        (∑ l : Fin 12,
          (∑ a ∈ Finset.range (6 - l.val / 2), ∑ b ∈ Finset.range (6 - l.val / 2),
            chebT a (2 * u_tilde / (7921 / 2500) - 1) * chebT b (2 * u_tilde / (7921 / 2500) - 1) *
              ((((A_Q l).getD a []).getD b 0 : ℝ) / D_A ^ 2)) *
          ((l.val + 1 : ℕ) : ℝ) * (u_tilde / (7921 / 2500)) ^ l.val) +
      shellW u_tilde * ((((F_Q 0).getD 0 []).getD 0 0 : ℝ) / D_F ^ 2) ≤ 0)
    (hC2_seg1 : ∀ u_tilde : ℝ, 1024 / 625 ≤ u_tilde → u_tilde ≤ 7921 / 2500 →
      (∑ k ∈ Finset.range cs.length, cs.getD k 0 * laguerre 1 k (9 * u_tilde)) +
      2 * (∑ a ∈ Finset.range 6, ∑ b ∈ Finset.range 6,
            (-1 : ℝ) ^ a * chebT b (2 * u_tilde / (7921 / 2500) - 1) *
              ((((A_Q 0).getD a []).getD b 0 : ℝ) / D_A ^ 2)) +
      Real.exp (-(9 / 2 : ℝ) * u_tilde) *
        (∑ l : Fin 12,
          (∑ a ∈ Finset.range (6 - l.val / 2), ∑ b ∈ Finset.range (6 - l.val / 2),
            chebT a (2 * u_tilde / (7921 / 2500) - 1) * chebT b (2 * u_tilde / (7921 / 2500) - 1) *
              ((((A_Q l).getD a []).getD b 0 : ℝ) / D_A ^ 2)) *
          ((l.val + 1 : ℕ) : ℝ) * (u_tilde / (7921 / 2500)) ^ l.val) ≤ 0)
    (S_R : Finset R4) (u : R4) (hu : u ∈ S_R) (hnb : pifreeR0 ≤ ‖u‖ ∧ ‖u‖ ≤ pifreeR) :
    let S_in := S_R.filter (fun u => ‖u‖ ≤ pifreeR4)
    let rad_x (x : R4) : ℝ := 2 * (‖x‖ ^ 2 / pifreeR ^ 2) - 1
    let A_eval (l : Fin 12) (a b : ℕ) : ℝ := (((A_Q l).getD a []).getD b 0 : ℝ) / D_A ^ 2
    let F3_0u (u : R4) : ℝ :=
      Real.exp (-Real.pi * ‖u‖ ^ 2) *
        ∑ a ∈ Finset.range 6, ∑ b ∈ Finset.range 6, (-1 : ℝ) ^ a * chebT b (rad_x u) * A_eval 0 a b
    let F3_uv (u v : R4) : ℝ :=
      Real.exp (-Real.pi * (‖u‖ ^ 2 + ‖v‖ ^ 2)) *
        ∑ l : Fin 12,
          (∑ a ∈ Finset.range (6 - l.val / 2), ∑ b ∈ Finset.range (6 - l.val / 2),
            chebT a (rad_x u) * chebT b (rad_x v) * A_eval l a b) *
          homChebU l.val (‖u‖ ^ 2 / pifreeR ^ 2) (‖v‖ ^ 2 / pifreeR ^ 2)
            (dot4 (toFin4 u) (toFin4 v) / pifreeR ^ 2)
    radLag4D cs u + 2 * F3_0u u + F3_uv u u +
      (if u ∈ S_in then shellChi u * ((((F_Q 0).getD 0 []).getD 0 0 : ℝ) / D_F ^ 2) else 0) ≤ 0 := by
  intro S_in rad_x A_eval F3_0u F3_uv
  have hr0_pos : 0 < pifreeR0 := pifreeR0_pos
  have hr0_sq_pos : 0 < pifreeR0 ^ 2 := by positivity
  have h2pi_r0 : 2 * Real.pi * pifreeR0 ^ 2 = 9 := two_pi_mul_pifreeR0_sq
  have hpi_r0 : Real.pi * pifreeR0 ^ 2 = 9 / 2 := by linarith
  have hR_sq_ratio : pifreeR ^ 2 / pifreeR0 ^ 2 = 7921 / 2500 := by
    unfold pifreeR; field_simp [ne_of_gt hr0_pos]; norm_num
  have hR4_sq_ratio : pifreeR4 ^ 2 / pifreeR0 ^ 2 = 1024 / 625 := by
    unfold pifreeR4; field_simp [ne_of_gt hr0_pos]; norm_num
  have hratio_R : ‖u‖ ^ 2 / pifreeR ^ 2 = (‖u‖ ^ 2 / pifreeR0 ^ 2) / (7921 / 2500) := by
    rw [← hR_sq_ratio]; field_simp [ne_of_gt hr0_pos, ne_of_gt pifreeR_pos]
  have h2pi_x : 2 * Real.pi * ‖u‖ ^ 2 = 9 * (‖u‖ ^ 2 / pifreeR0 ^ 2) := by
    rw [← h2pi_r0]; field_simp [ne_of_gt hr0_pos]
  have hpi_x : -Real.pi * ‖u‖ ^ 2 = -(9 / 2 : ℝ) * (‖u‖ ^ 2 / pifreeR0 ^ 2) := by
    rw [← hpi_r0]; field_simp [ne_of_gt hr0_pos]
  set ut : ℝ := ‖u‖ ^ 2 / pifreeR0 ^ 2
  have hut_lo : 1 ≤ ut := by
    dsimp only [ut]; rw [one_le_div hr0_sq_pos]; nlinarith [hr0_pos]
  have hut_hi : ut ≤ 7921 / 2500 := by
    dsimp only [ut]; rw [← hR_sq_ratio]
    exact div_le_div_of_nonneg_right (by nlinarith [pifreeR_pos]) (le_of_lt hr0_sq_pos)
  have hF3_uu : F3_uv u u =
      Real.exp (-Real.pi * ‖u‖ ^ 2) *
        (Real.exp (-(9 / 2 : ℝ) * ut) *
          ∑ l : Fin 12,
            (∑ a ∈ Finset.range (6 - l.val / 2), ∑ b ∈ Finset.range (6 - l.val / 2),
              chebT a (2 * ut / (7921 / 2500) - 1) * chebT b (2 * ut / (7921 / 2500) - 1) * A_eval l a b) *
            ((l.val + 1 : ℕ) : ℝ) * (ut / (7921 / 2500)) ^ l.val) := by
    dsimp only [F3_uv, rad_x]
    have hdot_self : dot4 (toFin4 u) (toFin4 u) = ‖u‖ ^ 2 := normSq4_toFin4 u
    have hexp2 : Real.exp (-Real.pi * (‖u‖ ^ 2 + ‖u‖ ^ 2)) =
        Real.exp (-Real.pi * ‖u‖ ^ 2) * Real.exp (-(9 / 2 : ℝ) * ut) := by
      rw [← Real.exp_add, ← hpi_x]; congr 1; ring
    rw [hexp2, mul_assoc]
    congr 1; congr 1
    apply Finset.sum_congr rfl; intro l _
    rw [hdot_self, homChebU_diag, hratio_R]
    simp only [← mul_div_assoc]
    dsimp only [ut]; ring
  have hfac_base :
      radLag4D cs u + 2 * F3_0u u + F3_uv u u =
      Real.exp (-Real.pi * ‖u‖ ^ 2) *
        ((∑ k ∈ Finset.range cs.length, cs.getD k 0 * laguerre 1 k (9 * ut)) +
         2 * (∑ a ∈ Finset.range 6, ∑ b ∈ Finset.range 6,
                (-1 : ℝ) ^ a * chebT b (2 * ut / (7921 / 2500) - 1) * A_eval 0 a b) +
         Real.exp (-(9 / 2 : ℝ) * ut) *
           (∑ l : Fin 12,
             (∑ a ∈ Finset.range (6 - l.val / 2), ∑ b ∈ Finset.range (6 - l.val / 2),
               chebT a (2 * ut / (7921 / 2500) - 1) * chebT b (2 * ut / (7921 / 2500) - 1) * A_eval l a b) *
             ((l.val + 1 : ℕ) : ℝ) * (ut / (7921 / 2500)) ^ l.val)) := by
    rw [hF3_uu]; unfold radLag4D; dsimp only [F3_0u, rad_x]
    rw [h2pi_x, hratio_R]
    simp only [← mul_div_assoc]
    dsimp only [ut]; ring
  by_cases hu_in : u ∈ S_in
  · simp only [hu_in, ↓reduceIte]
    have hu4 : ‖u‖ ≤ pifreeR4 := (Finset.mem_filter.mp hu_in).2
    have hut_mid : ut ≤ 1024 / 625 := by
      dsimp only [ut]; rw [← hR4_sq_ratio]
      exact div_le_div_of_nonneg_right (by nlinarith [pifreeR4_pos]) (le_of_lt hr0_sq_pos)
    have hcomb : radLag4D cs u + 2 * F3_0u u + F3_uv u u +
        shellChi u * ((((F_Q 0).getD 0 []).getD 0 0 : ℝ) / D_F ^ 2) =
        Real.exp (-Real.pi * ‖u‖ ^ 2) *
          ((∑ k ∈ Finset.range cs.length, cs.getD k 0 * laguerre 1 k (9 * ut)) +
           2 * (∑ a ∈ Finset.range 6, ∑ b ∈ Finset.range 6,
                  (-1 : ℝ) ^ a * chebT b (2 * ut / (7921 / 2500) - 1) * A_eval 0 a b) +
           Real.exp (-(9 / 2 : ℝ) * ut) *
             (∑ l : Fin 12,
               (∑ a ∈ Finset.range (6 - l.val / 2), ∑ b ∈ Finset.range (6 - l.val / 2),
                 chebT a (2 * ut / (7921 / 2500) - 1) * chebT b (2 * ut / (7921 / 2500) - 1) * A_eval l a b) *
               ((l.val + 1 : ℕ) : ℝ) * (ut / (7921 / 2500)) ^ l.val) +
           shellW ut * ((((F_Q 0).getD 0 []).getD 0 0 : ℝ) / D_F ^ 2)) := by
      rw [hfac_base]; unfold shellChi; ring
    rw [hcomb]
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (hC2_seg0 ut hut_lo hut_mid)
  · simp only [hu_in, ↓reduceIte, add_zero]
    have hu4 : pifreeR4 < ‖u‖ := by
      have : ¬(‖u‖ ≤ pifreeR4) := fun h => hu_in (Finset.mem_filter.mpr ⟨hu, h⟩)
      linarith
    have hut_mid : 1024 / 625 ≤ ut := by
      dsimp only [ut]; rw [← hR4_sq_ratio]
      exact div_le_div_of_nonneg_right (by nlinarith [pifreeR4_pos]) (le_of_lt hr0_sq_pos)
    rw [hfac_base]
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (hC2_seg1 ut hut_mid hut_hi)

private lemma master_pair_bound
    (A_L A_Q : Fin 12 → List (List Int))
    (hA_ok : ∀ l : Fin 12, checkGramLLT (A_L l) (A_Q l) = true)
    (hA_len : ∀ l : Fin 12, (A_L l).length = 6 - l.val / 2)
    (D_A : ℝ) (F_Q : Fin 10 → List (List Int)) (D_F : ℝ)
    (hS_far : ∀ ut vt tt : ℝ,
      1024 / 625 ≤ ut → ut ≤ 7921 / 2500 →
      1024 / 625 ≤ vt → vt ≤ 7921 / 2500 →
      tt ^ 2 ≤ ut * vt → 1 ≤ ut + vt - 2 * tt →
      ∑ l : Fin 12,
        (∑ a ∈ Finset.range (6 - l.val / 2), ∑ b ∈ Finset.range (6 - l.val / 2),
          chebT a (2 * ut / (7921 / 2500) - 1) * chebT b (2 * vt / (7921 / 2500) - 1) *
            ((((A_Q l).getD a []).getD b 0 : ℝ) / D_A ^ 2)) *
        homChebU l.val (ut / (7921 / 2500)) (vt / (7921 / 2500)) (tt / (7921 / 2500)) ≤ 0)
    (hS_mid : ∀ ut vt tt : ℝ,
      1 ≤ ut → ut ≤ 1024 / 625 →
      1024 / 625 ≤ vt → vt ≤ 7921 / 2500 →
      tt ^ 2 ≤ ut * vt → 1 ≤ ut + vt - 2 * tt →
      ∑ l : Fin 12,
        (∑ a ∈ Finset.range (6 - l.val / 2), ∑ b ∈ Finset.range (6 - l.val / 2),
          chebT a (2 * ut / (7921 / 2500) - 1) * chebT b (2 * vt / (7921 / 2500) - 1) *
            ((((A_Q l).getD a []).getD b 0 : ℝ) / D_A ^ 2)) *
        homChebU l.val (ut / (7921 / 2500)) (vt / (7921 / 2500)) (tt / (7921 / 2500)) ≤ 0)
    (hS_in : ∀ r1 r2 c : ℝ,
      1 ≤ r1 → r1 ≤ 32 / 25 →
      1 ≤ r2 → r2 ≤ 32 / 25 →
      -1 ≤ c → c ≤ 1423 / 2048 →
      1 ≤ r1 ^ 2 + r2 ^ 2 - 2 * r1 * r2 * c →
      (∑ l : Fin 12,
        (∑ a ∈ Finset.range (6 - l.val / 2), ∑ b ∈ Finset.range (6 - l.val / 2),
          chebT a (2 * r1 ^ 2 / (7921 / 2500) - 1) * chebT b (2 * r2 ^ 2 / (7921 / 2500) - 1) *
            ((((A_Q l).getD a []).getD b 0 : ℝ) / D_A ^ 2)) *
        homChebU l.val (r1 ^ 2 / (7921 / 2500)) (r2 ^ 2 / (7921 / 2500)) (r1 * r2 * c / (7921 / 2500))) +
      shellW (r1 ^ 2) * shellW (r2 ^ 2) *
        (2 * (∑ a ∈ Finset.range 10, chebT a (bvChat c) * ((((F_Q 0).getD 0 []).getD (1 + a) 0 : ℝ) / D_F ^ 2)) +
          ((shellW (r1 ^ 2) * Real.exp (-(9 / 2 : ℝ) * r1 ^ 2) +
            shellW (r2 ^ 2) * Real.exp (-(9 / 2 : ℝ) * r2 ^ 2)) / 2) *
            ((∑ a ∈ Finset.range 10, ∑ b ∈ Finset.range 10,
                chebT a (bvChat c) * chebT b (bvChat c) * ((((F_Q 0).getD (1 + a) []).getD (1 + b) 0 : ℝ) / D_F ^ 2)) +
              ∑ k : Fin 9,
                (∑ a ∈ Finset.range (9 - k.val), ∑ b ∈ Finset.range (9 - k.val),
                  chebT a (bvChat c) * chebT b (bvChat c) * ((((F_Q k.succ).getD a []).getD b 0 : ℝ) / D_F ^ 2)) *
                (1 - c ^ 2) ^ (k.val + 1))) ≤ 0)
    (S_R : Finset R4) (u v : R4) (hu : u ∈ S_R) (hv : v ∈ S_R)
    (hnbu : pifreeR0 ≤ ‖u‖ ∧ ‖u‖ ≤ pifreeR)
    (hnbv : pifreeR0 ≤ ‖v‖ ∧ ‖v‖ ≤ pifreeR)
    (hsep : pifreeR0 ≤ ‖u - v‖) :
    let S_in := S_R.filter (fun u => ‖u‖ ≤ pifreeR4)
    let rad_x (x : R4) : ℝ := 2 * (‖x‖ ^ 2 / pifreeR ^ 2) - 1
    let A_eval (l : Fin 12) (a b : ℕ) : ℝ := (((A_Q l).getD a []).getD b 0 : ℝ) / D_A ^ 2
    let F3_uv (u v : R4) : ℝ :=
      Real.exp (-Real.pi * (‖u‖ ^ 2 + ‖v‖ ^ 2)) *
        ∑ l : Fin 12,
          (∑ a ∈ Finset.range (6 - l.val / 2), ∑ b ∈ Finset.range (6 - l.val / 2),
            chebT a (rad_x u) * chebT b (rad_x v) * A_eval l a b) *
          homChebU l.val (‖u‖ ^ 2 / pifreeR ^ 2) (‖v‖ ^ 2 / pifreeR ^ 2)
            (dot4 (toFin4 u) (toFin4 v) / pifreeR ^ 2)
    F3_uv u v +
      (if u ∈ S_in ∧ v ∈ S_in then
        shellChi u * shellChi v *
          (2 * bvLin F_Q D_F u v + ((shellChi u + shellChi v) / 2) * bvKernel F_Q D_F u v v)
      else 0) ≤ 0 := by
  intro S_in rad_x A_eval F3_uv
  have hr0_pos : 0 < pifreeR0 := pifreeR0_pos
  have hr0_sq_pos : 0 < pifreeR0 ^ 2 := by positivity
  have h2pi_r0 : 2 * Real.pi * pifreeR0 ^ 2 = 9 := two_pi_mul_pifreeR0_sq
  have hpi_r0 : Real.pi * pifreeR0 ^ 2 = 9 / 2 := by linarith
  have hR_sq_ratio : pifreeR ^ 2 / pifreeR0 ^ 2 = 7921 / 2500 := by
    unfold pifreeR; field_simp [ne_of_gt hr0_pos]; norm_num
  have hR4_sq_ratio : pifreeR4 ^ 2 / pifreeR0 ^ 2 = 1024 / 625 := by
    unfold pifreeR4; field_simp [ne_of_gt hr0_pos]; norm_num
  have hratio_R : ∀ x : R4, ‖x‖ ^ 2 / pifreeR ^ 2 = (‖x‖ ^ 2 / pifreeR0 ^ 2) / (7921 / 2500) := by
    intro x; rw [← hR_sq_ratio]; field_simp [ne_of_gt hr0_pos, ne_of_gt pifreeR_pos]
  have hpi_x : ∀ x : R4, -Real.pi * ‖x‖ ^ 2 = -(9 / 2 : ℝ) * (‖x‖ ^ 2 / pifreeR0 ^ 2) := by
    intro x; rw [← hpi_r0]; field_simp [ne_of_gt hr0_pos]
  have hu_pos : 0 < ‖u‖ := lt_of_lt_of_le hr0_pos hnbu.1
  have hv_pos : 0 < ‖v‖ := lt_of_lt_of_le hr0_pos hnbv.1
  set ut : ℝ := ‖u‖ ^ 2 / pifreeR0 ^ 2
  set vt : ℝ := ‖v‖ ^ 2 / pifreeR0 ^ 2
  set tt : ℝ := dot4 (toFin4 u) (toFin4 v) / pifreeR0 ^ 2
  have hut_lo : 1 ≤ ut := by dsimp only [ut]; rw [one_le_div hr0_sq_pos]; nlinarith [hr0_pos]
  have hut_hi : ut ≤ 7921 / 2500 := by
    dsimp only [ut]; rw [← hR_sq_ratio]
    exact div_le_div_of_nonneg_right (by nlinarith [pifreeR_pos]) (le_of_lt hr0_sq_pos)
  have hvt_lo : 1 ≤ vt := by dsimp only [vt]; rw [one_le_div hr0_sq_pos]; nlinarith [hr0_pos]
  have hvt_hi : vt ≤ 7921 / 2500 := by
    dsimp only [vt]; rw [← hR_sq_ratio]
    exact div_le_div_of_nonneg_right (by nlinarith [pifreeR_pos]) (le_of_lt hr0_sq_pos)
  have htt_cs : tt ^ 2 ≤ ut * vt := by
    have hcs := dot4_sq_le (toFin4 u) (toFin4 v)
    rw [normSq4_toFin4, normSq4_toFin4] at hcs
    dsimp only [ut, vt, tt]
    rw [div_pow, div_mul_div_comm, ← sq]
    exact div_le_div_of_nonneg_right hcs (by positivity)
  have hsep_t : 1 ≤ ut + vt - 2 * tt := by
    have hsq := normSq4_sub_toFin4 u v
    have hsep2 : pifreeR0 ^ 2 ≤ ‖u - v‖ ^ 2 := by nlinarith [hr0_pos]
    dsimp only [ut, vt, tt]
    rw [← add_div, ← mul_div_assoc, ← sub_div, one_le_div hr0_sq_pos]
    linarith
  have htt_R : dot4 (toFin4 u) (toFin4 v) / pifreeR ^ 2 = tt / (7921 / 2500) := by
    dsimp only [tt]; rw [← hR_sq_ratio]; field_simp [ne_of_gt hr0_pos, ne_of_gt pifreeR_pos]
  have hF3_rew : F3_uv u v = Real.exp (-Real.pi * (‖u‖ ^ 2 + ‖v‖ ^ 2)) *
      ∑ l : Fin 12,
        (∑ a ∈ Finset.range (6 - l.val / 2), ∑ b ∈ Finset.range (6 - l.val / 2),
          chebT a (2 * ut / (7921 / 2500) - 1) * chebT b (2 * vt / (7921 / 2500) - 1) * A_eval l a b) *
        homChebU l.val (ut / (7921 / 2500)) (vt / (7921 / 2500)) (tt / (7921 / 2500)) := by
    dsimp only [F3_uv, rad_x]; rw [hratio_R u, hratio_R v, htt_R]
    simp only [mul_div_assoc (2 : ℝ) ut, mul_div_assoc (2 : ℝ) vt]; rfl
  by_cases hu_in : u ∈ S_in
  · by_cases hv_in : v ∈ S_in
    · simp only [hu_in, hv_in, and_self, ↓reduceIte]
      set r1 : ℝ := ‖u‖ / pifreeR0
      set r2 : ℝ := ‖v‖ / pifreeR0
      set c : ℝ := dot4 (unitFin4 u) (unitFin4 v)
      have hu4 : ‖u‖ ≤ pifreeR4 := (Finset.mem_filter.mp hu_in).2
      have hv4 : ‖v‖ ≤ pifreeR4 := (Finset.mem_filter.mp hv_in).2
      have hr1_lo : 1 ≤ r1 := (one_le_div hr0_pos).mpr hnbu.1
      have hr1_hi : r1 ≤ 32 / 25 := by dsimp only [r1]; rw [div_le_iff₀ hr0_pos]; exact hu4
      have hr2_lo : 1 ≤ r2 := (one_le_div hr0_pos).mpr hnbv.1
      have hr2_hi : r2 ≤ 32 / 25 := by dsimp only [r2]; rw [div_le_iff₀ hr0_pos]; exact hv4
      have hc_bds := unit_dot4_bounds (normSq4_unitFin4 hu_pos) (normSq4_unitFin4 hv_pos)
      have hut_eq : ut = r1 ^ 2 := by dsimp only [ut, r1]; rw [div_pow]
      have hvt_eq : vt = r2 ^ 2 := by dsimp only [vt, r2]; rw [div_pow]
      have htt_eq : tt = r1 * r2 * c := by
        dsimp only [tt, r1, r2, c]
        rw [dot4_unitFin4 hu_pos hv_pos]
        have h1 : ‖u‖ ≠ 0 := ne_of_gt hu_pos
        have h2 : ‖v‖ ≠ 0 := ne_of_gt hv_pos
        have h3 : pifreeR0 ≠ 0 := ne_of_gt hr0_pos
        field_simp [h1, h2, h3]
      have hsep_r : 1 ≤ r1 ^ 2 + r2 ^ 2 - 2 * r1 * r2 * c := by
        rw [← hut_eq, ← hvt_eq, show 2 * r1 * r2 * c = 2 * (r1 * r2 * c) by ring, ← htt_eq]; exact hsep_t
      have hc_hi : c ≤ 1423 / 2048 := shell_cos_le_tmax hr1_lo hr1_hi hr2_lo hr2_hi hsep_r
      have hK_eq : bvKernel F_Q D_F u v v =
          (∑ a ∈ Finset.range 10, ∑ b ∈ Finset.range 10,
            chebT a (bvChat c) * chebT b (bvChat c) * ((((F_Q 0).getD (1 + a) []).getD (1 + b) 0 : ℝ) / D_F ^ 2)) +
          ∑ k : Fin 9,
            (∑ a ∈ Finset.range (9 - k.val), ∑ b ∈ Finset.range (9 - k.val),
              chebT a (bvChat c) * chebT b (bvChat c) * ((((F_Q k.succ).getD a []).getD b 0 : ℝ) / D_F ^ 2)) *
            (1 - c ^ 2) ^ (k.val + 1) := by
        unfold bvKernel
        simp only [↓reduceIte]
        congr 1
        apply Finset.sum_congr rfl; intro k _
        rw [bvS_diag]
      have hchi_prod : shellChi u * shellChi v =
          Real.exp (-Real.pi * (‖u‖ ^ 2 + ‖v‖ ^ 2)) * (shellW (r1 ^ 2) * shellW (r2 ^ 2)) := by
        unfold shellChi
        rw [← hut_eq, ← hvt_eq]
        have hexp : Real.exp (-Real.pi * (‖u‖ ^ 2 + ‖v‖ ^ 2)) =
            Real.exp (-Real.pi * ‖u‖ ^ 2) * Real.exp (-Real.pi * ‖v‖ ^ 2) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp]; ring
      have hchi_u : shellChi u = shellW (r1 ^ 2) * Real.exp (-(9 / 2 : ℝ) * r1 ^ 2) := by
        unfold shellChi; rw [← hut_eq, hpi_x u]
      have hchi_v : shellChi v = shellW (r2 ^ 2) * Real.exp (-(9 / 2 : ℝ) * r2 ^ 2) := by
        unfold shellChi; rw [← hvt_eq, hpi_x v]
      rw [hF3_rew, hut_eq, hvt_eq, htt_eq, hchi_prod, hchi_u, hchi_v, hK_eq]
      unfold bvLin
      rw [mul_assoc (Real.exp (-Real.pi * (‖u‖ ^ 2 + ‖v‖ ^ 2))), ← mul_add]
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _))
        (hS_in r1 r2 c hr1_lo hr1_hi hr2_lo hr2_hi hc_bds.1 hc_hi hsep_r)
    · simp only [hu_in, hv_in, and_false, ↓reduceIte, add_zero]
      have hu4 : ‖u‖ ≤ pifreeR4 := (Finset.mem_filter.mp hu_in).2
      have hv4 : pifreeR4 < ‖v‖ := by
        have : ¬(‖v‖ ≤ pifreeR4) := fun h => hv_in (Finset.mem_filter.mpr ⟨hv, h⟩)
        linarith
      have hut_mid : ut ≤ 1024 / 625 := by
        dsimp only [ut]; rw [← hR4_sq_ratio]
        exact div_le_div_of_nonneg_right (by nlinarith [pifreeR4_pos]) (le_of_lt hr0_sq_pos)
      have hvt_mid : 1024 / 625 ≤ vt := by
        dsimp only [vt]; rw [← hR4_sq_ratio]
        exact div_le_div_of_nonneg_right (by nlinarith [pifreeR4_pos]) (le_of_lt hr0_sq_pos)
      rw [hF3_rew]
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _))
        (hS_mid ut vt tt hut_lo hut_mid hvt_mid hvt_hi htt_cs hsep_t)
  · by_cases hv_in : v ∈ S_in
    · simp only [hu_in, hv_in, false_and, ↓reduceIte, add_zero]
      have hu4 : pifreeR4 < ‖u‖ := by
        have : ¬(‖u‖ ≤ pifreeR4) := fun h => hu_in (Finset.mem_filter.mpr ⟨hu, h⟩)
        linarith
      have hv4 : ‖v‖ ≤ pifreeR4 := (Finset.mem_filter.mp hv_in).2
      have hut_mid : 1024 / 625 ≤ ut := by
        dsimp only [ut]; rw [← hR4_sq_ratio]
        exact div_le_div_of_nonneg_right (by nlinarith [pifreeR4_pos]) (le_of_lt hr0_sq_pos)
      have hvt_mid : vt ≤ 1024 / 625 := by
        dsimp only [vt]; rw [← hR4_sq_ratio]
        exact div_le_div_of_nonneg_right (by nlinarith [pifreeR4_pos]) (le_of_lt hr0_sq_pos)
      have hsym_F3 : F3_uv u v = F3_uv v u := by
        dsimp only [F3_uv, rad_x]
        rw [add_comm (‖u‖ ^ 2), dot4_toFin4_symm u v]
        congr 1
        apply Finset.sum_congr rfl; intro l _
        rw [homChebU_symm]
        congr 1
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro a ha
        apply Finset.sum_congr rfl; intro b hb
        have hsyml : A_eval l b a = A_eval l a b := by
          dsimp only [A_eval]
          have h1 := checkGramLLT_entry (A_L l) (A_Q l) (hA_ok l)
            (by rw [hA_len l]; exact Finset.mem_range.mp hb) (by rw [hA_len l]; exact Finset.mem_range.mp ha)
          have h2 := checkGramLLT_entry (A_L l) (A_Q l) (hA_ok l)
            (by rw [hA_len l]; exact Finset.mem_range.mp ha) (by rw [hA_len l]; exact Finset.mem_range.mp hb)
          rw [← h1, ← h2, dotListInt_comm]
        rw [hsyml]; ring
      rw [hsym_F3]
      have hF3_vu : F3_uv v u = Real.exp (-Real.pi * (‖v‖ ^ 2 + ‖u‖ ^ 2)) *
          ∑ l : Fin 12,
            (∑ a ∈ Finset.range (6 - l.val / 2), ∑ b ∈ Finset.range (6 - l.val / 2),
              chebT a (2 * vt / (7921 / 2500) - 1) * chebT b (2 * ut / (7921 / 2500) - 1) * A_eval l a b) *
            homChebU l.val (vt / (7921 / 2500)) (ut / (7921 / 2500)) (tt / (7921 / 2500)) := by
        dsimp only [F3_uv, rad_x]; rw [hratio_R v, hratio_R u, dot4_toFin4_symm v u, htt_R]
        simp only [mul_div_assoc (2 : ℝ) vt, mul_div_assoc (2 : ℝ) ut]; rfl
      rw [hF3_vu]
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _))
        (hS_mid vt ut tt hvt_lo hvt_mid hut_mid hut_hi (by linarith [mul_comm ut vt]) (by linarith))
    · simp only [hu_in, hv_in, and_self, ↓reduceIte, add_zero]
      have hu4 : pifreeR4 < ‖u‖ := by
        have : ¬(‖u‖ ≤ pifreeR4) := fun h => hu_in (Finset.mem_filter.mpr ⟨hu, h⟩)
        linarith
      have hv4 : pifreeR4 < ‖v‖ := by
        have : ¬(‖v‖ ≤ pifreeR4) := fun h => hv_in (Finset.mem_filter.mpr ⟨hv, h⟩)
        linarith
      have hut_mid : 1024 / 625 ≤ ut := by
        dsimp only [ut]; rw [← hR4_sq_ratio]
        exact div_le_div_of_nonneg_right (by nlinarith [pifreeR4_pos]) (le_of_lt hr0_sq_pos)
      have hvt_mid : 1024 / 625 ≤ vt := by
        dsimp only [vt]; rw [← hR4_sq_ratio]
        exact div_le_div_of_nonneg_right (by nlinarith [pifreeR4_pos]) (le_of_lt hr0_sq_pos)
      rw [hF3_rew]
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _))
        (hS_far ut vt tt hut_mid hut_hi hvt_mid hvt_hi htt_cs hsep_t)

private lemma master_bv3_bound
    (F_Q : Fin 10 → List (List Int)) (D_F : ℝ)
    (hD_BV : ∀ c1 c2 c3 : ℝ,
      -1 ≤ c1 → c1 ≤ 1423 / 2048 →
      -1 ≤ c2 → c2 ≤ 1423 / 2048 →
      -1 ≤ c3 → c3 ≤ 1423 / 2048 →
      0 ≤ 1 + 2 * c1 * c2 * c3 - c1 ^ 2 - c2 ^ 2 - c3 ^ 2 →
      let S3 (u v t : ℝ) : ℝ :=
        (∑ a ∈ Finset.range 10, ∑ b ∈ Finset.range 10,
          chebT a (bvChat u) * chebT b (bvChat v) * ((((F_Q 0).getD (1 + a) []).getD (1 + b) 0 : ℝ) / D_F ^ 2)) +
        ∑ k : Fin 9,
          (∑ a ∈ Finset.range (9 - k.val), ∑ b ∈ Finset.range (9 - k.val),
            chebT a (bvChat u) * chebT b (bvChat v) * ((((F_Q k.succ).getD a []).getD b 0 : ℝ) / D_F ^ 2)) *
          bvS (k.val + 1) u v t
      S3 c1 c2 c3 + S3 c2 c3 c1 + S3 c3 c1 c2 ≤ 0)
    (u v w : R4)
    (hu_b : pifreeR0 ≤ ‖u‖ ∧ ‖u‖ ≤ pifreeR4)
    (hv_b : pifreeR0 ≤ ‖v‖ ∧ ‖v‖ ≤ pifreeR4)
    (hw_b : pifreeR0 ≤ ‖w‖ ∧ ‖w‖ ≤ pifreeR4)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hsep_uv : pifreeR0 ≤ ‖u - v‖) (hsep_uw : pifreeR0 ≤ ‖u - w‖) (hsep_vw : pifreeR0 ≤ ‖v - w‖) :
    bvKernel F_Q D_F u v w + bvKernel F_Q D_F v w u + bvKernel F_Q D_F w u v ≤ 0 := by
  have hr0_pos : 0 < pifreeR0 := pifreeR0_pos
  have hr0_sq_pos : 0 < pifreeR0 ^ 2 := by positivity
  have hcos_le : ∀ x y : R4,
      pifreeR0 ≤ ‖x‖ → ‖x‖ ≤ pifreeR4 → pifreeR0 ≤ ‖y‖ → ‖y‖ ≤ pifreeR4 →
      pifreeR0 ≤ ‖x - y‖ →
      -1 ≤ dot4 (unitFin4 x) (unitFin4 y) ∧ dot4 (unitFin4 x) (unitFin4 y) ≤ 1423 / 2048 := by
    intro x y hx1 hx4 hy1 hy4 hsepxy
    have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le hr0_pos hx1
    have hy_pos : 0 < ‖y‖ := lt_of_lt_of_le hr0_pos hy1
    have hbd := unit_dot4_bounds (normSq4_unitFin4 hx_pos) (normSq4_unitFin4 hy_pos)
    refine ⟨hbd.1, ?_⟩
    refine shell_cos_le_tmax
      ((one_le_div hr0_pos).mpr hx1) ((div_le_iff₀ hr0_pos).mpr hx4)
      ((one_le_div hr0_pos).mpr hy1) ((div_le_iff₀ hr0_pos).mpr hy4) ?_
    have hsq := normSq4_sub_toFin4 x y
    have hsep2 : pifreeR0 ^ 2 ≤ ‖x - y‖ ^ 2 := by nlinarith [hr0_pos]
    rw [dot4_unitFin4 hx_pos hy_pos]
    have h1 : ‖x‖ ≠ 0 := ne_of_gt hx_pos
    have h2 : ‖y‖ ≠ 0 := ne_of_gt hy_pos
    have h3 : pifreeR0 ≠ 0 := ne_of_gt hr0_pos
    have hrew : (‖x‖ / pifreeR0) ^ 2 + (‖y‖ / pifreeR0) ^ 2 -
        2 * (‖x‖ / pifreeR0) * (‖y‖ / pifreeR0) * (dot4 (toFin4 x) (toFin4 y) / (‖x‖ * ‖y‖)) =
        (‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * dot4 (toFin4 x) (toFin4 y)) / pifreeR0 ^ 2 := by
      field_simp [h1, h2, h3]
    rw [hrew, one_le_div hr0_sq_pos]; linarith
  have h12 := hcos_le u v hu_b.1 hu_b.2 hv_b.1 hv_b.2 hsep_uv
  have h13 := hcos_le u w hu_b.1 hu_b.2 hw_b.1 hw_b.2 hsep_uw
  have h23 := hcos_le v w hv_b.1 hv_b.2 hw_b.1 hw_b.2 hsep_vw
  have hgram := gramDet3_nonneg
    (normSq4_unitFin4 (lt_of_lt_of_le hr0_pos hu_b.1))
    (normSq4_unitFin4 (lt_of_lt_of_le hr0_pos hv_b.1))
    (normSq4_unitFin4 (lt_of_lt_of_le hr0_pos hw_b.1))
  have hbv_eval : ∀ x y z : R4, y ≠ z →
      bvKernel F_Q D_F x y z =
        (∑ a ∈ Finset.range 10, ∑ b ∈ Finset.range 10,
          chebT a (bvChat (dot4 (unitFin4 x) (unitFin4 y))) *
          chebT b (bvChat (dot4 (unitFin4 x) (unitFin4 z))) *
          ((((F_Q 0).getD (1 + a) []).getD (1 + b) 0 : ℝ) / D_F ^ 2)) +
        ∑ k : Fin 9,
          (∑ a ∈ Finset.range (9 - k.val), ∑ b ∈ Finset.range (9 - k.val),
            chebT a (bvChat (dot4 (unitFin4 x) (unitFin4 y))) *
            chebT b (bvChat (dot4 (unitFin4 x) (unitFin4 z))) *
            ((((F_Q k.succ).getD a []).getD b 0 : ℝ) / D_F ^ 2)) *
          bvS (k.val + 1) (dot4 (unitFin4 x) (unitFin4 y)) (dot4 (unitFin4 x) (unitFin4 z))
            (dot4 (unitFin4 y) (unitFin4 z)) := by
    intro x y z hyz; unfold bvKernel; simp only [hyz, ↓reduceIte]
  rw [hbv_eval u v w hvw, hbv_eval v w u (Ne.symm huw), hbv_eval w u v huv]
  have hd_sym : ∀ a b : R4, dot4 (unitFin4 a) (unitFin4 b) = dot4 (unitFin4 b) (unitFin4 a) := by
    intro a b; unfold dot4; ring
  have hgoal := hD_BV
    (dot4 (unitFin4 u) (unitFin4 v))
    (dot4 (unitFin4 u) (unitFin4 w))
    (dot4 (unitFin4 v) (unitFin4 w))
    h12.1 h12.2 h13.1 h13.2 h23.1 h23.2 hgram
  dsimp only at hgoal
  rw [hd_sym v u, hd_sym w u, hd_sym w v]
  linarith [hgoal]

theorem spherePackingDensity4D_le_of_8domains
    (cs : List ℝ)
    (A_L A_Q : Fin 12 → List (List Int)) (A_m : Fin 12 → ℕ) (D_A : ℝ) (hDA : 0 < D_A)
    (hA_ok : ∀ l : Fin 12, checkGramLLT (A_L l) (A_Q l) = true)
    (hA_len : ∀ l : Fin 12, (A_L l).length = 6 - l.val / 2)
    (hA_row : ∀ l : Fin 12, ∀ r ∈ A_L l, r.length ≤ A_m l)
    (F_L F_Q : Fin 10 → List (List Int)) (F_m : Fin 10 → ℕ) (D_F : ℝ) (hDF : 0 < D_F)
    (hF_ok : ∀ k : Fin 10, checkGramLLT (F_L k) (F_Q k) = true)
    (hF_len : (F_L 0).length = 11 ∧ ∀ k : Fin 9, (F_L k.succ).length = 9 - k.val)
    (hF_row : ∀ k : Fin 10, ∀ r ∈ F_L k, r.length ≤ F_m k)
    (U : ℝ) (hU : 0 ≤ U)
    (hfhat0 : 0 < radLag4DHat cs 0)
    (hU_bound :
      (81 / 128 : ℝ) *
        (radLag4D cs 0 +
          ∑ a ∈ Finset.range 6, ∑ b ∈ Finset.range 6,
            (-1 : ℝ) ^ a * (-1 : ℝ) ^ b * ((((A_Q 0).getD a []).getD b 0 : ℝ) / D_A ^ 2)) /
        radLag4DHat cs 0 ≤ U)
    (hC0 : ∀ s : ℝ, 0 ≤ s →
      0 ≤ ∑ k ∈ Finset.range cs.length, (-1 : ℝ) ^ k * cs.getD k 0 * laguerre 1 k s)
    (hC1 : ∀ s : ℝ, (71289 / 2500 : ℝ) < s →
      ∑ k ∈ Finset.range cs.length, cs.getD k 0 * laguerre 1 k s ≤ 0)
    (hC2_seg0 : ∀ u_tilde : ℝ, 1 ≤ u_tilde → u_tilde ≤ 1024 / 625 →
      (∑ k ∈ Finset.range cs.length, cs.getD k 0 * laguerre 1 k (9 * u_tilde)) +
      2 * (∑ a ∈ Finset.range 6, ∑ b ∈ Finset.range 6,
            (-1 : ℝ) ^ a * chebT b (2 * u_tilde / (7921 / 2500) - 1) *
              ((((A_Q 0).getD a []).getD b 0 : ℝ) / D_A ^ 2)) +
      Real.exp (-(9 / 2 : ℝ) * u_tilde) *
        (∑ l : Fin 12,
          (∑ a ∈ Finset.range (6 - l.val / 2), ∑ b ∈ Finset.range (6 - l.val / 2),
            chebT a (2 * u_tilde / (7921 / 2500) - 1) * chebT b (2 * u_tilde / (7921 / 2500) - 1) *
              ((((A_Q l).getD a []).getD b 0 : ℝ) / D_A ^ 2)) *
          ((l.val + 1 : ℕ) : ℝ) * (u_tilde / (7921 / 2500)) ^ l.val) +
      shellW u_tilde * ((((F_Q 0).getD 0 []).getD 0 0 : ℝ) / D_F ^ 2) ≤ 0)
    (hC2_seg1 : ∀ u_tilde : ℝ, 1024 / 625 ≤ u_tilde → u_tilde ≤ 7921 / 2500 →
      (∑ k ∈ Finset.range cs.length, cs.getD k 0 * laguerre 1 k (9 * u_tilde)) +
      2 * (∑ a ∈ Finset.range 6, ∑ b ∈ Finset.range 6,
            (-1 : ℝ) ^ a * chebT b (2 * u_tilde / (7921 / 2500) - 1) *
              ((((A_Q 0).getD a []).getD b 0 : ℝ) / D_A ^ 2)) +
      Real.exp (-(9 / 2 : ℝ) * u_tilde) *
        (∑ l : Fin 12,
          (∑ a ∈ Finset.range (6 - l.val / 2), ∑ b ∈ Finset.range (6 - l.val / 2),
            chebT a (2 * u_tilde / (7921 / 2500) - 1) * chebT b (2 * u_tilde / (7921 / 2500) - 1) *
              ((((A_Q l).getD a []).getD b 0 : ℝ) / D_A ^ 2)) *
          ((l.val + 1 : ℕ) : ℝ) * (u_tilde / (7921 / 2500)) ^ l.val) ≤ 0)
    (hS_far : ∀ ut vt tt : ℝ,
      1024 / 625 ≤ ut → ut ≤ 7921 / 2500 →
      1024 / 625 ≤ vt → vt ≤ 7921 / 2500 →
      tt ^ 2 ≤ ut * vt → 1 ≤ ut + vt - 2 * tt →
      ∑ l : Fin 12,
        (∑ a ∈ Finset.range (6 - l.val / 2), ∑ b ∈ Finset.range (6 - l.val / 2),
          chebT a (2 * ut / (7921 / 2500) - 1) * chebT b (2 * vt / (7921 / 2500) - 1) *
            ((((A_Q l).getD a []).getD b 0 : ℝ) / D_A ^ 2)) *
        homChebU l.val (ut / (7921 / 2500)) (vt / (7921 / 2500)) (tt / (7921 / 2500)) ≤ 0)
    (hS_mid : ∀ ut vt tt : ℝ,
      1 ≤ ut → ut ≤ 1024 / 625 →
      1024 / 625 ≤ vt → vt ≤ 7921 / 2500 →
      tt ^ 2 ≤ ut * vt → 1 ≤ ut + vt - 2 * tt →
      ∑ l : Fin 12,
        (∑ a ∈ Finset.range (6 - l.val / 2), ∑ b ∈ Finset.range (6 - l.val / 2),
          chebT a (2 * ut / (7921 / 2500) - 1) * chebT b (2 * vt / (7921 / 2500) - 1) *
            ((((A_Q l).getD a []).getD b 0 : ℝ) / D_A ^ 2)) *
        homChebU l.val (ut / (7921 / 2500)) (vt / (7921 / 2500)) (tt / (7921 / 2500)) ≤ 0)
    (hS_in : ∀ r1 r2 c : ℝ,
      1 ≤ r1 → r1 ≤ 32 / 25 →
      1 ≤ r2 → r2 ≤ 32 / 25 →
      -1 ≤ c → c ≤ 1423 / 2048 →
      1 ≤ r1 ^ 2 + r2 ^ 2 - 2 * r1 * r2 * c →
      (∑ l : Fin 12,
        (∑ a ∈ Finset.range (6 - l.val / 2), ∑ b ∈ Finset.range (6 - l.val / 2),
          chebT a (2 * r1 ^ 2 / (7921 / 2500) - 1) * chebT b (2 * r2 ^ 2 / (7921 / 2500) - 1) *
            ((((A_Q l).getD a []).getD b 0 : ℝ) / D_A ^ 2)) *
        homChebU l.val (r1 ^ 2 / (7921 / 2500)) (r2 ^ 2 / (7921 / 2500)) (r1 * r2 * c / (7921 / 2500))) +
      shellW (r1 ^ 2) * shellW (r2 ^ 2) *
        (2 * (∑ a ∈ Finset.range 10, chebT a (bvChat c) * ((((F_Q 0).getD 0 []).getD (1 + a) 0 : ℝ) / D_F ^ 2)) +
          ((shellW (r1 ^ 2) * Real.exp (-(9 / 2 : ℝ) * r1 ^ 2) +
            shellW (r2 ^ 2) * Real.exp (-(9 / 2 : ℝ) * r2 ^ 2)) / 2) *
            ((∑ a ∈ Finset.range 10, ∑ b ∈ Finset.range 10,
                chebT a (bvChat c) * chebT b (bvChat c) * ((((F_Q 0).getD (1 + a) []).getD (1 + b) 0 : ℝ) / D_F ^ 2)) +
              ∑ k : Fin 9,
                (∑ a ∈ Finset.range (9 - k.val), ∑ b ∈ Finset.range (9 - k.val),
                  chebT a (bvChat c) * chebT b (bvChat c) * ((((F_Q k.succ).getD a []).getD b 0 : ℝ) / D_F ^ 2)) *
                (1 - c ^ 2) ^ (k.val + 1))) ≤ 0)
    (hD_BV : ∀ c1 c2 c3 : ℝ,
      -1 ≤ c1 → c1 ≤ 1423 / 2048 →
      -1 ≤ c2 → c2 ≤ 1423 / 2048 →
      -1 ≤ c3 → c3 ≤ 1423 / 2048 →
      0 ≤ 1 + 2 * c1 * c2 * c3 - c1 ^ 2 - c2 ^ 2 - c3 ^ 2 →
      let S3 (u v t : ℝ) : ℝ :=
        (∑ a ∈ Finset.range 10, ∑ b ∈ Finset.range 10,
          chebT a (bvChat u) * chebT b (bvChat v) * ((((F_Q 0).getD (1 + a) []).getD (1 + b) 0 : ℝ) / D_F ^ 2)) +
        ∑ k : Fin 9,
          (∑ a ∈ Finset.range (9 - k.val), ∑ b ∈ Finset.range (9 - k.val),
            chebT a (bvChat u) * chebT b (bvChat v) * ((((F_Q k.succ).getD a []).getD b 0 : ℝ) / D_F ^ 2)) *
          bvS (k.val + 1) u v t
      S3 c1 c2 c3 + S3 c2 c3 c1 + S3 c3 c1 c2 ≤ 0) :
    spherePackingDensity4D ≤ ENNReal.ofReal U := by
  have hr0_pos : 0 < pifreeR0 := pifreeR0_pos
  have h2pi_r0 : 2 * Real.pi * pifreeR0 ^ 2 = 9 := two_pi_mul_pifreeR0_sq
  have htR : 2 * Real.pi * pifreeR ^ 2 = 71289 / 2500 := by
    unfold pifreeR
    calc 2 * Real.pi * ((89 / 50 : ℝ) * pifreeR0) ^ 2
        = (89 / 50 : ℝ) ^ 2 * (2 * Real.pi * pifreeR0 ^ 2) := by ring
      _ = (89 / 50 : ℝ) ^ 2 * 9 := by rw [h2pi_r0]
      _ = 71289 / 2500 := by norm_num
  refine periodic_implies_spherePackingDensity4D_le pifreeR0 U hr0_pos hU ?_
  let F3_00 : ℝ := ∑ a ∈ Finset.range 6, ∑ b ∈ Finset.range 6,
    (-1 : ℝ) ^ a * (-1 : ℝ) ^ b * ((((A_Q 0).getD a []).getD b 0 : ℝ) / D_A ^ 2)
  refine periodic_density_of_per_center (f2_0 := radLag4D cs 0) (F3_00 := F3_00) hfhat0 hU ?_ ?_
  · rwa [ballVol4_pifree]
  · intro L T hpack
    refine cubic_periodic_poisson_ineq cs (R := pifreeR) (F3_00 := F3_00) hpack ?_ ?_ ?_
    ·
      intro ξ
      unfold radLag4DHat
      exact mul_nonneg (hC0 (2 * Real.pi * ‖ξ‖ ^ 2) (by have := Real.pi_pos; positivity))
        (le_of_lt (Real.exp_pos _))
    ·
      intro x hx
      unfold radLag4D
      have hs : (71289 / 2500 : ℝ) < 2 * Real.pi * ‖x‖ ^ 2 := by
        rw [← htR]
        have hsq : pifreeR ^ 2 < ‖x‖ ^ 2 := by nlinarith [pifreeR_pos]
        exact mul_lt_mul_of_pos_left hsq (by have := Real.pi_pos; positivity)
      exact mul_nonpos_of_nonpos_of_nonneg (hC1 _ hs) (le_of_lt (Real.exp_pos _))
    ·
      intro t₁ ht₁
      let S_R := periodicNbrs L pifreeR T t₁
      let S_in := S_R.filter (fun u => ‖u‖ ≤ pifreeR4)
      have hsub : S_in ⊆ S_R := Finset.filter_subset _ _
      let rad_x (x : R4) : ℝ := 2 * (‖x‖ ^ 2 / pifreeR ^ 2) - 1
      let A_eval (l : Fin 12) (a b : ℕ) : ℝ := (((A_Q l).getD a []).getD b 0 : ℝ) / D_A ^ 2
      let F3_0u (u : R4) : ℝ :=
        Real.exp (-Real.pi * ‖u‖ ^ 2) *
          ∑ a ∈ Finset.range 6, ∑ b ∈ Finset.range 6, (-1 : ℝ) ^ a * chebT b (rad_x u) * A_eval 0 a b
      let F3_uv (u v : R4) : ℝ :=
        Real.exp (-Real.pi * (‖u‖ ^ 2 + ‖v‖ ^ 2)) *
          ∑ l : Fin 12,
            (∑ a ∈ Finset.range (6 - l.val / 2), ∑ b ∈ Finset.range (6 - l.val / 2),
              chebT a (rad_x u) * chebT b (rad_x v) * A_eval l a b) *
            homChebU l.val (‖u‖ ^ 2 / pifreeR ^ 2) (‖v‖ ^ 2 / pifreeR ^ 2)
              (dot4 (toFin4 u) (toFin4 v) / pifreeR ^ 2)
      have hS_in_pos : ∀ x ∈ S_in, 0 < ‖x‖ := fun x hx =>
        lt_of_lt_of_le hr0_pos (periodicNbrs_norm_bounds hpack ht₁ (hsub hx)).1
      refine per_center_sum_le S_R S_in hsub (radLag4D cs) F3_00 F3_0u F3_uv
        (three_pt_psd_of_gramLLT A_L A_Q A_m hA_ok hA_len hA_row D_A hDA S_R)
        shellChi (fun u _ => shellChi_nonneg u)
        ((((F_Q 0).getD 0 []).getD 0 0 : ℝ) / D_F ^ 2)
        (bvLin F_Q D_F) (bvKernel F_Q D_F)
        (bvKernel_diag_symm F_Q D_F)
        (fun u hu => four_pt_bv_psd_of_gramLLT F_L F_Q F_m hF_ok hF_len hF_row D_F hDF S_in hS_in_pos hu)
        ?_ ?_ ?_
      · intro u hu
        exact master_c2_bound cs A_Q D_A F_Q D_F hC2_seg0 hC2_seg1 S_R u hu
          (periodicNbrs_norm_bounds hpack ht₁ hu)
      · intro u hu v hv_er
        have hv : v ∈ S_R := Finset.mem_of_mem_erase hv_er
        have huv : u ≠ v := (Finset.ne_of_mem_erase hv_er).symm
        exact master_pair_bound A_L A_Q hA_ok hA_len D_A F_Q D_F hS_far hS_mid hS_in S_R u v hu hv
          (periodicNbrs_norm_bounds hpack ht₁ hu)
          (periodicNbrs_norm_bounds hpack ht₁ hv)
          (periodicNbrs_sep hpack hu hv huv)
      · intro u hu v hv w hw huv huw hvw
        exact master_bv3_bound F_Q D_F hD_BV u v w
          ⟨(periodicNbrs_norm_bounds hpack ht₁ (hsub hu)).1, (Finset.mem_filter.mp hu).2⟩
          ⟨(periodicNbrs_norm_bounds hpack ht₁ (hsub hv)).1, (Finset.mem_filter.mp hv).2⟩
          ⟨(periodicNbrs_norm_bounds hpack ht₁ (hsub hw)).1, (Finset.mem_filter.mp hw).2⟩
          huv huw hvw
          (periodicNbrs_sep hpack (hsub hu) (hsub hv) huv)
          (periodicNbrs_sep hpack (hsub hu) (hsub hw) huw)
          (periodicNbrs_sep hpack (hsub hv) (hsub hw) hvw)

end SpherePacking4DC36a

end
