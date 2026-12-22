module

public import C36aUB.Cheb1Accum
public import C36aUB.Cheb3TargetEval
public import C36aUB.LaguerrePolyBridge
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring


@[expose] public section

namespace SpherePacking4DC36a

open scoped BigOperators


def cheb1L1Int : List (ℕ × Int) → Int
  | [] => 0
  | (_, val) :: rest => val.natAbs + cheb1L1Int rest

def checkCheb1Deg64 (p : List (ℕ × Int)) : Bool :=
  p.all (fun x => decide (x.1 < 64))

theorem cheb1Deg64_of_check (p : List (ℕ × Int)) (h : checkCheb1Deg64 p = true) :
    ∀ x ∈ p, x.1 < 64 := by
  unfold checkCheb1Deg64 at h
  rw [List.all_eq_true] at h
  intro x hx
  exact of_decide_eq_true (h x hx)

theorem abs_evalCheb1List_le_l1 (terms : List (ℕ × Int)) {z : ℝ} (hz1 : -1 ≤ z) (hz2 : z ≤ 1) :
    |evalCheb1List terms z| ≤ (cheb1L1Int terms : ℝ) := by
  induction terms with
  | nil => simp [evalCheb1List, cheb1L1Int]
  | cons hd rest ih =>
    rcases hd with ⟨a, val⟩
    simp only [evalCheb1List, cheb1L1Int, Int.cast_add, Int.cast_natCast]
    have habs : |(val : ℝ)| = (val.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have ht : |(val : ℝ) * chebT a z| ≤ (val.natAbs : ℝ) := by
      rw [abs_mul, habs]
      have hc := abs_chebT_le_one a hz1 hz2
      nlinarith [abs_nonneg (chebT a z), Nat.cast_nonneg (α := ℝ) val.natAbs]
    exact le_trans (abs_add_le _ _) (add_le_add ht ih)

theorem evalCheb1List_one_sub_T2 (z : ℝ) :
    evalCheb1List [(0, 1), (2, -1)] z = 2 * (1 - z ^ 2) := by
  simp only [evalCheb1List, chebT, Int.cast_one, Int.cast_neg, add_zero]
  ring

def lukacsResidTree (Q0 Q1 : List (List Int)) (target : List (ℕ × Int)) (S_t c0 : Int)
    (rem : List (ℕ × Int)) : IntTree 6 :=
  let tr0 := addQuadFormCheb1 (IntTree.zero 6) Q0
  let tr1 := mulTreeByCheb1Poly (addQuadFormCheb1 (IntTree.zero 6) Q1) [(0, 1), (2, -1)] tr0
  let tr2 := addCheb1Scaled tr1 target (-S_t)
  let tr3 := IntTree.addAt 6 tr2 0 c0
  addCheb1Scaled tr3 rem 1

theorem evalCheb1_nonneg_of_lukacs
    (target : List (ℕ × Int)) (S_t c0 : Int) (hSt : 0 < S_t)
    (L0 Q0 L1 Q1 : List (List Int)) (m0 m1 : ℕ) (rem : List (ℕ × Int))
    (hL0_ok : checkGramLLT L0 Q0 = true) (hL0_row : checkRowLens L0 m0 = true)
    (hQ0_sh : checkBilinShape Q0 L0.length L0.length = true) (hdeg0 : 2 * L0.length ≤ 64)
    (hL1_ok : checkGramLLT L1 Q1 = true) (hL1_row : checkRowLens L1 m1 = true)
    (hQ1_sh : checkBilinShape Q1 L1.length L1.length = true) (hdeg1 : 2 * L1.length ≤ 64)
    (hsafe1 : IntTree.checkLeaves 6 (addQuadFormCheb1 (IntTree.zero 6) Q1) 0 1
      (cheb1MulSafePred [(0, 1), (2, -1)]) = true)
    (ht_deg : checkCheb1Deg64 target = true)
    (hr_deg : checkCheb1Deg64 rem = true)
    (hmargin : cheb1L1Int rem ≤ c0)
    (hzero : IntTree.allZero 6 (lukacsResidTree Q0 Q1 target S_t c0 rem) = true)
    {z : ℝ} (hz1 : -1 ≤ z) (hz2 : z ≤ 1) :
    0 ≤ evalCheb1List target z := by
  have heval0 := IntTree.eval_eq_zero_of_allZero 6 _ hzero (fun j => chebT j z)
  obtain ⟨hQ0_len, hQ0_rlen⟩ := bilinShape_of_check Q0 L0.length L0.length hQ0_sh
  obtain ⟨hQ1_len, hQ1_rlen⟩ := bilinShape_of_check Q1 L1.length L1.length hQ1_sh
  unfold lukacsResidTree at heval0
  dsimp only at heval0
  rw [eval_addCheb1Scaled _ rem (cheb1Deg64_of_check rem hr_deg),
      IntTree.eval_addAt 6 _ 0 (by omega : 0 < 2 ^ 6),
      eval_addCheb1Scaled _ target (cheb1Deg64_of_check target ht_deg),
      eval_mulTreeByCheb1Poly _ _ hsafe1,
      eval_addQuadFormCheb1 _ Q1 L1.length hQ1_len hQ1_rlen hdeg1,
      eval_addQuadFormCheb1 _ Q0 L0.length hQ0_len hQ0_rlen hdeg0,
      IntTree.eval_zero, evalCheb1List_one_sub_T2, chebT] at heval0
  have hq0_nn := quadForm_list_nonneg_of_checkGramLLT L0 Q0 m0 hL0_ok
    (rowLens_of_checkRowLens L0 m0 hL0_row) (fun i => chebT i z)
  have hq1_nn := quadForm_list_nonneg_of_checkGramLLT L1 Q1 m1 hL1_ok
    (rowLens_of_checkRowLens L1 m1 hL1_row) (fun i => chebT i z)
  have h1z2 : 0 ≤ 1 - z ^ 2 := by nlinarith
  have hrem_bd := abs_evalCheb1List_le_l1 rem hz1 hz2
  have hrem_lo : -(c0 : ℝ) ≤ evalCheb1List rem z := by
    have hm : (cheb1L1Int rem : ℝ) ≤ (c0 : ℝ) := Int.cast_le.mpr hmargin
    linarith [(abs_le.mp hrem_bd).1]
  have hSt_pos : (0 : ℝ) < (S_t : ℝ) := Int.cast_pos.mpr hSt
  have hmul : 0 ≤ (S_t : ℝ) * evalCheb1List target z := by
    simp only [Int.cast_neg, Int.cast_one, one_mul, mul_one, zero_add] at heval0
    nlinarith
  exact nonneg_of_mul_nonneg_right hmul hSt_pos


theorem eval_band_compress_3d
    (Q_band : List (List Int)) (b_band basis : List (List (ℕ × ℕ × ℕ × Int)))
    (S_band : List (ℕ × ℕ × ℕ × Int))
    (hsh : checkBilinShape Q_band b_band.length basis.length = true)
    (hdeg : checkBilinDeg b_band basis = true)
    (hSdeg : checkListDeg32 S_band = true)
    (hzero : IntTree.allZero 15
      (addCheb3Scaled (addBilinFormCheb3 (IntTree.zero 15) Q_band b_band basis) S_band (-1)) = true)
    (u v t : ℝ) :
    8 * ∑ i ∈ Finset.range b_band.length, ∑ j ∈ Finset.range basis.length,
      evalCheb3List (b_band.getD i []) u v t * evalCheb3List (basis.getD j []) u v t *
        ((Q_band.getD i []).getD j 0 : ℝ) = evalCheb3List S_band u v t := by
  obtain ⟨hlen, hrlen⟩ := bilinShape_of_check Q_band b_band.length basis.length hsh
  have hz := IntTree.eval_eq_zero_of_allZero 15 _ hzero (cheb3Basis u v t)
  rw [eval_addCheb3Scaled _ S_band (listDeg32_of_check S_band hSdeg),
      eval_addBilinFormCheb3 _ Q_band b_band basis hlen hrlen (bilinDeg_of_check b_band basis hdeg),
      IntTree.eval_zero] at hz
  simp only [Int.cast_neg, Int.cast_one, zero_add] at hz
  linarith

theorem evalCheb3_nonneg_of_gram
    (L_full Q_full : List (List Int)) (m_cols : ℕ)
    (basis : List (List (ℕ × ℕ × ℕ × Int))) (S_full : List (ℕ × ℕ × ℕ × Int))
    (hL_ok : checkGramLLT L_full Q_full = true)
    (hL_row : checkRowLens L_full m_cols = true)
    (hL_len : L_full.length = basis.length)
    (hcomp : ∀ u v t : ℝ,
      8 * ∑ i ∈ Finset.range basis.length, ∑ j ∈ Finset.range basis.length,
        evalCheb3List (basis.getD i []) u v t * evalCheb3List (basis.getD j []) u v t *
          ((Q_full.getD i []).getD j 0 : ℝ) = evalCheb3List S_full u v t)
    (u v t : ℝ) :
    0 ≤ evalCheb3List S_full u v t := by
  have hq := quadForm_list_nonneg_of_checkGramLLT L_full Q_full m_cols hL_ok
    (rowLens_of_checkRowLens L_full m_cols hL_row) (fun i => evalCheb3List (basis.getD i []) u v t)
  rw [hL_len] at hq
  linarith [hcomp u v t]

def accumPutinar3 :
    List (List (ℕ × ℕ × ℕ × Int) × List (ℕ × ℕ × ℕ × Int) × Int) → IntTree 15 → IntTree 15
  | [], acc => acc
  | (g, s, w) :: rest, acc =>
      accumPutinar3 rest (mulTreeByCheb3Poly (addCheb3Scaled (IntTree.zero 15) s w) g acc)

def checkPutinar3Safe :
    List (List (ℕ × ℕ × ℕ × Int) × List (ℕ × ℕ × ℕ × Int) × Int) → Bool
  | [] => true
  | (g, s, w) :: rest =>
      decide (0 ≤ w) && checkListDeg32 s &&
        IntTree.checkLeaves 15 (addCheb3Scaled (IntTree.zero 15) s w) 0 1 (cheb3MulSafePred g) &&
        checkPutinar3Safe rest

theorem eval_accumPutinar3_nonneg
    (terms : List (List (ℕ × ℕ × ℕ × Int) × List (ℕ × ℕ × ℕ × Int) × Int))
    (hsafe : checkPutinar3Safe terms = true)
    (u v t : ℝ)
    (hnn : ∀ gs ∈ terms, 0 ≤ evalCheb3List gs.1 u v t ∧ 0 ≤ evalCheb3List gs.2.1 u v t)
    (acc : IntTree 15) :
    IntTree.eval 15 acc (cheb3Basis u v t) ≤
      IntTree.eval 15 (accumPutinar3 terms acc) (cheb3Basis u v t) := by
  induction terms generalizing acc with
  | nil => simp [accumPutinar3]
  | cons hd rest ih =>
    rcases hd with ⟨g, s, w⟩
    simp only [checkPutinar3Safe, Bool.and_eq_true, decide_eq_true_eq] at hsafe
    rcases hsafe with ⟨⟨⟨hw_nn, hs_deg⟩, hmul_safe⟩, hrest_safe⟩
    have hhd := hnn (g, s, w) List.mem_cons_self
    have hrest : ∀ gs ∈ rest, 0 ≤ evalCheb3List gs.1 u v t ∧ 0 ≤ evalCheb3List gs.2.1 u v t :=
      fun gs hgs => hnn gs (List.mem_cons_of_mem _ hgs)
    simp only [accumPutinar3]
    have hstep := ih hrest_safe hrest
      (mulTreeByCheb3Poly (addCheb3Scaled (IntTree.zero 15) s w) g acc)
    rw [eval_mulTreeByCheb3Poly _ g hmul_safe,
        eval_addCheb3Scaled _ s (listDeg32_of_check s hs_deg),
        IntTree.eval_zero] at hstep
    simp only [zero_add] at hstep
    have hprod : 0 ≤ 8 * evalCheb3List g u v t * ((w : ℝ) * evalCheb3List s u v t) := by
      have hg := hhd.1; have hs := hhd.2
      have hw : (0 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw_nn
      positivity
    linarith

def putinar3ResidTree
    (terms : List (List (ℕ × ℕ × ℕ × Int) × List (ℕ × ℕ × ℕ × Int) × Int))
    (target : List (ℕ × ℕ × ℕ × Int)) (S_t c0 : Int)
    (rem : List (ℕ × ℕ × ℕ × Int)) : IntTree 15 :=
  let tr0 := accumPutinar3 terms (IntTree.zero 15)
  let tr1 := addCheb3Scaled tr0 target S_t
  let tr2 := IntTree.addAt 15 tr1 0 c0
  addCheb3Scaled tr2 rem (-1)

theorem evalCheb3_le_zero_of_putinar
    (terms : List (List (ℕ × ℕ × ℕ × Int) × List (ℕ × ℕ × ℕ × Int) × Int))
    (target : List (ℕ × ℕ × ℕ × Int)) (S_t c0 : Int) (hSt : 0 < S_t)
    (rem : List (ℕ × ℕ × ℕ × Int))
    (hsafe : checkPutinar3Safe terms = true)
    (ht_deg : checkListDeg32 target = true)
    (hr_deg : checkListDeg32 rem = true)
    (hmargin : cheb3L1Int rem ≤ c0)
    (hzero : IntTree.allZero 15 (putinar3ResidTree terms target S_t c0 rem) = true)
    {u v t : ℝ} (hu1 : -1 ≤ u) (hu2 : u ≤ 1)
    (hv1 : -1 ≤ v) (hv2 : v ≤ 1)
    (ht1 : -1 ≤ t) (ht2 : t ≤ 1)
    (hnn : ∀ gs ∈ terms, 0 ≤ evalCheb3List gs.1 u v t ∧ 0 ≤ evalCheb3List gs.2.1 u v t) :
    evalCheb3List target u v t ≤ 0 := by
  have heval0 := IntTree.eval_eq_zero_of_allZero 15 _ hzero (cheb3Basis u v t)
  unfold putinar3ResidTree at heval0
  dsimp only at heval0
  rw [eval_addCheb3Scaled _ rem (listDeg32_of_check rem hr_deg),
      IntTree.eval_addAt 15 _ 0 (by omega : 0 < 2 ^ 15),
      eval_addCheb3Scaled _ target (listDeg32_of_check target ht_deg),
      cheb3Basis_zero] at heval0
  have hput := eval_accumPutinar3_nonneg terms hsafe u v t hnn (IntTree.zero 15)
  rw [IntTree.eval_zero] at hput
  have hrem := evalCheb3_le_zero_of_l1_margin c0 rem hmargin hu1 hu2 hv1 hv2 ht1 ht2
  have hSt_pos : (0 : ℝ) < (S_t : ℝ) := Int.cast_pos.mpr hSt
  have hmul : (S_t : ℝ) * evalCheb3List target u v t ≤ 0 := by
    simp only [Int.cast_neg, Int.cast_one, mul_one] at heval0
    linarith
  exact nonpos_of_mul_nonpos_right hmul hSt_pos


theorem evalCheb3_lincomb2_eq
    (p q r : List (ℕ × ℕ × ℕ × Int)) (a b c : Int)
    (hp : checkListDeg32 p = true) (hq : checkListDeg32 q = true) (hr : checkListDeg32 r = true)
    (hzero : IntTree.allZero 15
      (addCheb3Scaled (addCheb3Scaled (addCheb3Scaled (IntTree.zero 15) p a) q b) r (-c)) = true)
    (u v t : ℝ) :
    (a : ℝ) * evalCheb3List p u v t + (b : ℝ) * evalCheb3List q u v t =
      (c : ℝ) * evalCheb3List r u v t := by
  have hz := IntTree.eval_eq_zero_of_allZero 15 _ hzero (cheb3Basis u v t)
  rw [eval_addCheb3Scaled _ r (listDeg32_of_check r hr),
      eval_addCheb3Scaled _ q (listDeg32_of_check q hq),
      eval_addCheb3Scaled _ p (listDeg32_of_check p hp),
      IntTree.eval_zero] at hz
  simp only [Int.cast_neg, zero_add] at hz
  linarith

theorem evalCheb3_mul_eq
    (g p r : List (ℕ × ℕ × ℕ × Int)) (c : Int)
    (hp : checkListDeg32 p = true) (hr : checkListDeg32 r = true)
    (hsafe : IntTree.checkLeaves 15 (addCheb3Scaled (IntTree.zero 15) p 1) 0 1 (cheb3MulSafePred g) = true)
    (hzero : IntTree.allZero 15
      (addCheb3Scaled
        (mulTreeByCheb3Poly (addCheb3Scaled (IntTree.zero 15) p 1) g (IntTree.zero 15))
        r (-c)) = true)
    (u v t : ℝ) :
    8 * evalCheb3List g u v t * evalCheb3List p u v t = (c : ℝ) * evalCheb3List r u v t := by
  have hz := IntTree.eval_eq_zero_of_allZero 15 _ hzero (cheb3Basis u v t)
  rw [eval_addCheb3Scaled _ r (listDeg32_of_check r hr),
      eval_mulTreeByCheb3Poly _ g hsafe,
      eval_addCheb3Scaled _ p (listDeg32_of_check p hp),
      IntTree.eval_zero] at hz
  simp only [Int.cast_neg, Int.cast_one, one_mul, zero_add] at hz
  linarith

theorem evalCheb3_mul_add_eq
    (g p q r : List (ℕ × ℕ × ℕ × Int)) (a b c : Int)
    (hp : checkListDeg32 p = true) (hq : checkListDeg32 q = true) (hr : checkListDeg32 r = true)
    (hsafe : IntTree.checkLeaves 15 (addCheb3Scaled (IntTree.zero 15) p a) 0 1 (cheb3MulSafePred g) = true)
    (hzero : IntTree.allZero 15
      (addCheb3Scaled
        (addCheb3Scaled
          (mulTreeByCheb3Poly (addCheb3Scaled (IntTree.zero 15) p a) g (IntTree.zero 15))
          q b)
        r (-c)) = true)
    (u v t : ℝ) :
    8 * evalCheb3List g u v t * ((a : ℝ) * evalCheb3List p u v t) +
      (b : ℝ) * evalCheb3List q u v t = (c : ℝ) * evalCheb3List r u v t := by
  have hz := IntTree.eval_eq_zero_of_allZero 15 _ hzero (cheb3Basis u v t)
  rw [eval_addCheb3Scaled _ r (listDeg32_of_check r hr),
      eval_addCheb3Scaled _ q (listDeg32_of_check q hq),
      eval_mulTreeByCheb3Poly _ g hsafe,
      eval_addCheb3Scaled _ p (listDeg32_of_check p hp),
      IntTree.eval_zero] at hz
  simp only [Int.cast_neg, zero_add] at hz
  linarith

def swapUVCheb3 (p : List (ℕ × ℕ × ℕ × Int)) : List (ℕ × ℕ × ℕ × Int) :=
  p.map (fun x => (x.2.1, x.1, x.2.2.1, x.2.2.2))

theorem evalCheb3List_swapUV (p : List (ℕ × ℕ × ℕ × Int)) (u v t : ℝ) :
    evalCheb3List (swapUVCheb3 p) u v t = evalCheb3List p v u t := by
  induction p with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨a, b, c, val⟩
    change evalCheb3List ((b, a, c, val) :: swapUVCheb3 rest) u v t = evalCheb3List ((a, b, c, val) :: rest) v u t
    simp only [evalCheb3List, ih]
    ring

def accumScaledCheb3 : List (List (ℕ × ℕ × ℕ × Int) × Int) → IntTree 15 → IntTree 15
  | [], acc => acc
  | (p, w) :: rest, acc => accumScaledCheb3 rest (addCheb3Scaled acc p w)

def checkScaledCheb3Deg32 : List (List (ℕ × ℕ × ℕ × Int) × Int) → Bool
  | [] => true
  | (p, _) :: rest => checkListDeg32 p && checkScaledCheb3Deg32 rest

def evalScaledCheb3Sum (xs : List (List (ℕ × ℕ × ℕ × Int) × Int)) (u v t : ℝ) : ℝ :=
  match xs with
  | [] => 0
  | (p, w) :: rest => (w : ℝ) * evalCheb3List p u v t + evalScaledCheb3Sum rest u v t

theorem eval_accumScaledCheb3 (xs : List (List (ℕ × ℕ × ℕ × Int) × Int))
    (hdeg : checkScaledCheb3Deg32 xs = true) (acc : IntTree 15) (u v t : ℝ) :
    IntTree.eval 15 (accumScaledCheb3 xs acc) (cheb3Basis u v t) =
      IntTree.eval 15 acc (cheb3Basis u v t) + evalScaledCheb3Sum xs u v t := by
  induction xs generalizing acc with
  | nil => simp [accumScaledCheb3, evalScaledCheb3Sum]
  | cons hd rest ih =>
    rcases hd with ⟨p, w⟩
    simp only [checkScaledCheb3Deg32, Bool.and_eq_true] at hdeg
    simp only [accumScaledCheb3, evalScaledCheb3Sum]
    rw [ih hdeg.2, eval_addCheb3Scaled _ p (listDeg32_of_check p hdeg.1)]
    ring

theorem evalCheb3_sum_eq (xs : List (List (ℕ × ℕ × ℕ × Int) × Int))
    (r : List (ℕ × ℕ × ℕ × Int)) (c : Int)
    (hxs : checkScaledCheb3Deg32 xs = true) (hr : checkListDeg32 r = true)
    (hzero : IntTree.allZero 15 (addCheb3Scaled (accumScaledCheb3 xs (IntTree.zero 15)) r (-c)) = true)
    (u v t : ℝ) :
    evalScaledCheb3Sum xs u v t = (c : ℝ) * evalCheb3List r u v t := by
  have hz := IntTree.eval_eq_zero_of_allZero 15 _ hzero (cheb3Basis u v t)
  rw [eval_addCheb3Scaled _ r (listDeg32_of_check r hr),
      eval_accumScaledCheb3 xs hxs, IntTree.eval_zero] at hz
  simp only [Int.cast_neg, zero_add] at hz
  linarith

def mulPolyInt : List Int → List Int → List Int
  | [], _ => []
  | a :: p, q => addPolyInt (scalePolyInt a q) (0 :: mulPolyInt p q)

theorem evalPoly1D_mulPolyInt (p q : List Int) (y : ℝ) :
    evalPoly1D (mulPolyInt p q) y = evalPoly1D p y * evalPoly1D q y := by
  induction p with
  | nil => simp [mulPolyInt, evalPoly1D_nil]
  | cons a prest ih =>
    simp only [mulPolyInt, evalPoly1D_addPolyInt, evalPoly1D_scalePolyInt,
      evalPoly1D_cons, ih, Int.cast_zero, zero_add]
    ring

def powAffinePolyInt (a b : Int) : ℕ → List Int
  | 0 => [1]
  | n + 1 => mulAffinePolyInt a b (powAffinePolyInt a b n)

theorem evalPoly1D_powAffinePolyInt (a b : Int) (n : ℕ) (y : ℝ) :
    evalPoly1D (powAffinePolyInt a b n) y = ((a : ℝ) + (b : ℝ) * y) ^ n := by
  induction n with
  | zero => simp [powAffinePolyInt, evalPoly1D_cons, evalPoly1D_nil]
  | succ n ih =>
    simp only [powAffinePolyInt, evalPoly1D_mulAffinePolyInt, ih, pow_succ']

def posExpIntNumGo (M : ℕ) (p q : Int) : ℕ → Int
  | 0 => (M.factorial : Int) * q ^ M
  | k + 1 =>
    posExpIntNumGo M p q k +
      ((M.factorial / (k + 1).factorial : ℕ) : Int) * p ^ (k + 1) * q ^ (M - (k + 1))

theorem posExpIntNumGo_eq (M m : ℕ) (hm : m ≤ M) (p q : Int) (hq : (q : ℝ) ≠ 0) :
    (posExpIntNumGo M p q m : ℝ) =
      (M.factorial : ℝ) * (q : ℝ) ^ M *
        ∑ k ∈ Finset.range (m + 1), ((p : ℝ) / (q : ℝ)) ^ k / (k.factorial : ℝ) := by
  induction m with
  | zero =>
    simp [posExpIntNumGo]
  | succ m ih =>
    simp only [posExpIntNumGo, Finset.sum_range_succ, mul_add, Int.cast_add, Int.cast_mul,
      Int.cast_pow, Int.cast_natCast, ih (by omega)]
    congr 1
    have hdiv : (m + 1).factorial ∣ M.factorial := Nat.factorial_dvd_factorial hm
    have hfac_eq : ((M.factorial / (m + 1).factorial : ℕ) : ℝ) * (((m + 1).factorial : ℕ) : ℝ) =
        (M.factorial : ℝ) := by exact_mod_cast Nat.div_mul_cancel hdiv
    have hfac_ne : (((m + 1).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
    have hqpow : (q : ℝ) ^ (M - (m + 1)) * (q : ℝ) ^ (m + 1) = (q : ℝ) ^ M := by
      rw [← pow_add, Nat.sub_add_cancel hm]
    rw [div_pow]
    have hqp_ne : (q : ℝ) ^ (m + 1) ≠ 0 := pow_ne_zero _ hq
    field_simp [hfac_ne, hqp_ne]
    rw [← hfac_eq, ← hqpow]
    ring

theorem posExp_eq_div_int (M : ℕ) (p q : Int) (hq : (q : ℝ) ≠ 0) :
    posExp M ((p : ℝ) / (q : ℝ)) =
      (posExpIntNumGo M p q M : ℝ) / ((M.factorial : ℝ) * (q : ℝ) ^ M) := by
  have h := posExpIntNumGo_eq M M (le_refl M) p q hq
  have hne : (M.factorial : ℝ) * (q : ℝ) ^ M ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)) (pow_ne_zero _ hq)
  rw [eq_div_iff hne]
  unfold posExp
  linarith

def f30xPolyInR (A0 : List (List Int)) : List Int :=
  (List.range 6).foldl (fun acc b =>
    let colSum : Int := (List.range 6).foldl (fun s a =>
      s + (if a % 2 = 0 then 1 else -1) * getInt (A0.getD a []) b) 0
    addPolyInt acc (scalePolyInt colSum (chebTIntPoly b))) []

def f3xxTermInR (l : ℕ) (Al : List (List Int)) : List Int :=
  let ml := 6 - l / 2
  let quad : List Int := (List.range ml).foldl (fun accA a =>
    (List.range ml).foldl (fun accB b =>
      let qab := getInt (Al.getD a []) b
      if qab = 0 then accB
      else addPolyInt accB (scalePolyInt qab (mulPolyInt (chebTIntPoly a) (chebTIntPoly b)))) accA) []
  let factor : Int := ((l + 1 : ℕ) : Int) * (2 : Int) ^ (11 - l)
  scalePolyInt factor (mulPolyInt quad (powAffinePolyInt 1 1 l))

def f3xxPolyInR (A_Q : Fin 12 → List (List Int)) : List Int :=
  (List.range 12).foldl (fun acc l =>
    addPolyInt acc (if h : l < 12 then f3xxTermInR l (A_Q ⟨l, h⟩) else [])) []

private lemma foldl_add_range (n : ℕ) (f : ℕ → Int) (init : Int) :
    (List.range n).foldl (fun s k => s + f k) init =
      init + ∑ k ∈ Finset.range n, f k := by
  induction n generalizing init with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Finset.sum_range_succ, ih]
    ring

private lemma foldl_addPoly_range (n : ℕ) (f : ℕ → List Int) (init : List Int) (r : ℝ) :
    evalPoly1D ((List.range n).foldl (fun acc k => addPolyInt acc (f k)) init) r =
      evalPoly1D init r + ∑ k ∈ Finset.range n, evalPoly1D (f k) r := by
  induction n generalizing init with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        evalPoly1D_addPolyInt, Finset.sum_range_succ, ih]
    ring

theorem evalPoly1D_f30xPolyInR (A0 : List (List Int)) (r : ℝ) :
    evalPoly1D (f30xPolyInR A0) r =
      ∑ a ∈ Finset.range 6, ∑ b ∈ Finset.range 6,
        (-1 : ℝ) ^ a * chebT b r * ((A0.getD a []).getD b 0 : ℝ) := by
  unfold f30xPolyInR
  rw [foldl_addPoly_range, evalPoly1D_nil, zero_add, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  rw [evalPoly1D_scalePolyInt, evalPoly1D_chebTIntPoly, foldl_add_range]
  simp only [zero_add, Int.cast_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro a _
  have hsgn : ((if a % 2 = 0 then (1 : Int) else -1 : Int) : ℝ) = (-1 : ℝ) ^ a := by
    by_cases he : a % 2 = 0
    · simp only [he, ↓reduceIte, Int.cast_one]
      obtain ⟨q, hq⟩ : ∃ q, a = 2 * q := ⟨a / 2, by omega⟩; rw [hq, pow_mul]; norm_num
    · simp only [he, ↓reduceIte, Int.cast_neg, Int.cast_one]
      obtain ⟨q, hq⟩ : ∃ q, a = 2 * q + 1 := ⟨a / 2, by omega⟩; rw [hq, pow_succ, pow_mul]; norm_num
  simp only [Int.cast_mul, getInt, hsgn]; ring

theorem evalPoly1D_f3xxTermInR (l : ℕ) (hl : l ≤ 11) (Al : List (List Int)) (r : ℝ) :
    evalPoly1D (f3xxTermInR l Al) r =
      (2048 : ℝ) *
        (∑ a ∈ Finset.range (6 - l / 2), ∑ b ∈ Finset.range (6 - l / 2),
          chebT a r * chebT b r * ((Al.getD a []).getD b 0 : ℝ)) *
        ((l + 1 : ℕ) : ℝ) * ((r + 1) / 2) ^ l := by
  unfold f3xxTermInR
  dsimp only
  rw [evalPoly1D_scalePolyInt, evalPoly1D_mulPolyInt, evalPoly1D_powAffinePolyInt]
  have hquad :
      evalPoly1D
        ((List.range (6 - l / 2)).foldl (fun accA a =>
          (List.range (6 - l / 2)).foldl (fun accB b =>
            let qab := getInt (Al.getD a []) b
            if qab = 0 then accB
            else addPolyInt accB (scalePolyInt qab (mulPolyInt (chebTIntPoly a) (chebTIntPoly b)))) accA) []) r =
      ∑ a ∈ Finset.range (6 - l / 2), ∑ b ∈ Finset.range (6 - l / 2),
        chebT a r * chebT b r * ((Al.getD a []).getD b 0 : ℝ) := by
    have hinner : ∀ (m : ℕ) (a : ℕ) (init : List Int),
        evalPoly1D ((List.range m).foldl (fun accB b =>
          let qab := getInt (Al.getD a []) b
          if qab = 0 then accB
          else addPolyInt accB (scalePolyInt qab (mulPolyInt (chebTIntPoly a) (chebTIntPoly b)))) init) r =
        evalPoly1D init r + ∑ b ∈ Finset.range m, chebT a r * chebT b r * ((Al.getD a []).getD b 0 : ℝ) := by
      intro m a init
      induction m generalizing init with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ]
        dsimp only
        by_cases h0 : getInt (Al.getD a []) m = 0
        · simp only [h0, ↓reduceIte, ih]
          have h0' : (Al.getD a []).getD m 0 = 0 := h0
          rw [h0']; simp
        · simp only [h0, ↓reduceIte]
          rw [evalPoly1D_addPolyInt, evalPoly1D_scalePolyInt,
              evalPoly1D_mulPolyInt, evalPoly1D_chebTIntPoly, evalPoly1D_chebTIntPoly, ih]
          unfold getInt; ring
    have houter : ∀ (m : ℕ) (init : List Int),
        evalPoly1D ((List.range m).foldl (fun accA a =>
          (List.range (6 - l / 2)).foldl (fun accB b =>
            let qab := getInt (Al.getD a []) b
            if qab = 0 then accB
            else addPolyInt accB (scalePolyInt qab (mulPolyInt (chebTIntPoly a) (chebTIntPoly b)))) accA) init) r =
        evalPoly1D init r + ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range (6 - l / 2),
          chebT a r * chebT b r * ((Al.getD a []).getD b 0 : ℝ) := by
      intro m init
      induction m generalizing init with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
            hinner, ih, Finset.sum_range_succ]
        ring
    rw [houter, evalPoly1D_nil, zero_add]
  rw [hquad]
  have h2pow : (2 : ℝ) ^ (11 - l) * (2 : ℝ) ^ l = 2048 := by
    rw [← pow_add, Nat.sub_add_cancel hl]; norm_num
  have h2ne : (2 : ℝ) ^ l ≠ 0 := pow_ne_zero l (by norm_num)
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast, Int.cast_one, one_mul]
  rw [div_pow, show (1 : ℝ) + r = r + 1 by ring]
  field_simp [h2ne]
  rw [← h2pow]; ring

theorem evalPoly1D_f3xxPolyInR (A_Q : Fin 12 → List (List Int)) (r : ℝ) :
    evalPoly1D (f3xxPolyInR A_Q) r =
      (2048 : ℝ) * ∑ l : Fin 12,
        (∑ a ∈ Finset.range (6 - l.val / 2), ∑ b ∈ Finset.range (6 - l.val / 2),
          chebT a r * chebT b r * (((A_Q l).getD a []).getD b 0 : ℝ)) *
        ((l.val + 1 : ℕ) : ℝ) * ((r + 1) / 2) ^ l.val := by
  unfold f3xxPolyInR
  rw [foldl_addPoly_range, evalPoly1D_nil, zero_add, Finset.mul_sum]
  have hfin : ∀ (f : Fin 12 → ℝ), (∑ l : Fin 12, f l) =
      ∑ l ∈ Finset.range 12, if h : l < 12 then f ⟨l, h⟩ else 0 := by
    intro f
    rw [← Fin.sum_univ_eq_sum_range (fun l => if h : l < 12 then f ⟨l, h⟩ else 0) 12]
    apply Finset.sum_congr rfl; intro l _
    simp [l.isLt]
  rw [hfin]
  apply Finset.sum_congr rfl; intro l hl
  have hlt : l < 12 := Finset.mem_range.mp hl
  simp only [hlt, ↓reduceDIte]
  rw [evalPoly1D_f3xxTermInR l (by omega)]
  ring

end SpherePacking4DC36a
