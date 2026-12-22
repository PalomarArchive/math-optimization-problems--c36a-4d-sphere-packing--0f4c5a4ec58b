module

public import C36aUB.FourierPoisson4D
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
import C36aUB.ChebSOSCore


@[expose] public section

noncomputable section

namespace SpherePacking4DC36a

open MeasureTheory Filter Topology Polynomial Complex

def hermitePolyC : ℕ → Polynomial ℂ
  | 0 => 1
  | n + 1 => C (4 * (Real.pi : ℂ)) * X * hermitePolyC n - Polynomial.derivative (hermitePolyC n)

theorem hermitePolyC_eval_ofReal (n : ℕ) (x : ℝ) :
    Polynomial.eval (x : ℂ) (hermitePolyC n) = ((Polynomial.eval x (hermitePoly n) : ℝ) : ℂ) := by
  have hmap : hermitePolyC n = (hermitePoly n).map (algebraMap ℝ ℂ) := by
    induction n with
    | zero => simp [hermitePolyC, hermitePoly]
    | succ n ih =>
      simp only [hermitePolyC, hermitePoly, Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_C, Polynomial.map_X, Polynomial.derivative_map, ih]
      have h4 : algebraMap ℝ ℂ (4 * Real.pi) = 4 * (Real.pi : ℂ) := by
        rw [map_mul, map_ofNat]; rfl
      rw [h4]
  rw [hmap]
  change Polynomial.eval (algebraMap ℝ ℂ x) (Polynomial.map (algebraMap ℝ ℂ) (hermitePoly n)) =
    algebraMap ℝ ℂ (Polynomial.eval x (hermitePoly n))
  exact Polynomial.eval_map_apply (algebraMap ℝ ℂ) x

def K_left (a x : ℝ) : ℂ :=
  Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2 + 4 * (Real.pi : ℂ) * (a : ℂ) * (x : ℂ) -
    2 * (Real.pi : ℂ) * (a : ℂ) ^ 2)

def K_right (a ξ : ℝ) : ℂ :=
  Complex.exp (-(Real.pi : ℂ) * (ξ : ℂ) ^ 2 - 4 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (ξ : ℂ) +
    2 * (Real.pi : ℂ) * (a : ℂ) ^ 2)

theorem fourier_K_left (a ξ : ℝ) :
    (∫ x : ℝ, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (x : ℂ)) * K_left a x) =
      K_right a ξ := by
  have hpi : 0 < (Real.pi : ℂ).re := by simpa using Real.pi_pos
  set t : ℂ := -2 * (Real.pi : ℂ) * (ξ : ℂ) - 4 * (Real.pi : ℂ) * Complex.I * (a : ℂ)
  have hg := fourierIntegral_gaussian hpi t
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)
  have hdiv1 : ((Real.pi : ℂ) / (Real.pi : ℂ)) ^ (1 / 2 : ℂ) = 1 := by
    rw [div_self hpi_ne, Complex.one_cpow]
  rw [hdiv1, one_mul] at hg
  have hint_eq :
      (∫ x : ℝ, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (x : ℂ)) * K_left a x) =
        Complex.exp (-2 * (Real.pi : ℂ) * (a : ℂ) ^ 2) *
          (∫ x : ℝ, Complex.exp (Complex.I * t * (x : ℂ)) * Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2)) := by
    rw [← MeasureTheory.integral_const_mul]
    congr 1; funext x
    unfold K_left
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    dsimp only [t]
    ring_nf
    simp [Complex.I_sq]
  rw [hint_eq, hg]
  unfold K_right
  rw [← Complex.exp_add]
  congr 1
  dsimp only [t]
  have h4pi : (4 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) hpi_ne
  field_simp [h4pi]
  ring_nf
  simp [Complex.I_sq]
  ring

private lemma hasDerivAt_left_integrand (n : ℕ) (ξ x a : ℝ) :
    HasDerivAt
      (fun u : ℝ =>
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (x : ℂ)) *
          Polynomial.eval ((x : ℂ) - (u : ℂ)) (hermitePolyC n) * K_left u x)
      (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (x : ℂ)) *
          Polynomial.eval ((x : ℂ) - (a : ℂ)) (hermitePolyC (n + 1)) * K_left a x)
      a := by
  have hu : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 a := Complex.ofRealCLM.hasDerivAt
  have hsub : HasDerivAt (fun u : ℝ => (x : ℂ) - (u : ℂ)) (-1) a := by
    simpa using (hasDerivAt_const a (x : ℂ)).fun_sub hu
  have hpoly : HasDerivAt (fun u : ℝ => Polynomial.eval ((x : ℂ) - (u : ℂ)) (hermitePolyC n))
      ((-1 : ℂ) * Polynomial.eval ((x : ℂ) - (a : ℂ)) (Polynomial.derivative (hermitePolyC n))) a := by
    simpa [Function.comp_def, smul_eq_mul] using
      (Polynomial.hasDerivAt (hermitePolyC n) ((x : ℂ) - (a : ℂ))).scomp a hsub
  have hexp_arg : HasDerivAt
      (fun u : ℝ => -(Real.pi : ℂ) * (x : ℂ) ^ 2 + 4 * (Real.pi : ℂ) * (u : ℂ) * (x : ℂ) -
        2 * (Real.pi : ℂ) * (u : ℂ) ^ 2)
      (4 * (Real.pi : ℂ) * ((x : ℂ) - (a : ℂ))) a := by
    have h1 : HasDerivAt (fun u : ℝ => 4 * (Real.pi : ℂ) * (u : ℂ) * (x : ℂ))
        (4 * (Real.pi : ℂ) * (x : ℂ)) a := by
      have := (hu.const_mul (4 * (Real.pi : ℂ))).mul_const (x : ℂ)
      convert this using 1; ring
    have h2 : HasDerivAt (fun u : ℝ => 2 * (Real.pi : ℂ) * (u : ℂ) ^ 2)
        (4 * (Real.pi : ℂ) * (a : ℂ)) a := by
      have := (hu.pow 2).const_mul (2 * (Real.pi : ℂ))
      convert this using 1; ring
    have h0 := ((hasDerivAt_const a (-(Real.pi : ℂ) * (x : ℂ) ^ 2)).fun_add h1).fun_sub h2
    convert h0 using 1; ring
  have hK : HasDerivAt (fun u : ℝ => K_left u x)
      (K_left a x * (4 * (Real.pi : ℂ) * ((x : ℂ) - (a : ℂ)))) a := hexp_arg.cexp
  have hprod := (hpoly.fun_mul hK).const_mul
    (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (x : ℂ)))
  convert hprod using 1
  · funext u; ring
  · simp only [hermitePolyC, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    ring

private lemma hasDerivAt_right_expr (n : ℕ) (ξ a : ℝ) :
    HasDerivAt
      (fun u : ℝ => (-Complex.I) ^ n * Polynomial.eval ((ξ : ℂ) + Complex.I * (u : ℂ)) (hermitePolyC n) * K_right u ξ)
      ((-Complex.I) ^ (n + 1) * Polynomial.eval ((ξ : ℂ) + Complex.I * (a : ℂ)) (hermitePolyC (n + 1)) * K_right a ξ)
      a := by
  have hu : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 a := Complex.ofRealCLM.hasDerivAt
  have hadd : HasDerivAt (fun u : ℝ => (ξ : ℂ) + Complex.I * (u : ℂ)) Complex.I a := by
    have := (hasDerivAt_const a (ξ : ℂ)).fun_add (hu.const_mul Complex.I)
    convert this using 1; ring
  have hpoly : HasDerivAt (fun u : ℝ => Polynomial.eval ((ξ : ℂ) + Complex.I * (u : ℂ)) (hermitePolyC n))
      (Complex.I * Polynomial.eval ((ξ : ℂ) + Complex.I * (a : ℂ)) (Polynomial.derivative (hermitePolyC n))) a := by
    simpa [Function.comp_def, smul_eq_mul] using
      (Polynomial.hasDerivAt (hermitePolyC n) ((ξ : ℂ) + Complex.I * (a : ℂ))).scomp a hadd
  have hexp_arg : HasDerivAt
      (fun u : ℝ => -(Real.pi : ℂ) * (ξ : ℂ) ^ 2 - 4 * (Real.pi : ℂ) * Complex.I * (u : ℂ) * (ξ : ℂ) +
        2 * (Real.pi : ℂ) * (u : ℂ) ^ 2)
      ((-Complex.I) * (4 * (Real.pi : ℂ) * ((ξ : ℂ) + Complex.I * (a : ℂ)))) a := by
    have h1 : HasDerivAt (fun u : ℝ => 4 * (Real.pi : ℂ) * Complex.I * (u : ℂ) * (ξ : ℂ))
        (4 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) a := by
      have := (hu.const_mul (4 * (Real.pi : ℂ) * Complex.I)).mul_const (ξ : ℂ)
      convert this using 1; ring
    have h2 : HasDerivAt (fun u : ℝ => 2 * (Real.pi : ℂ) * (u : ℂ) ^ 2)
        (4 * (Real.pi : ℂ) * (a : ℂ)) a := by
      have := (hu.pow 2).const_mul (2 * (Real.pi : ℂ))
      convert this using 1; ring
    have h0 := ((hasDerivAt_const a (-(Real.pi : ℂ) * (ξ : ℂ) ^ 2)).fun_sub h1).fun_add h2
    convert h0 using 1
    ring_nf
    simp [Complex.I_sq]
  have hK : HasDerivAt (fun u : ℝ => K_right u ξ)
      (K_right a ξ * ((-Complex.I) * (4 * (Real.pi : ℂ) * ((ξ : ℂ) + Complex.I * (a : ℂ))))) a :=
    hexp_arg.cexp
  have hprod := (hpoly.fun_mul hK).const_mul ((-Complex.I) ^ n)
  convert hprod using 1
  · funext u; ring
  · simp only [hermitePolyC, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, pow_succ]
    ring

private lemma poly_exp_global_bound (d : ℕ) {M : ℝ} (_hM : 0 ≤ M) :
    ∃ K0 : ℝ, 0 ≤ K0 ∧ ∀ x : ℝ,
      (1 + |x|) ^ d * Real.exp (-(Real.pi / 2) * x ^ 2 + 4 * Real.pi * M * |x|) ≤ K0 := by
  let K0 : ℝ := Real.exp (16 * Real.pi * M ^ 2) * (2 ^ d * (2 + (d.factorial : ℝ) / (Real.pi / 4) ^ d))
  have hpi4 : 0 < Real.pi / 4 := by have := Real.pi_pos; positivity
  refine ⟨K0, by positivity, fun x => ?_⟩
  have hquad : -(Real.pi / 2) * x ^ 2 + 4 * Real.pi * M * |x| ≤
      -(Real.pi / 4) * x ^ 2 + 16 * Real.pi * M ^ 2 := by
    have hsq : 0 ≤ (|x| - 8 * M) ^ 2 := sq_nonneg _
    have hx2 : |x| ^ 2 = x ^ 2 := sq_abs x
    nlinarith [Real.pi_pos]
  have hexp_split :
      Real.exp (-(Real.pi / 2) * x ^ 2 + 4 * Real.pi * M * |x|) ≤
        Real.exp (16 * Real.pi * M ^ 2) * Real.exp (-(Real.pi / 4) * x ^ 2) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hpow1 : (1 + |x|) ^ d ≤ 2 ^ d * (1 + |x| ^ d) := by
    by_cases hx1 : |x| ≤ 1
    · have hle : 1 + |x| ≤ 2 := by linarith
      calc (1 + |x|) ^ d ≤ 2 ^ d := pow_le_pow_left₀ (by positivity) hle d
        _ ≤ 2 ^ d * (1 + |x| ^ d) := by
            have : 0 ≤ |x| ^ d := by positivity
            nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) d]
    · have hx1' : 1 < |x| := lt_of_not_ge hx1
      have hle : 1 + |x| ≤ 2 * |x| := by linarith
      calc (1 + |x|) ^ d ≤ (2 * |x|) ^ d := pow_le_pow_left₀ (by positivity) hle d
        _ = 2 ^ d * |x| ^ d := mul_pow 2 |x| d
        _ ≤ 2 ^ d * (1 + |x| ^ d) := by
            nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) d]
  have hpow2 : |x| ^ d ≤ 1 + (x ^ 2) ^ d := by
    by_cases hx1 : |x| ≤ 1
    · have : |x| ^ d ≤ 1 := pow_le_one₀ (abs_nonneg x) hx1
      linarith [pow_nonneg (sq_nonneg x) d]
    · have hx1' : 1 < |x| := lt_of_not_ge hx1
      have hx_le : |x| ≤ x ^ 2 := by rw [← sq_abs x]; nlinarith
      have : |x| ^ d ≤ (x ^ 2) ^ d := pow_le_pow_left₀ (abs_nonneg x) hx_le d
      linarith
  have hxd_exp : (x ^ 2) ^ d * Real.exp (-(Real.pi / 4) * x ^ 2) ≤
      (d.factorial : ℝ) / (Real.pi / 4) ^ d := by
    have harg : 0 ≤ (Real.pi / 4) * x ^ 2 := by positivity
    have hsum := Real.sum_le_exp_of_nonneg harg (d + 1)
    have hterm : ((Real.pi / 4) * x ^ 2) ^ d / (d.factorial : ℝ) ≤
        ∑ k ∈ Finset.range (d + 1), ((Real.pi / 4) * x ^ 2) ^ k / (k.factorial : ℝ) :=
      Finset.single_le_sum (f := fun k : ℕ => ((Real.pi / 4) * x ^ 2) ^ k / (k.factorial : ℝ))
        (fun k _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self d))
    have hge : ((Real.pi / 4) * x ^ 2) ^ d / (d.factorial : ℝ) ≤ Real.exp ((Real.pi / 4) * x ^ 2) :=
      le_trans hterm hsum
    have hexp_pos : 0 < Real.exp ((Real.pi / 4) * x ^ 2) := Real.exp_pos _
    have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
    have hpi_d : 0 < (Real.pi / 4) ^ d := pow_pos hpi4 d
    rw [show -(Real.pi / 4) * x ^ 2 = -((Real.pi / 4) * x ^ 2) by ring, Real.exp_neg]
    rw [mul_pow] at hge
    have hmul : (Real.pi / 4) ^ d * (x ^ 2) ^ d ≤ (d.factorial : ℝ) * Real.exp ((Real.pi / 4) * x ^ 2) := by
      have hge' := (div_le_iff₀ hfac_pos).mp hge
      linarith
    have hstep1 : (x ^ 2) ^ d * (Real.exp ((Real.pi / 4) * x ^ 2))⁻¹ ≤
        ((d.factorial : ℝ) / (Real.pi / 4) ^ d) := by
      rw [mul_inv_le_iff₀ hexp_pos, div_mul_eq_mul_div, le_div_iff₀ hpi_d]
      linarith
    exact hstep1
  have hexp_le1 : Real.exp (-(Real.pi / 4) * x ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
  have hcore : (1 + |x|) ^ d * Real.exp (-(Real.pi / 4) * x ^ 2) ≤
      2 ^ d * (2 + (d.factorial : ℝ) / (Real.pi / 4) ^ d) := by
    calc
      (1 + |x|) ^ d * Real.exp (-(Real.pi / 4) * x ^ 2)
        ≤ (2 ^ d * (1 + |x| ^ d)) * Real.exp (-(Real.pi / 4) * x ^ 2) :=
            mul_le_mul_of_nonneg_right hpow1 (le_of_lt (Real.exp_pos _))
      _ ≤ (2 ^ d * (2 + (x ^ 2) ^ d)) * Real.exp (-(Real.pi / 4) * x ^ 2) := by
            have : 2 ^ d * (1 + |x| ^ d) ≤ 2 ^ d * (2 + (x ^ 2) ^ d) := by
              nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) d]
            exact mul_le_mul_of_nonneg_right this (le_of_lt (Real.exp_pos _))
      _ = 2 ^ d * (2 * Real.exp (-(Real.pi / 4) * x ^ 2) + (x ^ 2) ^ d * Real.exp (-(Real.pi / 4) * x ^ 2)) := by ring
      _ ≤ 2 ^ d * (2 + (d.factorial : ℝ) / (Real.pi / 4) ^ d) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            linarith
  calc
    (1 + |x|) ^ d * Real.exp (-(Real.pi / 2) * x ^ 2 + 4 * Real.pi * M * |x|)
      ≤ (1 + |x|) ^ d * (Real.exp (16 * Real.pi * M ^ 2) * Real.exp (-(Real.pi / 4) * x ^ 2)) :=
          mul_le_mul_of_nonneg_left hexp_split (by positivity)
    _ = Real.exp (16 * Real.pi * M ^ 2) * ((1 + |x|) ^ d * Real.exp (-(Real.pi / 4) * x ^ 2)) := by ring
    _ ≤ K0 := mul_le_mul_of_nonneg_left hcore (le_of_lt (Real.exp_pos _))

private lemma exists_dom_bound_hermite (n : ℕ) (a₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (ξ x u : ℝ), u ∈ Metric.ball a₀ 1 →
        ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (x : ℂ)) *
            Polynomial.eval ((x : ℂ) - (u : ℂ)) (hermitePolyC n) * K_left u x‖ ≤
          C * Real.exp (-(Real.pi / 2) * x ^ 2) := by
  let p := hermitePolyC n
  let M : ℝ := |a₀| + 1
  have hM : 0 ≤ M := by positivity
  let B : ℝ := ∑ k ∈ Finset.range (p.natDegree + 1), ‖p.coeff k‖ * (1 + M) ^ k
  have hB : 0 ≤ B := Finset.sum_nonneg (fun _ _ => by positivity)
  let d : ℕ := p.natDegree
  obtain ⟨K0, hK0_nn, hK0⟩ := poly_exp_global_bound d hM
  refine ⟨B * K0, mul_nonneg hB hK0_nn, fun ξ x u hu => ?_⟩
  have hu_abs : |u| ≤ M := by
    rw [Metric.mem_ball, Real.dist_eq] at hu
    have := abs_sub_abs_le_abs_sub u a₀
    linarith [abs_nonneg a₀]
  have he1 : ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (x : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    have hre : (-2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (x : ℂ)).re = 0 := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre, Real.exp_zero]
  have hK_norm : ‖K_left u x‖ ≤ Real.exp (-Real.pi * x ^ 2 + 4 * Real.pi * M * |x|) := by
    unfold K_left
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hre : (-(Real.pi : ℂ) * (x : ℂ) ^ 2 + 4 * (Real.pi : ℂ) * (u : ℂ) * (x : ℂ) -
        2 * (Real.pi : ℂ) * (u : ℂ) ^ 2).re =
        -Real.pi * x ^ 2 + 4 * Real.pi * u * x - 2 * Real.pi * u ^ 2 := by
      simp [Complex.mul_re, Complex.mul_im, sq]
    rw [hre]
    have hux : u * x ≤ M * |x| := by
      calc u * x ≤ |u * x| := le_abs_self _
        _ = |u| * |x| := abs_mul u x
        _ ≤ M * |x| := mul_le_mul_of_nonneg_right hu_abs (abs_nonneg x)
    nlinarith [Real.pi_pos, sq_nonneg u]
  have hp_norm : ‖Polynomial.eval ((x : ℂ) - (u : ℂ)) p‖ ≤ B * (1 + |x|) ^ d := by
    rw [Polynomial.eval_eq_sum_range]
    calc
      ‖∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * ((x : ℂ) - (u : ℂ)) ^ k‖
        ≤ ∑ k ∈ Finset.range (p.natDegree + 1), ‖p.coeff k * ((x : ℂ) - (u : ℂ)) ^ k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range (p.natDegree + 1), ‖p.coeff k‖ * ((1 + M) * (1 + |x|)) ^ k := by
            apply Finset.sum_le_sum; intro k _
            rw [norm_mul, norm_pow]
            apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
            apply pow_le_pow_left₀ (norm_nonneg _)
            have hxu : ‖(x : ℂ) - (u : ℂ)‖ ≤ |x| + M := by
              rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
              calc |x - u| ≤ |x| + |u| := abs_sub x u
                _ ≤ |x| + M := by linarith
            nlinarith [abs_nonneg x]
      _ ≤ ∑ k ∈ Finset.range (p.natDegree + 1), (‖p.coeff k‖ * (1 + M) ^ k) * (1 + |x|) ^ d := by
            apply Finset.sum_le_sum; intro k hk
            rw [mul_pow, ← mul_assoc]
            have hkd : k ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [abs_nonneg x]) hkd) (by positivity)
      _ = B * (1 + |x|) ^ d := by rw [← Finset.sum_mul]
  have hexp_fac : Real.exp (-Real.pi * x ^ 2 + 4 * Real.pi * M * |x|) =
      Real.exp (-(Real.pi / 2) * x ^ 2 + 4 * Real.pi * M * |x|) * Real.exp (-(Real.pi / 2) * x ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [norm_mul, norm_mul, he1, one_mul]
  calc
    ‖Polynomial.eval ((x : ℂ) - (u : ℂ)) p‖ * ‖K_left u x‖
      ≤ (B * (1 + |x|) ^ d) * Real.exp (-Real.pi * x ^ 2 + 4 * Real.pi * M * |x|) :=
          mul_le_mul hp_norm hK_norm (norm_nonneg _) (by positivity)
    _ = B * ((1 + |x|) ^ d * Real.exp (-(Real.pi / 2) * x ^ 2 + 4 * Real.pi * M * |x|)) *
          Real.exp (-(Real.pi / 2) * x ^ 2) := by
          rw [hexp_fac]; ring
    _ ≤ B * K0 * Real.exp (-(Real.pi / 2) * x ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hK0 x) hB) (le_of_lt (Real.exp_pos _))

private lemma continuous_left_integrand (n : ℕ) (ξ u : ℝ) :
    Continuous (fun x : ℝ =>
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (x : ℂ)) *
        Polynomial.eval ((x : ℂ) - (u : ℂ)) (hermitePolyC n) * K_left u x) := by
  have h1 : Continuous (fun x : ℝ => Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (x : ℂ))) := by
    fun_prop
  have h2 : Continuous (fun x : ℝ => Polynomial.eval ((x : ℂ) - (u : ℂ)) (hermitePolyC n)) := by
    simp_rw [Polynomial.eval_eq_sum_range]
    fun_prop
  have h3 : Continuous (fun x : ℝ => K_left u x) := by
    unfold K_left; fun_prop
  exact (h1.mul h2).mul h3

theorem fourier_hermite_shifted (n : ℕ) (a ξ : ℝ) :
    (∫ x : ℝ, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (x : ℂ)) *
        Polynomial.eval ((x : ℂ) - (a : ℂ)) (hermitePolyC n) * K_left a x) =
      (-Complex.I) ^ n * Polynomial.eval ((ξ : ℂ) + Complex.I * (a : ℂ)) (hermitePolyC n) * K_right a ξ := by
  induction n generalizing a with
  | zero =>
    simpa [hermitePolyC] using fourier_K_left a ξ
  | succ n ih =>
    obtain ⟨C, _, hdom⟩ := exists_dom_bound_hermite (n + 1) a
    have hbound_int : Integrable (fun x : ℝ => C * Real.exp (-(Real.pi / 2) * x ^ 2)) volume :=
      (integrable_exp_neg_mul_sq (by have := Real.pi_pos; positivity)).const_mul C
    obtain ⟨C0, _, hdom0⟩ := exists_dom_bound_hermite n a
    have hbound_int0 : Integrable (fun x : ℝ => C0 * Real.exp (-(Real.pi / 2) * x ^ 2)) volume :=
      (integrable_exp_neg_mul_sq (by have := Real.pi_pos; positivity)).const_mul C0
    have hF_int : Integrable
        (fun x : ℝ => Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (x : ℂ)) *
          Polynomial.eval ((x : ℂ) - (a : ℂ)) (hermitePolyC n) * K_left a x) volume :=
      hbound_int0.mono' (continuous_left_integrand n ξ a).aestronglyMeasurable
        (Filter.Eventually.of_forall (fun x => hdom0 ξ x a (Metric.mem_ball_self zero_lt_one)))
    have hderiv_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds a zero_lt_one)
      (Filter.Eventually.of_forall (fun u => (continuous_left_integrand n ξ u).aestronglyMeasurable))
      hF_int
      (continuous_left_integrand (n + 1) ξ a).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x u hu => hdom ξ x u hu))
      hbound_int
      (Filter.Eventually.of_forall (fun x u _ => hasDerivAt_left_integrand n ξ x u))).2
    have hderiv_rhs := hasDerivAt_right_expr n ξ a
    have hfun_eq :
        (fun u : ℝ => ∫ x : ℝ, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (x : ℂ)) *
          Polynomial.eval ((x : ℂ) - (u : ℂ)) (hermitePolyC n) * K_left u x) =
        (fun u : ℝ => (-Complex.I) ^ n * Polynomial.eval ((ξ : ℂ) + Complex.I * (u : ℂ)) (hermitePolyC n) * K_right u ξ) := by
      funext u; exact ih u
    rw [hfun_eq] at hderiv_int
    exact hderiv_int.unique hderiv_rhs

theorem fourier_laguerre_half_1d (a : ℕ) (ξ : ℝ) :
    (∫ x : ℝ, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (x : ℂ)) *
        ((laguerre (-(1 / 2 : ℝ)) a (2 * Real.pi * x ^ 2) * Real.exp (-Real.pi * x ^ 2) : ℝ) : ℂ)) =
      ((-1 : ℝ) ^ a : ℂ) *
        ((laguerre (-(1 / 2 : ℝ)) a (2 * Real.pi * ξ ^ 2) * Real.exp (-Real.pi * ξ ^ 2) : ℝ) : ℂ) := by
  have h2a := fourier_hermite_shifted (2 * a) 0 ξ
  have hK0 : ∀ x : ℝ, K_left 0 x = ((Real.exp (-Real.pi * x ^ 2) : ℝ) : ℂ) := by
    intro x; unfold K_left; simp [Complex.ofReal_exp]
  have hKr0 : K_right 0 ξ = ((Real.exp (-Real.pi * ξ ^ 2) : ℝ) : ℂ) := by
    unfold K_right; simp [Complex.ofReal_exp]
  have hI2a : (-Complex.I) ^ (2 * a) = ((-1 : ℝ) ^ a : ℂ) := by
    rw [pow_mul]
    have hsq : (-Complex.I) ^ 2 = (-1 : ℂ) := by rw [neg_sq, Complex.I_sq]
    rw [hsq]; push_cast; rfl
  let c : ℝ := (-1 : ℝ) ^ a * (8 * Real.pi) ^ a * (a.factorial : ℝ)
  have hc_ne : (c : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    dsimp only [c]
    have h1 : (-1 : ℝ) ^ a ≠ 0 := pow_ne_zero a (by norm_num)
    have h2 : (8 * Real.pi) ^ a ≠ 0 := pow_ne_zero a (ne_of_gt (by have := Real.pi_pos; positivity))
    have h3 : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
    exact mul_ne_zero (mul_ne_zero h1 h2) h3
  apply mul_left_cancel₀ hc_ne
  have hL :
      (c : ℂ) * (∫ x : ℝ, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (x : ℂ)) *
          ((laguerre (-(1 / 2 : ℝ)) a (2 * Real.pi * x ^ 2) * Real.exp (-Real.pi * x ^ 2) : ℝ) : ℂ)) =
        ∫ x : ℝ, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (x : ℂ)) *
          Polynomial.eval ((x : ℂ) - ((0 : ℝ) : ℂ)) (hermitePolyC (2 * a)) * K_left 0 x := by
    rw [← MeasureTheory.integral_const_mul]
    congr 1; funext x
    rw [Complex.ofReal_zero, sub_zero, hermitePolyC_eval_ofReal, hermitePoly_even_eq_laguerre, hK0]
    dsimp only [c]; push_cast; ring
  rw [hL, h2a, Complex.ofReal_zero, mul_zero, add_zero, hermitePolyC_eval_ofReal,
    hermitePoly_even_eq_laguerre, hKr0, hI2a]
  dsimp only [c]; push_cast; ring

end SpherePacking4DC36a

end
