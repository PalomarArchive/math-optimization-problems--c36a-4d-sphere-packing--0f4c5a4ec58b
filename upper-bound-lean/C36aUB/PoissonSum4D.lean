module

public import C36aUB.HermiteFourier1D
public import C36aUB.PeriodicReduction
public import Mathlib.Analysis.Fourier.PoissonSummation
public import Mathlib.Analysis.PSeries
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
import C36aUB.Laguerre1DSOS


@[expose] public section

noncomputable section

namespace SpherePacking4DC36a

open scoped BigOperators FourierTransform
open MeasureTheory Filter Topology Complex

def psi1D (a : ℕ) (x : ℝ) : ℝ :=
  laguerre (-(1 / 2 : ℝ)) a (2 * Real.pi * x ^ 2) * Real.exp (-Real.pi * x ^ 2)

def psi1DC (a : ℕ) (L : ℝ) (y : ℝ) : ℂ :=
  ((psi1D a (L * y) : ℝ) : ℂ)

def radLag4D (cs : List ℝ) (x : R4) : ℝ :=
  (∑ k ∈ Finset.range cs.length, cs.getD k 0 * laguerre 1 k (2 * Real.pi * ‖x‖ ^ 2)) *
    Real.exp (-Real.pi * ‖x‖ ^ 2)

def radLag4DHat (cs : List ℝ) (ξ : R4) : ℝ :=
  (∑ k ∈ Finset.range cs.length,
      (-1 : ℝ) ^ k * cs.getD k 0 * laguerre 1 k (2 * Real.pi * ‖ξ‖ ^ 2)) *
    Real.exp (-Real.pi * ‖ξ‖ ^ 2)

theorem continuous_psi1D (a : ℕ) : Continuous (psi1D a) := by
  unfold psi1D laguerre
  fun_prop

theorem continuous_psi1DC (a : ℕ) (L : ℝ) : Continuous (psi1DC a L) :=
  Complex.continuous_ofReal.comp ((continuous_psi1D a).comp (continuous_const.mul continuous_id))

theorem psi1D_decay_rpow2 (a : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, |psi1D a (c * x)| ≤ K / (1 + x ^ 2) := by
  let B : ℝ := ∑ j ∈ Finset.range (a + 1),
    |risingChoose (-(1 / 2 : ℝ) + (j : ℝ) + 1) (a - j)| * (2 * Real.pi * c ^ 2) ^ j / (j.factorial : ℝ)
  have hB : 0 ≤ B := Finset.sum_nonneg (fun j _ => by have := Real.pi_pos; positivity)
  have hα : 0 < Real.pi * c ^ 2 := by have := Real.pi_pos; positivity
  let M : ℝ := 2 ^ (a + 1) * (1 + (((a + 1).factorial : ℝ) / (Real.pi * c ^ 2) ^ (a + 1)))
  have hM : 0 ≤ M := by positivity
  refine ⟨B * M, mul_nonneg hB hM, fun x => ?_⟩
  have h1x : 0 < 1 + x ^ 2 := by positivity
  rw [le_div_iff₀ h1x]
  have hlag : |laguerre (-(1 / 2 : ℝ)) a (2 * Real.pi * (c * x) ^ 2)| ≤ B * (1 + x ^ 2) ^ a := by
    unfold laguerre
    calc
      |∑ j ∈ Finset.range (a + 1),
          (-1 : ℝ) ^ j * risingChoose (-(1 / 2 : ℝ) + (j : ℝ) + 1) (a - j) *
            (2 * Real.pi * (c * x) ^ 2) ^ j / (j.factorial : ℝ)|
        ≤ ∑ j ∈ Finset.range (a + 1),
            |(-1 : ℝ) ^ j * risingChoose (-(1 / 2 : ℝ) + (j : ℝ) + 1) (a - j) *
              (2 * Real.pi * (c * x) ^ 2) ^ j / (j.factorial : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (a + 1),
            (|risingChoose (-(1 / 2 : ℝ) + (j : ℝ) + 1) (a - j)| * (2 * Real.pi * c ^ 2) ^ j /
              (j.factorial : ℝ)) * (1 + x ^ 2) ^ a := by
            apply Finset.sum_le_sum; intro j hj
            have hja : j ≤ a := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
            have hpow : (2 * Real.pi * (c * x) ^ 2) ^ j = (2 * Real.pi * c ^ 2) ^ j * (x ^ 2) ^ j := by
              rw [show 2 * Real.pi * (c * x) ^ 2 = (2 * Real.pi * c ^ 2) * x ^ 2 by ring, mul_pow]
            rw [hpow, abs_div, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
              abs_of_nonneg (by positivity : 0 ≤ (2 * Real.pi * c ^ 2) ^ j),
              abs_of_nonneg (by positivity : 0 ≤ (x ^ 2) ^ j),
              abs_of_nonneg (by positivity : (0 : ℝ) ≤ (j.factorial : ℝ))]
            have hxj : (x ^ 2) ^ j ≤ (1 + x ^ 2) ^ a := by
              calc (x ^ 2) ^ j ≤ (1 + x ^ 2) ^ j := pow_le_pow_left₀ (sq_nonneg x) (by linarith) j
                _ ≤ (1 + x ^ 2) ^ a := pow_le_pow_right₀ (by linarith [sq_nonneg x]) hja
            have hc0 : 0 ≤ |risingChoose (-(1 / 2 : ℝ) + (j : ℝ) + 1) (a - j)| *
                (2 * Real.pi * c ^ 2) ^ j / (j.factorial : ℝ) := by have := Real.pi_pos; positivity
            calc
              |risingChoose (-(1 / 2 : ℝ) + (j : ℝ) + 1) (a - j)| *
                  ((2 * Real.pi * c ^ 2) ^ j * (x ^ 2) ^ j) / (j.factorial : ℝ)
                = (|risingChoose (-(1 / 2 : ℝ) + (j : ℝ) + 1) (a - j)| *
                    (2 * Real.pi * c ^ 2) ^ j / (j.factorial : ℝ)) * (x ^ 2) ^ j := by ring
              _ ≤ (|risingChoose (-(1 / 2 : ℝ) + (j : ℝ) + 1) (a - j)| *
                    (2 * Real.pi * c ^ 2) ^ j / (j.factorial : ℝ)) * (1 + x ^ 2) ^ a :=
                    mul_le_mul_of_nonneg_left hxj hc0
      _ = B * (1 + x ^ 2) ^ a := by rw [← Finset.sum_mul]
  have hexp_bound : (1 + x ^ 2) ^ (a + 1) * Real.exp (-Real.pi * (c * x) ^ 2) ≤ M := by
    have hpow : (1 + x ^ 2) ^ (a + 1) ≤ 2 ^ (a + 1) * (1 + (x ^ 2) ^ (a + 1)) := by
      by_cases hx1 : x ^ 2 ≤ 1
      · calc (1 + x ^ 2) ^ (a + 1) ≤ 2 ^ (a + 1) := pow_le_pow_left₀ (by positivity) (by linarith) _
          _ ≤ 2 ^ (a + 1) * (1 + (x ^ 2) ^ (a + 1)) := by
              have : 0 ≤ (x ^ 2) ^ (a + 1) := by positivity
              nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (a + 1)]
      · have hx1' : 1 < x ^ 2 := lt_of_not_ge hx1
        calc (1 + x ^ 2) ^ (a + 1) ≤ (2 * x ^ 2) ^ (a + 1) := pow_le_pow_left₀ (by positivity) (by linarith) _
          _ = 2 ^ (a + 1) * (x ^ 2) ^ (a + 1) := mul_pow 2 (x ^ 2) _
          _ ≤ 2 ^ (a + 1) * (1 + (x ^ 2) ^ (a + 1)) := by
              nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (a + 1)]
    have hxd : (x ^ 2) ^ (a + 1) * Real.exp (-Real.pi * (c * x) ^ 2) ≤
        (((a + 1).factorial : ℝ) / (Real.pi * c ^ 2) ^ (a + 1)) := by
      have harg : 0 ≤ Real.pi * c ^ 2 * x ^ 2 := by positivity
      have hsum := Real.sum_le_exp_of_nonneg harg (a + 2)
      have hterm : (Real.pi * c ^ 2 * x ^ 2) ^ (a + 1) / ((a + 1).factorial : ℝ) ≤
          ∑ k ∈ Finset.range (a + 2), (Real.pi * c ^ 2 * x ^ 2) ^ k / (k.factorial : ℝ) :=
        Finset.single_le_sum (f := fun k : ℕ => (Real.pi * c ^ 2 * x ^ 2) ^ k / (k.factorial : ℝ))
          (fun k _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self (a + 1)))
      have hge := le_trans hterm hsum
      rw [mul_pow] at hge
      have hfac_pos : (0 : ℝ) < ((a + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hexp_pos : 0 < Real.exp (Real.pi * c ^ 2 * x ^ 2) := Real.exp_pos _
      have hαp : 0 < (Real.pi * c ^ 2) ^ (a + 1) := pow_pos hα _
      have hge' := (div_le_iff₀ hfac_pos).mp hge
      rw [show -Real.pi * (c * x) ^ 2 = -(Real.pi * c ^ 2 * x ^ 2) by ring, Real.exp_neg,
        mul_inv_le_iff₀ hexp_pos, div_mul_eq_mul_div, le_div_iff₀ hαp]
      linarith
    have hexp_le1 : Real.exp (-Real.pi * (c * x) ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg (c * x)])
    calc
      (1 + x ^ 2) ^ (a + 1) * Real.exp (-Real.pi * (c * x) ^ 2)
        ≤ (2 ^ (a + 1) * (1 + (x ^ 2) ^ (a + 1))) * Real.exp (-Real.pi * (c * x) ^ 2) :=
            mul_le_mul_of_nonneg_right hpow (le_of_lt (Real.exp_pos _))
      _ = 2 ^ (a + 1) * (Real.exp (-Real.pi * (c * x) ^ 2) +
            (x ^ 2) ^ (a + 1) * Real.exp (-Real.pi * (c * x) ^ 2)) := by ring
      _ ≤ M := by
            dsimp only [M]
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            linarith
  unfold psi1D
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    |laguerre (-(1 / 2 : ℝ)) a (2 * Real.pi * (c * x) ^ 2)| * Real.exp (-Real.pi * (c * x) ^ 2) * (1 + x ^ 2)
      ≤ (B * (1 + x ^ 2) ^ a) * Real.exp (-Real.pi * (c * x) ^ 2) * (1 + x ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ (le_of_lt h1x)
          exact mul_le_mul_of_nonneg_right hlag (le_of_lt (Real.exp_pos _))
    _ = B * ((1 + x ^ 2) ^ (a + 1) * Real.exp (-Real.pi * (c * x) ^ 2)) := by rw [pow_succ]; ring
    _ ≤ B * M := mul_le_mul_of_nonneg_left hexp_bound hB

private lemma isBigO_cocompact_rpow_neg2 {f : ℝ → ℂ} {K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ x : ℝ, ‖f x‖ ≤ K / (1 + x ^ 2)) :
    f =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-2 : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨K, ?_⟩
  filter_upwards [(isCompact_Icc (a := (-1 : ℝ)) (b := 1)).compl_mem_cocompact] with x hx
  simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hx
  have hax : 1 ≤ |x| := by
    rcases hx with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have hax_pos : 0 < |x| := by linarith
  have hx2_pos : 0 < x ^ 2 := by rw [← sq_abs x]; positivity
  have hrpow : ‖|x| ^ (-2 : ℝ)‖ = (x ^ 2)⁻¹ := by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _),
      show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (abs_nonneg x),
      Real.rpow_natCast, sq_abs]
  rw [hrpow]
  calc
    ‖f x‖ ≤ K / (1 + x ^ 2) := hf x
    _ ≤ K / (x ^ 2) := by
        apply div_le_div_of_nonneg_left hK hx2_pos (by linarith)
    _ = K * (x ^ 2)⁻¹ := div_eq_mul_inv K (x ^ 2)

theorem fourierIntegral_psi1DC (a : ℕ) {L : ℝ} (hL : 0 < L) (ξ : ℝ) :
    𝓕 (psi1DC a L) ξ =
      ((1 / L : ℝ) : ℂ) * ((-1 : ℝ) ^ a : ℂ) * ((psi1D a (ξ / L) : ℝ) : ℂ) := by
  have hdef : 𝓕 (psi1DC a L) ξ =
      ∫ y : ℝ, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (y : ℂ) * (ξ : ℂ)) • psi1DC a L y := by
    rw [Real.fourier_real_eq]
    congr 1; funext y
    rw [Circle.smul_def, Real.fourierChar_apply]
    congr 1; congr 1
    push_cast; ring
  rw [hdef]
  have hchange :
      (∫ y : ℝ, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (y : ℂ) * (ξ : ℂ)) • psi1DC a L y) =
      ((1 / L : ℝ) : ℂ) *
        ∫ u : ℝ, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((ξ / L : ℝ) : ℂ) * (u : ℂ)) *
          ((psi1D a u : ℝ) : ℂ) := by
    have h1 := Measure.integral_comp_mul_left
      (fun u : ℝ => Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((ξ / L : ℝ) : ℂ) * (u : ℂ)) *
        ((psi1D a u : ℝ) : ℂ)) L
    have habsL : |L⁻¹| = 1 / L := by rw [abs_of_pos (inv_pos.mpr hL), one_div]
    rw [habsL] at h1
    have hsmul : ((1 / L : ℝ) •
        ∫ u : ℝ, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((ξ / L : ℝ) : ℂ) * (u : ℂ)) *
          ((psi1D a u : ℝ) : ℂ)) =
        ((1 / L : ℝ) : ℂ) *
          ∫ u : ℝ, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((ξ / L : ℝ) : ℂ) * (u : ℂ)) *
            ((psi1D a u : ℝ) : ℂ) := Complex.real_smul
    rw [← hsmul, ← h1]
    congr 1; funext y
    unfold psi1DC
    rw [smul_eq_mul]
    congr 1
    congr 1
    have hLne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hL)
    push_cast
    field_simp [hLne]
  rw [hchange]
  have hbase := fourier_laguerre_half_1d a (ξ / L)
  unfold psi1D at *
  rw [hbase]
  ring

theorem poisson_psi1D_scaled (a : ℕ) {L : ℝ} (hL : 0 < L) (s : ℝ) :
    (∑' m : ℤ, ((psi1D a (s + L * (m : ℝ)) : ℝ) : ℂ)) =
      ((1 / L : ℝ) : ℂ) * ((-1 : ℝ) ^ a : ℂ) *
        ∑' n : ℤ, ((psi1D a ((n : ℝ) / L) : ℝ) : ℂ) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * ((s / L : ℝ) : ℂ)) := by
  have hLne : L ≠ 0 := ne_of_gt hL
  obtain ⟨K1, hK1, hb1⟩ := psi1D_decay_rpow2 a hL
  obtain ⟨K2, hK2, hb2⟩ := psi1D_decay_rpow2 a (inv_pos.mpr hL)
  have hf_bigO : psi1DC a L =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-2 : ℝ)) := by
    refine isBigO_cocompact_rpow_neg2 hK1 (fun x => ?_)
    unfold psi1DC
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hb1 x
  have hFf_bigO : (𝓕 (psi1DC a L)) =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-2 : ℝ)) := by
    refine isBigO_cocompact_rpow_neg2 (K := (1 / L) * K2) (mul_nonneg (by positivity) hK2) (fun ξ => ?_)
    rw [fourierIntegral_psi1DC a hL ξ, norm_mul, norm_mul]
    have h1 : ‖((1 / L : ℝ) : ℂ)‖ = 1 / L := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have h2 : ‖((-1 : ℝ) ^ a : ℂ)‖ = 1 := by
      rw [← Complex.ofReal_pow, Complex.norm_real, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow]
    have h3 : ‖((psi1D a (ξ / L) : ℝ) : ℂ)‖ = |psi1D a (ξ / L)| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [h1, h2, h3, mul_one]
    have hle := hb2 ξ
    rw [show L⁻¹ * ξ = ξ / L by ring] at hle
    calc (1 / L) * |psi1D a (ξ / L)| ≤ (1 / L) * (K2 / (1 + ξ ^ 2)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = ((1 / L) * K2) / (1 + ξ ^ 2) := by ring
  have hpois := Real.tsum_eq_tsum_fourier_of_rpow_decay (continuous_psi1DC a L)
    (by norm_num : (1 : ℝ) < 2) hf_bigO hFf_bigO (s / L)
  have hLHS : (∑' m : ℤ, psi1DC a L (s / L + (m : ℝ))) =
      ∑' m : ℤ, ((psi1D a (s + L * (m : ℝ)) : ℝ) : ℂ) := by
    congr 1; funext m
    unfold psi1DC
    congr 2
    field_simp [hLne]
  have hRHS : (∑' n : ℤ, 𝓕 (psi1DC a L) (n : ℝ) * fourier n ((s / L : ℝ) : UnitAddCircle)) =
      ((1 / L : ℝ) : ℂ) * ((-1 : ℝ) ^ a : ℂ) *
        ∑' n : ℤ, ((psi1D a ((n : ℝ) / L) : ℝ) : ℂ) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * ((s / L : ℝ) : ℂ)) := by
    rw [← tsum_mul_left]
    congr 1; funext n
    rw [fourierIntegral_psi1DC a hL (n : ℝ), fourier_coe_apply]
    have hexp :
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * ((s / L : ℝ) : ℂ) / ((1 : ℝ) : ℂ)) =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * ((s / L : ℝ) : ℂ)) := by
      simp
    rw [hexp]
    ring
  rw [← hLHS, ← hRHS]
  exact hpois

theorem summable_psi1D_shift (a : ℕ) {L : ℝ} (hL : 0 < L) (s : ℝ) :
    Summable (fun m : ℤ => ((psi1D a (s + L * (m : ℝ)) : ℝ) : ℂ)) := by
  obtain ⟨K, hK, hb⟩ := psi1D_decay_rpow2 a hL
  have hbase : Summable (fun m : ℤ => |((m : ℝ))| ^ (-2 : ℝ)) := by
    have hnat : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
    have hnat' : Summable (fun n : ℕ => |((n : ℤ) : ℝ)| ^ (-2 : ℝ)) := by
      convert hnat using 1; funext n
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n),
        show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (Nat.cast_nonneg n),
        Real.rpow_natCast, one_div]
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨hnat', ?_⟩
    convert hnat' using 1; funext n; simp [abs_neg]
  have hO : (fun m : ℤ => ((psi1D a (s + L * (m : ℝ)) : ℝ) : ℂ)) =O[cofinite]
      (fun m : ℤ => |(m : ℝ)| ^ (-2 : ℝ)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨4 * K, ?_⟩
    have hfin : Set.Finite {m : ℤ | |(m : ℝ)| < 2 * |s / L| + 1} := by
      refine (Set.finite_Icc (-(⌈2 * |s / L| + 1⌉ : ℤ)) ⌈2 * |s / L| + 1⌉).subset ?_
      intro m hm
      simp only [Set.mem_ofPred_eq] at hm
      simp only [Set.mem_Icc]
      have hceil : 2 * |s / L| + 1 ≤ (⌈2 * |s / L| + 1⌉ : ℝ) := Int.le_ceil _
      have habs : |(m : ℝ)| ≤ (⌈2 * |s / L| + 1⌉ : ℝ) := le_trans (le_of_lt hm) hceil
      rw [abs_le] at habs
      exact ⟨by exact_mod_cast habs.1, by exact_mod_cast habs.2⟩
    filter_upwards [hfin.compl_mem_cofinite] with m hm
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hm
    have hm_pos : 0 < |(m : ℝ)| := by linarith [abs_nonneg (s / L)]
    have hshift : |(m : ℝ)| / 2 ≤ |s / L + (m : ℝ)| := by
      have htri := abs_sub_abs_le_abs_sub (m : ℝ) (-(s / L))
      rw [sub_neg_eq_add, abs_neg, add_comm] at htri
      linarith
    have harg_eq : s + L * (m : ℝ) = L * (s / L + (m : ℝ)) := by field_simp [ne_of_gt hL]
    rw [Complex.norm_real, Real.norm_eq_abs, harg_eq,
      Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (abs_nonneg _),
      Real.rpow_natCast, sq_abs]
    have hden_pos : 0 < ((m : ℝ) ^ 2) / 4 := by
      have : 0 < (m : ℝ) ^ 2 := by rw [← sq_abs]; positivity
      positivity
    have hsq_le : ((m : ℝ) ^ 2) / 4 ≤ 1 + (s / L + (m : ℝ)) ^ 2 := by
      have hsq1 : (|(m : ℝ)| / 2) ^ 2 ≤ |s / L + (m : ℝ)| ^ 2 :=
        pow_le_pow_left₀ (by positivity) hshift 2
      rw [div_pow, sq_abs, sq_abs] at hsq1
      linarith
    calc
      |psi1D a (L * (s / L + (m : ℝ)))| ≤ K / (1 + (s / L + (m : ℝ)) ^ 2) := hb (s / L + (m : ℝ))
      _ ≤ K / (((m : ℝ) ^ 2) / 4) := div_le_div_of_nonneg_left hK hden_pos hsq_le
      _ = 4 * K * ((m : ℝ) ^ 2)⁻¹ := by field_simp [ne_of_gt (by rw [← sq_abs]; positivity : 0 < (m : ℝ) ^ 2)]
  exact summable_of_isBigO hbase hO

theorem summable_psi1D_dual (a : ℕ) {L : ℝ} (hL : 0 < L) (s : ℝ) :
    Summable (fun n : ℤ => ((psi1D a ((n : ℝ) / L) : ℝ) : ℂ) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * ((s / L : ℝ) : ℂ))) := by
  have h1 := summable_psi1D_shift a (inv_pos.mpr hL) 0
  have hnorm : Summable (fun n : ℤ => ‖((psi1D a ((n : ℝ) / L) : ℝ) : ℂ) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * ((s / L : ℝ) : ℂ))‖) := by
    have heq : (fun n : ℤ => ‖((psi1D a ((n : ℝ) / L) : ℝ) : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * ((s / L : ℝ) : ℂ))‖) =
        (fun n : ℤ => ‖((psi1D a (0 + L⁻¹ * (n : ℝ)) : ℝ) : ℂ)‖) := by
      funext n
      rw [norm_mul, Complex.norm_exp]
      have hre : (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * ((s / L : ℝ) : ℂ)).re = 0 := by
        simp [Complex.mul_re, Complex.mul_im]
      rw [hre, Real.exp_zero, mul_one, zero_add, show L⁻¹ * (n : ℝ) = (n : ℝ) / L by ring]
    rw [heq]
    exact h1.norm
  exact hnorm.of_norm

private lemma summable_prod_mul_of_norm {α β : Type*} {f : α → ℂ} {g : β → ℂ}
    (hf : Summable (fun x => ‖f x‖)) (hg : Summable (fun y => ‖g y‖)) :
    Summable (fun p : α × β => f p.1 * g p.2) := by
  have hnorm : Summable (fun p : α × β => ‖f p.1 * g p.2‖) := by
    simp_rw [norm_mul]
    rw [summable_prod_of_nonneg (fun p => mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    refine ⟨fun x => hg.mul_left ‖f x‖, ?_⟩
    simp_rw [tsum_mul_left]
    exact hf.mul_right _
  exact hnorm.of_norm

private lemma tsum_prod_mul_of_norm {α β : Type*} {f : α → ℂ} {g : β → ℂ}
    (hf : Summable (fun x => ‖f x‖)) (hg : Summable (fun y => ‖g y‖)) :
    (∑' p : α × β, f p.1 * g p.2) = (∑' x : α, f x) * (∑' y : β, g y) := by
  have hprod := summable_prod_mul_of_norm hf hg
  rw [hprod.tsum_prod]
  simp_rw [tsum_mul_left]
  rw [tsum_mul_right]

def latVec (L : ℝ) (m : Fin 4 → ℤ) : R4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun i : Fin 4 => L * (m i : ℝ))

def dualVec (L : ℝ) (n : Fin 4 → ℤ) : R4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun i : Fin 4 => (n i : ℝ) / L)

theorem norm_sq_R4_eq (x : R4) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp only [Real.norm_eq_abs, sq_abs]

private def equivFin4Int : (Fin 4 → ℤ) ≃ (ℤ × ℤ) × (ℤ × ℤ) where
  toFun m := ((m 0, m 1), (m 2, m 3))
  invFun q := ![q.1.1, q.1.2, q.2.1, q.2.2]
  left_inv m := by ext i; fin_cases i <;> rfl
  right_inv q := by rcases q with ⟨⟨a, b⟩, ⟨c, d⟩⟩; rfl

def phase4 (L : ℝ) (z : R4) (n : Fin 4 → ℤ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
    (((n 0 : ℂ) * ((z 0 / L : ℝ) : ℂ)) + ((n 1 : ℂ) * ((z 1 / L : ℝ) : ℂ)) +
     ((n 2 : ℂ) * ((z 2 / L : ℝ) : ℂ)) + ((n 3 : ℂ) * ((z 3 / L : ℝ) : ℂ))))

private lemma phase4_split (L : ℝ) (z : R4) (n : Fin 4 → ℤ) :
    phase4 L z n =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n 0 : ℂ) * ((z 0 / L : ℝ) : ℂ)) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n 1 : ℂ) * ((z 1 / L : ℝ) : ℂ)) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n 2 : ℂ) * ((z 2 / L : ℝ) : ℂ)) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n 3 : ℂ) * ((z 3 / L : ℝ) : ℂ)) := by
  unfold phase4
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; ring

private lemma poisson_4d_sep (a₀ a₁ a₂ a₃ : ℕ) {L : ℝ} (hL : 0 < L) (z : R4) :
    Summable (fun m : Fin 4 → ℤ =>
      ((psi1D a₀ (z 0 + L * (m 0 : ℝ)) * psi1D a₁ (z 1 + L * (m 1 : ℝ)) *
        psi1D a₂ (z 2 + L * (m 2 : ℝ)) * psi1D a₃ (z 3 + L * (m 3 : ℝ)) : ℝ) : ℂ)) ∧
    Summable (fun n : Fin 4 → ℤ =>
      ((psi1D a₀ ((n 0 : ℝ) / L) * psi1D a₁ ((n 1 : ℝ) / L) *
        psi1D a₂ ((n 2 : ℝ) / L) * psi1D a₃ ((n 3 : ℝ) / L) : ℝ) : ℂ) * phase4 L z n) ∧
    (∑' m : Fin 4 → ℤ,
      ((psi1D a₀ (z 0 + L * (m 0 : ℝ)) * psi1D a₁ (z 1 + L * (m 1 : ℝ)) *
        psi1D a₂ (z 2 + L * (m 2 : ℝ)) * psi1D a₃ (z 3 + L * (m 3 : ℝ)) : ℝ) : ℂ)) =
      ((1 / L ^ 4 : ℝ) : ℂ) * ((-1 : ℝ) ^ (a₀ + a₁ + a₂ + a₃) : ℂ) *
        ∑' n : Fin 4 → ℤ,
          ((psi1D a₀ ((n 0 : ℝ) / L) * psi1D a₁ ((n 1 : ℝ) / L) *
            psi1D a₂ ((n 2 : ℝ) / L) * psi1D a₃ ((n 3 : ℝ) / L) : ℝ) : ℂ) * phase4 L z n := by
  let f0 : ℤ → ℂ := fun m => ((psi1D a₀ (z 0 + L * (m : ℝ)) : ℝ) : ℂ)
  let f1 : ℤ → ℂ := fun m => ((psi1D a₁ (z 1 + L * (m : ℝ)) : ℝ) : ℂ)
  let f2 : ℤ → ℂ := fun m => ((psi1D a₂ (z 2 + L * (m : ℝ)) : ℝ) : ℂ)
  let f3 : ℤ → ℂ := fun m => ((psi1D a₃ (z 3 + L * (m : ℝ)) : ℝ) : ℂ)
  have hf0 : Summable (fun m => ‖f0 m‖) := (summable_psi1D_shift a₀ hL (z 0)).norm
  have hf1 : Summable (fun m => ‖f1 m‖) := (summable_psi1D_shift a₁ hL (z 1)).norm
  have hf2 : Summable (fun m => ‖f2 m‖) := (summable_psi1D_shift a₂ hL (z 2)).norm
  have hf3 : Summable (fun m => ‖f3 m‖) := (summable_psi1D_shift a₃ hL (z 3)).norm
  let g0 : ℤ → ℂ := fun n => ((psi1D a₀ ((n : ℝ) / L) : ℝ) : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * ((z 0 / L : ℝ) : ℂ))
  let g1 : ℤ → ℂ := fun n => ((psi1D a₁ ((n : ℝ) / L) : ℝ) : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * ((z 1 / L : ℝ) : ℂ))
  let g2 : ℤ → ℂ := fun n => ((psi1D a₂ ((n : ℝ) / L) : ℝ) : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * ((z 2 / L : ℝ) : ℂ))
  let g3 : ℤ → ℂ := fun n => ((psi1D a₃ ((n : ℝ) / L) : ℝ) : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * ((z 3 / L : ℝ) : ℂ))
  have hg0 : Summable (fun n => ‖g0 n‖) := (summable_psi1D_dual a₀ hL (z 0)).norm
  have hg1 : Summable (fun n => ‖g1 n‖) := (summable_psi1D_dual a₁ hL (z 1)).norm
  have hg2 : Summable (fun n => ‖g2 n‖) := (summable_psi1D_dual a₂ hL (z 2)).norm
  have hg3 : Summable (fun n => ‖g3 n‖) := (summable_psi1D_dual a₃ hL (z 3)).norm
  have hf01 : Summable (fun p : ℤ × ℤ => ‖f0 p.1 * f1 p.2‖) := (summable_prod_mul_of_norm hf0 hf1).norm
  have hf23 : Summable (fun p : ℤ × ℤ => ‖f2 p.1 * f3 p.2‖) := (summable_prod_mul_of_norm hf2 hf3).norm
  have hg01 : Summable (fun p : ℤ × ℤ => ‖g0 p.1 * g1 p.2‖) := (summable_prod_mul_of_norm hg0 hg1).norm
  have hg23 : Summable (fun p : ℤ × ℤ => ‖g2 p.1 * g3 p.2‖) := (summable_prod_mul_of_norm hg2 hg3).norm
  have hsumF_prod : Summable (fun q : (ℤ × ℤ) × (ℤ × ℤ) => (f0 q.1.1 * f1 q.1.2) * (f2 q.2.1 * f3 q.2.2)) :=
    summable_prod_mul_of_norm hf01 hf23
  have hsumG_prod : Summable (fun q : (ℤ × ℤ) × (ℤ × ℤ) => (g0 q.1.1 * g1 q.1.2) * (g2 q.2.1 * g3 q.2.2)) :=
    summable_prod_mul_of_norm hg01 hg23
  have hF_eq : (fun m : Fin 4 → ℤ =>
      ((psi1D a₀ (z 0 + L * (m 0 : ℝ)) * psi1D a₁ (z 1 + L * (m 1 : ℝ)) *
        psi1D a₂ (z 2 + L * (m 2 : ℝ)) * psi1D a₃ (z 3 + L * (m 3 : ℝ)) : ℝ) : ℂ)) =
      (fun q : (ℤ × ℤ) × (ℤ × ℤ) => (f0 q.1.1 * f1 q.1.2) * (f2 q.2.1 * f3 q.2.2)) ∘ equivFin4Int := by
    funext m
    change ((psi1D a₀ (z 0 + L * (m 0 : ℝ)) * psi1D a₁ (z 1 + L * (m 1 : ℝ)) *
      psi1D a₂ (z 2 + L * (m 2 : ℝ)) * psi1D a₃ (z 3 + L * (m 3 : ℝ)) : ℝ) : ℂ) =
      (f0 (m 0) * f1 (m 1)) * (f2 (m 2) * f3 (m 3))
    dsimp only [f0, f1, f2, f3]; push_cast; ring
  have hG_eq : (fun n : Fin 4 → ℤ =>
      ((psi1D a₀ ((n 0 : ℝ) / L) * psi1D a₁ ((n 1 : ℝ) / L) *
        psi1D a₂ ((n 2 : ℝ) / L) * psi1D a₃ ((n 3 : ℝ) / L) : ℝ) : ℂ) * phase4 L z n) =
      (fun q : (ℤ × ℤ) × (ℤ × ℤ) => (g0 q.1.1 * g1 q.1.2) * (g2 q.2.1 * g3 q.2.2)) ∘ equivFin4Int := by
    funext n
    change ((psi1D a₀ ((n 0 : ℝ) / L) * psi1D a₁ ((n 1 : ℝ) / L) *
      psi1D a₂ ((n 2 : ℝ) / L) * psi1D a₃ ((n 3 : ℝ) / L) : ℝ) : ℂ) * phase4 L z n =
      (g0 (n 0) * g1 (n 1)) * (g2 (n 2) * g3 (n 3))
    dsimp only [g0, g1, g2, g3]; rw [phase4_split]; push_cast; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hF_eq]; exact hsumF_prod.comp_injective equivFin4Int.injective
  · rw [hG_eq]; exact hsumG_prod.comp_injective equivFin4Int.injective
  · rw [hF_eq, hG_eq]
    have hts1 : tsum ((fun q : (ℤ × ℤ) × (ℤ × ℤ) => (f0 q.1.1 * f1 q.1.2) * (f2 q.2.1 * f3 q.2.2)) ∘ equivFin4Int) =
        ∑' q : (ℤ × ℤ) × (ℤ × ℤ), (f0 q.1.1 * f1 q.1.2) * (f2 q.2.1 * f3 q.2.2) :=
      equivFin4Int.tsum_eq (fun q : (ℤ × ℤ) × (ℤ × ℤ) => (f0 q.1.1 * f1 q.1.2) * (f2 q.2.1 * f3 q.2.2))
    have hts2 : tsum ((fun q : (ℤ × ℤ) × (ℤ × ℤ) => (g0 q.1.1 * g1 q.1.2) * (g2 q.2.1 * g3 q.2.2)) ∘ equivFin4Int) =
        ∑' q : (ℤ × ℤ) × (ℤ × ℤ), (g0 q.1.1 * g1 q.1.2) * (g2 q.2.1 * g3 q.2.2) :=
      equivFin4Int.tsum_eq (fun q : (ℤ × ℤ) × (ℤ × ℤ) => (g0 q.1.1 * g1 q.1.2) * (g2 q.2.1 * g3 q.2.2))
    rw [hts1, hts2,
      tsum_prod_mul_of_norm hf01 hf23, tsum_prod_mul_of_norm hf0 hf1, tsum_prod_mul_of_norm hf2 hf3,
      tsum_prod_mul_of_norm hg01 hg23, tsum_prod_mul_of_norm hg0 hg1, tsum_prod_mul_of_norm hg2 hg3]
    dsimp only [f0, f1, f2, f3, g0, g1, g2, g3]
    rw [poisson_psi1D_scaled a₀ hL (z 0), poisson_psi1D_scaled a₁ hL (z 1),
        poisson_psi1D_scaled a₂ hL (z 2), poisson_psi1D_scaled a₃ hL (z 3)]
    have hpowL : ((1 / L ^ 4 : ℝ) : ℂ) =
        ((1 / L : ℝ) : ℂ) * ((1 / L : ℝ) : ℂ) * ((1 / L : ℝ) : ℂ) * ((1 / L : ℝ) : ℂ) := by
      push_cast; ring
    have hpowM : ((-1 : ℝ) ^ (a₀ + a₁ + a₂ + a₃) : ℂ) =
        ((-1 : ℝ) ^ a₀ : ℂ) * ((-1 : ℝ) ^ a₁ : ℂ) * ((-1 : ℝ) ^ a₂ : ℂ) * ((-1 : ℝ) ^ a₃ : ℂ) := by
      rw [pow_add, pow_add, pow_add]
    rw [hpowL, hpowM]
    ring

theorem poisson_radLag4D (cs : List ℝ) {L : ℝ} (hL : 0 < L) (z : R4) :
    Summable (fun m : Fin 4 → ℤ => (radLag4D cs (z + latVec L m) : ℂ)) ∧
    Summable (fun n : Fin 4 → ℤ => (radLag4DHat cs (dualVec L n) : ℂ) * phase4 L z n) ∧
    (∑' m : Fin 4 → ℤ, (radLag4D cs (z + latVec L m) : ℂ)) =
      ((1 / L ^ 4 : ℝ) : ℂ) *
        ∑' n : Fin 4 → ℤ, (radLag4DHat cs (dualVec L n) : ℂ) * phase4 L z n := by
  have hdecomp_primal : ∀ m : Fin 4 → ℤ,
      (radLag4D cs (z + latVec L m) : ℂ) =
        ∑ k ∈ Finset.range cs.length,
          (cs.getD k 0 : ℂ) *
            ∑ p ∈ Finset.range (k + 1),
              ∑ a ∈ Finset.range (p + 1),
                ∑ c ∈ Finset.range (k - p + 1),
                  ((psi1D a (z 0 + L * (m 0 : ℝ)) * psi1D (p - a) (z 1 + L * (m 1 : ℝ)) *
                    psi1D c (z 2 + L * (m 2 : ℝ)) * psi1D (k - p - c) (z 3 + L * (m 3 : ℝ)) : ℝ) : ℂ) := by
    intro m
    unfold radLag4D
    have hnorm : ‖z + latVec L m‖ ^ 2 =
        (z 0 + L * (m 0 : ℝ)) ^ 2 + (z 1 + L * (m 1 : ℝ)) ^ 2 +
        (z 2 + L * (m 2 : ℝ)) ^ 2 + (z 3 + L * (m 3 : ℝ)) ^ 2 := by
      rw [norm_sq_R4_eq]; rfl
    have hexp : Real.exp (-Real.pi * ‖z + latVec L m‖ ^ 2) =
        Real.exp (-Real.pi * (z 0 + L * (m 0 : ℝ)) ^ 2) *
        Real.exp (-Real.pi * (z 1 + L * (m 1 : ℝ)) ^ 2) *
        Real.exp (-Real.pi * (z 2 + L * (m 2 : ℝ)) ^ 2) *
        Real.exp (-Real.pi * (z 3 + L * (m 3 : ℝ)) ^ 2) := by
      rw [hnorm, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [Finset.sum_mul, Complex.ofReal_sum]
    apply Finset.sum_congr rfl; intro k _
    have hlag : laguerre 1 k (2 * Real.pi * ‖z + latVec L m‖ ^ 2) =
        ∑ p ∈ Finset.range (k + 1), ∑ a ∈ Finset.range (p + 1), ∑ c ∈ Finset.range (k - p + 1),
          laguerre (-(1 / 2 : ℝ)) a (2 * Real.pi * (z 0 + L * (m 0 : ℝ)) ^ 2) *
          laguerre (-(1 / 2 : ℝ)) (p - a) (2 * Real.pi * (z 1 + L * (m 1 : ℝ)) ^ 2) *
          laguerre (-(1 / 2 : ℝ)) c (2 * Real.pi * (z 2 + L * (m 2 : ℝ)) ^ 2) *
          laguerre (-(1 / 2 : ℝ)) (k - p - c) (2 * Real.pi * (z 3 + L * (m 3 : ℝ)) ^ 2) := by
      rw [hnorm, show 2 * Real.pi * ((z 0 + L * (m 0 : ℝ)) ^ 2 + (z 1 + L * (m 1 : ℝ)) ^ 2 +
          (z 2 + L * (m 2 : ℝ)) ^ 2 + (z 3 + L * (m 3 : ℝ)) ^ 2) =
          2 * Real.pi * (z 0 + L * (m 0 : ℝ)) ^ 2 + 2 * Real.pi * (z 1 + L * (m 1 : ℝ)) ^ 2 +
          2 * Real.pi * (z 2 + L * (m 2 : ℝ)) ^ 2 + 2 * Real.pi * (z 3 + L * (m 3 : ℝ)) ^ 2 by ring]
      exact laguerre_one_four_vars k _ _ _ _
    rw [hlag, hexp, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum,
      Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro p _
    rw [Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    rw [Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro c _
    unfold psi1D; push_cast; ring
  have hdecomp_dual : ∀ n : Fin 4 → ℤ,
      (radLag4DHat cs (dualVec L n) : ℂ) * phase4 L z n =
        ∑ k ∈ Finset.range cs.length,
          (cs.getD k 0 : ℂ) *
            ∑ p ∈ Finset.range (k + 1),
              ∑ a ∈ Finset.range (p + 1),
                ∑ c ∈ Finset.range (k - p + 1),
                  ((-1 : ℝ) ^ (a + (p - a) + c + (k - p - c)) : ℂ) *
                    (((psi1D a ((n 0 : ℝ) / L) * psi1D (p - a) ((n 1 : ℝ) / L) *
                      psi1D c ((n 2 : ℝ) / L) * psi1D (k - p - c) ((n 3 : ℝ) / L) : ℝ) : ℂ) *
                      phase4 L z n) := by
    intro n
    unfold radLag4DHat
    have hnorm : ‖dualVec L n‖ ^ 2 =
        ((n 0 : ℝ) / L) ^ 2 + ((n 1 : ℝ) / L) ^ 2 + ((n 2 : ℝ) / L) ^ 2 + ((n 3 : ℝ) / L) ^ 2 := by
      rw [norm_sq_R4_eq]; rfl
    have hexp : Real.exp (-Real.pi * ‖dualVec L n‖ ^ 2) =
        Real.exp (-Real.pi * ((n 0 : ℝ) / L) ^ 2) * Real.exp (-Real.pi * ((n 1 : ℝ) / L) ^ 2) *
        Real.exp (-Real.pi * ((n 2 : ℝ) / L) ^ 2) * Real.exp (-Real.pi * ((n 3 : ℝ) / L) ^ 2) := by
      rw [hnorm, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [Finset.sum_mul, Complex.ofReal_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro k _
    have hlag : laguerre 1 k (2 * Real.pi * ‖dualVec L n‖ ^ 2) =
        ∑ p ∈ Finset.range (k + 1), ∑ a ∈ Finset.range (p + 1), ∑ c ∈ Finset.range (k - p + 1),
          laguerre (-(1 / 2 : ℝ)) a (2 * Real.pi * ((n 0 : ℝ) / L) ^ 2) *
          laguerre (-(1 / 2 : ℝ)) (p - a) (2 * Real.pi * ((n 1 : ℝ) / L) ^ 2) *
          laguerre (-(1 / 2 : ℝ)) c (2 * Real.pi * ((n 2 : ℝ) / L) ^ 2) *
          laguerre (-(1 / 2 : ℝ)) (k - p - c) (2 * Real.pi * ((n 3 : ℝ) / L) ^ 2) := by
      rw [hnorm, show 2 * Real.pi * (((n 0 : ℝ) / L) ^ 2 + ((n 1 : ℝ) / L) ^ 2 +
          ((n 2 : ℝ) / L) ^ 2 + ((n 3 : ℝ) / L) ^ 2) =
          2 * Real.pi * ((n 0 : ℝ) / L) ^ 2 + 2 * Real.pi * ((n 1 : ℝ) / L) ^ 2 +
          2 * Real.pi * ((n 2 : ℝ) / L) ^ 2 + 2 * Real.pi * ((n 3 : ℝ) / L) ^ 2 by ring]
      exact laguerre_one_four_vars k _ _ _ _
    rw [hlag, hexp, Finset.mul_sum, Finset.sum_mul, Complex.ofReal_sum, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro p hp
    have hpk : p ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hp)
    rw [Finset.mul_sum, Finset.sum_mul, Complex.ofReal_sum, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a ha
    have hap : a ≤ p := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
    rw [Finset.mul_sum, Finset.sum_mul, Complex.ofReal_sum, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro c hc
    have hckp : c ≤ k - p := Nat.le_of_lt_succ (Finset.mem_range.mp hc)
    have hsum_idx : a + (p - a) + c + (k - p - c) = k := by omega
    rw [hsum_idx]
    unfold psi1D; push_cast; ring
  have hsumP : Summable (fun m : Fin 4 → ℤ => (radLag4D cs (z + latVec L m) : ℂ)) := by
    simp_rw [hdecomp_primal]
    refine summable_sum (fun k _ => (summable_sum (fun p _ => summable_sum (fun a _ =>
      summable_sum (fun c _ => (poisson_4d_sep a (p - a) c (k - p - c) hL z).1)))).mul_left _)
  have hsumD : Summable (fun n : Fin 4 → ℤ => (radLag4DHat cs (dualVec L n) : ℂ) * phase4 L z n) := by
    simp_rw [hdecomp_dual]
    refine summable_sum (fun k _ => (summable_sum (fun p _ => summable_sum (fun a _ =>
      summable_sum (fun c _ => ((poisson_4d_sep a (p - a) c (k - p - c) hL z).2.1).mul_left _)))).mul_left _)
  refine ⟨hsumP, hsumD, ?_⟩
  simp_rw [hdecomp_primal, hdecomp_dual]
  rw [Summable.tsum_finsetSum (fun k _ => (summable_sum (fun p _ => summable_sum (fun a _ =>
      summable_sum (fun c _ => (poisson_4d_sep a (p - a) c (k - p - c) hL z).1)))).mul_left _)]
  rw [Summable.tsum_finsetSum (fun k _ => (summable_sum (fun p _ => summable_sum (fun a _ =>
      summable_sum (fun c _ => ((poisson_4d_sep a (p - a) c (k - p - c) hL z).2.1).mul_left _)))).mul_left _)]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k _
  rw [tsum_mul_left, tsum_mul_left]
  rw [Summable.tsum_finsetSum (fun p _ => summable_sum (fun a _ =>
      summable_sum (fun c _ => (poisson_4d_sep a (p - a) c (k - p - c) hL z).1)))]
  rw [Summable.tsum_finsetSum (fun p _ => summable_sum (fun a _ =>
      summable_sum (fun c _ => ((poisson_4d_sep a (p - a) c (k - p - c) hL z).2.1).mul_left _)))]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro p _
  rw [Summable.tsum_finsetSum (fun a _ => summable_sum (fun c _ =>
      (poisson_4d_sep a (p - a) c (k - p - c) hL z).1))]
  rw [Summable.tsum_finsetSum (fun a _ => summable_sum (fun c _ =>
      ((poisson_4d_sep a (p - a) c (k - p - c) hL z).2.1).mul_left _))]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _
  rw [Summable.tsum_finsetSum (fun c _ => (poisson_4d_sep a (p - a) c (k - p - c) hL z).1)]
  rw [Summable.tsum_finsetSum (fun c _ => ((poisson_4d_sep a (p - a) c (k - p - c) hL z).2.1).mul_left _)]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro c _
  rw [(poisson_4d_sep a (p - a) c (k - p - c) hL z).2.2, tsum_mul_left]
  ring

def latBox (L R : ℝ) (T : Finset R4) : Finset (Fin 4 → ℤ) :=
  let B : ℝ := ∑ t ∈ T, ‖t‖
  let M : ℤ := max 0 ⌈(R + 2 * B) / L⌉ + 1
  Fintype.piFinset (fun _ : Fin 4 => Finset.Icc (-M) M)

def periodicNbrs (L R : ℝ) (T : Finset R4) (t₁ : R4) : Finset R4 :=
  ((T ×ˢ latBox L R T).filter (fun q => (q.1 ≠ t₁ ∨ q.2 ≠ 0) ∧ ‖t₁ - q.1 + latVec L q.2‖ ≤ R)).image
    (fun q => t₁ - q.1 + latVec L q.2)

private lemma mem_latBox_of_norm_le {L R : ℝ} (hL : 0 < L) {T : Finset R4}
    {t₁ t₂ : R4} (ht₁ : t₁ ∈ T) (ht₂ : t₂ ∈ T) {m : Fin 4 → ℤ}
    (hnorm : ‖t₁ - t₂ + latVec L m‖ ≤ R) :
    m ∈ latBox L R T := by
  unfold latBox
  rw [Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc]
  set B : ℝ := ∑ t ∈ T, ‖t‖
  have h1 : ‖t₁‖ ≤ B := Finset.single_le_sum (fun t _ => norm_nonneg t) ht₁
  have h2 : ‖t₂‖ ≤ B := Finset.single_le_sum (fun t _ => norm_nonneg t) ht₂
  have hcoord : |t₁ i - t₂ i + L * (m i : ℝ)| ≤ R := by
    have := PiLp.norm_apply_le (t₁ - t₂ + latVec L m) i
    simpa [Real.norm_eq_abs, latVec] using le_trans this hnorm
  have ht1i : |t₁ i| ≤ ‖t₁‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le t₁ i
  have ht2i : |t₂ i| ≤ ‖t₂‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le t₂ i
  have hLm : L * |(m i : ℝ)| ≤ R + 2 * B := by
    have htri : |L * (m i : ℝ)| ≤ |t₁ i - t₂ i + L * (m i : ℝ)| + |t₁ i| + |t₂ i| := by
      have hsub : L * (m i : ℝ) = (t₁ i - t₂ i + L * (m i : ℝ)) - t₁ i + t₂ i := by ring
      have h1a := abs_add_le ((t₁ i - t₂ i + L * (m i : ℝ)) - t₁ i) (t₂ i)
      have h1b := abs_sub (t₁ i - t₂ i + L * (m i : ℝ)) (t₁ i)
      conv_lhs => rw [hsub]
      linarith
    rw [abs_mul, abs_of_pos hL] at htri
    linarith
  have hm_le : |(m i : ℝ)| ≤ (R + 2 * B) / L := (le_div_iff₀ hL).mpr (by linarith)
  have hceil : (R + 2 * B) / L ≤ (⌈(R + 2 * B) / L⌉ : ℝ) := Int.le_ceil _
  have hmax : (⌈(R + 2 * B) / L⌉ : ℝ) ≤ max (0 : ℝ) (⌈(R + 2 * B) / L⌉ : ℝ) := le_max_right _ _
  have habs : |(m i : ℝ)| ≤ ((max 0 ⌈(R + 2 * B) / L⌉ + 1 : ℤ) : ℝ) := by push_cast; linarith
  rw [abs_le] at habs
  exact ⟨by exact_mod_cast habs.1, by exact_mod_cast habs.2⟩

private lemma latVec_sub (L : ℝ) (m₁ m₂ : Fin 4 → ℤ) :
    latVec L m₁ - latVec L m₂ = latVec L (m₁ - m₂) := by
  ext i
  simp [latVec, mul_sub]

private lemma latVec_neg (L : ℝ) (m : Fin 4 → ℤ) :
    -latVec L m = latVec L (-m) := by
  ext i
  simp [latVec]

private lemma latVec_zero (L : ℝ) : latVec L 0 = 0 := by
  ext i
  simp [latVec]

theorem periodicNbrs_norm_bounds {L r₀ R : ℝ} {T : Finset R4}
    (hpack : IsCubicPeriodicPacking L r₀ T) {t₁ : R4} (ht₁ : t₁ ∈ T)
    {u : R4} (hu : u ∈ periodicNbrs L R T t₁) :
    r₀ ≤ ‖u‖ ∧ ‖u‖ ≤ R := by
  unfold periodicNbrs at hu
  rcases Finset.mem_image.mp hu with ⟨⟨t₂, m⟩, hmem, rfl⟩
  simp only [Finset.mem_filter, Finset.mem_product] at hmem
  refine ⟨?_, hmem.2.2⟩
  have hne : t₁ ≠ t₂ ∨ (-m) ≠ 0 := by
    rcases hmem.2.1 with h | h
    · exact Or.inl (Ne.symm h)
    · exact Or.inr (neg_ne_zero.mpr h)
  have hdist := hpack.2.2 t₁ ht₁ t₂ hmem.1.1 (-m) hne
  have heq : dist t₁ (t₂ + latVec L (-m)) = ‖t₁ - t₂ + latVec L m‖ := by
    rw [dist_eq_norm, ← latVec_neg]
    congr 1; abel
  simpa [latVec] using heq ▸ hdist

theorem periodicNbrs_sep {L r₀ R : ℝ} {T : Finset R4}
    (hpack : IsCubicPeriodicPacking L r₀ T) {t₁ : R4}
    {u v : R4} (hu : u ∈ periodicNbrs L R T t₁) (hv : v ∈ periodicNbrs L R T t₁) (huv : u ≠ v) :
    r₀ ≤ ‖u - v‖ := by
  unfold periodicNbrs at hu hv
  rcases Finset.mem_image.mp hu with ⟨⟨t₂, m⟩, hm1, rfl⟩
  rcases Finset.mem_image.mp hv with ⟨⟨t₃, m'⟩, hm2, rfl⟩
  simp only [Finset.mem_filter, Finset.mem_product] at hm1 hm2
  have hne : t₃ ≠ t₂ ∨ (m' - m) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have ht : t₃ = t₂ := hcon.1
    have hm : m' = m := sub_eq_zero.mp hcon.2
    subst ht; subst hm
    exact huv rfl
  have hdist := hpack.2.2 t₃ hm2.1.1 t₂ hm1.1.1 (m' - m) hne
  have heq : dist t₃ (t₂ + latVec L (m' - m)) = ‖(t₁ - t₂ + latVec L m) - (t₁ - t₃ + latVec L m')‖ := by
    rw [dist_eq_norm, ← latVec_sub]
    congr 1; abel
  simpa [latVec] using heq ▸ hdist

theorem cubic_periodic_poisson_ineq (cs : List ℝ) {L r₀ R F3_00 : ℝ} {T : Finset R4}
    (hpack : IsCubicPeriodicPacking L r₀ T)
    (hC0 : ∀ ξ : R4, 0 ≤ radLag4DHat cs ξ)
    (hC1 : ∀ x : R4, R < ‖x‖ → radLag4D cs x ≤ 0)
    (hPer : ∀ t₁ ∈ T, ∑ u ∈ periodicNbrs L R T t₁, radLag4D cs u ≤ F3_00) :
    (T.card : ℝ) ^ 2 / L ^ 4 * radLag4DHat cs 0 ≤ (T.card : ℝ) * (radLag4D cs 0 + F3_00) := by
  have hL : 0 < L := hpack.1
  have hr₀ : 0 < r₀ := hpack.2.1
  have hpois_pair : ∀ t₁ t₂ : R4,
      (∑' m : Fin 4 → ℤ, (radLag4D cs (t₁ - t₂ + latVec L m) : ℂ)) =
        ((1 / L ^ 4 : ℝ) : ℂ) *
          ∑' n : Fin 4 → ℤ, (radLag4DHat cs (dualVec L n) : ℂ) * phase4 L (t₁ - t₂) n :=
    fun t₁ t₂ => (poisson_radLag4D cs hL (t₁ - t₂)).2.2
  have hphase_sub : ∀ (t₁ t₂ : R4) (n : Fin 4 → ℤ),
      phase4 L (t₁ - t₂) n = phase4 L t₁ n * star (phase4 L t₂ n) := by
    intro t₁ t₂ n
    unfold phase4
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, map_add, map_ofNat, map_intCast, map_div₀, Complex.conj_ofReal,
      Complex.conj_I, PiLp.sub_apply, sub_div, Complex.ofReal_sub, Complex.ofReal_div]
    ring
  have hdual_lb :
      (T.card : ℝ) ^ 2 / L ^ 4 * radLag4DHat cs 0 ≤
        ∑ t₁ ∈ T, ∑ t₂ ∈ T, ∑' m : Fin 4 → ℤ, radLag4D cs (t₁ - t₂ + latVec L m) := by
    have hsumD_all : Summable (fun n : Fin 4 → ℤ =>
        ∑ t₁ ∈ T, ∑ t₂ ∈ T, (radLag4DHat cs (dualVec L n) : ℂ) * phase4 L (t₁ - t₂) n) :=
      summable_sum (fun t₁ _ => summable_sum (fun t₂ _ => (poisson_radLag4D cs hL (t₁ - t₂)).2.1))
    have hfactor_phase : ∀ n : Fin 4 → ℤ,
        (∑ t₁ ∈ T, ∑ t₂ ∈ T, (radLag4DHat cs (dualVec L n) : ℂ) * phase4 L (t₁ - t₂) n) =
        (radLag4DHat cs (dualVec L n) : ℂ) *
          ((∑ t₁ ∈ T, phase4 L t₁ n) * star (∑ t₂ ∈ T, phase4 L t₂ n)) := by
      intro n
      rw [star_sum, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro t₁ _
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro t₂ _
      rw [hphase_sub]
    have hCeq :
        (∑ t₁ ∈ T, ∑ t₂ ∈ T, ∑' m : Fin 4 → ℤ, (radLag4D cs (t₁ - t₂ + latVec L m) : ℂ)) =
        ((1 / L ^ 4 : ℝ) : ℂ) *
          ∑' n : Fin 4 → ℤ,
            (radLag4DHat cs (dualVec L n) : ℂ) *
              ((∑ t₁ ∈ T, phase4 L t₁ n) * star (∑ t₂ ∈ T, phase4 L t₂ n)) := by
      simp_rw [hpois_pair]
      have hpull : (∑ t₁ ∈ T, ∑ t₂ ∈ T, ((1 / L ^ 4 : ℝ) : ℂ) *
          ∑' n : Fin 4 → ℤ, (radLag4DHat cs (dualVec L n) : ℂ) * phase4 L (t₁ - t₂) n) =
          ((1 / L ^ 4 : ℝ) : ℂ) * ∑ t₁ ∈ T, ∑ t₂ ∈ T,
          ∑' n : Fin 4 → ℤ, (radLag4DHat cs (dualVec L n) : ℂ) * phase4 L (t₁ - t₂) n := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro t₁ _
        rw [Finset.mul_sum]
      rw [hpull]
      congr 1
      have hinner_swap : ∀ t₁ ∈ T,
          (∑ t₂ ∈ T, ∑' n : Fin 4 → ℤ, (radLag4DHat cs (dualVec L n) : ℂ) * phase4 L (t₁ - t₂) n) =
          ∑' n : Fin 4 → ℤ, ∑ t₂ ∈ T, (radLag4DHat cs (dualVec L n) : ℂ) * phase4 L (t₁ - t₂) n :=
        fun t₁ _ => (Summable.tsum_finsetSum (fun t₂ _ => (poisson_radLag4D cs hL (t₁ - t₂)).2.1)).symm
      rw [Finset.sum_congr rfl (fun t₁ ht₁ => hinner_swap t₁ ht₁)]
      rw [← Summable.tsum_finsetSum (fun t₁ _ => summable_sum (fun t₂ _ => (poisson_radLag4D cs hL (t₁ - t₂)).2.1))]
      congr 1; funext n
      exact hfactor_phase n
    have hre_eq :
        (∑ t₁ ∈ T, ∑ t₂ ∈ T, ∑' m : Fin 4 → ℤ, radLag4D cs (t₁ - t₂ + latVec L m)) =
        (1 / L ^ 4) *
          ∑' n : Fin 4 → ℤ,
            radLag4DHat cs (dualVec L n) * ‖∑ t ∈ T, phase4 L t n‖ ^ 2 := by
      have hre := congrArg Complex.re hCeq
      have hLHS_re : (∑ t₁ ∈ T, ∑ t₂ ∈ T, ∑' m : Fin 4 → ℤ, (radLag4D cs (t₁ - t₂ + latVec L m) : ℂ)).re =
          ∑ t₁ ∈ T, ∑ t₂ ∈ T, ∑' m : Fin 4 → ℤ, radLag4D cs (t₁ - t₂ + latVec L m) := by
        simp only [Complex.re_sum]
        apply Finset.sum_congr rfl; intro t₁ _
        apply Finset.sum_congr rfl; intro t₂ _
        rw [Complex.re_tsum (poisson_radLag4D cs hL (t₁ - t₂)).1]
        rfl
      have hsum_term_eq : ∀ n : Fin 4 → ℤ,
          ((radLag4DHat cs (dualVec L n) : ℂ) *
            ((∑ t₁ ∈ T, phase4 L t₁ n) * star (∑ t₂ ∈ T, phase4 L t₂ n))) =
          ((radLag4DHat cs (dualVec L n) * ‖∑ t ∈ T, phase4 L t n‖ ^ 2 : ℝ) : ℂ) := by
        intro n
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast; ring
      have hsumR_norm : Summable (fun n : Fin 4 → ℤ =>
          ((radLag4DHat cs (dualVec L n) * ‖∑ t ∈ T, phase4 L t n‖ ^ 2 : ℝ) : ℂ)) := by
        have hrew : (fun n : Fin 4 → ℤ =>
            ((radLag4DHat cs (dualVec L n) * ‖∑ t ∈ T, phase4 L t n‖ ^ 2 : ℝ) : ℂ)) =
            (fun n : Fin 4 → ℤ => ∑ t₁ ∈ T, ∑ t₂ ∈ T, (radLag4DHat cs (dualVec L n) : ℂ) * phase4 L (t₁ - t₂) n) := by
          funext n
          rw [← hsum_term_eq n, ← hfactor_phase n]
        rw [hrew]; exact hsumD_all
      have hRHS_re :
          (((1 / L ^ 4 : ℝ) : ℂ) *
            ∑' n : Fin 4 → ℤ,
              (radLag4DHat cs (dualVec L n) : ℂ) *
                ((∑ t₁ ∈ T, phase4 L t₁ n) * star (∑ t₂ ∈ T, phase4 L t₂ n))).re =
          (1 / L ^ 4) * ∑' n : Fin 4 → ℤ, radLag4DHat cs (dualVec L n) * ‖∑ t ∈ T, phase4 L t n‖ ^ 2 := by
        simp_rw [hsum_term_eq]
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.re_tsum hsumR_norm]
        rfl
      rw [hLHS_re, hRHS_re] at hre
      exact hre
    rw [hre_eq]
    have hsum_real : Summable (fun n : Fin 4 → ℤ => radLag4DHat cs (dualVec L n) * ‖∑ t ∈ T, phase4 L t n‖ ^ 2) := by
      have hrew : (fun n : Fin 4 → ℤ => radLag4DHat cs (dualVec L n) * ‖∑ t ∈ T, phase4 L t n‖ ^ 2) =
          fun n => ((∑ t₁ ∈ T, ∑ t₂ ∈ T, (radLag4DHat cs (dualVec L n) : ℂ) * phase4 L (t₁ - t₂) n).re) := by
        funext n
        have : (∑ t₁ ∈ T, ∑ t₂ ∈ T, (radLag4DHat cs (dualVec L n) : ℂ) * phase4 L (t₁ - t₂) n) =
            ((radLag4DHat cs (dualVec L n) * ‖∑ t ∈ T, phase4 L t n‖ ^ 2 : ℝ) : ℂ) := by
          rw [hfactor_phase n, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          push_cast; ring
        rw [this, Complex.ofReal_re]
      rw [hrew]
      exact Complex.reCLM.summable hsumD_all
    have hterm0 : radLag4DHat cs (dualVec L 0) * ‖∑ t ∈ T, phase4 L t 0‖ ^ 2 ≤
        ∑' n : Fin 4 → ℤ, radLag4DHat cs (dualVec L n) * ‖∑ t ∈ T, phase4 L t n‖ ^ 2 :=
      hsum_real.le_tsum 0 (fun n _ => mul_nonneg (hC0 (dualVec L n)) (sq_nonneg _))
    have hdual0 : dualVec L 0 = 0 := by ext i; simp [dualVec]
    have hph0 : ∀ t : R4, phase4 L t 0 = 1 := fun t => by simp [phase4]
    have hnorm0 : ‖∑ t ∈ T, phase4 L t 0‖ ^ 2 = (T.card : ℝ) ^ 2 := by
      have hs : (∑ t ∈ T, phase4 L t 0) = (T.card : ℂ) := by
        simp [hph0]
      rw [hs, Complex.norm_natCast]
    rw [hdual0, hnorm0] at hterm0
    have hL4 : 0 < 1 / L ^ 4 := by positivity
    calc
      (T.card : ℝ) ^ 2 / L ^ 4 * radLag4DHat cs 0
        = (1 / L ^ 4) * (radLag4DHat cs 0 * (T.card : ℝ) ^ 2) := by ring
      _ ≤ (1 / L ^ 4) * ∑' n : Fin 4 → ℤ, radLag4DHat cs (dualVec L n) * ‖∑ t ∈ T, phase4 L t n‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hterm0 (le_of_lt hL4)
  have hprimal_ub :
      (∑ t₁ ∈ T, ∑ t₂ ∈ T, ∑' m : Fin 4 → ℤ, radLag4D cs (t₁ - t₂ + latVec L m)) ≤
        (T.card : ℝ) * (radLag4D cs 0 + F3_00) := by
    have hcard : (T.card : ℝ) * (radLag4D cs 0 + F3_00) = ∑ _t₁ ∈ T, (radLag4D cs 0 + F3_00) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hcard]
    apply Finset.sum_le_sum; intro t₁ ht₁
    have hbox_le :
        (∑ t₂ ∈ T, ∑' m : Fin 4 → ℤ, radLag4D cs (t₁ - t₂ + latVec L m)) ≤
          ∑ t₂ ∈ T, ∑ m ∈ latBox L R T, radLag4D cs (t₁ - t₂ + latVec L m) := by
      apply Finset.sum_le_sum; intro t₂ ht₂
      have hsumR : Summable (fun m : Fin 4 → ℤ => radLag4D cs (t₁ - t₂ + latVec L m)) := by
        have h := Complex.reCLM.summable (poisson_radLag4D cs hL (t₁ - t₂)).1
        simpa using h
      rw [← hsumR.sum_add_tsum_compl (s := latBox L R T)]
      have htail : (∑' m : ↑((latBox L R T : Set (Fin 4 → ℤ))ᶜ), radLag4D cs (t₁ - t₂ + latVec L m.1)) ≤ 0 := by
        apply tsum_nonpos
        intro m
        apply hC1
        by_contra hle
        push Not at hle
        exact m.2 (mem_latBox_of_norm_le hL ht₁ ht₂ hle)
      linarith
    have hsplit_box :
        (∑ t₂ ∈ T, ∑ m ∈ latBox L R T, radLag4D cs (t₁ - t₂ + latVec L m)) ≤
          radLag4D cs 0 + ∑ u ∈ periodicNbrs L R T t₁, radLag4D cs u := by
      rw [← Finset.sum_product']
      have h0mem : (t₁, (0 : Fin 4 → ℤ)) ∈ T ×ˢ latBox L R T := by
        refine Finset.mem_product.mpr ⟨ht₁, ?_⟩
        unfold latBox
        rw [Fintype.mem_piFinset]; intro i; rw [Finset.mem_Icc]
        simp only [Pi.zero_apply]
        have hMnn : (0 : ℤ) ≤ max 0 ⌈(R + 2 * ∑ t ∈ T, ‖t‖) / L⌉ + 1 := by
          have := le_max_left (0 : ℤ) ⌈(R + 2 * ∑ t ∈ T, ‖t‖) / L⌉
          omega
        exact ⟨by omega, hMnn⟩
      rw [← Finset.add_sum_erase _ _ h0mem]
      have h0val : radLag4D cs (t₁ - t₁ + latVec L 0) = radLag4D cs 0 := by
        rw [sub_self, latVec_zero, add_zero]
      rw [h0val]
      let S_all := (T ×ˢ latBox L R T).erase (t₁, 0)
      let S_in := S_all.filter (fun q => ‖t₁ - q.1 + latVec L q.2‖ ≤ R)
      let S_out := S_all.filter (fun q => ¬(‖t₁ - q.1 + latVec L q.2‖ ≤ R))
      have hpart : (∑ q ∈ S_all, radLag4D cs (t₁ - q.1 + latVec L q.2)) =
          (∑ q ∈ S_in, radLag4D cs (t₁ - q.1 + latVec L q.2)) +
          (∑ q ∈ S_out, radLag4D cs (t₁ - q.1 + latVec L q.2)) :=
        (Finset.sum_filter_add_sum_filter_not S_all (fun q => ‖t₁ - q.1 + latVec L q.2‖ ≤ R) _).symm
      have hout_le : (∑ q ∈ S_out, radLag4D cs (t₁ - q.1 + latVec L q.2)) ≤ 0 := by
        apply Finset.sum_nonpos; intro q hq
        simp only [S_out, Finset.mem_filter, not_le] at hq
        exact hC1 _ hq.2
      have hin_eq : (∑ q ∈ S_in, radLag4D cs (t₁ - q.1 + latVec L q.2)) =
          ∑ u ∈ periodicNbrs L R T t₁, radLag4D cs u := by
        have hS_in_eq : S_in =
            (T ×ˢ latBox L R T).filter (fun q => (q.1 ≠ t₁ ∨ q.2 ≠ 0) ∧ ‖t₁ - q.1 + latVec L q.2‖ ≤ R) := by
          ext ⟨t₂, m⟩
          simp only [S_in, S_all, Finset.mem_filter, Finset.mem_erase, ne_eq, Prod.mk.injEq, not_and_or]
          tauto
        unfold periodicNbrs
        rw [← hS_in_eq, Finset.sum_image]
        intro q₁ hq₁ q₂ hq₂ heq
        rw [Finset.mem_coe] at hq₁ hq₂
        simp only [S_in, S_all, Finset.mem_filter, Finset.mem_erase, Finset.mem_product] at hq₁ hq₂
        dsimp only at heq
        by_contra hne
        have hneq : q₁.1 ≠ q₂.1 ∨ (q₁.2 - q₂.2) ≠ 0 := by
          by_contra hcon
          push Not at hcon
          exact hne (Prod.ext hcon.1 (sub_eq_zero.mp hcon.2))
        have hdist := hpack.2.2 q₁.1 hq₁.1.2.1 q₂.1 hq₂.1.2.1 (q₁.2 - q₂.2) hneq
        have hzero : dist q₁.1 (q₂.1 + latVec L (q₁.2 - q₂.2)) = 0 := by
          rw [dist_eq_norm, ← latVec_sub]
          have hsub0 : q₁.1 - (q₂.1 + (latVec L q₁.2 - latVec L q₂.2)) =
              (t₁ - q₂.1 + latVec L q₂.2) - (t₁ - q₁.1 + latVec L q₁.2) := by abel
          rw [hsub0, heq, sub_self, norm_zero]
        have hdist' : r₀ ≤ dist q₁.1 (q₂.1 + latVec L (q₁.2 - q₂.2)) := hdist
        linarith
      linarith [hpart, hout_le, hin_eq]
    linarith [hPer t₁ ht₁]
  linarith

end SpherePacking4DC36a

end
