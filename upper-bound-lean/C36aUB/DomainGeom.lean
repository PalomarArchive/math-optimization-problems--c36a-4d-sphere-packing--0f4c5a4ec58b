module

public import C36aUB.PeriodicReduction
public import C36aUB.LegendreS2PosDef
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
import C36aUB.PoissonSum4D


@[expose] public section

noncomputable section

namespace SpherePacking4DC36a

def pifreeR0 : ℝ := Real.sqrt (9 / (2 * Real.pi))

theorem pifreeR0_pos : 0 < pifreeR0 := by
  unfold pifreeR0
  have := Real.pi_pos
  positivity

theorem two_pi_mul_pifreeR0_sq : 2 * Real.pi * pifreeR0 ^ 2 = 9 := by
  unfold pifreeR0
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [Real.sq_sqrt (by positivity)]
  field_simp [ne_of_gt hpi]

theorem ballVol4_pifree : ballVol4 (pifreeR0 / 2) = 81 / 128 := by
  unfold ballVol4
  have hsq : pifreeR0 ^ 2 = 9 / (2 * Real.pi) := by
    unfold pifreeR0
    have := Real.pi_pos
    exact Real.sq_sqrt (by positivity)
  have h4 : pifreeR0 ^ 4 = (pifreeR0 ^ 2) ^ 2 := by ring
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  calc
    Real.pi ^ 2 / 2 * (pifreeR0 / 2) ^ 4
      = Real.pi ^ 2 / 32 * pifreeR0 ^ 4 := by ring
    _ = Real.pi ^ 2 / 32 * (9 / (2 * Real.pi)) ^ 2 := by rw [h4, hsq]
    _ = 81 / 128 := by field_simp [hpi]; ring

theorem dot3_sq_le (w₁ w₂ : Fin 3 → ℝ) :
    dot3 w₁ w₂ ^ 2 ≤ normSq3 w₁ * normSq3 w₂ := by
  unfold normSq3 dot3
  have hlag :
      (w₁ 0 * w₁ 0 + w₁ 1 * w₁ 1 + w₁ 2 * w₁ 2) *
        (w₂ 0 * w₂ 0 + w₂ 1 * w₂ 1 + w₂ 2 * w₂ 2) -
      (w₁ 0 * w₂ 0 + w₁ 1 * w₂ 1 + w₁ 2 * w₂ 2) ^ 2 =
      (w₁ 0 * w₂ 1 - w₁ 1 * w₂ 0) ^ 2 +
      (w₁ 0 * w₂ 2 - w₁ 2 * w₂ 0) ^ 2 +
      (w₁ 1 * w₂ 2 - w₁ 2 * w₂ 1) ^ 2 := by ring
  nlinarith [sq_nonneg (w₁ 0 * w₂ 1 - w₁ 1 * w₂ 0),
    sq_nonneg (w₁ 0 * w₂ 2 - w₁ 2 * w₂ 0),
    sq_nonneg (w₁ 1 * w₂ 2 - w₁ 2 * w₂ 1)]

theorem dot4_sq_le (u v : Fin 4 → ℝ) :
    dot4 u v ^ 2 ≤ normSq4 u * normSq4 v := by
  have h := normSq3_quatProj u v
  have hnn : 0 ≤ normSq3 (quatProj u v) := by
    unfold normSq3 dot3
    nlinarith [sq_nonneg (quatProj u v 0), sq_nonneg (quatProj u v 1), sq_nonneg (quatProj u v 2)]
  linarith

theorem unit_dot4_bounds {u v : Fin 4 → ℝ} (hu : normSq4 u = 1) (hv : normSq4 v = 1) :
    -1 ≤ dot4 u v ∧ dot4 u v ≤ 1 := by
  have hsq : dot4 u v ^ 2 ≤ 1 := by
    have := dot4_sq_le u v
    rw [hu, hv, mul_one] at this
    exact this
  constructor <;> nlinarith

theorem gramDet3_nonneg {u v w : Fin 4 → ℝ}
    (hu : normSq4 u = 1) (hv : normSq4 v = 1) (hw : normSq4 w = 1) :
    0 ≤ 1 + 2 * dot4 u v * dot4 u w * dot4 v w -
      dot4 u v ^ 2 - dot4 u w ^ 2 - dot4 v w ^ 2 := by
  have hcs := dot3_sq_le (quatProj u v) (quatProj u w)
  rw [dot3_quatProj, normSq3_quatProj, normSq3_quatProj, hu, hv, hw, one_mul, one_mul] at hcs
  linarith [show (1 - dot4 u v ^ 2) * (1 - dot4 u w ^ 2) - (dot4 v w - dot4 u v * dot4 u w) ^ 2 =
      1 + 2 * dot4 u v * dot4 u w * dot4 v w - dot4 u v ^ 2 - dot4 u w ^ 2 - dot4 v w ^ 2 by ring]

theorem shell_cos_le_tmax {ρ₁ ρ₂ c : ℝ}
    (h1lo : 1 ≤ ρ₁) (h1hi : ρ₁ ≤ 32 / 25)
    (h2lo : 1 ≤ ρ₂) (h2hi : ρ₂ ≤ 32 / 25)
    (hsep : 1 ≤ ρ₁ ^ 2 + ρ₂ ^ 2 - 2 * ρ₁ * ρ₂ * c) :
    c ≤ 1423 / 2048 := by
  have hprod : 0 < 2 * ρ₁ * ρ₂ := by positivity
  have hbound : ρ₁ ^ 2 + ρ₂ ^ 2 - 1 ≤ 2 * (1423 / 2048 : ℝ) * ρ₁ * ρ₂ := by
    have hfac :
        (ρ₁ ^ 2 + ρ₂ ^ 2 - 1) - 2 * (1423 / 2048 : ℝ) * ρ₁ * ρ₂ =
          (ρ₁ - 32 / 25) * (ρ₁ + 32 / 25 - 2 * (1423 / 2048) * ρ₂) +
          (ρ₂ - 32 / 25) * (ρ₂ + 32 / 25 - 2 * (1423 / 2048) * (32 / 25)) := by ring
    have ha : ρ₁ - 32 / 25 ≤ 0 := by linarith
    have hb : 0 ≤ ρ₁ + 32 / 25 - 2 * (1423 / 2048 : ℝ) * ρ₂ := by nlinarith
    have hc : ρ₂ - 32 / 25 ≤ 0 := by linarith
    have hd : 0 ≤ ρ₂ + 32 / 25 - 2 * (1423 / 2048 : ℝ) * (32 / 25) := by linarith
    nlinarith
  nlinarith

end SpherePacking4DC36a

end
