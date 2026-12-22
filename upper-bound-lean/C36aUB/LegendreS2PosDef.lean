module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import C36aUB.SU2Harmonics


@[expose] public section

noncomputable section

namespace SpherePacking4DC36a

open scoped BigOperators

def homLeg3 : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, _, _, _ => 1
  | 1, _, _, g => g
  | k + 2, r1, r2, g =>
      ((2 * k + 3 : ℝ) * g * homLeg3 (k + 1) r1 r2 g -
        (k + 1 : ℝ) * r1 * r2 * homLeg3 k r1 r2 g) / (k + 2 : ℝ)

def homChebT : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 1
  | 1, _, p => p
  | m + 2, R, p => 2 * p * homChebT (m + 1) R p - R * homChebT m R p

def rePow (m : ℕ) (x y : ℝ) : ℝ := (((x : ℂ) + Complex.I * (y : ℂ)) ^ m).re
def imPow (m : ℕ) (x y : ℝ) : ℝ := (((x : ℂ) + Complex.I * (y : ℂ)) ^ m).im

private lemma homChebT_eq_re_mul_conj (m : ℕ) (x1 y1 x2 y2 : ℝ) :
    homChebT m ((x1 ^ 2 + y1 ^ 2) * (x2 ^ 2 + y2 ^ 2)) (x1 * x2 + y1 * y2) =
      rePow m x1 y1 * rePow m x2 y2 + imPow m x1 y1 * imPow m x2 y2 := by
  set z1 : ℂ := (x1 : ℂ) + Complex.I * (y1 : ℂ)
  set z2 : ℂ := (x2 : ℂ) + Complex.I * (y2 : ℂ)
  set w : ℂ := z1 * star z2
  have hw_re : w.re = x1 * x2 + y1 * y2 := by
    simp [w, z1, z2, Complex.mul_re, Complex.mul_im]
  have hw_nsq : Complex.normSq w = (x1 ^ 2 + y1 ^ 2) * (x2 ^ 2 + y2 ^ 2) := by
    have h1 : Complex.normSq z1 = x1 ^ 2 + y1 ^ 2 := by
      simp [z1, Complex.normSq_apply]; ring
    have h2 : Complex.normSq z2 = x2 ^ 2 + y2 ^ 2 := by
      simp [z2, Complex.normSq_apply]; ring
    rw [show w = z1 * starRingEnd ℂ z2 from rfl, map_mul, Complex.normSq_conj, h1, h2]
  have hw_pow : ∀ n : ℕ, (w ^ n).re = rePow n x1 y1 * rePow n x2 y2 + imPow n x1 y1 * imPow n x2 y2 := by
    intro n
    have hwn : w ^ n = z1 ^ n * starRingEnd ℂ (z2 ^ n) := by
      rw [show w = z1 * starRingEnd ℂ z2 from rfl, mul_pow, map_pow]
    rw [hwn, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    simp only [rePow, imPow, z1, z2]; ring
  rw [← hw_pow m]
  have hw_quad : w ^ 2 = (2 * (w.re : ℂ)) * w - (Complex.normSq w : ℂ) := by
    have hadd : w + starRingEnd ℂ w = 2 * (w.re : ℂ) := by
      simpa [Complex.ofReal_mul] using Complex.add_conj w
    have hmul : w * starRingEnd ℂ w = (Complex.normSq w : ℂ) := Complex.mul_conj w
    linear_combination w * hadd - hmul
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 => simp [homChebT]
    | 1 => simp [homChebT, hw_re]
    | n + 2 =>
      simp only [homChebT, ih (n + 1) (by omega), ih n (by omega)]
      have hstep : w ^ (n + 2) = (2 * (w.re : ℂ)) * w ^ (n + 1) - (Complex.normSq w : ℂ) * w ^ n := by
        calc w ^ (n + 2) = w ^ 2 * w ^ n := by ring
          _ = ((2 * (w.re : ℂ)) * w - (Complex.normSq w : ℂ)) * w ^ n := by rw [hw_quad]
          _ = (2 * (w.re : ℂ)) * w ^ (n + 1) - (Complex.normSq w : ℂ) * w ^ n := by ring
      rw [hstep, Complex.sub_re, ← hw_re, ← hw_nsq]
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
      ring

private lemma homLeg3_closed_0 (r1 r2 g : ℝ) :
    homLeg3 0 r1 r2 g = (1 : ℝ) := by
  simp [homLeg3]

private lemma homLeg3_closed_1 (r1 r2 g : ℝ) :
    homLeg3 1 r1 r2 g = (1 : ℝ) * g := by
  simp [homLeg3]

private lemma homLeg3_closed_2 (r1 r2 g : ℝ) :
    homLeg3 2 r1 r2 g = (3 : ℝ) / 2 * g^2 + (-1 : ℝ) / 2 * (r1 * r2) := by
  rw [homLeg3, homLeg3_closed_1, homLeg3_closed_0]; ring

private lemma homLeg3_closed_3 (r1 r2 g : ℝ) :
    homLeg3 3 r1 r2 g = (5 : ℝ) / 2 * g^3 + (-3 : ℝ) / 2 * g * (r1 * r2) := by
  rw [homLeg3, homLeg3_closed_2, homLeg3_closed_1]; ring

private lemma homLeg3_closed_4 (r1 r2 g : ℝ) :
    homLeg3 4 r1 r2 g = (35 : ℝ) / 8 * g^4 + (-15 : ℝ) / 4 * g^2 * (r1 * r2) + (3 : ℝ) / 8 * (r1 * r2)^2 := by
  rw [homLeg3, homLeg3_closed_3, homLeg3_closed_2]; ring

private lemma homLeg3_closed_5 (r1 r2 g : ℝ) :
    homLeg3 5 r1 r2 g = (63 : ℝ) / 8 * g^5 + (-35 : ℝ) / 4 * g^3 * (r1 * r2) + (15 : ℝ) / 8 * g * (r1 * r2)^2 := by
  rw [homLeg3, homLeg3_closed_4, homLeg3_closed_3]; ring

private lemma homLeg3_closed_6 (r1 r2 g : ℝ) :
    homLeg3 6 r1 r2 g = (231 : ℝ) / 16 * g^6 + (-315 : ℝ) / 16 * g^4 * (r1 * r2) + (105 : ℝ) / 16 * g^2 * (r1 * r2)^2 + (-5 : ℝ) / 16 * (r1 * r2)^3 := by
  rw [homLeg3, homLeg3_closed_5, homLeg3_closed_4]; ring

private lemma homLeg3_closed_7 (r1 r2 g : ℝ) :
    homLeg3 7 r1 r2 g = (429 : ℝ) / 16 * g^7 + (-693 : ℝ) / 16 * g^5 * (r1 * r2) + (315 : ℝ) / 16 * g^3 * (r1 * r2)^2 + (-35 : ℝ) / 16 * g * (r1 * r2)^3 := by
  rw [homLeg3, homLeg3_closed_6, homLeg3_closed_5]; ring

private lemma homLeg3_closed_8 (r1 r2 g : ℝ) :
    homLeg3 8 r1 r2 g = (6435 : ℝ) / 128 * g^8 + (-3003 : ℝ) / 32 * g^6 * (r1 * r2) + (3465 : ℝ) / 64 * g^4 * (r1 * r2)^2 + (-315 : ℝ) / 32 * g^2 * (r1 * r2)^3 + (35 : ℝ) / 128 * (r1 * r2)^4 := by
  rw [homLeg3, homLeg3_closed_7, homLeg3_closed_6]; ring

private lemma homLeg3_closed_9 (r1 r2 g : ℝ) :
    homLeg3 9 r1 r2 g = (12155 : ℝ) / 128 * g^9 + (-6435 : ℝ) / 32 * g^7 * (r1 * r2) + (9009 : ℝ) / 64 * g^5 * (r1 * r2)^2 + (-1155 : ℝ) / 32 * g^3 * (r1 * r2)^3 + (315 : ℝ) / 128 * g * (r1 * r2)^4 := by
  rw [homLeg3, homLeg3_closed_8, homLeg3_closed_7]; ring

private lemma homLeg3_reduced_0 (z1 z2 ρ1 ρ2 p : ℝ) :
    homLeg3 0 (ρ1 + z1 ^ 2) (ρ2 + z2 ^ 2) (p + z1 * z2) =
      (1 : ℝ) * ((1 : ℝ)) * ((1 : ℝ)) * homChebT 0 (ρ1 * ρ2) p := by
  rw [homLeg3_closed_0]
  simp only [homChebT]
  ring

private lemma homLeg3_reduced_1 (z1 z2 ρ1 ρ2 p : ℝ) :
    homLeg3 1 (ρ1 + z1 ^ 2) (ρ2 + z2 ^ 2) (p + z1 * z2) =
      (1 : ℝ) * ((1 : ℝ) * z1) * ((1 : ℝ) * z2) * homChebT 0 (ρ1 * ρ2) p
      + (1 : ℝ) * ((1 : ℝ)) * ((1 : ℝ)) * homChebT 1 (ρ1 * ρ2) p := by
  rw [homLeg3_closed_1]
  simp only [homChebT]
  ring

private lemma homLeg3_reduced_2 (z1 z2 ρ1 ρ2 p : ℝ) :
    homLeg3 2 (ρ1 + z1 ^ 2) (ρ2 + z2 ^ 2) (p + z1 * z2) =
      (1 : ℝ) * ((3 : ℝ) / 2 * z1^2 + (-1 : ℝ) / 2 * (ρ1 + z1^2)) * ((3 : ℝ) / 2 * z2^2 + (-1 : ℝ) / 2 * (ρ2 + z2^2)) * homChebT 0 (ρ1 * ρ2) p
      + (1 : ℝ) / 3 * ((3 : ℝ) * z1) * ((3 : ℝ) * z2) * homChebT 1 (ρ1 * ρ2) p
      + (1 : ℝ) / 12 * ((3 : ℝ)) * ((3 : ℝ)) * homChebT 2 (ρ1 * ρ2) p := by
  rw [homLeg3_closed_2]
  simp only [homChebT]
  ring

private lemma homLeg3_reduced_3 (z1 z2 ρ1 ρ2 p : ℝ) :
    homLeg3 3 (ρ1 + z1 ^ 2) (ρ2 + z2 ^ 2) (p + z1 * z2) =
      (1 : ℝ) * ((5 : ℝ) / 2 * z1^3 + (-3 : ℝ) / 2 * z1 * (ρ1 + z1^2)) * ((5 : ℝ) / 2 * z2^3 + (-3 : ℝ) / 2 * z2 * (ρ2 + z2^2)) * homChebT 0 (ρ1 * ρ2) p
      + (1 : ℝ) / 6 * ((15 : ℝ) / 2 * z1^2 + (-3 : ℝ) / 2 * (ρ1 + z1^2)) * ((15 : ℝ) / 2 * z2^2 + (-3 : ℝ) / 2 * (ρ2 + z2^2)) * homChebT 1 (ρ1 * ρ2) p
      + (1 : ℝ) / 60 * ((15 : ℝ) * z1) * ((15 : ℝ) * z2) * homChebT 2 (ρ1 * ρ2) p
      + (1 : ℝ) / 360 * ((15 : ℝ)) * ((15 : ℝ)) * homChebT 3 (ρ1 * ρ2) p := by
  rw [homLeg3_closed_3]
  simp only [homChebT]
  ring

private lemma homLeg3_reduced_4 (z1 z2 ρ1 ρ2 p : ℝ) :
    homLeg3 4 (ρ1 + z1 ^ 2) (ρ2 + z2 ^ 2) (p + z1 * z2) =
      (1 : ℝ) * ((35 : ℝ) / 8 * z1^4 + (-15 : ℝ) / 4 * z1^2 * (ρ1 + z1^2) + (3 : ℝ) / 8 * (ρ1 + z1^2)^2) * ((35 : ℝ) / 8 * z2^4 + (-15 : ℝ) / 4 * z2^2 * (ρ2 + z2^2) + (3 : ℝ) / 8 * (ρ2 + z2^2)^2) * homChebT 0 (ρ1 * ρ2) p
      + (1 : ℝ) / 10 * ((35 : ℝ) / 2 * z1^3 + (-15 : ℝ) / 2 * z1 * (ρ1 + z1^2)) * ((35 : ℝ) / 2 * z2^3 + (-15 : ℝ) / 2 * z2 * (ρ2 + z2^2)) * homChebT 1 (ρ1 * ρ2) p
      + (1 : ℝ) / 180 * ((105 : ℝ) / 2 * z1^2 + (-15 : ℝ) / 2 * (ρ1 + z1^2)) * ((105 : ℝ) / 2 * z2^2 + (-15 : ℝ) / 2 * (ρ2 + z2^2)) * homChebT 2 (ρ1 * ρ2) p
      + (1 : ℝ) / 2520 * ((105 : ℝ) * z1) * ((105 : ℝ) * z2) * homChebT 3 (ρ1 * ρ2) p
      + (1 : ℝ) / 20160 * ((105 : ℝ)) * ((105 : ℝ)) * homChebT 4 (ρ1 * ρ2) p := by
  rw [homLeg3_closed_4]
  simp only [homChebT]
  ring

private lemma homLeg3_reduced_5 (z1 z2 ρ1 ρ2 p : ℝ) :
    homLeg3 5 (ρ1 + z1 ^ 2) (ρ2 + z2 ^ 2) (p + z1 * z2) =
      (1 : ℝ) * ((63 : ℝ) / 8 * z1^5 + (-35 : ℝ) / 4 * z1^3 * (ρ1 + z1^2) + (15 : ℝ) / 8 * z1 * (ρ1 + z1^2)^2) * ((63 : ℝ) / 8 * z2^5 + (-35 : ℝ) / 4 * z2^3 * (ρ2 + z2^2) + (15 : ℝ) / 8 * z2 * (ρ2 + z2^2)^2) * homChebT 0 (ρ1 * ρ2) p
      + (1 : ℝ) / 15 * ((315 : ℝ) / 8 * z1^4 + (-105 : ℝ) / 4 * z1^2 * (ρ1 + z1^2) + (15 : ℝ) / 8 * (ρ1 + z1^2)^2) * ((315 : ℝ) / 8 * z2^4 + (-105 : ℝ) / 4 * z2^2 * (ρ2 + z2^2) + (15 : ℝ) / 8 * (ρ2 + z2^2)^2) * homChebT 1 (ρ1 * ρ2) p
      + (1 : ℝ) / 420 * ((315 : ℝ) / 2 * z1^3 + (-105 : ℝ) / 2 * z1 * (ρ1 + z1^2)) * ((315 : ℝ) / 2 * z2^3 + (-105 : ℝ) / 2 * z2 * (ρ2 + z2^2)) * homChebT 2 (ρ1 * ρ2) p
      + (1 : ℝ) / 10080 * ((945 : ℝ) / 2 * z1^2 + (-105 : ℝ) / 2 * (ρ1 + z1^2)) * ((945 : ℝ) / 2 * z2^2 + (-105 : ℝ) / 2 * (ρ2 + z2^2)) * homChebT 3 (ρ1 * ρ2) p
      + (1 : ℝ) / 181440 * ((945 : ℝ) * z1) * ((945 : ℝ) * z2) * homChebT 4 (ρ1 * ρ2) p
      + (1 : ℝ) / 1814400 * ((945 : ℝ)) * ((945 : ℝ)) * homChebT 5 (ρ1 * ρ2) p := by
  rw [homLeg3_closed_5]
  simp only [homChebT]
  ring

private lemma homLeg3_reduced_6 (z1 z2 ρ1 ρ2 p : ℝ) :
    homLeg3 6 (ρ1 + z1 ^ 2) (ρ2 + z2 ^ 2) (p + z1 * z2) =
      (1 : ℝ) * ((231 : ℝ) / 16 * z1^6 + (-315 : ℝ) / 16 * z1^4 * (ρ1 + z1^2) + (105 : ℝ) / 16 * z1^2 * (ρ1 + z1^2)^2 + (-5 : ℝ) / 16 * (ρ1 + z1^2)^3) * ((231 : ℝ) / 16 * z2^6 + (-315 : ℝ) / 16 * z2^4 * (ρ2 + z2^2) + (105 : ℝ) / 16 * z2^2 * (ρ2 + z2^2)^2 + (-5 : ℝ) / 16 * (ρ2 + z2^2)^3) * homChebT 0 (ρ1 * ρ2) p
      + (1 : ℝ) / 21 * ((693 : ℝ) / 8 * z1^5 + (-315 : ℝ) / 4 * z1^3 * (ρ1 + z1^2) + (105 : ℝ) / 8 * z1 * (ρ1 + z1^2)^2) * ((693 : ℝ) / 8 * z2^5 + (-315 : ℝ) / 4 * z2^3 * (ρ2 + z2^2) + (105 : ℝ) / 8 * z2 * (ρ2 + z2^2)^2) * homChebT 1 (ρ1 * ρ2) p
      + (1 : ℝ) / 840 * ((3465 : ℝ) / 8 * z1^4 + (-945 : ℝ) / 4 * z1^2 * (ρ1 + z1^2) + (105 : ℝ) / 8 * (ρ1 + z1^2)^2) * ((3465 : ℝ) / 8 * z2^4 + (-945 : ℝ) / 4 * z2^2 * (ρ2 + z2^2) + (105 : ℝ) / 8 * (ρ2 + z2^2)^2) * homChebT 2 (ρ1 * ρ2) p
      + (1 : ℝ) / 30240 * ((3465 : ℝ) / 2 * z1^3 + (-945 : ℝ) / 2 * z1 * (ρ1 + z1^2)) * ((3465 : ℝ) / 2 * z2^3 + (-945 : ℝ) / 2 * z2 * (ρ2 + z2^2)) * homChebT 3 (ρ1 * ρ2) p
      + (1 : ℝ) / 907200 * ((10395 : ℝ) / 2 * z1^2 + (-945 : ℝ) / 2 * (ρ1 + z1^2)) * ((10395 : ℝ) / 2 * z2^2 + (-945 : ℝ) / 2 * (ρ2 + z2^2)) * homChebT 4 (ρ1 * ρ2) p
      + (1 : ℝ) / 19958400 * ((10395 : ℝ) * z1) * ((10395 : ℝ) * z2) * homChebT 5 (ρ1 * ρ2) p
      + (1 : ℝ) / 239500800 * ((10395 : ℝ)) * ((10395 : ℝ)) * homChebT 6 (ρ1 * ρ2) p := by
  rw [homLeg3_closed_6]
  simp only [homChebT]
  ring

private lemma homLeg3_reduced_7 (z1 z2 ρ1 ρ2 p : ℝ) :
    homLeg3 7 (ρ1 + z1 ^ 2) (ρ2 + z2 ^ 2) (p + z1 * z2) =
      (1 : ℝ) * ((429 : ℝ) / 16 * z1^7 + (-693 : ℝ) / 16 * z1^5 * (ρ1 + z1^2) + (315 : ℝ) / 16 * z1^3 * (ρ1 + z1^2)^2 + (-35 : ℝ) / 16 * z1 * (ρ1 + z1^2)^3) * ((429 : ℝ) / 16 * z2^7 + (-693 : ℝ) / 16 * z2^5 * (ρ2 + z2^2) + (315 : ℝ) / 16 * z2^3 * (ρ2 + z2^2)^2 + (-35 : ℝ) / 16 * z2 * (ρ2 + z2^2)^3) * homChebT 0 (ρ1 * ρ2) p
      + (1 : ℝ) / 28 * ((3003 : ℝ) / 16 * z1^6 + (-3465 : ℝ) / 16 * z1^4 * (ρ1 + z1^2) + (945 : ℝ) / 16 * z1^2 * (ρ1 + z1^2)^2 + (-35 : ℝ) / 16 * (ρ1 + z1^2)^3) * ((3003 : ℝ) / 16 * z2^6 + (-3465 : ℝ) / 16 * z2^4 * (ρ2 + z2^2) + (945 : ℝ) / 16 * z2^2 * (ρ2 + z2^2)^2 + (-35 : ℝ) / 16 * (ρ2 + z2^2)^3) * homChebT 1 (ρ1 * ρ2) p
      + (1 : ℝ) / 1512 * ((9009 : ℝ) / 8 * z1^5 + (-3465 : ℝ) / 4 * z1^3 * (ρ1 + z1^2) + (945 : ℝ) / 8 * z1 * (ρ1 + z1^2)^2) * ((9009 : ℝ) / 8 * z2^5 + (-3465 : ℝ) / 4 * z2^3 * (ρ2 + z2^2) + (945 : ℝ) / 8 * z2 * (ρ2 + z2^2)^2) * homChebT 2 (ρ1 * ρ2) p
      + (1 : ℝ) / 75600 * ((45045 : ℝ) / 8 * z1^4 + (-10395 : ℝ) / 4 * z1^2 * (ρ1 + z1^2) + (945 : ℝ) / 8 * (ρ1 + z1^2)^2) * ((45045 : ℝ) / 8 * z2^4 + (-10395 : ℝ) / 4 * z2^2 * (ρ2 + z2^2) + (945 : ℝ) / 8 * (ρ2 + z2^2)^2) * homChebT 3 (ρ1 * ρ2) p
      + (1 : ℝ) / 3326400 * ((45045 : ℝ) / 2 * z1^3 + (-10395 : ℝ) / 2 * z1 * (ρ1 + z1^2)) * ((45045 : ℝ) / 2 * z2^3 + (-10395 : ℝ) / 2 * z2 * (ρ2 + z2^2)) * homChebT 4 (ρ1 * ρ2) p
      + (1 : ℝ) / 119750400 * ((135135 : ℝ) / 2 * z1^2 + (-10395 : ℝ) / 2 * (ρ1 + z1^2)) * ((135135 : ℝ) / 2 * z2^2 + (-10395 : ℝ) / 2 * (ρ2 + z2^2)) * homChebT 5 (ρ1 * ρ2) p
      + (1 : ℝ) / 3113510400 * ((135135 : ℝ) * z1) * ((135135 : ℝ) * z2) * homChebT 6 (ρ1 * ρ2) p
      + (1 : ℝ) / 43589145600 * ((135135 : ℝ)) * ((135135 : ℝ)) * homChebT 7 (ρ1 * ρ2) p := by
  rw [homLeg3_closed_7]
  simp only [homChebT]
  ring

private lemma homLeg3_reduced_8 (z1 z2 ρ1 ρ2 p : ℝ) :
    homLeg3 8 (ρ1 + z1 ^ 2) (ρ2 + z2 ^ 2) (p + z1 * z2) =
      (1 : ℝ) * ((6435 : ℝ) / 128 * z1^8 + (-3003 : ℝ) / 32 * z1^6 * (ρ1 + z1^2) + (3465 : ℝ) / 64 * z1^4 * (ρ1 + z1^2)^2 + (-315 : ℝ) / 32 * z1^2 * (ρ1 + z1^2)^3 + (35 : ℝ) / 128 * (ρ1 + z1^2)^4) * ((6435 : ℝ) / 128 * z2^8 + (-3003 : ℝ) / 32 * z2^6 * (ρ2 + z2^2) + (3465 : ℝ) / 64 * z2^4 * (ρ2 + z2^2)^2 + (-315 : ℝ) / 32 * z2^2 * (ρ2 + z2^2)^3 + (35 : ℝ) / 128 * (ρ2 + z2^2)^4) * homChebT 0 (ρ1 * ρ2) p
      + (1 : ℝ) / 36 * ((6435 : ℝ) / 16 * z1^7 + (-9009 : ℝ) / 16 * z1^5 * (ρ1 + z1^2) + (3465 : ℝ) / 16 * z1^3 * (ρ1 + z1^2)^2 + (-315 : ℝ) / 16 * z1 * (ρ1 + z1^2)^3) * ((6435 : ℝ) / 16 * z2^7 + (-9009 : ℝ) / 16 * z2^5 * (ρ2 + z2^2) + (3465 : ℝ) / 16 * z2^3 * (ρ2 + z2^2)^2 + (-315 : ℝ) / 16 * z2 * (ρ2 + z2^2)^3) * homChebT 1 (ρ1 * ρ2) p
      + (1 : ℝ) / 2520 * ((45045 : ℝ) / 16 * z1^6 + (-45045 : ℝ) / 16 * z1^4 * (ρ1 + z1^2) + (10395 : ℝ) / 16 * z1^2 * (ρ1 + z1^2)^2 + (-315 : ℝ) / 16 * (ρ1 + z1^2)^3) * ((45045 : ℝ) / 16 * z2^6 + (-45045 : ℝ) / 16 * z2^4 * (ρ2 + z2^2) + (10395 : ℝ) / 16 * z2^2 * (ρ2 + z2^2)^2 + (-315 : ℝ) / 16 * (ρ2 + z2^2)^3) * homChebT 2 (ρ1 * ρ2) p
      + (1 : ℝ) / 166320 * ((135135 : ℝ) / 8 * z1^5 + (-45045 : ℝ) / 4 * z1^3 * (ρ1 + z1^2) + (10395 : ℝ) / 8 * z1 * (ρ1 + z1^2)^2) * ((135135 : ℝ) / 8 * z2^5 + (-45045 : ℝ) / 4 * z2^3 * (ρ2 + z2^2) + (10395 : ℝ) / 8 * z2 * (ρ2 + z2^2)^2) * homChebT 3 (ρ1 * ρ2) p
      + (1 : ℝ) / 9979200 * ((675675 : ℝ) / 8 * z1^4 + (-135135 : ℝ) / 4 * z1^2 * (ρ1 + z1^2) + (10395 : ℝ) / 8 * (ρ1 + z1^2)^2) * ((675675 : ℝ) / 8 * z2^4 + (-135135 : ℝ) / 4 * z2^2 * (ρ2 + z2^2) + (10395 : ℝ) / 8 * (ρ2 + z2^2)^2) * homChebT 4 (ρ1 * ρ2) p
      + (1 : ℝ) / 518918400 * ((675675 : ℝ) / 2 * z1^3 + (-135135 : ℝ) / 2 * z1 * (ρ1 + z1^2)) * ((675675 : ℝ) / 2 * z2^3 + (-135135 : ℝ) / 2 * z2 * (ρ2 + z2^2)) * homChebT 5 (ρ1 * ρ2) p
      + (1 : ℝ) / 21794572800 * ((2027025 : ℝ) / 2 * z1^2 + (-135135 : ℝ) / 2 * (ρ1 + z1^2)) * ((2027025 : ℝ) / 2 * z2^2 + (-135135 : ℝ) / 2 * (ρ2 + z2^2)) * homChebT 6 (ρ1 * ρ2) p
      + (1 : ℝ) / 653837184000 * ((2027025 : ℝ) * z1) * ((2027025 : ℝ) * z2) * homChebT 7 (ρ1 * ρ2) p
      + (1 : ℝ) / 10461394944000 * ((2027025 : ℝ)) * ((2027025 : ℝ)) * homChebT 8 (ρ1 * ρ2) p := by
  rw [homLeg3_closed_8]
  simp only [homChebT]
  ring

private lemma homLeg3_reduced_9 (z1 z2 ρ1 ρ2 p : ℝ) :
    homLeg3 9 (ρ1 + z1 ^ 2) (ρ2 + z2 ^ 2) (p + z1 * z2) =
      (1 : ℝ) * ((12155 : ℝ) / 128 * z1^9 + (-6435 : ℝ) / 32 * z1^7 * (ρ1 + z1^2) + (9009 : ℝ) / 64 * z1^5 * (ρ1 + z1^2)^2 + (-1155 : ℝ) / 32 * z1^3 * (ρ1 + z1^2)^3 + (315 : ℝ) / 128 * z1 * (ρ1 + z1^2)^4) * ((12155 : ℝ) / 128 * z2^9 + (-6435 : ℝ) / 32 * z2^7 * (ρ2 + z2^2) + (9009 : ℝ) / 64 * z2^5 * (ρ2 + z2^2)^2 + (-1155 : ℝ) / 32 * z2^3 * (ρ2 + z2^2)^3 + (315 : ℝ) / 128 * z2 * (ρ2 + z2^2)^4) * homChebT 0 (ρ1 * ρ2) p
      + (1 : ℝ) / 45 * ((109395 : ℝ) / 128 * z1^8 + (-45045 : ℝ) / 32 * z1^6 * (ρ1 + z1^2) + (45045 : ℝ) / 64 * z1^4 * (ρ1 + z1^2)^2 + (-3465 : ℝ) / 32 * z1^2 * (ρ1 + z1^2)^3 + (315 : ℝ) / 128 * (ρ1 + z1^2)^4) * ((109395 : ℝ) / 128 * z2^8 + (-45045 : ℝ) / 32 * z2^6 * (ρ2 + z2^2) + (45045 : ℝ) / 64 * z2^4 * (ρ2 + z2^2)^2 + (-3465 : ℝ) / 32 * z2^2 * (ρ2 + z2^2)^3 + (315 : ℝ) / 128 * (ρ2 + z2^2)^4) * homChebT 1 (ρ1 * ρ2) p
      + (1 : ℝ) / 3960 * ((109395 : ℝ) / 16 * z1^7 + (-135135 : ℝ) / 16 * z1^5 * (ρ1 + z1^2) + (45045 : ℝ) / 16 * z1^3 * (ρ1 + z1^2)^2 + (-3465 : ℝ) / 16 * z1 * (ρ1 + z1^2)^3) * ((109395 : ℝ) / 16 * z2^7 + (-135135 : ℝ) / 16 * z2^5 * (ρ2 + z2^2) + (45045 : ℝ) / 16 * z2^3 * (ρ2 + z2^2)^2 + (-3465 : ℝ) / 16 * z2 * (ρ2 + z2^2)^3) * homChebT 2 (ρ1 * ρ2) p
      + (1 : ℝ) / 332640 * ((765765 : ℝ) / 16 * z1^6 + (-675675 : ℝ) / 16 * z1^4 * (ρ1 + z1^2) + (135135 : ℝ) / 16 * z1^2 * (ρ1 + z1^2)^2 + (-3465 : ℝ) / 16 * (ρ1 + z1^2)^3) * ((765765 : ℝ) / 16 * z2^6 + (-675675 : ℝ) / 16 * z2^4 * (ρ2 + z2^2) + (135135 : ℝ) / 16 * z2^2 * (ρ2 + z2^2)^2 + (-3465 : ℝ) / 16 * (ρ2 + z2^2)^3) * homChebT 3 (ρ1 * ρ2) p
      + (1 : ℝ) / 25945920 * ((2297295 : ℝ) / 8 * z1^5 + (-675675 : ℝ) / 4 * z1^3 * (ρ1 + z1^2) + (135135 : ℝ) / 8 * z1 * (ρ1 + z1^2)^2) * ((2297295 : ℝ) / 8 * z2^5 + (-675675 : ℝ) / 4 * z2^3 * (ρ2 + z2^2) + (135135 : ℝ) / 8 * z2 * (ρ2 + z2^2)^2) * homChebT 4 (ρ1 * ρ2) p
      + (1 : ℝ) / 1816214400 * ((11486475 : ℝ) / 8 * z1^4 + (-2027025 : ℝ) / 4 * z1^2 * (ρ1 + z1^2) + (135135 : ℝ) / 8 * (ρ1 + z1^2)^2) * ((11486475 : ℝ) / 8 * z2^4 + (-2027025 : ℝ) / 4 * z2^2 * (ρ2 + z2^2) + (135135 : ℝ) / 8 * (ρ2 + z2^2)^2) * homChebT 5 (ρ1 * ρ2) p
      + (1 : ℝ) / 108972864000 * ((11486475 : ℝ) / 2 * z1^3 + (-2027025 : ℝ) / 2 * z1 * (ρ1 + z1^2)) * ((11486475 : ℝ) / 2 * z2^3 + (-2027025 : ℝ) / 2 * z2 * (ρ2 + z2^2)) * homChebT 6 (ρ1 * ρ2) p
      + (1 : ℝ) / 5230697472000 * ((34459425 : ℝ) / 2 * z1^2 + (-2027025 : ℝ) / 2 * (ρ1 + z1^2)) * ((34459425 : ℝ) / 2 * z2^2 + (-2027025 : ℝ) / 2 * (ρ2 + z2^2)) * homChebT 7 (ρ1 * ρ2) p
      + (1 : ℝ) / 177843714048000 * ((34459425 : ℝ) * z1) * ((34459425 : ℝ) * z2) * homChebT 8 (ρ1 * ρ2) p
      + (1 : ℝ) / 3201186852864000 * ((34459425 : ℝ)) * ((34459425 : ℝ)) * homChebT 9 (ρ1 * ρ2) p := by
  rw [homLeg3_closed_9]
  simp only [homChebT]
  ring

def dot3 (u v : Fin 3 → ℝ) : ℝ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2
def normSq3 (u : Fin 3 → ℝ) : ℝ := dot3 u u

private lemma quad_sep_nonneg {ι : Type*} (s : Finset ι) (c : ι → ℝ) (f : ι → ℝ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * (f i * f j) := by
  have h : (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f i * f j)) = (∑ i ∈ s, c i * f i) ^ 2 := by
    rw [sq, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    ring
  rw [h]
  exact sq_nonneg _

private lemma quad_reim_nonneg {ι : Type*} (s : Finset ι) (c : ι → ℝ) (a : ι → ℝ) (m : ℕ)
    (x y : ι → ℝ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j *
      (a i * a j * homChebT m ((x i ^ 2 + y i ^ 2) * (x j ^ 2 + y j ^ 2)) (x i * x j + y i * y j)) := by
  have h : (∑ i ∈ s, ∑ j ∈ s, c i * c j *
      (a i * a j * homChebT m ((x i ^ 2 + y i ^ 2) * (x j ^ 2 + y j ^ 2)) (x i * x j + y i * y j))) =
      (∑ i ∈ s, ∑ j ∈ s, c i * c j * ((a i * rePow m (x i) (y i)) * (a j * rePow m (x j) (y j)))) +
      (∑ i ∈ s, ∑ j ∈ s, c i * c j * ((a i * imPow m (x i) (y i)) * (a j * imPow m (x j) (y j)))) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    rw [homChebT_eq_re_mul_conj]
    ring
  rw [h]
  exact add_nonneg (quad_sep_nonneg s c _) (quad_sep_nonneg s c _)

theorem homLeg3_posDef_0 {ι : Type*} (s : Finset ι) (w : ι → Fin 3 → ℝ) (c : ι → ℝ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * homLeg3 0 (normSq3 (w i)) (normSq3 (w j)) (dot3 (w i) (w j)) := by
  have hrew : ∀ i j : ι,
      homLeg3 0 (normSq3 (w i)) (normSq3 (w j)) (dot3 (w i) (w j)) =
      homLeg3 0 ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2 ^ 2) ((w j 0 ^ 2 + w j 1 ^ 2) + w j 2 ^ 2)
        ((w i 0 * w j 0 + w i 1 * w j 1) + w i 2 * w j 2) := by
    intro i j; simp only [normSq3, dot3]; congr 1 <;> ring
  let f0 : ι → ℝ := fun i => ((1 : ℝ))
  have hsplit :
      (∑ i ∈ s, ∑ j ∈ s, c i * c j * homLeg3 0 (normSq3 (w i)) (normSq3 (w j)) (dot3 (w i) (w j))) =
        (1 : ℝ) * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f0 i * f0 j * homChebT 0 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1))) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [hrew i j, homLeg3_reduced_0]
    dsimp only [f0]
    ring
  rw [hsplit]
  have ht0 : 0 ≤ (1 : ℝ) * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f0 i * f0 j * homChebT 0 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1))) :=
    mul_nonneg (by positivity) (quad_reim_nonneg s c f0 0 (fun i => w i 0) (fun i => w i 1))
  exact ht0

theorem homLeg3_posDef_1 {ι : Type*} (s : Finset ι) (w : ι → Fin 3 → ℝ) (c : ι → ℝ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * homLeg3 1 (normSq3 (w i)) (normSq3 (w j)) (dot3 (w i) (w j)) := by
  have hrew : ∀ i j : ι,
      homLeg3 1 (normSq3 (w i)) (normSq3 (w j)) (dot3 (w i) (w j)) =
      homLeg3 1 ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2 ^ 2) ((w j 0 ^ 2 + w j 1 ^ 2) + w j 2 ^ 2)
        ((w i 0 * w j 0 + w i 1 * w j 1) + w i 2 * w j 2) := by
    intro i j; simp only [normSq3, dot3]; congr 1 <;> ring
  let f0 : ι → ℝ := fun i => ((1 : ℝ) * w i 2)
  let f1 : ι → ℝ := fun i => ((1 : ℝ))
  have hsplit :
      (∑ i ∈ s, ∑ j ∈ s, c i * c j * homLeg3 1 (normSq3 (w i)) (normSq3 (w j)) (dot3 (w i) (w j))) =
        (1 : ℝ) * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f0 i * f0 j * homChebT 0 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1)))
        + (1 : ℝ) * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f1 i * f1 j * homChebT 1 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1))) := by
    simp only [Finset.mul_sum]
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [hrew i j, homLeg3_reduced_1]
    dsimp only [f0, f1]
    ring
  rw [hsplit]
  have ht0 : 0 ≤ (1 : ℝ) * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f0 i * f0 j * homChebT 0 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1))) :=
    mul_nonneg (by positivity) (quad_reim_nonneg s c f0 0 (fun i => w i 0) (fun i => w i 1))
  have ht1 : 0 ≤ (1 : ℝ) * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f1 i * f1 j * homChebT 1 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1))) :=
    mul_nonneg (by positivity) (quad_reim_nonneg s c f1 1 (fun i => w i 0) (fun i => w i 1))
  exact add_nonneg (ht0) ht1

theorem homLeg3_posDef_2 {ι : Type*} (s : Finset ι) (w : ι → Fin 3 → ℝ) (c : ι → ℝ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * homLeg3 2 (normSq3 (w i)) (normSq3 (w j)) (dot3 (w i) (w j)) := by
  have hrew : ∀ i j : ι,
      homLeg3 2 (normSq3 (w i)) (normSq3 (w j)) (dot3 (w i) (w j)) =
      homLeg3 2 ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2 ^ 2) ((w j 0 ^ 2 + w j 1 ^ 2) + w j 2 ^ 2)
        ((w i 0 * w j 0 + w i 1 * w j 1) + w i 2 * w j 2) := by
    intro i j; simp only [normSq3, dot3]; congr 1 <;> ring
  let f0 : ι → ℝ := fun i => ((3 : ℝ) / 2 * w i 2^2 + (-1 : ℝ) / 2 * ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2^2))
  let f1 : ι → ℝ := fun i => ((3 : ℝ) * w i 2)
  let f2 : ι → ℝ := fun i => ((3 : ℝ))
  have hsplit :
      (∑ i ∈ s, ∑ j ∈ s, c i * c j * homLeg3 2 (normSq3 (w i)) (normSq3 (w j)) (dot3 (w i) (w j))) =
        (1 : ℝ) * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f0 i * f0 j * homChebT 0 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1)))
        + (1 : ℝ) / 3 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f1 i * f1 j * homChebT 1 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1)))
        + (1 : ℝ) / 12 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f2 i * f2 j * homChebT 2 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1))) := by
    simp only [Finset.mul_sum]
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [hrew i j, homLeg3_reduced_2]
    dsimp only [f0, f1, f2]
    ring
  rw [hsplit]
  have ht0 : 0 ≤ (1 : ℝ) * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f0 i * f0 j * homChebT 0 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1))) :=
    mul_nonneg (by positivity) (quad_reim_nonneg s c f0 0 (fun i => w i 0) (fun i => w i 1))
  have ht1 : 0 ≤ (1 : ℝ) / 3 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f1 i * f1 j * homChebT 1 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1))) :=
    mul_nonneg (by positivity) (quad_reim_nonneg s c f1 1 (fun i => w i 0) (fun i => w i 1))
  have ht2 : 0 ≤ (1 : ℝ) / 12 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f2 i * f2 j * homChebT 2 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1))) :=
    mul_nonneg (by positivity) (quad_reim_nonneg s c f2 2 (fun i => w i 0) (fun i => w i 1))
  exact add_nonneg (add_nonneg (ht0) ht1) ht2

theorem homLeg3_posDef_3 {ι : Type*} (s : Finset ι) (w : ι → Fin 3 → ℝ) (c : ι → ℝ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * homLeg3 3 (normSq3 (w i)) (normSq3 (w j)) (dot3 (w i) (w j)) := by
  have hrew : ∀ i j : ι,
      homLeg3 3 (normSq3 (w i)) (normSq3 (w j)) (dot3 (w i) (w j)) =
      homLeg3 3 ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2 ^ 2) ((w j 0 ^ 2 + w j 1 ^ 2) + w j 2 ^ 2)
        ((w i 0 * w j 0 + w i 1 * w j 1) + w i 2 * w j 2) := by
    intro i j; simp only [normSq3, dot3]; congr 1 <;> ring
  let f0 : ι → ℝ := fun i => ((5 : ℝ) / 2 * w i 2^3 + (-3 : ℝ) / 2 * w i 2 * ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2^2))
  let f1 : ι → ℝ := fun i => ((15 : ℝ) / 2 * w i 2^2 + (-3 : ℝ) / 2 * ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2^2))
  let f2 : ι → ℝ := fun i => ((15 : ℝ) * w i 2)
  let f3 : ι → ℝ := fun i => ((15 : ℝ))
  have hsplit :
      (∑ i ∈ s, ∑ j ∈ s, c i * c j * homLeg3 3 (normSq3 (w i)) (normSq3 (w j)) (dot3 (w i) (w j))) =
        (1 : ℝ) * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f0 i * f0 j * homChebT 0 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1)))
        + (1 : ℝ) / 6 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f1 i * f1 j * homChebT 1 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1)))
        + (1 : ℝ) / 60 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f2 i * f2 j * homChebT 2 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1)))
        + (1 : ℝ) / 360 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f3 i * f3 j * homChebT 3 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1))) := by
    simp only [Finset.mul_sum]
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [hrew i j, homLeg3_reduced_3]
    dsimp only [f0, f1, f2, f3]
    ring
  rw [hsplit]
  have ht0 : 0 ≤ (1 : ℝ) * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f0 i * f0 j * homChebT 0 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1))) :=
    mul_nonneg (by positivity) (quad_reim_nonneg s c f0 0 (fun i => w i 0) (fun i => w i 1))
  have ht1 : 0 ≤ (1 : ℝ) / 6 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f1 i * f1 j * homChebT 1 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1))) :=
    mul_nonneg (by positivity) (quad_reim_nonneg s c f1 1 (fun i => w i 0) (fun i => w i 1))
  have ht2 : 0 ≤ (1 : ℝ) / 60 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f2 i * f2 j * homChebT 2 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1))) :=
    mul_nonneg (by positivity) (quad_reim_nonneg s c f2 2 (fun i => w i 0) (fun i => w i 1))
  have ht3 : 0 ≤ (1 : ℝ) / 360 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f3 i * f3 j * homChebT 3 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1))) :=
    mul_nonneg (by positivity) (quad_reim_nonneg s c f3 3 (fun i => w i 0) (fun i => w i 1))
  exact add_nonneg (add_nonneg (add_nonneg (ht0) ht1) ht2) ht3

theorem homLeg3_posDef_4 {ι : Type*} (s : Finset ι) (w : ι → Fin 3 → ℝ) (c : ι → ℝ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * homLeg3 4 (normSq3 (w i)) (normSq3 (w j)) (dot3 (w i) (w j)) := by
  have hrew : ∀ i j : ι,
      homLeg3 4 (normSq3 (w i)) (normSq3 (w j)) (dot3 (w i) (w j)) =
      homLeg3 4 ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2 ^ 2) ((w j 0 ^ 2 + w j 1 ^ 2) + w j 2 ^ 2)
        ((w i 0 * w j 0 + w i 1 * w j 1) + w i 2 * w j 2) := by
    intro i j; simp only [normSq3, dot3]; congr 1 <;> ring
  let f0 : ι → ℝ := fun i => ((35 : ℝ) / 8 * w i 2^4 + (-15 : ℝ) / 4 * w i 2^2 * ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2^2) + (3 : ℝ) / 8 * ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2^2)^2)
  let f1 : ι → ℝ := fun i => ((35 : ℝ) / 2 * w i 2^3 + (-15 : ℝ) / 2 * w i 2 * ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2^2))
  let f2 : ι → ℝ := fun i => ((105 : ℝ) / 2 * w i 2^2 + (-15 : ℝ) / 2 * ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2^2))
  let f3 : ι → ℝ := fun i => ((105 : ℝ) * w i 2)
  let f4 : ι → ℝ := fun i => ((105 : ℝ))
  have hsplit :
      (∑ i ∈ s, ∑ j ∈ s, c i * c j * homLeg3 4 (normSq3 (w i)) (normSq3 (w j)) (dot3 (w i) (w j))) =
        (1 : ℝ) * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f0 i * f0 j * homChebT 0 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1)))
        + (1 : ℝ) / 10 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f1 i * f1 j * homChebT 1 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1)))
        + (1 : ℝ) / 180 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f2 i * f2 j * homChebT 2 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1)))
        + (1 : ℝ) / 2520 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f3 i * f3 j * homChebT 3 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1)))
        + (1 : ℝ) / 20160 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f4 i * f4 j * homChebT 4 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1))) := by
    simp only [Finset.mul_sum]
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [hrew i j, homLeg3_reduced_4]
    dsimp only [f0, f1, f2, f3, f4]
    ring
  rw [hsplit]
  have ht0 : 0 ≤ (1 : ℝ) * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f0 i * f0 j * homChebT 0 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1))) :=
    mul_nonneg (by positivity) (quad_reim_nonneg s c f0 0 (fun i => w i 0) (fun i => w i 1))
  have ht1 : 0 ≤ (1 : ℝ) / 10 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f1 i * f1 j * homChebT 1 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1))) :=
    mul_nonneg (by positivity) (quad_reim_nonneg s c f1 1 (fun i => w i 0) (fun i => w i 1))
  have ht2 : 0 ≤ (1 : ℝ) / 180 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f2 i * f2 j * homChebT 2 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1))) :=
    mul_nonneg (by positivity) (quad_reim_nonneg s c f2 2 (fun i => w i 0) (fun i => w i 1))
  have ht3 : 0 ≤ (1 : ℝ) / 2520 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f3 i * f3 j * homChebT 3 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1))) :=
    mul_nonneg (by positivity) (quad_reim_nonneg s c f3 3 (fun i => w i 0) (fun i => w i 1))
  have ht4 : 0 ≤ (1 : ℝ) / 20160 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f4 i * f4 j * homChebT 4 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1))) :=
    mul_nonneg (by positivity) (quad_reim_nonneg s c f4 4 (fun i => w i 0) (fun i => w i 1))
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (ht0) ht1) ht2) ht3) ht4

theorem homLeg3_posDef_5 {ι : Type*} (s : Finset ι) (w : ι → Fin 3 → ℝ) (c : ι → ℝ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * homLeg3 5 (normSq3 (w i)) (normSq3 (w j)) (dot3 (w i) (w j)) := by
  have hrew : ∀ i j : ι,
      homLeg3 5 (normSq3 (w i)) (normSq3 (w j)) (dot3 (w i) (w j)) =
      homLeg3 5 ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2 ^ 2) ((w j 0 ^ 2 + w j 1 ^ 2) + w j 2 ^ 2)
        ((w i 0 * w j 0 + w i 1 * w j 1) + w i 2 * w j 2) := by
    intro i j; simp only [normSq3, dot3]; congr 1 <;> ring
  let f0 : ι → ℝ := fun i => ((63 : ℝ) / 8 * w i 2^5 + (-35 : ℝ) / 4 * w i 2^3 * ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2^2) + (15 : ℝ) / 8 * w i 2 * ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2^2)^2)
  let f1 : ι → ℝ := fun i => ((315 : ℝ) / 8 * w i 2^4 + (-105 : ℝ) / 4 * w i 2^2 * ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2^2) + (15 : ℝ) / 8 * ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2^2)^2)
  let f2 : ι → ℝ := fun i => ((315 : ℝ) / 2 * w i 2^3 + (-105 : ℝ) / 2 * w i 2 * ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2^2))
  let f3 : ι → ℝ := fun i => ((945 : ℝ) / 2 * w i 2^2 + (-105 : ℝ) / 2 * ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2^2))
  let f4 : ι → ℝ := fun i => ((945 : ℝ) * w i 2)
  let f5 : ι → ℝ := fun i => ((945 : ℝ))
  have hsplit :
      (∑ i ∈ s, ∑ j ∈ s, c i * c j * homLeg3 5 (normSq3 (w i)) (normSq3 (w j)) (dot3 (w i) (w j))) =
        (1 : ℝ) * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f0 i * f0 j * homChebT 0 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1)))
        + (1 : ℝ) / 15 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f1 i * f1 j * homChebT 1 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1)))
        + (1 : ℝ) / 420 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f2 i * f2 j * homChebT 2 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1)))
        + (1 : ℝ) / 10080 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f3 i * f3 j * homChebT 3 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1)))
        + (1 : ℝ) / 181440 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f4 i * f4 j * homChebT 4 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1)))
        + (1 : ℝ) / 1814400 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f5 i * f5 j * homChebT 5 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1))) := by
    simp only [Finset.mul_sum]
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [hrew i j, homLeg3_reduced_5]
    dsimp only [f0, f1, f2, f3, f4, f5]
    ring
  rw [hsplit]
  have ht0 : 0 ≤ (1 : ℝ) * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f0 i * f0 j * homChebT 0 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1))) :=
    mul_nonneg (by positivity) (quad_reim_nonneg s c f0 0 (fun i => w i 0) (fun i => w i 1))
  have ht1 : 0 ≤ (1 : ℝ) / 15 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f1 i * f1 j * homChebT 1 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1))) :=
    mul_nonneg (by positivity) (quad_reim_nonneg s c f1 1 (fun i => w i 0) (fun i => w i 1))
  have ht2 : 0 ≤ (1 : ℝ) / 420 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f2 i * f2 j * homChebT 2 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1))) :=
    mul_nonneg (by positivity) (quad_reim_nonneg s c f2 2 (fun i => w i 0) (fun i => w i 1))
  have ht3 : 0 ≤ (1 : ℝ) / 10080 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f3 i * f3 j * homChebT 3 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1))) :=
    mul_nonneg (by positivity) (quad_reim_nonneg s c f3 3 (fun i => w i 0) (fun i => w i 1))
  have ht4 : 0 ≤ (1 : ℝ) / 181440 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f4 i * f4 j * homChebT 4 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1))) :=
    mul_nonneg (by positivity) (quad_reim_nonneg s c f4 4 (fun i => w i 0) (fun i => w i 1))
  have ht5 : 0 ≤ (1 : ℝ) / 1814400 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f5 i * f5 j * homChebT 5 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1))) :=
    mul_nonneg (by positivity) (quad_reim_nonneg s c f5 5 (fun i => w i 0) (fun i => w i 1))
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (ht0) ht1) ht2) ht3) ht4) ht5

theorem homLeg3_posDef_6 {ι : Type*} (s : Finset ι) (w : ι → Fin 3 → ℝ) (c : ι → ℝ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * homLeg3 6 (normSq3 (w i)) (normSq3 (w j)) (dot3 (w i) (w j)) := by
  have hrew : ∀ i j : ι,
      homLeg3 6 (normSq3 (w i)) (normSq3 (w j)) (dot3 (w i) (w j)) =
      homLeg3 6 ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2 ^ 2) ((w j 0 ^ 2 + w j 1 ^ 2) + w j 2 ^ 2)
        ((w i 0 * w j 0 + w i 1 * w j 1) + w i 2 * w j 2) := by
    intro i j; simp only [normSq3, dot3]; congr 1 <;> ring
  let f0 : ι → ℝ := fun i => ((231 : ℝ) / 16 * w i 2^6 + (-315 : ℝ) / 16 * w i 2^4 * ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2^2) + (105 : ℝ) / 16 * w i 2^2 * ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2^2)^2 + (-5 : ℝ) / 16 * ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2^2)^3)
  let f1 : ι → ℝ := fun i => ((693 : ℝ) / 8 * w i 2^5 + (-315 : ℝ) / 4 * w i 2^3 * ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2^2) + (105 : ℝ) / 8 * w i 2 * ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2^2)^2)
  let f2 : ι → ℝ := fun i => ((3465 : ℝ) / 8 * w i 2^4 + (-945 : ℝ) / 4 * w i 2^2 * ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2^2) + (105 : ℝ) / 8 * ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2^2)^2)
  let f3 : ι → ℝ := fun i => ((3465 : ℝ) / 2 * w i 2^3 + (-945 : ℝ) / 2 * w i 2 * ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2^2))
  let f4 : ι → ℝ := fun i => ((10395 : ℝ) / 2 * w i 2^2 + (-945 : ℝ) / 2 * ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2^2))
  let f5 : ι → ℝ := fun i => ((10395 : ℝ) * w i 2)
  let f6 : ι → ℝ := fun i => ((10395 : ℝ))
  have hsplit :
      (∑ i ∈ s, ∑ j ∈ s, c i * c j * homLeg3 6 (normSq3 (w i)) (normSq3 (w j)) (dot3 (w i) (w j))) =
        (1 : ℝ) * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f0 i * f0 j * homChebT 0 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1)))
        + (1 : ℝ) / 21 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f1 i * f1 j * homChebT 1 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1)))
        + (1 : ℝ) / 840 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f2 i * f2 j * homChebT 2 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1)))
        + (1 : ℝ) / 30240 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f3 i * f3 j * homChebT 3 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1)))
        + (1 : ℝ) / 907200 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f4 i * f4 j * homChebT 4 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1)))
        + (1 : ℝ) / 19958400 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f5 i * f5 j * homChebT 5 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1)))
        + (1 : ℝ) / 239500800 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f6 i * f6 j * homChebT 6 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1))) := by
    simp only [Finset.mul_sum]
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [hrew i j, homLeg3_reduced_6]
    dsimp only [f0, f1, f2, f3, f4, f5, f6]
    ring
  rw [hsplit]
  have ht0 : 0 ≤ (1 : ℝ) * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f0 i * f0 j * homChebT 0 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1))) :=
    mul_nonneg (by positivity) (quad_reim_nonneg s c f0 0 (fun i => w i 0) (fun i => w i 1))
  have ht1 : 0 ≤ (1 : ℝ) / 21 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f1 i * f1 j * homChebT 1 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1))) :=
    mul_nonneg (by positivity) (quad_reim_nonneg s c f1 1 (fun i => w i 0) (fun i => w i 1))
  have ht2 : 0 ≤ (1 : ℝ) / 840 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f2 i * f2 j * homChebT 2 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1))) :=
    mul_nonneg (by positivity) (quad_reim_nonneg s c f2 2 (fun i => w i 0) (fun i => w i 1))
  have ht3 : 0 ≤ (1 : ℝ) / 30240 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f3 i * f3 j * homChebT 3 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1))) :=
    mul_nonneg (by positivity) (quad_reim_nonneg s c f3 3 (fun i => w i 0) (fun i => w i 1))
  have ht4 : 0 ≤ (1 : ℝ) / 907200 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f4 i * f4 j * homChebT 4 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1))) :=
    mul_nonneg (by positivity) (quad_reim_nonneg s c f4 4 (fun i => w i 0) (fun i => w i 1))
  have ht5 : 0 ≤ (1 : ℝ) / 19958400 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f5 i * f5 j * homChebT 5 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1))) :=
    mul_nonneg (by positivity) (quad_reim_nonneg s c f5 5 (fun i => w i 0) (fun i => w i 1))
  have ht6 : 0 ≤ (1 : ℝ) / 239500800 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f6 i * f6 j * homChebT 6 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1))) :=
    mul_nonneg (by positivity) (quad_reim_nonneg s c f6 6 (fun i => w i 0) (fun i => w i 1))
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (ht0) ht1) ht2) ht3) ht4) ht5) ht6

theorem homLeg3_posDef_7 {ι : Type*} (s : Finset ι) (w : ι → Fin 3 → ℝ) (c : ι → ℝ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * homLeg3 7 (normSq3 (w i)) (normSq3 (w j)) (dot3 (w i) (w j)) := by
  have hrew : ∀ i j : ι,
      homLeg3 7 (normSq3 (w i)) (normSq3 (w j)) (dot3 (w i) (w j)) =
      homLeg3 7 ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2 ^ 2) ((w j 0 ^ 2 + w j 1 ^ 2) + w j 2 ^ 2)
        ((w i 0 * w j 0 + w i 1 * w j 1) + w i 2 * w j 2) := by
    intro i j; simp only [normSq3, dot3]; congr 1 <;> ring
  let f0 : ι → ℝ := fun i => ((429 : ℝ) / 16 * w i 2^7 + (-693 : ℝ) / 16 * w i 2^5 * ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2^2) + (315 : ℝ) / 16 * w i 2^3 * ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2^2)^2 + (-35 : ℝ) / 16 * w i 2 * ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2^2)^3)
  let f1 : ι → ℝ := fun i => ((3003 : ℝ) / 16 * w i 2^6 + (-3465 : ℝ) / 16 * w i 2^4 * ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2^2) + (945 : ℝ) / 16 * w i 2^2 * ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2^2)^2 + (-35 : ℝ) / 16 * ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2^2)^3)
  let f2 : ι → ℝ := fun i => ((9009 : ℝ) / 8 * w i 2^5 + (-3465 : ℝ) / 4 * w i 2^3 * ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2^2) + (945 : ℝ) / 8 * w i 2 * ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2^2)^2)
  let f3 : ι → ℝ := fun i => ((45045 : ℝ) / 8 * w i 2^4 + (-10395 : ℝ) / 4 * w i 2^2 * ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2^2) + (945 : ℝ) / 8 * ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2^2)^2)
  let f4 : ι → ℝ := fun i => ((45045 : ℝ) / 2 * w i 2^3 + (-10395 : ℝ) / 2 * w i 2 * ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2^2))
  let f5 : ι → ℝ := fun i => ((135135 : ℝ) / 2 * w i 2^2 + (-10395 : ℝ) / 2 * ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2^2))
  let f6 : ι → ℝ := fun i => ((135135 : ℝ) * w i 2)
  let f7 : ι → ℝ := fun i => ((135135 : ℝ))
  have hsplit :
      (∑ i ∈ s, ∑ j ∈ s, c i * c j * homLeg3 7 (normSq3 (w i)) (normSq3 (w j)) (dot3 (w i) (w j))) =
        (1 : ℝ) * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f0 i * f0 j * homChebT 0 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1)))
        + (1 : ℝ) / 28 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f1 i * f1 j * homChebT 1 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1)))
        + (1 : ℝ) / 1512 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f2 i * f2 j * homChebT 2 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1)))
        + (1 : ℝ) / 75600 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f3 i * f3 j * homChebT 3 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1)))
        + (1 : ℝ) / 3326400 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f4 i * f4 j * homChebT 4 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1)))
        + (1 : ℝ) / 119750400 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f5 i * f5 j * homChebT 5 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1)))
        + (1 : ℝ) / 3113510400 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f6 i * f6 j * homChebT 6 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1)))
        + (1 : ℝ) / 43589145600 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f7 i * f7 j * homChebT 7 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1))) := by
    simp only [Finset.mul_sum]
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [hrew i j, homLeg3_reduced_7]
    dsimp only [f0, f1, f2, f3, f4, f5, f6, f7]
    ring
  rw [hsplit]
  have ht0 : 0 ≤ (1 : ℝ) * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f0 i * f0 j * homChebT 0 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1))) :=
    mul_nonneg (by positivity) (quad_reim_nonneg s c f0 0 (fun i => w i 0) (fun i => w i 1))
  have ht1 : 0 ≤ (1 : ℝ) / 28 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f1 i * f1 j * homChebT 1 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1))) :=
    mul_nonneg (by positivity) (quad_reim_nonneg s c f1 1 (fun i => w i 0) (fun i => w i 1))
  have ht2 : 0 ≤ (1 : ℝ) / 1512 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f2 i * f2 j * homChebT 2 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1))) :=
    mul_nonneg (by positivity) (quad_reim_nonneg s c f2 2 (fun i => w i 0) (fun i => w i 1))
  have ht3 : 0 ≤ (1 : ℝ) / 75600 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f3 i * f3 j * homChebT 3 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1))) :=
    mul_nonneg (by positivity) (quad_reim_nonneg s c f3 3 (fun i => w i 0) (fun i => w i 1))
  have ht4 : 0 ≤ (1 : ℝ) / 3326400 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f4 i * f4 j * homChebT 4 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1))) :=
    mul_nonneg (by positivity) (quad_reim_nonneg s c f4 4 (fun i => w i 0) (fun i => w i 1))
  have ht5 : 0 ≤ (1 : ℝ) / 119750400 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f5 i * f5 j * homChebT 5 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1))) :=
    mul_nonneg (by positivity) (quad_reim_nonneg s c f5 5 (fun i => w i 0) (fun i => w i 1))
  have ht6 : 0 ≤ (1 : ℝ) / 3113510400 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f6 i * f6 j * homChebT 6 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1))) :=
    mul_nonneg (by positivity) (quad_reim_nonneg s c f6 6 (fun i => w i 0) (fun i => w i 1))
  have ht7 : 0 ≤ (1 : ℝ) / 43589145600 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f7 i * f7 j * homChebT 7 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1))) :=
    mul_nonneg (by positivity) (quad_reim_nonneg s c f7 7 (fun i => w i 0) (fun i => w i 1))
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (ht0) ht1) ht2) ht3) ht4) ht5) ht6) ht7

theorem homLeg3_posDef_8 {ι : Type*} (s : Finset ι) (w : ι → Fin 3 → ℝ) (c : ι → ℝ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * homLeg3 8 (normSq3 (w i)) (normSq3 (w j)) (dot3 (w i) (w j)) := by
  have hrew : ∀ i j : ι,
      homLeg3 8 (normSq3 (w i)) (normSq3 (w j)) (dot3 (w i) (w j)) =
      homLeg3 8 ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2 ^ 2) ((w j 0 ^ 2 + w j 1 ^ 2) + w j 2 ^ 2)
        ((w i 0 * w j 0 + w i 1 * w j 1) + w i 2 * w j 2) := by
    intro i j; simp only [normSq3, dot3]; congr 1 <;> ring
  let f0 : ι → ℝ := fun i => ((6435 : ℝ) / 128 * w i 2^8 + (-3003 : ℝ) / 32 * w i 2^6 * ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2^2) + (3465 : ℝ) / 64 * w i 2^4 * ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2^2)^2 + (-315 : ℝ) / 32 * w i 2^2 * ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2^2)^3 + (35 : ℝ) / 128 * ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2^2)^4)
  let f1 : ι → ℝ := fun i => ((6435 : ℝ) / 16 * w i 2^7 + (-9009 : ℝ) / 16 * w i 2^5 * ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2^2) + (3465 : ℝ) / 16 * w i 2^3 * ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2^2)^2 + (-315 : ℝ) / 16 * w i 2 * ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2^2)^3)
  let f2 : ι → ℝ := fun i => ((45045 : ℝ) / 16 * w i 2^6 + (-45045 : ℝ) / 16 * w i 2^4 * ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2^2) + (10395 : ℝ) / 16 * w i 2^2 * ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2^2)^2 + (-315 : ℝ) / 16 * ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2^2)^3)
  let f3 : ι → ℝ := fun i => ((135135 : ℝ) / 8 * w i 2^5 + (-45045 : ℝ) / 4 * w i 2^3 * ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2^2) + (10395 : ℝ) / 8 * w i 2 * ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2^2)^2)
  let f4 : ι → ℝ := fun i => ((675675 : ℝ) / 8 * w i 2^4 + (-135135 : ℝ) / 4 * w i 2^2 * ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2^2) + (10395 : ℝ) / 8 * ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2^2)^2)
  let f5 : ι → ℝ := fun i => ((675675 : ℝ) / 2 * w i 2^3 + (-135135 : ℝ) / 2 * w i 2 * ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2^2))
  let f6 : ι → ℝ := fun i => ((2027025 : ℝ) / 2 * w i 2^2 + (-135135 : ℝ) / 2 * ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2^2))
  let f7 : ι → ℝ := fun i => ((2027025 : ℝ) * w i 2)
  let f8 : ι → ℝ := fun i => ((2027025 : ℝ))
  have hsplit :
      (∑ i ∈ s, ∑ j ∈ s, c i * c j * homLeg3 8 (normSq3 (w i)) (normSq3 (w j)) (dot3 (w i) (w j))) =
        (1 : ℝ) * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f0 i * f0 j * homChebT 0 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1)))
        + (1 : ℝ) / 36 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f1 i * f1 j * homChebT 1 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1)))
        + (1 : ℝ) / 2520 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f2 i * f2 j * homChebT 2 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1)))
        + (1 : ℝ) / 166320 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f3 i * f3 j * homChebT 3 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1)))
        + (1 : ℝ) / 9979200 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f4 i * f4 j * homChebT 4 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1)))
        + (1 : ℝ) / 518918400 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f5 i * f5 j * homChebT 5 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1)))
        + (1 : ℝ) / 21794572800 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f6 i * f6 j * homChebT 6 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1)))
        + (1 : ℝ) / 653837184000 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f7 i * f7 j * homChebT 7 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1)))
        + (1 : ℝ) / 10461394944000 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f8 i * f8 j * homChebT 8 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1))) := by
    simp only [Finset.mul_sum]
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [hrew i j, homLeg3_reduced_8]
    dsimp only [f0, f1, f2, f3, f4, f5, f6, f7, f8]
    ring
  rw [hsplit]
  have ht0 : 0 ≤ (1 : ℝ) * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f0 i * f0 j * homChebT 0 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1))) :=
    mul_nonneg (by positivity) (quad_reim_nonneg s c f0 0 (fun i => w i 0) (fun i => w i 1))
  have ht1 : 0 ≤ (1 : ℝ) / 36 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f1 i * f1 j * homChebT 1 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1))) :=
    mul_nonneg (by positivity) (quad_reim_nonneg s c f1 1 (fun i => w i 0) (fun i => w i 1))
  have ht2 : 0 ≤ (1 : ℝ) / 2520 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f2 i * f2 j * homChebT 2 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1))) :=
    mul_nonneg (by positivity) (quad_reim_nonneg s c f2 2 (fun i => w i 0) (fun i => w i 1))
  have ht3 : 0 ≤ (1 : ℝ) / 166320 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f3 i * f3 j * homChebT 3 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1))) :=
    mul_nonneg (by positivity) (quad_reim_nonneg s c f3 3 (fun i => w i 0) (fun i => w i 1))
  have ht4 : 0 ≤ (1 : ℝ) / 9979200 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f4 i * f4 j * homChebT 4 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1))) :=
    mul_nonneg (by positivity) (quad_reim_nonneg s c f4 4 (fun i => w i 0) (fun i => w i 1))
  have ht5 : 0 ≤ (1 : ℝ) / 518918400 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f5 i * f5 j * homChebT 5 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1))) :=
    mul_nonneg (by positivity) (quad_reim_nonneg s c f5 5 (fun i => w i 0) (fun i => w i 1))
  have ht6 : 0 ≤ (1 : ℝ) / 21794572800 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f6 i * f6 j * homChebT 6 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1))) :=
    mul_nonneg (by positivity) (quad_reim_nonneg s c f6 6 (fun i => w i 0) (fun i => w i 1))
  have ht7 : 0 ≤ (1 : ℝ) / 653837184000 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f7 i * f7 j * homChebT 7 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1))) :=
    mul_nonneg (by positivity) (quad_reim_nonneg s c f7 7 (fun i => w i 0) (fun i => w i 1))
  have ht8 : 0 ≤ (1 : ℝ) / 10461394944000 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f8 i * f8 j * homChebT 8 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1))) :=
    mul_nonneg (by positivity) (quad_reim_nonneg s c f8 8 (fun i => w i 0) (fun i => w i 1))
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (ht0) ht1) ht2) ht3) ht4) ht5) ht6) ht7) ht8

theorem homLeg3_posDef_9 {ι : Type*} (s : Finset ι) (w : ι → Fin 3 → ℝ) (c : ι → ℝ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * homLeg3 9 (normSq3 (w i)) (normSq3 (w j)) (dot3 (w i) (w j)) := by
  have hrew : ∀ i j : ι,
      homLeg3 9 (normSq3 (w i)) (normSq3 (w j)) (dot3 (w i) (w j)) =
      homLeg3 9 ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2 ^ 2) ((w j 0 ^ 2 + w j 1 ^ 2) + w j 2 ^ 2)
        ((w i 0 * w j 0 + w i 1 * w j 1) + w i 2 * w j 2) := by
    intro i j; simp only [normSq3, dot3]; congr 1 <;> ring
  let f0 : ι → ℝ := fun i => ((12155 : ℝ) / 128 * w i 2^9 + (-6435 : ℝ) / 32 * w i 2^7 * ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2^2) + (9009 : ℝ) / 64 * w i 2^5 * ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2^2)^2 + (-1155 : ℝ) / 32 * w i 2^3 * ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2^2)^3 + (315 : ℝ) / 128 * w i 2 * ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2^2)^4)
  let f1 : ι → ℝ := fun i => ((109395 : ℝ) / 128 * w i 2^8 + (-45045 : ℝ) / 32 * w i 2^6 * ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2^2) + (45045 : ℝ) / 64 * w i 2^4 * ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2^2)^2 + (-3465 : ℝ) / 32 * w i 2^2 * ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2^2)^3 + (315 : ℝ) / 128 * ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2^2)^4)
  let f2 : ι → ℝ := fun i => ((109395 : ℝ) / 16 * w i 2^7 + (-135135 : ℝ) / 16 * w i 2^5 * ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2^2) + (45045 : ℝ) / 16 * w i 2^3 * ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2^2)^2 + (-3465 : ℝ) / 16 * w i 2 * ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2^2)^3)
  let f3 : ι → ℝ := fun i => ((765765 : ℝ) / 16 * w i 2^6 + (-675675 : ℝ) / 16 * w i 2^4 * ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2^2) + (135135 : ℝ) / 16 * w i 2^2 * ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2^2)^2 + (-3465 : ℝ) / 16 * ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2^2)^3)
  let f4 : ι → ℝ := fun i => ((2297295 : ℝ) / 8 * w i 2^5 + (-675675 : ℝ) / 4 * w i 2^3 * ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2^2) + (135135 : ℝ) / 8 * w i 2 * ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2^2)^2)
  let f5 : ι → ℝ := fun i => ((11486475 : ℝ) / 8 * w i 2^4 + (-2027025 : ℝ) / 4 * w i 2^2 * ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2^2) + (135135 : ℝ) / 8 * ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2^2)^2)
  let f6 : ι → ℝ := fun i => ((11486475 : ℝ) / 2 * w i 2^3 + (-2027025 : ℝ) / 2 * w i 2 * ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2^2))
  let f7 : ι → ℝ := fun i => ((34459425 : ℝ) / 2 * w i 2^2 + (-2027025 : ℝ) / 2 * ((w i 0 ^ 2 + w i 1 ^ 2) + w i 2^2))
  let f8 : ι → ℝ := fun i => ((34459425 : ℝ) * w i 2)
  let f9 : ι → ℝ := fun i => ((34459425 : ℝ))
  have hsplit :
      (∑ i ∈ s, ∑ j ∈ s, c i * c j * homLeg3 9 (normSq3 (w i)) (normSq3 (w j)) (dot3 (w i) (w j))) =
        (1 : ℝ) * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f0 i * f0 j * homChebT 0 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1)))
        + (1 : ℝ) / 45 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f1 i * f1 j * homChebT 1 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1)))
        + (1 : ℝ) / 3960 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f2 i * f2 j * homChebT 2 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1)))
        + (1 : ℝ) / 332640 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f3 i * f3 j * homChebT 3 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1)))
        + (1 : ℝ) / 25945920 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f4 i * f4 j * homChebT 4 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1)))
        + (1 : ℝ) / 1816214400 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f5 i * f5 j * homChebT 5 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1)))
        + (1 : ℝ) / 108972864000 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f6 i * f6 j * homChebT 6 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1)))
        + (1 : ℝ) / 5230697472000 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f7 i * f7 j * homChebT 7 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1)))
        + (1 : ℝ) / 177843714048000 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f8 i * f8 j * homChebT 8 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1)))
        + (1 : ℝ) / 3201186852864000 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f9 i * f9 j * homChebT 9 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1))) := by
    simp only [Finset.mul_sum]
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [hrew i j, homLeg3_reduced_9]
    dsimp only [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9]
    ring
  rw [hsplit]
  have ht0 : 0 ≤ (1 : ℝ) * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f0 i * f0 j * homChebT 0 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1))) :=
    mul_nonneg (by positivity) (quad_reim_nonneg s c f0 0 (fun i => w i 0) (fun i => w i 1))
  have ht1 : 0 ≤ (1 : ℝ) / 45 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f1 i * f1 j * homChebT 1 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1))) :=
    mul_nonneg (by positivity) (quad_reim_nonneg s c f1 1 (fun i => w i 0) (fun i => w i 1))
  have ht2 : 0 ≤ (1 : ℝ) / 3960 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f2 i * f2 j * homChebT 2 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1))) :=
    mul_nonneg (by positivity) (quad_reim_nonneg s c f2 2 (fun i => w i 0) (fun i => w i 1))
  have ht3 : 0 ≤ (1 : ℝ) / 332640 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f3 i * f3 j * homChebT 3 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1))) :=
    mul_nonneg (by positivity) (quad_reim_nonneg s c f3 3 (fun i => w i 0) (fun i => w i 1))
  have ht4 : 0 ≤ (1 : ℝ) / 25945920 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f4 i * f4 j * homChebT 4 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1))) :=
    mul_nonneg (by positivity) (quad_reim_nonneg s c f4 4 (fun i => w i 0) (fun i => w i 1))
  have ht5 : 0 ≤ (1 : ℝ) / 1816214400 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f5 i * f5 j * homChebT 5 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1))) :=
    mul_nonneg (by positivity) (quad_reim_nonneg s c f5 5 (fun i => w i 0) (fun i => w i 1))
  have ht6 : 0 ≤ (1 : ℝ) / 108972864000 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f6 i * f6 j * homChebT 6 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1))) :=
    mul_nonneg (by positivity) (quad_reim_nonneg s c f6 6 (fun i => w i 0) (fun i => w i 1))
  have ht7 : 0 ≤ (1 : ℝ) / 5230697472000 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f7 i * f7 j * homChebT 7 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1))) :=
    mul_nonneg (by positivity) (quad_reim_nonneg s c f7 7 (fun i => w i 0) (fun i => w i 1))
  have ht8 : 0 ≤ (1 : ℝ) / 177843714048000 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f8 i * f8 j * homChebT 8 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1))) :=
    mul_nonneg (by positivity) (quad_reim_nonneg s c f8 8 (fun i => w i 0) (fun i => w i 1))
  have ht9 : 0 ≤ (1 : ℝ) / 3201186852864000 * (∑ i ∈ s, ∑ j ∈ s, c i * c j * (f9 i * f9 j * homChebT 9 ((w i 0 ^ 2 + w i 1 ^ 2) * (w j 0 ^ 2 + w j 1 ^ 2)) (w i 0 * w j 0 + w i 1 * w j 1))) :=
    mul_nonneg (by positivity) (quad_reim_nonneg s c f9 9 (fun i => w i 0) (fun i => w i 1))
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (ht0) ht1) ht2) ht3) ht4) ht5) ht6) ht7) ht8) ht9

theorem homLeg3_posDef {ι : Type*} (s : Finset ι) {k : ℕ} (hk : k ≤ 9)
    (w : ι → Fin 3 → ℝ) (c : ι → ℝ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * homLeg3 k (normSq3 (w i)) (normSq3 (w j)) (dot3 (w i) (w j)) := by
  match k with
  | 0 => exact homLeg3_posDef_0 s w c
  | 1 => exact homLeg3_posDef_1 s w c
  | 2 => exact homLeg3_posDef_2 s w c
  | 3 => exact homLeg3_posDef_3 s w c
  | 4 => exact homLeg3_posDef_4 s w c
  | 5 => exact homLeg3_posDef_5 s w c
  | 6 => exact homLeg3_posDef_6 s w c
  | 7 => exact homLeg3_posDef_7 s w c
  | 8 => exact homLeg3_posDef_8 s w c
  | 9 => exact homLeg3_posDef_9 s w c
  | k + 10 => omega

def quatProj (e u : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![e 0 * u 1 - e 1 * u 0 - e 2 * u 3 + e 3 * u 2,
    e 0 * u 2 - e 2 * u 0 - e 3 * u 1 + e 1 * u 3,
    e 0 * u 3 - e 3 * u 0 - e 1 * u 2 + e 2 * u 1]

theorem dot3_quatProj (e u v : Fin 4 → ℝ) :
    dot3 (quatProj e u) (quatProj e v) = normSq4 e * dot4 u v - dot4 e u * dot4 e v := by
  simp only [dot3, quatProj, normSq4, dot4, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem normSq3_quatProj (e u : Fin 4 → ℝ) :
    normSq3 (quatProj e u) = normSq4 e * normSq4 u - dot4 e u ^ 2 := by
  have h := dot3_quatProj e u u
  simpa only [normSq3, normSq4, sq] using h

def bvS (k : ℕ) (c1 c2 t : ℝ) : ℝ :=
  homLeg3 k (1 - c1 ^ 2) (1 - c2 ^ 2) (t - c1 * c2)

theorem bvS_posDef {ι : Type*} (s : Finset ι) {k : ℕ} (hk : k ≤ 9)
    (e : Fin 4 → ℝ) (he : normSq4 e = 1)
    (u : ι → Fin 4 → ℝ) (hu : ∀ i ∈ s, normSq4 (u i) = 1) (c : ι → ℝ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * bvS k (dot4 e (u i)) (dot4 e (u j)) (dot4 (u i) (u j)) := by
  have h := homLeg3_posDef s hk (fun i => quatProj e (u i)) c
  have heq : (∑ i ∈ s, ∑ j ∈ s, c i * c j * bvS k (dot4 e (u i)) (dot4 e (u j)) (dot4 (u i) (u j))) =
      (∑ i ∈ s, ∑ j ∈ s, c i * c j *
        homLeg3 k (normSq3 (quatProj e (u i))) (normSq3 (quatProj e (u j)))
          (dot3 (quatProj e (u i)) (quatProj e (u j)))) := by
    apply Finset.sum_congr rfl; intro i hi
    apply Finset.sum_congr rfl; intro j hj
    simp only [bvS, normSq3_quatProj, dot3_quatProj, he, hu i hi, hu j hj, one_mul]
  rw [heq]
  exact h

end SpherePacking4DC36a

end
