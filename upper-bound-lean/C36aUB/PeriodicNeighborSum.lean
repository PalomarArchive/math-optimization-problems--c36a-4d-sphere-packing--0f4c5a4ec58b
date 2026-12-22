module

public import C36aUB.JointMasterTheorem
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring


@[expose] public section

noncomputable section

namespace SpherePacking4DC36a

open scoped BigOperators

private lemma sum_diag_add_offdiag {ι : Type*} [DecidableEq ι] (s : Finset ι) (g : ι → ι → ℝ) :
    (∑ v ∈ s, ∑ w ∈ s, g v w) =
      (∑ v ∈ s, g v v) + ∑ v ∈ s, ∑ w ∈ s.erase v, g v w := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro v hv
  exact (Finset.add_sum_erase s (g v) hv).symm

private lemma sum_ite_subset {ι : Type*} [DecidableEq ι] {S_in S_R : Finset ι}
    (hsub : S_in ⊆ S_R) (g : ι → ℝ) :
    (∑ u ∈ S_R, if u ∈ S_in then g u else 0) = ∑ u ∈ S_in, g u := by
  rw [← Finset.sum_filter]
  congr 1
  ext u
  simp only [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩

private lemma sum_offdiag_ite_subset {ι : Type*} [DecidableEq ι] {S_in S_R : Finset ι}
    (hsub : S_in ⊆ S_R) (g : ι → ι → ℝ) :
    (∑ u ∈ S_R, ∑ v ∈ S_R.erase u, if u ∈ S_in ∧ v ∈ S_in then g u v else 0) =
      ∑ u ∈ S_in, ∑ v ∈ S_in.erase u, g u v := by
  have h1 : ∀ u ∈ S_R,
      (∑ v ∈ S_R.erase u, if u ∈ S_in ∧ v ∈ S_in then g u v else 0) =
        if u ∈ S_in then ∑ v ∈ S_in.erase u, g u v else 0 := by
    intro u _
    split_ifs with hu
    · have hsum_eq : (∑ v ∈ S_R.erase u, if u ∈ S_in ∧ v ∈ S_in then g u v else 0) =
          ∑ v ∈ S_R.erase u, if v ∈ S_in then g u v else 0 := by
        apply Finset.sum_congr rfl; intro v _
        simp [hu]
      rw [hsum_eq, ← Finset.sum_filter]
      congr 1
      ext v
      simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hsub h.2⟩, h.2⟩⟩
    · apply Finset.sum_eq_zero; intro v _
      split_ifs with hcond
      · exact absurd hcond.1 hu
      · rfl
  rw [Finset.sum_congr rfl h1]
  exact sum_ite_subset hsub (fun u => ∑ v ∈ S_in.erase u, g u v)

theorem per_center_sum_le {ι : Type*} [DecidableEq ι]
    (S_R S_in : Finset ι) (hsub : S_in ⊆ S_R)
    (f₂ : ι → ℝ)
    (F3_00 : ℝ) (F3_0u : ι → ℝ) (F3_uv : ι → ι → ℝ)
    (h3pt : 0 ≤ F3_00 + 2 * (∑ u ∈ S_R, F3_0u u) + (∑ u ∈ S_R, F3_uv u u) +
      ∑ u ∈ S_R, ∑ v ∈ S_R.erase u, F3_uv u v)
    (χ : ι → ℝ) (hχ : ∀ u ∈ S_in, 0 ≤ χ u)
    (F00 : ℝ) (b_lin : ι → ι → ℝ) (K_bv : ι → ι → ι → ℝ)
    (hK_diag_sym : ∀ u v, K_bv u v v = K_bv v u u)
    (h4pt : ∀ u ∈ S_in,
      0 ≤ F00 + 2 * (∑ v ∈ S_in.erase u, χ v * b_lin u v) +
        ∑ v ∈ S_in.erase u, ∑ w ∈ S_in.erase u, χ v * χ w * K_bv u v w)
    (hC2 : ∀ u ∈ S_R,
      f₂ u + 2 * F3_0u u + F3_uv u u + (if u ∈ S_in then χ u * F00 else 0) ≤ 0)
    (hPair : ∀ u ∈ S_R, ∀ v ∈ S_R.erase u,
      F3_uv u v +
        (if u ∈ S_in ∧ v ∈ S_in then
          χ u * χ v * (2 * b_lin u v + ((χ u + χ v) / 2) * K_bv u v v)
        else 0) ≤ 0)
    (hBV3 : ∀ u ∈ S_in, ∀ v ∈ S_in, ∀ w ∈ S_in, u ≠ v → u ≠ w → v ≠ w →
      K_bv u v w + K_bv v w u + K_bv w u v ≤ 0) :
    (∑ u ∈ S_R, f₂ u) ≤ F3_00 := by
  have h4_sum :
      0 ≤ (∑ u ∈ S_in, χ u * F00) +
        (∑ u ∈ S_in, ∑ v ∈ S_in.erase u,
          χ u * χ v * (2 * b_lin u v + ((χ u + χ v) / 2) * K_bv u v v)) +
        (∑ u ∈ S_in, ∑ v ∈ S_in.erase u, ∑ w ∈ (S_in.erase u).erase v,
          χ u * χ v * χ w * K_bv u v w) := by
    have hraw : 0 ≤ ∑ u ∈ S_in, χ u * (F00 + 2 * (∑ v ∈ S_in.erase u, χ v * b_lin u v) +
        ∑ v ∈ S_in.erase u, ∑ w ∈ S_in.erase u, χ v * χ w * K_bv u v w) :=
      Finset.sum_nonneg (fun u hu => mul_nonneg (hχ u hu) (h4pt u hu))
    have hsplit :
        (∑ u ∈ S_in, χ u * (F00 + 2 * (∑ v ∈ S_in.erase u, χ v * b_lin u v) +
          ∑ v ∈ S_in.erase u, ∑ w ∈ S_in.erase u, χ v * χ w * K_bv u v w)) =
        (∑ u ∈ S_in, χ u * F00) +
        (∑ u ∈ S_in, ∑ v ∈ S_in.erase u, 2 * χ u * χ v * b_lin u v) +
        (∑ u ∈ S_in, ∑ v ∈ S_in.erase u, χ u * (χ v * χ v * K_bv u v v)) +
        (∑ u ∈ S_in, ∑ v ∈ S_in.erase u, ∑ w ∈ (S_in.erase u).erase v,
          χ u * χ v * χ w * K_bv u v w) := by
      have hterm : ∀ u ∈ S_in,
          χ u * (F00 + 2 * (∑ v ∈ S_in.erase u, χ v * b_lin u v) +
            ∑ v ∈ S_in.erase u, ∑ w ∈ S_in.erase u, χ v * χ w * K_bv u v w) =
          χ u * F00 +
          (∑ v ∈ S_in.erase u, 2 * χ u * χ v * b_lin u v) +
          (∑ v ∈ S_in.erase u, χ u * (χ v * χ v * K_bv u v v)) +
          (∑ v ∈ S_in.erase u, ∑ w ∈ (S_in.erase u).erase v, χ u * χ v * χ w * K_bv u v w) := by
        intro u _
        rw [sum_diag_add_offdiag (S_in.erase u) (fun v w => χ v * χ w * K_bv u v w)]
        rw [mul_add, mul_add, mul_add]
        have hlin : χ u * (2 * ∑ v ∈ S_in.erase u, χ v * b_lin u v) =
            ∑ v ∈ S_in.erase u, 2 * χ u * χ v * b_lin u v := by
          rw [← mul_assoc, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro v _; ring
        have hdiag : χ u * (∑ v ∈ S_in.erase u, χ v * χ v * K_bv u v v) =
            ∑ v ∈ S_in.erase u, χ u * (χ v * χ v * K_bv u v v) := Finset.mul_sum _ _ _
        have hoff : χ u * (∑ v ∈ S_in.erase u, ∑ w ∈ (S_in.erase u).erase v, χ v * χ w * K_bv u v w) =
            ∑ v ∈ S_in.erase u, ∑ w ∈ (S_in.erase u).erase v, χ u * χ v * χ w * K_bv u v w := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro v _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro w _; ring
        rw [hlin, hdiag, hoff]
        ring
      rw [Finset.sum_congr rfl hterm]
      simp only [Finset.sum_add_distrib]
    rw [hsplit] at hraw
    rw [sum_offdiag_bv_sym S_in χ (fun u v => K_bv u v v) hK_diag_sym] at hraw
    have hcomb :
        (∑ u ∈ S_in, ∑ v ∈ S_in.erase u, 2 * χ u * χ v * b_lin u v) +
        (∑ u ∈ S_in, ∑ v ∈ S_in.erase u, χ u * χ v * ((χ u + χ v) / 2) * K_bv u v v) =
        ∑ u ∈ S_in, ∑ v ∈ S_in.erase u,
          χ u * χ v * (2 * b_lin u v + ((χ u + χ v) / 2) * K_bv u v v) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro u _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro v _; ring
    linarith
  have h3_nonpos :
      (∑ u ∈ S_in, ∑ v ∈ S_in.erase u, ∑ w ∈ (S_in.erase u).erase v,
        χ u * χ v * χ w * K_bv u v w) ≤ 0 :=
    sum_distinct_triples_nonpos S_in χ hχ K_bv hBV3
  have hC2_sum :
      (∑ u ∈ S_R, f₂ u) + 2 * (∑ u ∈ S_R, F3_0u u) + (∑ u ∈ S_R, F3_uv u u) +
        (∑ u ∈ S_in, χ u * F00) ≤ 0 := by
    rw [← sum_ite_subset hsub (fun u => χ u * F00), Finset.mul_sum]
    have hmerge :
        (∑ u ∈ S_R, f₂ u) + (∑ u ∈ S_R, 2 * F3_0u u) + (∑ u ∈ S_R, F3_uv u u) +
          (∑ u ∈ S_R, if u ∈ S_in then χ u * F00 else 0) =
        ∑ u ∈ S_R, (f₂ u + 2 * F3_0u u + F3_uv u u + (if u ∈ S_in then χ u * F00 else 0)) := by
      simp only [Finset.sum_add_distrib]
    rw [hmerge]
    exact Finset.sum_nonpos hC2
  have hPair_sum :
      (∑ u ∈ S_R, ∑ v ∈ S_R.erase u, F3_uv u v) +
        (∑ u ∈ S_in, ∑ v ∈ S_in.erase u,
          χ u * χ v * (2 * b_lin u v + ((χ u + χ v) / 2) * K_bv u v v)) ≤ 0 := by
    rw [← sum_offdiag_ite_subset hsub
      (fun u v => χ u * χ v * (2 * b_lin u v + ((χ u + χ v) / 2) * K_bv u v v))]
    have hmerge :
        (∑ u ∈ S_R, ∑ v ∈ S_R.erase u, F3_uv u v) +
          (∑ u ∈ S_R, ∑ v ∈ S_R.erase u,
            if u ∈ S_in ∧ v ∈ S_in then
              χ u * χ v * (2 * b_lin u v + ((χ u + χ v) / 2) * K_bv u v v)
            else 0) =
        ∑ u ∈ S_R, ∑ v ∈ S_R.erase u,
          (F3_uv u v +
            if u ∈ S_in ∧ v ∈ S_in then
              χ u * χ v * (2 * b_lin u v + ((χ u + χ v) / 2) * K_bv u v v)
            else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro u _
      rw [← Finset.sum_add_distrib]
    rw [hmerge]
    exact Finset.sum_nonpos (fun u hu => Finset.sum_nonpos (fun v hv => hPair u hu v hv))
  linarith

theorem periodic_density_of_per_center {r₀ f2_0 F3_00 fhat0 U : ℝ}
    (hfhat0 : 0 < fhat0) (hU : 0 ≤ U)
    (hU_bound : ballVol4 (r₀ / 2) * (f2_0 + F3_00) / fhat0 ≤ U)
    (hper_poisson : ∀ (L : ℝ) (T : Finset R4), IsCubicPeriodicPacking L r₀ T →
      (T.card : ℝ) ^ 2 / L ^ 4 * fhat0 ≤ (T.card : ℝ) * (f2_0 + F3_00)) :
    PeriodicPackingBound r₀ U := by
  intro L T hpack
  have hL : 0 < L := hpack.1
  by_cases hT0 : T.card = 0
  · simp [hT0, hU]
  · have hTpos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT0)
    have hpois := hper_poisson L T hpack
    have hN_le : (T.card : ℝ) / L ^ 4 ≤ (f2_0 + F3_00) / fhat0 := by
      have h1 : (T.card : ℝ) * ((T.card : ℝ) / L ^ 4 * fhat0) ≤ (T.card : ℝ) * (f2_0 + F3_00) := by
        linarith [show (T.card : ℝ) * ((T.card : ℝ) / L ^ 4 * fhat0) = (T.card : ℝ) ^ 2 / L ^ 4 * fhat0 by ring]
      have h2 : (T.card : ℝ) / L ^ 4 * fhat0 ≤ f2_0 + F3_00 := le_of_mul_le_mul_left h1 hTpos
      rwa [le_div_iff₀ hfhat0]
    have hvol_nn : 0 ≤ ballVol4 (r₀ / 2) := ballVol4_nonneg (r₀ / 2)
    calc
      (T.card : ℝ) * ballVol4 (r₀ / 2) / L ^ 4
        = ballVol4 (r₀ / 2) * ((T.card : ℝ) / L ^ 4) := by ring
      _ ≤ ballVol4 (r₀ / 2) * ((f2_0 + F3_00) / fhat0) := mul_le_mul_of_nonneg_left hN_le hvol_nn
      _ = ballVol4 (r₀ / 2) * (f2_0 + F3_00) / fhat0 := by ring
      _ ≤ U := hU_bound

end SpherePacking4DC36a

end
