module

public import C36aUB.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring


@[expose] public section

noncomputable section

namespace SpherePacking4DC36a

open MeasureTheory Filter Topology

def IsCubicPeriodicPacking (L r₀ : ℝ) (T : Finset R4) : Prop :=
  0 < L ∧ 0 < r₀ ∧
    ∀ t₁ ∈ T, ∀ t₂ ∈ T, ∀ m : Fin 4 → ℤ,
      (t₁ ≠ t₂ ∨ m ≠ 0) →
        r₀ ≤ dist t₁ (t₂ + (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun i : Fin 4 => L * (m i : ℝ)))

def ballVol4 (ρ : ℝ) : ℝ :=
  (Real.pi ^ 2 / 2) * ρ ^ 4

theorem ballVol4_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < ballVol4 ρ := by
  unfold ballVol4
  have := Real.pi_pos
  positivity

theorem ballVol4_nonneg (ρ : ℝ) : 0 ≤ ballVol4 ρ := by
  unfold ballVol4
  have := Real.pi_pos
  positivity

def PeriodicPackingBound (r₀ U : ℝ) : Prop :=
  ∀ (L : ℝ) (T : Finset R4),
    IsCubicPeriodicPacking L r₀ T →
      (T.card : ℝ) * ballVol4 (r₀ / 2) / L ^ 4 ≤ U

theorem volume_ball_R4 (x : R4) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volume (Metric.ball x ρ) = ENNReal.ofReal (ballVol4 ρ) := by
  rw [EuclideanSpace.volume_ball]
  have hcard : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
  rw [hcard]
  have hgam : Real.Gamma (((4 : ℕ) : ℝ) / 2 + 1) = 2 := by
    have h3 : ((4 : ℕ) : ℝ) / 2 + 1 = ((2 : ℕ) : ℝ) + 1 := by norm_num
    rw [h3, Real.Gamma_nat_eq_factorial]
    norm_num
  have hsqrt4 : Real.sqrt Real.pi ^ 4 = Real.pi ^ 2 := by
    have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt (le_of_lt Real.pi_pos)
    calc Real.sqrt Real.pi ^ 4 = (Real.sqrt Real.pi ^ 2) ^ 2 := by ring
      _ = Real.pi ^ 2 := by rw [hsq]
  rw [hgam, hsqrt4, ← ENNReal.ofReal_pow hρ, ← ENNReal.ofReal_mul (pow_nonneg hρ 4)]
  congr 1
  unfold ballVol4
  ring

private def gridCube (p : R4) (h : ℝ) (k : Fin 4 → ℤ) : Set R4 :=
  {y | ∀ i : Fin 4, p i + h * (k i : ℝ) ≤ y i ∧ y i < p i + h * ((k i : ℝ) + 1)}

private def fatCube (p : R4) (h r : ℝ) (k : Fin 4 → ℤ) : Set R4 :=
  {x | ∀ i : Fin 4, p i + h * (k i : ℝ) - r < x i ∧ x i < p i + h * ((k i : ℝ) + 1) + r}

private lemma abs_coord_sub_le_dist (x y : R4) (i : Fin 4) : |x i - y i| ≤ dist x y := by
  simpa [Real.norm_eq_abs, dist_eq_norm] using PiLp.norm_apply_le (x - y) i

private lemma dist_lt_two_mul_of_coord_lt {x y : R4} {h : ℝ} (hh : 0 < h)
    (hcoord : ∀ i : Fin 4, |x i - y i| < h) : dist x y < 2 * h := by
  rw [EuclideanSpace.dist_eq]
  have hsum : (∑ i : Fin 4, dist (x i) (y i) ^ 2) < (2 * h) ^ 2 := by
    have hlt : ∀ i : Fin 4, dist (x i) (y i) ^ 2 < h ^ 2 := by
      intro i
      rw [Real.dist_eq, sq_lt_sq, abs_of_pos hh, abs_abs]
      exact hcoord i
    calc
      (∑ i : Fin 4, dist (x i) (y i) ^ 2) < ∑ _i : Fin 4, h ^ 2 :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hlt i)
      _ = (2 * h) ^ 2 := by simp; ring
  have h2h : 0 ≤ 2 * h := by positivity
  calc
    Real.sqrt (∑ i : Fin 4, dist (x i) (y i) ^ 2) < Real.sqrt ((2 * h) ^ 2) :=
      Real.sqrt_lt_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hsum
    _ = 2 * h := Real.sqrt_sq h2h

private lemma gridCube_disjoint {p : R4} {h : ℝ} (hh : 0 < h) {k₁ k₂ : Fin 4 → ℤ}
    (hne : k₁ ≠ k₂) : Disjoint (gridCube p h k₁) (gridCube p h k₂) := by
  rw [Set.disjoint_left]
  intro y hy₁ hy₂
  have hex : ∃ i : Fin 4, k₁ i ≠ k₂ i := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨i, hi⟩ := hex
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · have hstep : (k₁ i : ℝ) + 1 ≤ (k₂ i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    have h1 := (hy₁ i).2
    have h2 := (hy₂ i).1
    nlinarith
  · have hstep : (k₂ i : ℝ) + 1 ≤ (k₁ i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
    have h1 := (hy₁ i).1
    have h2 := (hy₂ i).2
    nlinarith

private lemma measurableSet_gridCube (p : R4) (h : ℝ) (k : Fin 4 → ℤ) :
    MeasurableSet (gridCube p h k) := by
  have heq : gridCube p h k =
      (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm ⁻¹'
        (Set.univ.pi (fun i : Fin 4 => Set.Ico (p i + h * (k i : ℝ)) (p i + h * ((k i : ℝ) + 1)))) := by
    ext y
    simp [gridCube, Set.mem_pi, Set.mem_Ico]
  rw [heq]
  exact (MeasurableSet.univ_pi (fun _ => measurableSet_Ico)).preimage
    (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm.measurable

private lemma volume_gridCube (p : R4) {h : ℝ} (hh : 0 ≤ h) (k : Fin 4 → ℤ) :
    volume (gridCube p h k) = ENNReal.ofReal (h ^ 4) := by
  have heq : gridCube p h k =
      WithLp.ofLp ⁻¹'
        (Set.univ.pi (fun i : Fin 4 => Set.Ico (p i + h * (k i : ℝ)) (p i + h * ((k i : ℝ) + 1)))) := by
    ext y
    simp [gridCube, Set.mem_pi, Set.mem_Ico]
  rw [heq, (PiLp.volume_preserving_ofLp (Fin 4)).measure_preimage
    (MeasurableSet.univ_pi (fun _ => measurableSet_Ico)).nullMeasurableSet]
  rw [MeasureTheory.volume_pi_pi]
  have hlen : ∀ i : Fin 4,
      volume (Set.Ico (p i + h * (k i : ℝ)) (p i + h * ((k i : ℝ) + 1))) = ENNReal.ofReal h := by
    intro i
    rw [Real.volume_Ico]
    congr 1
    ring
  simp only [hlen, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow hh]

private lemma finite_packing_inter_bounded {C : Set R4} {r : ℝ} (hpack : IsSpherePacking4D C r)
    (c : R4) (M : ℝ) : (C ∩ Metric.closedBall c M).Finite := by
  have hcomp : IsCompact (Metric.closedBall c M) := isCompact_closedBall c M
  have hr2 : 0 < r / 2 := half_pos hpack.1
  have hcov : Metric.closedBall c M ⊆ ⋃ x ∈ Metric.closedBall c M, Metric.ball x (r / 2) := by
    intro x hx
    exact Set.mem_biUnion hx (Metric.mem_ball_self hr2)
  obtain ⟨F, _, hFfin, hFcov⟩ := hcomp.elim_finite_subcover_image
    (fun x _ => Metric.isOpen_ball) hcov
  have hsub : C ∩ Metric.closedBall c M ⊆ ⋃ x ∈ F, (C ∩ Metric.ball x (r / 2)) := by
    intro y ⟨hyC, hyB⟩
    have hyF := hFcov hyB
    simp only [Set.mem_iUnion, exists_prop] at hyF ⊢
    obtain ⟨x, hxF, hyx⟩ := hyF
    exact ⟨x, hxF, hyC, hyx⟩
  refine (hFfin.biUnion fun x _ => ?_).subset hsub
  refine Set.Subsingleton.finite ?_
  intro y₁ ⟨hy₁C, hy₁B⟩ y₂ ⟨hy₂C, hy₂B⟩
  by_contra hne
  have hsep := hpack.2 y₁ hy₁C y₂ hy₂C hne
  have htri : dist y₁ y₂ < r := by
    calc dist y₁ y₂ ≤ dist y₁ x + dist x y₂ := dist_triangle y₁ x y₂
      _ = dist y₁ x + dist y₂ x := by rw [dist_comm x y₂]
      _ < r / 2 + r / 2 := add_lt_add (Metric.mem_ball.mp hy₁B) (Metric.mem_ball.mp hy₂B)
      _ = r := add_halves r
  linarith [hpack.1]

private def gridIndexFinset (R h : ℝ) : Finset (Fin 4 → ℤ) :=
  let N : ℤ := Int.ceil (R / h) + 1
  Fintype.piFinset (fun _ : Fin 4 => Finset.Icc (-N) N)

private lemma mem_gridIndexFinset_of_inter {p : R4} {R h : ℝ} (hh : 0 < h)
    {k : Fin 4 → ℤ} (hne : (gridCube p h k ∩ Metric.ball p R).Nonempty) :
    k ∈ gridIndexFinset R h := by
  obtain ⟨y, hyQ, hyB⟩ := hne
  simp only [gridIndexFinset, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  have hdist : |y i - p i| < R := lt_of_le_of_lt (abs_coord_sub_le_dist y p i) (Metric.mem_ball.mp hyB)
  have hlo : -R < y i - p i := (abs_lt.mp hdist).1
  have hhi : y i - p i < R := (abs_lt.mp hdist).2
  have hQ1 : h * (k i : ℝ) ≤ y i - p i := by linarith [(hyQ i).1]
  have hQ2 : y i - p i < h * ((k i : ℝ) + 1) := by linarith [(hyQ i).2]
  have hceil : R / h ≤ (Int.ceil (R / h) : ℝ) := Int.le_ceil (R / h)
  constructor
  · have hlt : -((Int.ceil (R / h) : ℝ) + 1) < (k i : ℝ) + 1 := by
      have hdiv : -(R / h) < (k i : ℝ) + 1 := by
        rw [← neg_div, div_lt_iff₀ hh]
        nlinarith
      linarith
    have : -(Int.ceil (R / h) + 1) ≤ k i := by
      have hltZ : -(Int.ceil (R / h) + 1) < k i + 1 := by exact_mod_cast hlt
      omega
    exact this
  · have hlt : (k i : ℝ) < (Int.ceil (R / h) : ℝ) + 1 := by
      have hdiv : (k i : ℝ) < R / h := by
        rw [lt_div_iff₀ hh]
        linarith
      linarith
    have hltZ : k i < Int.ceil (R / h) + 1 := by exact_mod_cast hlt
    omega

private lemma volume_packing_inter_gridCube_le {C : Set R4} {r r₀ U : ℝ}
    (hpack : IsSpherePacking4D C r) (hr₀ : 0 < r₀)
    (hper : PeriodicPackingBound r₀ U) (p : R4) {h : ℝ} (hh : 0 < h) (k : Fin 4 → ℤ) :
    volume (packingSet C r ∩ gridCube p h k) ≤ ENNReal.ofReal (U * (h + 4 * r) ^ 4) := by
  have hr : 0 < r := hpack.1
  let c₀ : R4 := (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun i => p i + h * (k i : ℝ))
  have hfat_sub : C ∩ fatCube p h r k ⊆ C ∩ Metric.closedBall c₀ (2 * (h + r)) := by
    intro x ⟨hxC, hxF⟩
    refine ⟨hxC, ?_⟩
    rw [Metric.mem_closedBall]
    apply le_of_lt
    apply dist_lt_two_mul_of_coord_lt (by positivity : 0 < h + r)
    intro i
    have hc₀ : c₀ i = p i + h * (k i : ℝ) := rfl
    rw [hc₀, abs_lt]
    constructor <;> linarith [(hxF i).1, (hxF i).2]
  have hfin : (C ∩ fatCube p h r k).Finite :=
    (finite_packing_inter_bounded hpack c₀ (2 * (h + r))).subset hfat_sub
  let F : Finset R4 := hfin.toFinset
  have hcov : packingSet C r ∩ gridCube p h k ⊆ ⋃ x ∈ F, Metric.ball x r := by
    intro y ⟨hyP, hyQ⟩
    simp only [packingSet, Set.mem_iUnion, exists_prop] at hyP
    obtain ⟨x, hxC, hyx⟩ := hyP
    have hxF : x ∈ F := by
      rw [Set.Finite.mem_toFinset]
      refine ⟨hxC, fun i => ?_⟩
      have hd : |x i - y i| < r :=
        lt_of_le_of_lt (abs_coord_sub_le_dist x y i) (by rw [dist_comm]; exact Metric.mem_ball.mp hyx)
      constructor <;> linarith [(abs_lt.mp hd).1, (abs_lt.mp hd).2, (hyQ i).1, (hyQ i).2]
    exact Set.mem_biUnion hxF hyx
  let s : ℝ := r₀ / (2 * r)
  have hs : 0 < s := by positivity
  let L : ℝ := s * (h + 4 * r)
  have hL : 0 < L := by positivity
  let T : Finset R4 := F.image (fun x => s • x)
  have hT_card : T.card = F.card := by
    apply Finset.card_image_of_injective
    intro x₁ x₂ hsm
    exact smul_right_injective R4 (ne_of_gt hs) hsm
  have hT_per : IsCubicPeriodicPacking L r₀ T := by
    refine ⟨hL, hr₀, ?_⟩
    intro t₁ ht₁ t₂ ht₂ m hne
    rw [Finset.mem_image] at ht₁ ht₂
    obtain ⟨x₁, hx₁, rfl⟩ := ht₁
    obtain ⟨x₂, hx₂, rfl⟩ := ht₂
    rw [Set.Finite.mem_toFinset] at hx₁ hx₂
    by_cases hm : m = 0
    · subst hm
      have hxne : x₁ ≠ x₂ := by
        intro heq
        rcases hne with h1 | h2
        · exact h1 (by rw [heq])
        · exact h2 rfl
      have hsep := hpack.2 x₁ hx₁.1 x₂ hx₂.1 hxne
      have hzero : (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun i : Fin 4 => L * ((0 : Fin 4 → ℤ) i : ℝ)) = 0 := by
        ext i; simp
      rw [hzero, add_zero, dist_smul₀, Real.norm_of_nonneg (le_of_lt hs)]
      have hsr : s * (2 * r) = r₀ := by
        dsimp only [s]; field_simp [ne_of_gt hr]
      nlinarith
    · have hex : ∃ i : Fin 4, m i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hm (funext hall)
      obtain ⟨i, hi⟩ := hex
      have hmi : (1 : ℝ) ≤ |(m i : ℝ)| := by
        have h1 : (1 : ℤ) ≤ |m i| := Int.one_le_abs hi
        exact_mod_cast h1
      have hdiff : |x₁ i - x₂ i| < h + 2 * r := by
        rw [abs_lt]
        constructor <;> linarith [(hx₁.2 i).1, (hx₁.2 i).2, (hx₂.2 i).1, (hx₂.2 i).2]
      have hsd : |s * x₁ i - s * x₂ i| < s * (h + 2 * r) := by
        rw [← mul_sub, abs_mul, abs_of_pos hs]
        exact mul_lt_mul_of_pos_left hdiff hs
      have hcoord := abs_coord_sub_le_dist (s • x₁)
        (s • x₂ + (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun j : Fin 4 => L * (m j : ℝ))) i
      have hshift : (s • x₂ + (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun j : Fin 4 => L * (m j : ℝ))) i =
          s * x₂ i + L * (m i : ℝ) := rfl
      have hsmul : (s • x₁) i = s * x₁ i := rfl
      rw [hshift, hsmul] at hcoord
      have htri : L * |(m i : ℝ)| - |s * x₁ i - s * x₂ i| ≤
          |s * x₁ i - (s * x₂ i + L * (m i : ℝ))| := by
        have hrew : s * x₁ i - (s * x₂ i + L * (m i : ℝ)) =
            (s * x₁ i - s * x₂ i) - L * (m i : ℝ) := by ring
        rw [hrew, abs_sub_comm (s * x₁ i - s * x₂ i) (L * (m i : ℝ))]
        have h1 := abs_sub_abs_le_abs_sub (L * (m i : ℝ)) (s * x₁ i - s * x₂ i)
        rw [abs_mul, abs_of_pos hL] at h1
        linarith
      have hLm : L ≤ L * |(m i : ℝ)| := by nlinarith
      have hgap : L - s * (h + 2 * r) = r₀ := by
        dsimp only [L, s]; field_simp [ne_of_gt hr]; ring
      linarith
  have hbound_per := hper L T hT_per
  rw [hT_card] at hbound_per
  have hreal_bound : (F.card : ℝ) * ballVol4 r ≤ U * (h + 4 * r) ^ 4 := by
    have hvol_scale : ballVol4 (r₀ / 2) = s ^ 4 * ballVol4 r := by
      unfold ballVol4; dsimp only [s]; field_simp [ne_of_gt hr]
    have hL4 : L ^ 4 = s ^ 4 * (h + 4 * r) ^ 4 := by dsimp only [L]; ring
    rw [hvol_scale, hL4] at hbound_per
    have hs4 : 0 < s ^ 4 := pow_pos hs 4
    have hh4 : 0 < (h + 4 * r) ^ 4 := by positivity
    rw [div_le_iff₀ (mul_pos hs4 hh4)] at hbound_per
    nlinarith
  calc
    volume (packingSet C r ∩ gridCube p h k)
      ≤ volume (⋃ x ∈ F, Metric.ball x r) := measure_mono hcov
    _ ≤ ∑ x ∈ F, volume (Metric.ball x r) := measure_biUnion_finset_le F (fun x => Metric.ball x r)
    _ = ∑ _x ∈ F, ENNReal.ofReal (ballVol4 r) := by
          apply Finset.sum_congr rfl; intro x _
          exact volume_ball_R4 x (le_of_lt hr)
    _ = ENNReal.ofReal ((F.card : ℝ) * ballVol4 r) := by
          rw [Finset.sum_const, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (U * (h + 4 * r) ^ 4) := ENNReal.ofReal_le_ofReal hreal_bound

private lemma ball_density_le_of_periodic {C : Set R4} {r r₀ U : ℝ}
    (hpack : IsSpherePacking4D C r) (hr₀ : 0 < r₀) (hU : 0 ≤ U)
    (hper : PeriodicPackingBound r₀ U) (p : R4) {R : ℝ} (hR : 1 ≤ R) :
    volume (packingSet C r ∩ Metric.ball p R) / volume (Metric.ball p R) ≤
      ENNReal.ofReal (U * (1 + 4 * r / Real.sqrt R) ^ 4 * (1 + 2 / Real.sqrt R) ^ 4) := by
  classical
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  let h : ℝ := Real.sqrt R
  have hh : 0 < h := Real.sqrt_pos.mpr hRpos
  let K : Finset (Fin 4 → ℤ) :=
    (gridIndexFinset R h).filter (fun k => (gridCube p h k ∩ Metric.ball p R).Nonempty)
  have hcovB : packingSet C r ∩ Metric.ball p R ⊆
      ⋃ k ∈ K, (packingSet C r ∩ gridCube p h k) := by
    intro y ⟨hyP, hyB⟩
    let k : Fin 4 → ℤ := fun i => ⌊(y i - p i) / h⌋
    have hyQ : y ∈ gridCube p h k := by
      intro i
      have h1 : (k i : ℝ) ≤ (y i - p i) / h := Int.floor_le _
      have h2 : (y i - p i) / h < (k i : ℝ) + 1 := Int.lt_floor_add_one _
      rw [le_div_iff₀ hh] at h1
      rw [div_lt_iff₀ hh] at h2
      constructor <;> linarith
    have hkK : k ∈ K := by
      rw [Finset.mem_filter]
      exact ⟨mem_gridIndexFinset_of_inter hh ⟨y, hyQ, hyB⟩, ⟨y, hyQ, hyB⟩⟩
    exact Set.mem_biUnion hkK ⟨hyP, hyQ⟩
  have hsubB : (⋃ k ∈ K, gridCube p h k) ⊆ Metric.ball p (R + 2 * h) := by
    intro y hy
    simp only [Set.mem_iUnion, exists_prop] at hy
    obtain ⟨k, hkK, hyQ⟩ := hy
    obtain ⟨z, hzQ, hzB⟩ := (Finset.mem_filter.mp hkK).2
    rw [Metric.mem_ball] at hzB ⊢
    have hyz : dist y z < 2 * h := by
      apply dist_lt_two_mul_of_coord_lt hh
      intro i
      rw [abs_lt]
      constructor <;> linarith [(hyQ i).1, (hyQ i).2, (hzQ i).1, (hzQ i).2]
    linarith [dist_triangle y z p]
  have hvol_cubes : (K.card : ENNReal) * ENNReal.ofReal (h ^ 4) ≤
      volume (Metric.ball p (R + 2 * h)) := by
    have hdisj : Set.PairwiseDisjoint (K : Set (Fin 4 → ℤ)) (fun k => gridCube p h k) := by
      intro k₁ _ k₂ _ hne
      exact gridCube_disjoint hh hne
    have hsum : volume (⋃ k ∈ K, gridCube p h k) = ∑ k ∈ K, volume (gridCube p h k) :=
      measure_biUnion_finset hdisj (fun k _ => measurableSet_gridCube p h k)
    calc
      (K.card : ENNReal) * ENNReal.ofReal (h ^ 4)
        = ∑ _k ∈ K, ENNReal.ofReal (h ^ 4) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ k ∈ K, volume (gridCube p h k) := by
            apply Finset.sum_congr rfl; intro k _
            exact (volume_gridCube p (le_of_lt hh) k).symm
      _ = volume (⋃ k ∈ K, gridCube p h k) := hsum.symm
      _ ≤ volume (Metric.ball p (R + 2 * h)) := measure_mono hsubB
  have hfactor : ENNReal.ofReal (U * (h + 4 * r) ^ 4) =
      ENNReal.ofReal (U * (1 + 4 * r / h) ^ 4) * ENNReal.ofReal (h ^ 4) := by
    rw [← ENNReal.ofReal_mul (by have := hpack.1; positivity)]
    congr 1
    field_simp [ne_of_gt hh]
  have hnum : volume (packingSet C r ∩ Metric.ball p R) ≤
      ENNReal.ofReal (U * (1 + 4 * r / h) ^ 4) * volume (Metric.ball p (R + 2 * h)) := by
    calc
      volume (packingSet C r ∩ Metric.ball p R)
        ≤ volume (⋃ k ∈ K, (packingSet C r ∩ gridCube p h k)) := measure_mono hcovB
      _ ≤ ∑ k ∈ K, volume (packingSet C r ∩ gridCube p h k) :=
            measure_biUnion_finset_le K (fun k => packingSet C r ∩ gridCube p h k)
      _ ≤ ∑ _k ∈ K, ENNReal.ofReal (U * (h + 4 * r) ^ 4) :=
            Finset.sum_le_sum (fun k _ => volume_packing_inter_gridCube_le hpack hr₀ hper p hh k)
      _ = (K.card : ENNReal) * ENNReal.ofReal (U * (h + 4 * r) ^ 4) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal (U * (1 + 4 * r / h) ^ 4) *
            ((K.card : ENNReal) * ENNReal.ofReal (h ^ 4)) := by
            rw [hfactor]; ring
      _ ≤ ENNReal.ofReal (U * (1 + 4 * r / h) ^ 4) * volume (Metric.ball p (R + 2 * h)) :=
            mul_le_mul_of_nonneg_left hvol_cubes zero_le
  have hvolR : volume (Metric.ball p R) = ENNReal.ofReal (ballVol4 R) :=
    volume_ball_R4 p (le_of_lt hRpos)
  have hvolR2 : volume (Metric.ball p (R + 2 * h)) = ENNReal.ofReal (ballVol4 (R + 2 * h)) :=
    volume_ball_R4 p (by positivity)
  have hratio : ballVol4 (R + 2 * h) / ballVol4 R = (1 + 2 / h) ^ 4 := by
    unfold ballVol4
    have hsq : R = h ^ 2 := (Real.sq_sqrt (le_of_lt hRpos)).symm
    have hpi : Real.pi ^ 2 / 2 ≠ 0 := ne_of_gt (by have := Real.pi_pos; positivity)
    have hneh : h ≠ 0 := ne_of_gt hh
    rw [hsq]
    field_simp [hpi, hneh]
  calc
    volume (packingSet C r ∩ Metric.ball p R) / volume (Metric.ball p R)
      ≤ (ENNReal.ofReal (U * (1 + 4 * r / h) ^ 4) * volume (Metric.ball p (R + 2 * h))) /
          volume (Metric.ball p R) := ENNReal.div_le_div_right hnum _
    _ = ENNReal.ofReal (U * (1 + 4 * r / h) ^ 4) *
          (ENNReal.ofReal (ballVol4 (R + 2 * h)) / ENNReal.ofReal (ballVol4 R)) := by
          rw [hvolR, hvolR2, mul_div_assoc]
    _ = ENNReal.ofReal (U * (1 + 4 * r / h) ^ 4) * ENNReal.ofReal ((1 + 2 / h) ^ 4) := by
          rw [← ENNReal.ofReal_div_of_pos (ballVol4_pos hRpos), hratio]
    _ = ENNReal.ofReal (U * (1 + 4 * r / h) ^ 4 * (1 + 2 / h) ^ 4) := by
          rw [← ENNReal.ofReal_mul (by have := hpack.1; positivity)]

theorem periodic_implies_packingUpperDensity_le {C : Set R4} {r r₀ U : ℝ}
    (hpack : IsSpherePacking4D C r) (hr₀ : 0 < r₀) (hU : 0 ≤ U)
    (hper : PeriodicPackingBound r₀ U) :
    packingUpperDensity C r ≤ ENNReal.ofReal U := by
  let g : ℝ → ENNReal := fun R =>
    ENNReal.ofReal (U * (1 + 4 * r / Real.sqrt R) ^ 4 * (1 + 2 / Real.sqrt R) ^ 4)
  have hle : (fun R : ℝ =>
      ⨆ p : R4, volume (packingSet C r ∩ Metric.ball p R) / volume (Metric.ball p R)) ≤ᶠ[atTop] g := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R hR
    exact iSup_le (fun p => ball_density_le_of_periodic hpack hr₀ hU hper p hR)
  have hsqrt : Tendsto Real.sqrt atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr (fun b => ⟨max b 0 ^ 2, fun x hx => by
      calc b ≤ max b 0 := le_max_left _ _
        _ = Real.sqrt (max b 0 ^ 2) := (Real.sqrt_sq (le_max_right _ _)).symm
        _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hx⟩)
  have h1 : Tendsto (fun R : ℝ => 4 * r / Real.sqrt R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsqrt
  have h2 : Tendsto (fun R : ℝ => 2 / Real.sqrt R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsqrt
  have hlim_real : Tendsto
      (fun R : ℝ => U * (1 + 4 * r / Real.sqrt R) ^ 4 * (1 + 2 / Real.sqrt R) ^ 4)
      atTop (𝓝 U) := by
    have ha : Tendsto (fun R : ℝ => (1 + 4 * r / Real.sqrt R) ^ 4) atTop (𝓝 ((1 + 0 : ℝ) ^ 4)) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).add h1).pow 4
    have hb : Tendsto (fun R : ℝ => (1 + 2 / Real.sqrt R) ^ 4) atTop (𝓝 ((1 + 0 : ℝ) ^ 4)) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).add h2).pow 4
    have h := ((tendsto_const_nhds (x := U)).mul ha).mul hb
    simpa using h
  have hlim : Tendsto g atTop (𝓝 (ENNReal.ofReal U)) :=
    (ENNReal.continuous_ofReal.tendsto U).comp hlim_real
  unfold packingUpperDensity
  calc
    limsup (fun R : ℝ =>
        ⨆ p : R4, volume (packingSet C r ∩ Metric.ball p R) / volume (Metric.ball p R)) atTop
      ≤ limsup g atTop := limsup_le_limsup hle
    _ = ENNReal.ofReal U := hlim.limsup_eq

theorem periodic_implies_spherePackingDensity4D_le (r₀ U : ℝ)
    (hr₀ : 0 < r₀) (hU : 0 ≤ U) (hper : PeriodicPackingBound r₀ U) :
    spherePackingDensity4D ≤ ENNReal.ofReal U := by
  unfold spherePackingDensity4D
  exact iSup_le fun _ => iSup_le fun _ => iSup_le fun hpack =>
    periodic_implies_packingUpperDensity_le hpack hr₀ hU hper

end SpherePacking4DC36a

end
