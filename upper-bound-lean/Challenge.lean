module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Order.LiminfLimsup

/-!
# Sphere Packing Density in `ℝ⁴` (`C_36a`)

Formal statement of the optimal sphere packing upper density `Δ₄` in four-dimensional
Euclidean space `ℝ⁴`, following Cohn–Elkies (2003, Appendix A) and the Tao optimization
problems catalog (`constants/36a.md`).
-/

@[expose] public section

namespace SpherePacking4DC36a

open MeasureTheory Filter

/-- Four-dimensional Euclidean space `ℝ⁴`. -/
abbrev R4 : Type := EuclideanSpace ℝ (Fin 4)

/-- A collection of centers `C ⊆ ℝ⁴` forms a packing of congruent balls of radius `r > 0`
    if distinct centers are separated by at least `2 r` (disjoint open ball interiors). -/
def IsSpherePacking4D (C : Set R4) (r : ℝ) : Prop :=
  0 < r ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 * r ≤ dist x y

/-- The union of open balls of radius `r` centered at points of `C`. -/
noncomputable def packingSet (C : Set R4) (r : ℝ) : Set R4 :=
  ⋃ x ∈ C, Metric.ball x r

/-- The upper density of a packing `(C, r)` in `ℝ⁴`:
    `limsup_{R → ∞} sup_{p ∈ ℝ⁴} vol(P ∩ B(p, R)) / vol(B(p, R))`. -/
noncomputable def packingUpperDensity (C : Set R4) (r : ℝ) : ENNReal :=
  limsup
    (fun R : ℝ =>
      ⨆ p : R4, volume (packingSet C r ∩ Metric.ball p R) / volume (Metric.ball p R))
    atTop

/-- The optimal sphere packing density `Δ₄` in `ℝ⁴`. -/
noncomputable def spherePackingDensity4D : ENNReal :=
  ⨆ (C : Set R4) (r : ℝ) (_ : IsSpherePacking4D C r), packingUpperDensity C r

/-- Certified exact rational upper bound target (`627283 / 1000000`). -/
def targetUpperBound : ℚ := 627283 / 1000000

/-- Upper bound on the optimal four-dimensional sphere packing density `Δ₄`. -/
theorem spherePackingDensity4D_upper_bound :
    spherePackingDensity4D ≤ ENNReal.ofReal (targetUpperBound : ℝ) := by
  sorry

end SpherePacking4DC36a
