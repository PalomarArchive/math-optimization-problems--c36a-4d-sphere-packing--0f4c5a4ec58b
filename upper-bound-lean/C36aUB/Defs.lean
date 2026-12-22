module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Order.LiminfLimsup


@[expose] public section

namespace SpherePacking4DC36a

open MeasureTheory Filter

abbrev R4 : Type := EuclideanSpace ℝ (Fin 4)

def IsSpherePacking4D (C : Set R4) (r : ℝ) : Prop :=
  0 < r ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 * r ≤ dist x y

noncomputable def packingSet (C : Set R4) (r : ℝ) : Set R4 :=
  ⋃ x ∈ C, Metric.ball x r

noncomputable def packingUpperDensity (C : Set R4) (r : ℝ) : ENNReal :=
  limsup
    (fun R : ℝ =>
      ⨆ p : R4, volume (packingSet C r ∩ Metric.ball p R) / volume (Metric.ball p R))
    atTop

noncomputable def spherePackingDensity4D : ENNReal :=
  ⨆ (C : Set R4) (r : ℝ) (_ : IsSpherePacking4D C r), packingUpperDensity C r

def targetUpperBound : ℚ := 627283 / 1000000

end SpherePacking4DC36a
