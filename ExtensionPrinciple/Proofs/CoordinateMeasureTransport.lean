import ExtensionPrinciple.Proofs.ClosedCoordinateInverse
import ExtensionPrinciple.Proofs.CylinderChartNormalization
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! Exact positive-density measure substitution for the fixed boundary chart,
source TeX824–850. The generic coordinate assumptions are discharged internally
by the source-facing boundary-time construction. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- A strictly increasing positive-derivative coordinate pushes its weighted
Lebesgue measure to ordinary Lebesgue measure on its exact closed image. -/
theorem coordinate_positiveDensity_measure_transport {a b : ℝ} {f d : ℝ → ℝ}
    (hab : a < b) (hf : ContinuousOn f (Set.Icc a b))
    (hStrict : StrictMonoOn f (Set.Icc a b))
    (hD : ∀ x ∈ Set.Icc a b, HasDerivWithinAt f (d x) (Set.Icc a b) x)
    (hPositive : ∀ x ∈ Set.Icc a b, 0 < d x) :
    Measure.map f ((volume.restrict (Set.Icc a b)).withDensity
      (fun x => ENNReal.ofReal (d x))) = volume.restrict (Set.Icc (f a) (f b)) := by
  have hJacobian := map_withDensity_abs_det_fderiv_eq_addHaar
    (μ := volume) (f' := fun x => ContinuousLinearMap.toSpanSingleton ℝ (d x))
    measurableSet_Icc.nullMeasurableSet
    (fun x hx => hD x hx) hStrict.injOn
  have hDensity : (volume.restrict (Set.Icc a b)).withDensity
      (fun x => ENNReal.ofReal |(ContinuousLinearMap.toSpanSingleton ℝ (d x)).det|) =
      (volume.restrict (Set.Icc a b)).withDensity (fun x => ENNReal.ofReal (d x)) := by
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [ContinuousLinearMap.det_toSpanSingleton, abs_of_pos (hPositive x hx)]
  rw [hDensity] at hJacobian
  rw [hf.image_Icc_of_monotoneOn hab.le hStrict.monotoneOn] at hJacobian
  exact hJacobian

/-- The actual invariant outer boundary measure becomes ds on the exact
normalized chart interval, without any added measurability hypothesis. -/
theorem radiusCylinder_boundaryMeasure_chart {D : TriangleDomain} {F : NullFields}
    {C : Internal.RadiusCylinder} (hSource : Internal.SourceSolution D F)
    (hC : Internal.IsRadiusCylinder D F C) :
    Measure.map (radiusCylinderBoundaryTime F C) (Internal.boundaryMeasure F C) =
      volume.restrict (Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1)) := by
  have hTime := radiusCylinder_boundaryTime_calculus hSource hC
  have hPositive : ∀ u ∈ Set.Icc C.a0 C.a1, 0 < -F.nu u (C.boundary u) := by
    intro u hu
    exact neg_pos.mpr (hSource.2.2.1 _ (hC.2.2 u hu).1.1).2.1
  have hMap := coordinate_positiveDensity_measure_transport hC.1 hTime.2.1.continuousOn
    hTime.2.2 hTime.1 hPositive
  rw [(radiusCylinder_chart_boundary_normalization hSource hC).1] at hMap
  exact hMap

end ExtensionPrinciple.Proofs
