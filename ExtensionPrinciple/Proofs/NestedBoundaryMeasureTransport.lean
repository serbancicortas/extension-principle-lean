import ExtensionPrinciple.Proofs.CoordinateWeightedMeasureTransport
import ExtensionPrinciple.Proofs.NestedBoundaryIntegralTransport

/-! Exact smaller-boundary measure in the single fixed outer chart,
source TeX840–850. The two concrete inverse definitions are identified on the
actual smaller image by injectivity, never by an exterior trace convention. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- The literal smaller-boundary measure pushes forward with density -r_s in
the same outer chart. All coordinate conditions are supplied by source data. -/
theorem radiusCylinder_nested_boundaryMeasure_chart {D : TriangleDomain}
    {F : NullFields} {C C' : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution D F)
    (hC : Internal.IsRadiusCylinder D F C)
    (hC' : Internal.IsRadiusCylinder D F C')
    (hStart : C.a0 ≤ C'.a0) (hEnd : C'.a1 ≤ C.a1) :
    Measure.map (radiusCylinderBoundaryTime F C) (Internal.boundaryMeasure F C') =
      (volume.restrict (Set.Icc (radiusCylinderBoundaryTime F C C'.a0)
        (radiusCylinderBoundaryTime F C C'.a1))).withDensity
        (fun s => ENNReal.ofReal (nestedBoundaryDurationDensity F C C' s)) := by
  let f := radiusCylinderBoundaryTime F C
  let d := fun u => -F.nu u (C.boundary u)
  let w := fun u => -F.nu u (C'.boundary u)
  have hTime := radiusCylinder_boundaryTime_calculus hSource hC
  have hSub : Set.Icc C'.a0 C'.a1 ⊆ Set.Icc C.a0 C.a1 := by
    intro u hu
    exact ⟨hStart.trans hu.1,hu.2.trans hEnd⟩
  have hfLocal : ContinuousOn f (Set.Icc C'.a0 C'.a1) := hTime.2.1.continuousOn.mono hSub
  have hStrictLocal : StrictMonoOn f (Set.Icc C'.a0 C'.a1) := hTime.2.2.mono hSub
  have hDLocal : ∀ u ∈ Set.Icc C'.a0 C'.a1,
      HasDerivWithinAt f (d u) (Set.Icc C'.a0 C'.a1) u := by
    intro u hu
    exact (hTime.1 u (hSub hu)).mono hSub
  have hPositive : ∀ u ∈ Set.Icc C'.a0 C'.a1, 0 < d u := by
    intro u hu
    exact neg_pos.mpr (hSource.2.2.1 _ (hC.2.2 u (hSub hu)).1.1).2.1
  have hTransport := coordinate_weighted_measure_transport hC'.1 hfLocal hStrictLocal
    hDLocal hPositive w
  have hLocal := closedIntervalCoordinateInverse_properties hC'.1 hfLocal hStrictLocal
  have hGlobal := closedIntervalCoordinateInverse_properties hC.1 hTime.2.1.continuousOn hTime.2.2
  have hStartImage : f C.a0 ≤ f C'.a0 := hTime.2.2.monotoneOn
    ⟨le_rfl,hC.1.le⟩ (hSub ⟨le_rfl,hC'.1.le⟩) hStart
  have hEndImage : f C'.a1 ≤ f C.a1 := hTime.2.2.monotoneOn
    (hSub ⟨hC'.1.le,le_rfl⟩) ⟨hC.1.le,le_rfl⟩ hEnd
  have hInverseEq : ∀ y ∈ Set.Icc (f C'.a0) (f C'.a1),
      closedIntervalCoordinateInverse C'.a0 C'.a1 f y =
        radiusCylinderOutgoingTimeInverse F C y := by
    intro y hy
    have hyGlobal : y ∈ Set.Icc (f C.a0) (f C.a1) :=
      ⟨hStartImage.trans hy.1,hy.2.trans hEndImage⟩
    apply hTime.2.2.injOn (hSub (hLocal.2.1 y hy)) (hGlobal.2.1 y hyGlobal)
    exact (hLocal.2.2.2 y hy).trans (hGlobal.2.2.2 y hyGlobal).symm
  change Measure.map f ((volume.restrict (Set.Icc C'.a0 C'.a1)).withDensity
    (fun u => ENNReal.ofReal (w u))) = _
  rw [hTransport]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  rw [hInverseEq y hy]
  rfl

end ExtensionPrinciple.Proofs
