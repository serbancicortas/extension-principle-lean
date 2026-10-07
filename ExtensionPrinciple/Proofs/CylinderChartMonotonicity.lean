import ExtensionPrinciple.Proofs.CylinderChartNormalization
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Monotonicity and exact endpoint ranges of the concrete P07 time labels.

Source: latest TeX 824–850. The earlier incoming label is the explicit P07k
primitive, whose derivative is the constructed positive density. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

/-- The extended incoming label is strictly increasing on its earlier
half-line and is negative strictly before the first entry label. -/
theorem radiusCylinder_incomingTimeExtension_strictMono {D : TriangleDomain}
    {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution D F)
    (hC : Internal.IsRadiusCylinder D F C) :
    StrictMonoOn (radiusCylinderIncomingTimeExtension F C)
      (Set.Iic (C.boundary C.a1)) ∧
    (∀ v < C.boundary C.a0,
      radiusCylinderIncomingTimeExtension F C v < 0) := by
  let a := C.boundary C.a0
  let b := C.boundary C.a1
  let densityExt := radiusCylinderEntryDensityExtension F C
  let timeExt := radiusCylinderIncomingTimeExtension F C
  have hEntry := radiusCylinder_incomingTime_extension_properties hSource hC
  have hStrict : StrictMonoOn timeExt (Set.Iic b) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (D := Set.Iic b)
      (f' := densityExt) (convex_Iic b) hEntry.2.2.continuousOn ?_ ?_
    · intro v hv
      have hvIic := interior_subset hv
      exact (hEntry.2.1 v hvIic).1.mono
        (interior_subset : interior (Set.Iic b) ⊆ Set.Iic b)
    · intro v hv
      exact (hEntry.2.1 v (interior_subset hv)).2
  have hab : a < b := by
    exact (radiusCylinder_boundary_label_inverse hSource hC).1
      ⟨le_rfl, hC.1.le⟩ ⟨hC.1.le, le_rfl⟩ hC.1
  have hNorm := radiusCylinder_chart_boundary_normalization hSource hC
  have hStart : timeExt a = 0 := by
    have h := (hNorm.2.2 C.a0 ⟨le_rfl, hC.1.le⟩).1
    rw [hNorm.1] at h
    simpa [timeExt, a] using h
  have hNegative : ∀ v < a, timeExt v < 0 := by
    intro v hv
    have hvIic : v ∈ Set.Iic b := le_trans hv.le hab.le
    have haIic : a ∈ Set.Iic b := hab.le
    have hlt := hStrict hvIic haIic hv
    simpa [hStart] using hlt
  exact ⟨hStrict, hNegative⟩

/-- The boundary-time coordinate and its extended incoming counterpart both
map their actual closed label intervals onto the same interval `[0,T]`. -/
theorem radiusCylinder_chart_time_ranges {D : TriangleDomain}
    {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution D F)
    (hC : Internal.IsRadiusCylinder D F C) :
    Set.image (radiusCylinderBoundaryTime F C) (Set.Icc C.a0 C.a1) =
      Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1) ∧
    Set.image (radiusCylinderIncomingTimeExtension F C)
        (Set.Icc (C.boundary C.a0) (C.boundary C.a1)) =
      Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1) := by
  let a := C.boundary C.a0
  let b := C.boundary C.a1
  let J := Set.Icc a b
  let timeExt := radiusCylinderIncomingTimeExtension F C
  have hBoundaryTime := radiusCylinder_boundaryTime_calculus hSource hC
  have hNorm := radiusCylinder_chart_boundary_normalization hSource hC
  have hImageS : Set.image (radiusCylinderBoundaryTime F C)
      (Set.Icc C.a0 C.a1) =
        Set.Icc (radiusCylinderBoundaryTime F C C.a0)
          (radiusCylinderBoundaryTime F C C.a1) :=
    hBoundaryTime.2.1.continuousOn.image_Icc_of_monotoneOn hC.1.le
      hBoundaryTime.2.2.monotoneOn
  rw [hNorm.1] at hImageS

  have hIncoming := radiusCylinder_incomingTimeExtension_strictMono hSource hC
  have hEntryProps := radiusCylinder_incomingTime_extension_properties hSource hC
  have hab : a < b := by
    exact (radiusCylinder_boundary_label_inverse hSource hC).1
      ⟨le_rfl, hC.1.le⟩ ⟨hC.1.le, le_rfl⟩ hC.1
  have hJsubset : J ⊆ Set.Iic b := by
    intro v hv
    exact hv.2
  have hImageT : Set.image timeExt J = Set.Icc (timeExt a) (timeExt b) :=
    (hEntryProps.2.2.continuousOn.mono hJsubset).image_Icc_of_monotoneOn
      hab.le (hIncoming.1.mono hJsubset).monotoneOn
  have hStart : timeExt a = 0 := by
    have h := (hNorm.2.2 C.a0 ⟨le_rfl, hC.1.le⟩).1
    rw [hNorm.1] at h
    simpa [timeExt, a] using h
  have hEnd : timeExt b = radiusCylinderBoundaryTime F C C.a1 := by
    have h := (hNorm.2.2 C.a1 ⟨hC.1.le, le_rfl⟩).1
    simpa [timeExt, b] using h
  rw [hStart, hEnd] at hImageT
  exact ⟨hImageS, hImageT⟩

end ExtensionPrinciple.Proofs
