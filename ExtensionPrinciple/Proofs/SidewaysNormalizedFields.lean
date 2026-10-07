import ExtensionPrinciple.Proofs.SidewaysStoppedChart
import ExtensionPrinciple.Proofs.SidewaysWavePotential
import ExtensionPrinciple.Proofs.CylinderCoordinateInverseCalculus

/-! Concrete source fields on the stopped normalized time triangle,
latest TeX824–850,908–910,1119–1132. The normalized potential is the
original potential divided by both positive chart densities. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- The actual shifted scalar pulled back by the fixed characteristic chart. -/
def radiusCylinderChartShiftedScalar (F : NullFields) (C : Internal.RadiusCylinder)
    (c s t : ℝ) : ℝ :=
  Internal.shiftedScalar F c (radiusCylinderOutgoingTimeInverse F C s)
    (radiusCylinderIncomingTimeInverse F C t)

/-- The actual normalized mixed-wave potential, with both Jacobian factors. -/
def radiusCylinderChartWavePotential (F : NullFields) (C : Internal.RadiusCylinder)
    (s t : ℝ) : ℝ :=
  sidewaysWavePotential0 F (radiusCylinderOutgoingTimeInverse F C s)
    (radiusCylinderIncomingTimeInverse F C t)/
      ((-F.nu (radiusCylinderOutgoingTimeInverse F C s)
        (C.boundary (radiusCylinderOutgoingTimeInverse F C s)))*
        radiusCylinderEntryDensityExtension F C (radiusCylinderIncomingTimeInverse F C t))

/-- The normalized potential is exactly the source formula in terms of
the normalized incoming and outgoing radius rates. -/
theorem radiusCylinderChartWavePotential_eq_rates (F : NullFields)
    (C : Internal.RadiusCylinder) (s t : ℝ) :
    radiusCylinderChartWavePotential F C s t =
      -(mu F (radiusCylinderOutgoingTimeInverse F C s)
          (radiusCylinderIncomingTimeInverse F C t)*
        radiusCylinderOutgoingRate F C (radiusCylinderOutgoingTimeInverse F C s)
          (radiusCylinderIncomingTimeInverse F C t)*
        radiusCylinderIncomingRate F C (radiusCylinderOutgoingTimeInverse F C s)
          (radiusCylinderIncomingTimeInverse F C t))/
        ((1-mu F (radiusCylinderOutgoingTimeInverse F C s)
          (radiusCylinderIncomingTimeInverse F C t))*
          (radiusCylinderChartRadius F C s t)^2) := by
  simp only [radiusCylinderChartWavePotential,sidewaysWavePotential0,
    radiusCylinderOutgoingRate,radiusCylinderIncomingRate,radiusCylinderChartRadius,
    div_eq_mul_inv,mul_inv_rev]
  ring

/-- Actual source regularity and the certified stopped chart produce the
continuity of Ψ,V and the nonnegative kernel on the whole closed triangle. -/
theorem source_radiusCylinder_stopped_chart_fields
    {ui U : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hEnd : (U,C.boundary C.a0) ∈ Internal.cylinderPoints (originalTriangle ui) F C)
    (hEndOff : (U,C.boundary C.a0) ∈ (originalTriangle ui).offAxis) (c : ℝ) :
    ContinuousOn (fun q : Point => radiusCylinderChartShiftedScalar F C c q.1 q.2)
        (sidewaysTimeTriangle (radiusCylinderBoundaryTime F C U)) ∧
      ContinuousOn (fun q : Point => radiusCylinderChartWavePotential F C q.1 q.2)
        (sidewaysTimeTriangle (radiusCylinderBoundaryTime F C U)) ∧
      ∀ q ∈ sidewaysTimeTriangle (radiusCylinderBoundaryTime F C U),
        0 ≤ radiusCylinderChartWavePotential F C q.1 q.2 := by
  let I := sidewaysTimeTriangle (radiusCylinderBoundaryTime F C U)
  have hStop := source_radiusCylinder_stopped_time_triangle hSource hC hEnd hEndOff
  have hProps := radiusCylinder_coordinate_inverse_properties hSource hC
  have hCalc := radiusCylinder_coordinate_inverse_calculus hSource hC
  have hOut : ContinuousOn (fun q : Point => radiusCylinderOutgoingTimeInverse F C q.1) I :=
    hCalc.1.2.continuousOn.comp continuousOn_fst (fun q hq => (hStop.2 q hq).2.1.1)
  have hIn : ContinuousOn (fun q : Point => radiusCylinderIncomingTimeInverse F C q.2) I :=
    hCalc.2.2.continuousOn.comp continuousOn_snd (fun q hq => (hStop.2 q hq).2.1.2.1)
  have hMap : ContinuousOn (radiusCylinderChartInverse F C) I := hOut.prodMk hIn
  have hOff : ∀ q ∈ I, radiusCylinderChartInverse F C q ∈ (originalTriangle ui).offAxis :=
    fun q hq => (hStop.2 q hq).2.2.1
  have hPoint : ∀ q ∈ I, radiusCylinderChartInverse F C q ∈ (originalTriangle ui).points :=
    fun q hq => (hOff q hq).1
  have hRadius := hSource.2.1.1.comp hMap hPoint
  have hPhi := hSource.1.2.2.1.continuousOn.comp hMap hPoint
  have hPsi : ContinuousOn (fun q : Point => radiusCylinderChartShiftedScalar F C c q.1 q.2) I :=
    hRadius.mul (hPhi.sub continuousOn_const)
  have hV0 := (source_sidewaysWavePotential0_continuousOn_original_offAxis hSource).comp hMap hOff
  have hOutRange : ∀ q ∈ I, radiusCylinderOutgoingTimeInverse F C q.1 ∈ Set.Icc C.a0 C.a1 :=
    fun q hq => hProps.2.1.2.1 q.1 (hStop.2 q hq).2.1.1
  have hInUpper : ∀ q ∈ I, radiusCylinderIncomingTimeInverse F C q.2 ≤ C.boundary C.a1 :=
    fun q hq => (hProps.2.2.2.1 q.2 (hStop.2 q hq).2.1.2.1).2
  have hRho := (radiusCylinder_trace_continuousOn hSource hC
    hSource.1.2.1.continuousOn).neg.comp hOut hOutRange
  have hEntry := (radiusCylinder_entryDensityExtension_continuousOn hSource hC).comp hIn hInUpper
  have hRhoPos : ∀ q ∈ I, 0 < -F.nu (radiusCylinderOutgoingTimeInverse F C q.1)
      (C.boundary (radiusCylinderOutgoingTimeInverse F C q.1)) := by
    intro q hq
    exact neg_pos.mpr (hSource.2.2.1 _ (hC.2.2 _ (hOutRange q hq)).1.1).2.1
  have hEntryPos : ∀ q ∈ I,
      0 < radiusCylinderEntryDensityExtension F C (radiusCylinderIncomingTimeInverse F C q.2) :=
    fun q hq => ((radiusCylinder_incomingTime_extension_properties hSource hC).2.1
      _ (hInUpper q hq)).2
  have hV : ContinuousOn (fun q : Point => radiusCylinderChartWavePotential F C q.1 q.2) I :=
    hV0.div (hRho.mul hEntry) (fun q hq => ne_of_gt (mul_pos (hRhoPos q hq) (hEntryPos q hq)))
  refine ⟨hPsi,hV,?_⟩
  intro q hq
  exact div_nonneg (source_sidewaysWavePotential0_nonneg_original_offAxis hSource (hOff q hq))
    (mul_pos (hRhoPos q hq) (hEntryPos q hq)).le

end ExtensionPrinciple.Proofs
