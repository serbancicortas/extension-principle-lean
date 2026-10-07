import ExtensionPrinciple.Proofs.SidewaysChartFirstDerivatives

/-! Actual first derivative continuity on the stopped time triangle,
latest TeX1119–1132. All source and chart regularity is discharged internally. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

theorem source_radiusCylinder_stopped_chart_firstDerivatives_continuousOn
    {ui U : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hEnd : (U,C.boundary C.a0) ∈ Internal.cylinderPoints (originalTriangle ui) F C)
    (hEndOff : (U,C.boundary C.a0) ∈ (originalTriangle ui).offAxis) (c : ℝ) :
    ContinuousOn (fun q : Point => radiusCylinderChartShiftedScalarS F C c q.1 q.2)
        (sidewaysTimeTriangle (radiusCylinderBoundaryTime F C U)) ∧
      ContinuousOn (fun q : Point => radiusCylinderChartShiftedScalarT F C c q.1 q.2)
        (sidewaysTimeTriangle (radiusCylinderBoundaryTime F C U)) := by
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
  have hOriginal := shiftedScalarFirstDerivatives_C1On hSource c
  have hS := hOriginal.1.continuousOn.comp hMap hPoint
  have hT := hOriginal.2.continuousOn.comp hMap hPoint
  exact ⟨hS.div hRho (fun q hq => ne_of_gt (hRhoPos q hq)),
    hT.div hEntry (fun q hq => ne_of_gt (hEntryPos q hq))⟩

end ExtensionPrinciple.Proofs
