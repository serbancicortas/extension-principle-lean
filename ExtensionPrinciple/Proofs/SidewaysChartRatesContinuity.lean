import ExtensionPrinciple.Proofs.SidewaysNormalizedFields

/-! Continuity of the actual normalized incoming rate and shifted radial
scalar on a stopped source cylinder, latest TeX831–844,895,1134–1140. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

/-- The actual incoming rate and shifted radial scalar are continuous on the
whole stopped time triangle; the incoming rate is strictly positive there. -/
theorem source_radiusCylinder_stopped_chart_rates_continuousOn
    {ui U : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hEnd : (U,C.boundary C.a0) ∈ Internal.cylinderPoints (originalTriangle ui) F C)
    (hEndOff : (U,C.boundary C.a0) ∈ (originalTriangle ui).offAxis) (c : ℝ) :
    ContinuousOn
        (fun q : Point => radiusCylinderIncomingRate F C
          (radiusCylinderOutgoingTimeInverse F C q.1)
          (radiusCylinderIncomingTimeInverse F C q.2))
        (sidewaysTimeTriangle (radiusCylinderBoundaryTime F C U)) ∧
      ContinuousOn
        (fun q : Point => alphaRatio F
          (radiusCylinderOutgoingTimeInverse F C q.1)
          (radiusCylinderIncomingTimeInverse F C q.2) - c)
        (sidewaysTimeTriangle (radiusCylinderBoundaryTime F C U)) ∧
      ∀ q ∈ sidewaysTimeTriangle (radiusCylinderBoundaryTime F C U),
        0 < radiusCylinderIncomingRate F C
          (radiusCylinderOutgoingTimeInverse F C q.1)
          (radiusCylinderIncomingTimeInverse F C q.2) := by
  let I := sidewaysTimeTriangle (radiusCylinderBoundaryTime F C U)
  have hStop := source_radiusCylinder_stopped_time_triangle hSource hC hEnd hEndOff
  have hProps := radiusCylinder_coordinate_inverse_properties hSource hC
  have hCalc := radiusCylinder_coordinate_inverse_calculus hSource hC
  have hOut : ContinuousOn
      (fun q : Point => radiusCylinderOutgoingTimeInverse F C q.1) I :=
    hCalc.1.2.continuousOn.comp continuousOn_fst
      (fun q hq => (hStop.2 q hq).2.1.1)
  have hIn : ContinuousOn
      (fun q : Point => radiusCylinderIncomingTimeInverse F C q.2) I :=
    hCalc.2.2.continuousOn.comp continuousOn_snd
      (fun q hq => (hStop.2 q hq).2.1.2.1)
  have hMap : ContinuousOn (radiusCylinderChartInverse F C) I := hOut.prodMk hIn
  have hOff : ∀ q ∈ I,
      radiusCylinderChartInverse F C q ∈ (originalTriangle ui).offAxis :=
    fun q hq => (hStop.2 q hq).2.2.1
  have hPoint : ∀ q ∈ I,
      radiusCylinderChartInverse F C q ∈ (originalTriangle ui).points :=
    fun q hq => (hOff q hq).1
  have hInUpper : ∀ q ∈ I,
      radiusCylinderIncomingTimeInverse F C q.2 ≤ C.boundary C.a1 :=
    fun q hq => (hProps.2.2.2.1 q.2 (hStop.2 q hq).2.1.2.1).2
  have hLambda : ContinuousOn
      (fun q : Point => F.lambda
        (radiusCylinderOutgoingTimeInverse F C q.1)
        (radiusCylinderIncomingTimeInverse F C q.2)) I := by
    change ContinuousOn
      ((fun p : Point => F.lambda p.1 p.2) ∘ radiusCylinderChartInverse F C) I
    exact hSource.1.1.continuousOn.comp hMap hPoint
  have hEntry : ContinuousOn
      (fun q : Point => radiusCylinderEntryDensityExtension F C
        (radiusCylinderIncomingTimeInverse F C q.2)) I :=
    (radiusCylinder_entryDensityExtension_continuousOn hSource hC).comp hIn hInUpper
  have hRateContinuous : ContinuousOn
      (fun q : Point => radiusCylinderIncomingRate F C
        (radiusCylinderOutgoingTimeInverse F C q.1)
        (radiusCylinderIncomingTimeInverse F C q.2)) I := by
    change ContinuousOn
      (fun q : Point => F.lambda
        (radiusCylinderOutgoingTimeInverse F C q.1)
        (radiusCylinderIncomingTimeInverse F C q.2) /
        radiusCylinderEntryDensityExtension F C
          (radiusCylinderIncomingTimeInverse F C q.2)) I
    exact hLambda.div hEntry (fun q hq => ne_of_gt
      (((radiusCylinder_incomingTime_extension_properties hSource hC).2.1
        _ (hInUpper q hq)).2))
  have hAlpha : ContinuousOn
      (fun q : Point => alphaRatio F
        (radiusCylinderOutgoingTimeInverse F C q.1)
        (radiusCylinderIncomingTimeInverse F C q.2)) I := by
    change ContinuousOn
      ((fun p : Point => alphaRatio F p.1 p.2) ∘ radiusCylinderChartInverse F C) I
    exact (source_ratios_C1On hSource).2.continuousOn.comp hMap hPoint
  have hShiftedScalar : ContinuousOn
      (fun q : Point => alphaRatio F
        (radiusCylinderOutgoingTimeInverse F C q.1)
        (radiusCylinderIncomingTimeInverse F C q.2) - c) I := by
    exact hAlpha.sub continuousOn_const
  have hRatePositive : ∀ q ∈ I,
      0 < radiusCylinderIncomingRate F C
        (radiusCylinderOutgoingTimeInverse F C q.1)
        (radiusCylinderIncomingTimeInverse F C q.2) := by
    intro q hq
    have hLambdaPositive :=
      (hSource.2.2.1 _ (hPoint q hq)).1
    have hEntryPositive :=
      ((radiusCylinder_incomingTime_extension_properties hSource hC).2.1
        _ (hInUpper q hq)).2
    exact div_pos hLambdaPositive hEntryPositive
  exact ⟨hRateContinuous, hShiftedScalar, hRatePositive⟩

end ExtensionPrinciple.Proofs
