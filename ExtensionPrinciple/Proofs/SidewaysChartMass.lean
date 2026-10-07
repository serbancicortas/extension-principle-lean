import ExtensionPrinciple.Proofs.SidewaysChartRatesContinuity
import ExtensionPrinciple.Proofs.CylinderChartScalarTransport

/-! Source mass transported to the stopped characteristic chart,
latest TeX 902–903,1143–1148. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

/-- Hawking mass in the fixed P07 characteristic chart. -/
def radiusCylinderChartMass (F : NullFields) (C : Internal.RadiusCylinder)
    (s t : ℝ) : ℝ :=
  F.m (radiusCylinderOutgoingTimeInverse F C s)
    (radiusCylinderIncomingTimeInverse F C t)

/-- The actual chart mass is continuous on the stopped closed time triangle;
its certified source image remains off-axis throughout this region. -/
theorem source_radiusCylinder_stopped_chartMass_continuousOn
    {ui U : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hEnd : (U,C.boundary C.a0) ∈ Internal.cylinderPoints (originalTriangle ui) F C)
    (hEndOff : (U,C.boundary C.a0) ∈ (originalTriangle ui).offAxis) :
    ContinuousOn (fun q : Point => radiusCylinderChartMass F C q.1 q.2)
      (sidewaysTimeTriangle (radiusCylinderBoundaryTime F C U)) := by
  let I := sidewaysTimeTriangle (radiusCylinderBoundaryTime F C U)
  have hStop := source_radiusCylinder_stopped_time_triangle hSource hC hEnd hEndOff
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
  change ContinuousOn
    ((fun p : Point => F.m p.1 p.2) ∘ radiusCylinderChartInverse F C) I
  exact hSource.2.1.2.1.comp hMap hPoint

/-- The source massV primitive law transports to the actual incoming chart
slice. Its derivative is expressed in the normalized incoming rate and the
source scalar ratio, only at certified off-axis chart points. -/
theorem radiusCylinder_chartMass_partialDerivative
    {D : TriangleDomain} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution D F)
    (hC : Internal.IsRadiusCylinder D F C) :
    ∀ s t, (s,t) ∈ radiusCylinderChartPoints D F C →
      (radiusCylinderOutgoingTimeInverse F C s,
        radiusCylinderIncomingTimeInverse F C t) ∈ D.offAxis →
      HasDerivWithinAt (fun y => radiusCylinderChartMass F C s y)
        (radiusCylinderIncomingRate F C
            (radiusCylinderOutgoingTimeInverse F C s)
            (radiusCylinderIncomingTimeInverse F C t) *
          (1 - mu F (radiusCylinderOutgoingTimeInverse F C s)
            (radiusCylinderIncomingTimeInverse F C t)) / 2 *
          (scalarRatio F (radiusCylinderOutgoingTimeInverse F C s)
            (radiusCylinderIncomingTimeInverse F C t)) ^ 2)
        (radiusCylinderChartTSlice D F C s) t := by
  have hInvCalc := radiusCylinder_coordinate_inverse_calculus hSource hC
  have hMassV : MassVLaw D F := by
    rcases hSource.2.2.2 with ⟨_, _, _, _, _, _, _, h, _, _⟩
    exact h
  have hInverseProperties := radiusCylinder_coordinate_inverse_properties hSource hC
  intro s t hq hOff
  change s ∈ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1) ∧
    t ∈ Set.Icc (radiusCylinderIncomingTimeExtension F C C.a0)
      (radiusCylinderBoundaryTime F C C.a1) ∧
    (radiusCylinderOutgoingTimeInverse F C s,
      radiusCylinderIncomingTimeInverse F C t) ∈ Internal.cylinderPoints D F C at hq
  rcases hq with ⟨hs, ht, hOld⟩
  let u := radiusCylinderOutgoingTimeInverse F C s
  let v := radiusCylinderIncomingTimeInverse F C t
  have hTSubset : radiusCylinderChartTSlice D F C s ⊆
      Set.Icc (radiusCylinderIncomingTimeExtension F C C.a0)
        (radiusCylinderBoundaryTime F C C.a1) := by
    intro y hy
    change (s,y) ∈ radiusCylinderChartPoints D F C at hy
    change _ ∧ y ∈ Set.Icc (radiusCylinderIncomingTimeExtension F C C.a0)
      (radiusCylinderBoundaryTime F C C.a1) ∧ _ at hy
    exact hy.2.1
  have hTMaps : Set.MapsTo (radiusCylinderIncomingTimeInverse F C)
      (radiusCylinderChartTSlice D F C s) (D.vSlice u) := by
    intro y hy
    change (s,y) ∈ radiusCylinderChartPoints D F C at hy
    change _ ∧ _ ∧
      (radiusCylinderOutgoingTimeInverse F C s,
        radiusCylinderIncomingTimeInverse F C y) ∈ Internal.cylinderPoints D F C at hy
    change (radiusCylinderOutgoingTimeInverse F C s,
      radiusCylinderIncomingTimeInverse F C y) ∈ D.points
    exact hy.2.2.1
  have hInnerT := (hInvCalc.2.1 t ht).mono hTSubset
  have hOuterT := hMassV (u,v) hOff
  have hCompT := hOuterT.comp t hInnerT hTMaps
  have hLambdaPos : 0 < F.lambda u v := (hSource.2.2.1 (u,v) hOld.1).1
  have hDensityPos : 0 < radiusCylinderEntryDensityExtension F C v :=
    ((radiusCylinder_incomingTime_extension_properties hSource hC).2.1 v
      (hInverseProperties.2.2.2.1 t ht).2).2
  have hChartDerivative :
      (1 - mu F u v) * F.theta u v ^ 2 / (2 * F.lambda u v) *
          (radiusCylinderEntryDensityExtension F C v)⁻¹ =
        radiusCylinderIncomingRate F C u v * (1 - mu F u v) / 2 *
          (scalarRatio F u v) ^ 2 := by
    dsimp [radiusCylinderIncomingRate, scalarRatio]
    field_simp [ne_of_gt hLambdaPos, ne_of_gt hDensityPos]
  convert hCompT using 1
  · simp [radiusCylinderChartMass, Function.comp_def, u]
  · simpa [u, v] using hChartDerivative.symm

end ExtensionPrinciple.Proofs
