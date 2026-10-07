import ExtensionPrinciple.Proofs.SmallMassVolterraRegion
import ExtensionPrinciple.Proofs.CylinderCoordinateInverseCalculus
import ExtensionPrinciple.Proofs.SidewaysNormalizedFields
import ExtensionPrinciple.Proofs.SidewaysWavePotential

/-! Source regularity on the literal small-mass Volterra region,
latest TeX 58–117, 824–850, and 1261–1326. Positive chart radius keeps every
inverse image off the regular axis; no stopped-ray endpoint is used. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

/-- The inverse chart, source fields, and normalized rates are continuous on
the actual entered small-mass region. Its positive-radius condition also
certifies that every inverse image lies in the original off-axis source. -/
theorem source_smallMassVolterraRegion_fields_continuousOn
    {ui K b0 : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hb0 : 0 < b0) (c : ℝ) :
    ContinuousOn (radiusCylinderChartInverse F C)
        (smallMassVolterraRegion ui F C K b0) ∧
      (∀ q ∈ smallMassVolterraRegion ui F C K b0,
        radiusCylinderChartInverse F C q ∈ (originalTriangle ui).offAxis) ∧
      ContinuousOn (fun q : Point => radiusCylinderChartRadius F C q.1 q.2)
        (smallMassVolterraRegion ui F C K b0) ∧
      ContinuousOn (fun q : Point => radiusCylinderChartShiftedScalar F C c q.1 q.2)
        (smallMassVolterraRegion ui F C K b0) ∧
      ContinuousOn (fun q : Point => radiusCylinderChartWavePotential F C q.1 q.2)
        (smallMassVolterraRegion ui F C K b0) ∧
      ContinuousOn (fun q : Point => radiusCylinderOutgoingRate F C
        (radiusCylinderOutgoingTimeInverse F C q.1)
        (radiusCylinderIncomingTimeInverse F C q.2))
        (smallMassVolterraRegion ui F C K b0) ∧
      ContinuousOn (fun q : Point => radiusCylinderIncomingRate F C
        (radiusCylinderOutgoingTimeInverse F C q.1)
        (radiusCylinderIncomingTimeInverse F C q.2))
        (smallMassVolterraRegion ui F C K b0) := by
  let R := smallMassVolterraRegion ui F C K b0
  have hChart : ∀ q ∈ R, q ∈ radiusCylinderChartPoints (originalTriangle ui) F C :=
    fun q hq => hq.1
  have hInverseCalc := radiusCylinder_coordinate_inverse_calculus hSource hC
  have hOut : ContinuousOn
      (fun q : Point => radiusCylinderOutgoingTimeInverse F C q.1) R :=
    hInverseCalc.1.2.continuousOn.comp continuousOn_fst
      (fun q hq => (hChart q hq).1)
  have hIn : ContinuousOn
      (fun q : Point => radiusCylinderIncomingTimeInverse F C q.2) R :=
    hInverseCalc.2.2.continuousOn.comp continuousOn_snd
      (fun q hq => (hChart q hq).2.1)
  have hMap : ContinuousOn (radiusCylinderChartInverse F C) R := by
    change ContinuousOn
      (fun q : Point => (radiusCylinderOutgoingTimeInverse F C q.1,
        radiusCylinderIncomingTimeInverse F C q.2)) R
    exact hOut.prodMk hIn
  have hPoint : ∀ q ∈ R,
      radiusCylinderChartInverse F C q ∈ (originalTriangle ui).points :=
    fun q hq => ((hChart q hq).2.2).1
  have hOff : ∀ q ∈ R,
      radiusCylinderChartInverse F C q ∈ (originalTriangle ui).offAxis := by
    intro q hq
    let p := radiusCylinderChartInverse F C q
    have hCoords := (originalTriangle_mem_iff ui p).mp (hPoint q hq)
    have hRadiusLower : b0 ≤ F.r p.1 p.2 := by
      change b0 ≤ radiusCylinderChartRadius F C q.1 q.2
      exact hq.2.2
    have hStrict : p.1 < p.2 := by
      by_contra hNot
      have hAxisEq : p.1 = p.2 := le_antisymm hCoords.2.1 (le_of_not_gt hNot)
      have hAxisPoint : (p.1,p.1) ∈ (originalTriangle ui).points :=
        (originalTriangle_mem_iff ui (p.1,p.1)).mpr
          ⟨hCoords.1,le_rfl,hCoords.2.2.1,hCoords.2.2.1.le⟩
      have hAxisRadius := hSource.2.1.2.2.2.1 p.1 hAxisPoint
      rw [hAxisEq.symm] at hRadiusLower
      linarith only [hRadiusLower,hAxisRadius.1,hb0]
    exact (originalTriangle_offAxis_mem_iff ui p).mpr
      ⟨hCoords.1,hStrict,hCoords.2.2.2⟩
  have hRadius : ContinuousOn
      (fun q : Point => radiusCylinderChartRadius F C q.1 q.2) R := by
    change ContinuousOn
      ((fun p : Point => F.r p.1 p.2) ∘ radiusCylinderChartInverse F C) R
    exact hSource.2.1.1.comp hMap hPoint
  have hPhi : ContinuousOn
      (fun q : Point => F.phi
        (radiusCylinderOutgoingTimeInverse F C q.1)
        (radiusCylinderIncomingTimeInverse F C q.2)) R := by
    change ContinuousOn
      ((fun p : Point => F.phi p.1 p.2) ∘ radiusCylinderChartInverse F C) R
    exact hSource.1.2.2.1.continuousOn.comp hMap hPoint
  have hShifted : ContinuousOn
      (fun q : Point => radiusCylinderChartShiftedScalar F C c q.1 q.2) R := by
    change ContinuousOn
      (fun q : Point => F.r
        (radiusCylinderOutgoingTimeInverse F C q.1)
        (radiusCylinderIncomingTimeInverse F C q.2) *
        (F.phi (radiusCylinderOutgoingTimeInverse F C q.1)
          (radiusCylinderIncomingTimeInverse F C q.2) - c)) R
    exact hRadius.mul (hPhi.sub continuousOn_const)
  have hWave0 : ContinuousOn
      (fun q : Point => sidewaysWavePotential0 F
        (radiusCylinderOutgoingTimeInverse F C q.1)
        (radiusCylinderIncomingTimeInverse F C q.2)) R :=
    (source_sidewaysWavePotential0_continuousOn_original_offAxis hSource).comp hMap hOff
  have hInverseProperties := radiusCylinder_coordinate_inverse_properties hSource hC
  have hOutRange : ∀ q ∈ R,
      radiusCylinderOutgoingTimeInverse F C q.1 ∈ Set.Icc C.a0 C.a1 := by
    intro q hq
    exact hInverseProperties.2.1.2.1 q.1 (hChart q hq).1
  have hInUpper : ∀ q ∈ R,
      radiusCylinderIncomingTimeInverse F C q.2 ≤ C.boundary C.a1 := by
    intro q hq
    exact (hInverseProperties.2.2.2.1 q.2 (hChart q hq).2.1).2
  have hNuTrace := radiusCylinder_trace_continuousOn hSource hC
    hSource.1.2.1.continuousOn
  have hRho : ContinuousOn
      (fun q : Point => -F.nu
        (radiusCylinderOutgoingTimeInverse F C q.1)
        (C.boundary (radiusCylinderOutgoingTimeInverse F C q.1))) R := by
    change ContinuousOn
      ((fun u => -(Internal.boundaryTrace C F.nu u)) ∘
        (fun q : Point => radiusCylinderOutgoingTimeInverse F C q.1)) R
    exact hNuTrace.neg.comp hOut hOutRange
  have hRhoPos : ∀ q ∈ R, 0 < -F.nu
      (radiusCylinderOutgoingTimeInverse F C q.1)
      (C.boundary (radiusCylinderOutgoingTimeInverse F C q.1)) := by
    intro q hq
    have hu := hOutRange q hq
    have hBoundary := hC.2.2 (radiusCylinderOutgoingTimeInverse F C q.1) hu
    exact neg_pos.mpr (hSource.2.2.1 _ hBoundary.1.1).2.1
  have hEntry : ContinuousOn
      (fun q : Point => radiusCylinderEntryDensityExtension F C
        (radiusCylinderIncomingTimeInverse F C q.2)) R :=
    (radiusCylinder_entryDensityExtension_continuousOn hSource hC).comp hIn hInUpper
  have hEntryPos : ∀ q ∈ R, 0 < radiusCylinderEntryDensityExtension F C
      (radiusCylinderIncomingTimeInverse F C q.2) := by
    intro q hq
    exact ((radiusCylinder_incomingTime_extension_properties hSource hC).2.1
      (radiusCylinderIncomingTimeInverse F C q.2) (hInUpper q hq)).2
  have hWave : ContinuousOn
      (fun q : Point => radiusCylinderChartWavePotential F C q.1 q.2) R := by
    change ContinuousOn
      (fun q : Point => sidewaysWavePotential0 F
        (radiusCylinderOutgoingTimeInverse F C q.1)
        (radiusCylinderIncomingTimeInverse F C q.2) /
        ((-F.nu (radiusCylinderOutgoingTimeInverse F C q.1)
          (C.boundary (radiusCylinderOutgoingTimeInverse F C q.1))) *
          radiusCylinderEntryDensityExtension F C
            (radiusCylinderIncomingTimeInverse F C q.2))) R
    exact hWave0.div (hRho.mul hEntry) (fun q hq =>
      ne_of_gt (mul_pos (hRhoPos q hq) (hEntryPos q hq)))
  have hNu : ContinuousOn
      (fun q : Point => F.nu
        (radiusCylinderOutgoingTimeInverse F C q.1)
        (radiusCylinderIncomingTimeInverse F C q.2)) R :=
    hSource.1.2.1.continuousOn.comp hMap hPoint
  have hOutgoing : ContinuousOn
      (fun q : Point => radiusCylinderOutgoingRate F C
        (radiusCylinderOutgoingTimeInverse F C q.1)
        (radiusCylinderIncomingTimeInverse F C q.2)) R := by
    change ContinuousOn
      (fun q : Point => F.nu
        (radiusCylinderOutgoingTimeInverse F C q.1)
        (radiusCylinderIncomingTimeInverse F C q.2) /
        (-F.nu (radiusCylinderOutgoingTimeInverse F C q.1)
          (C.boundary (radiusCylinderOutgoingTimeInverse F C q.1)))) R
    exact hNu.div hRho (fun q hq => ne_of_gt (hRhoPos q hq))
  have hLambda : ContinuousOn
      (fun q : Point => F.lambda
        (radiusCylinderOutgoingTimeInverse F C q.1)
        (radiusCylinderIncomingTimeInverse F C q.2)) R :=
    hSource.1.1.continuousOn.comp hMap hPoint
  have hIncoming : ContinuousOn
      (fun q : Point => radiusCylinderIncomingRate F C
        (radiusCylinderOutgoingTimeInverse F C q.1)
        (radiusCylinderIncomingTimeInverse F C q.2)) R := by
    change ContinuousOn
      (fun q : Point => F.lambda
        (radiusCylinderOutgoingTimeInverse F C q.1)
        (radiusCylinderIncomingTimeInverse F C q.2) /
        radiusCylinderEntryDensityExtension F C
          (radiusCylinderIncomingTimeInverse F C q.2)) R
    exact hLambda.div hEntry (fun q hq => ne_of_gt (hEntryPos q hq))
  exact ⟨hMap,hOff,hRadius,hShifted,hWave,hOutgoing,hIncoming⟩

end ExtensionPrinciple.Proofs
