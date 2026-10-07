import ExtensionPrinciple.Proofs.ClosedCoordinateInverse
import ExtensionPrinciple.Proofs.CylinderChartMonotonicity

/-! Concrete coordinate inverses for the P07 boundary-time chart.

Source: latest TeX 824–850. The outgoing time has domain `[a0,a1]` and image
`[0,T]`. The extended incoming time has domain `[a0,v_b(a1)]`; its left endpoint
is strictly negative, while its right endpoint is `T`. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

/-- Outgoing label recovered from the actual boundary-time coordinate. -/
def radiusCylinderOutgoingTimeInverse (F : NullFields)
    (C : Internal.RadiusCylinder) (s : ℝ) : ℝ :=
  closedIntervalCoordinateInverse C.a0 C.a1 (radiusCylinderBoundaryTime F C) s

/-- Incoming label recovered from the actual earlier-extended time coordinate. -/
def radiusCylinderIncomingTimeInverse (F : NullFields)
    (C : Internal.RadiusCylinder) (t : ℝ) : ℝ :=
  closedIntervalCoordinateInverse C.a0 (C.boundary C.a1)
    (radiusCylinderIncomingTimeExtension F C) t

/-- Both concrete time coordinates have interval inverses with the exact
images, memberships, and left/right inverse identities. Their endpoint signs
are derived from cylinder nondegeneracy and the extended positive density. -/
theorem radiusCylinder_coordinate_inverse_properties {D : TriangleDomain}
    {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution D F)
    (hC : Internal.IsRadiusCylinder D F C) :
    (0 < radiusCylinderBoundaryTime F C C.a1 ∧
      C.a0 < C.boundary C.a0 ∧
      radiusCylinderIncomingTimeExtension F C C.a0 < 0) ∧
    (Set.image (radiusCylinderBoundaryTime F C) (Set.Icc C.a0 C.a1) =
      Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1) ∧
      (∀ s ∈ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1),
        radiusCylinderOutgoingTimeInverse F C s ∈ Set.Icc C.a0 C.a1) ∧
      (∀ u ∈ Set.Icc C.a0 C.a1,
        radiusCylinderOutgoingTimeInverse F C (radiusCylinderBoundaryTime F C u) = u) ∧
      (∀ s ∈ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1),
        radiusCylinderBoundaryTime F C (radiusCylinderOutgoingTimeInverse F C s) = s)) ∧
    (Set.image (radiusCylinderIncomingTimeExtension F C)
        (Set.Icc C.a0 (C.boundary C.a1)) =
      Set.Icc (radiusCylinderIncomingTimeExtension F C C.a0)
        (radiusCylinderBoundaryTime F C C.a1) ∧
      (∀ t ∈ Set.Icc (radiusCylinderIncomingTimeExtension F C C.a0)
          (radiusCylinderBoundaryTime F C C.a1),
        radiusCylinderIncomingTimeInverse F C t ∈ Set.Icc C.a0 (C.boundary C.a1)) ∧
      (∀ v ∈ Set.Icc C.a0 (C.boundary C.a1),
        radiusCylinderIncomingTimeInverse F C
          (radiusCylinderIncomingTimeExtension F C v) = v) ∧
      (∀ t ∈ Set.Icc (radiusCylinderIncomingTimeExtension F C C.a0)
          (radiusCylinderBoundaryTime F C C.a1),
        radiusCylinderIncomingTimeExtension F C
          (radiusCylinderIncomingTimeInverse F C t) = t)) := by
  have hBoundaryTime := radiusCylinder_boundaryTime_calculus hSource hC
  have hBoundaryLabel := radiusCylinder_boundary_label_inverse hSource hC
  have hIncomingMono := radiusCylinder_incomingTimeExtension_strictMono hSource hC
  have hNorm := radiusCylinder_chart_boundary_normalization hSource hC
  have hOff := (hC.2.2 C.a0 ⟨le_rfl, hC.1.le⟩).1
  have hAxisOrder := hOff.2
  change C.a0 < C.boundary C.a0 at hAxisOrder
  have hInitialBeforeEntry : C.a0 < C.boundary C.a0 := by
    exact hAxisOrder
  have hBoundaryLabels : C.boundary C.a0 < C.boundary C.a1 :=
    hBoundaryLabel.1 ⟨le_rfl, hC.1.le⟩ ⟨hC.1.le, le_rfl⟩ hC.1
  have hIncomingDomain : C.a0 < C.boundary C.a1 :=
    lt_trans hInitialBeforeEntry hBoundaryLabels
  have hIncomingNegative :
      radiusCylinderIncomingTimeExtension F C C.a0 < 0 :=
    hIncomingMono.2 C.a0 hInitialBeforeEntry
  have hIncomingContinuous :
      ContinuousOn (radiusCylinderIncomingTimeExtension F C)
        (Set.Icc C.a0 (C.boundary C.a1)) :=
    (radiusCylinder_incomingTime_extension_properties hSource hC).2.2.continuousOn.mono
      (fun t ht => ht.2)
  have hIncomingStrict : StrictMonoOn (radiusCylinderIncomingTimeExtension F C)
      (Set.Icc C.a0 (C.boundary C.a1)) :=
    hIncomingMono.1.mono (fun t ht => ht.2)
  have hIncomingProps := closedIntervalCoordinateInverse_properties hIncomingDomain
    hIncomingContinuous hIncomingStrict
  rcases closedIntervalCoordinateInverse_properties hC.1 hBoundaryTime.2.1.continuousOn
      hBoundaryTime.2.2 with ⟨hOutImage, hOutMap, hOutLeft, hOutRight⟩
  rcases hIncomingProps with ⟨hInImage, hInMap, hInLeft, hInRight⟩
  have hNormEnd := (hNorm.2.2 C.a1 ⟨hC.1.le, le_rfl⟩).1
  rw [hNorm.1] at hOutImage hOutMap hOutRight
  rw [hNormEnd] at hInImage hInMap hInRight
  exact ⟨⟨hNorm.2.1, hInitialBeforeEntry, hIncomingNegative⟩,
    ⟨hOutImage, hOutMap, hOutLeft, hOutRight⟩,
    ⟨hInImage, hInMap, hInLeft, hInRight⟩⟩

/-- The outgoing and incoming concrete coordinate inverses are continuous on
their exact image intervals. -/
theorem radiusCylinder_coordinate_inverse_continuousOn {D : TriangleDomain}
    {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution D F)
    (hC : Internal.IsRadiusCylinder D F C) :
    ContinuousOn (radiusCylinderOutgoingTimeInverse F C)
      (Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1)) ∧
    ContinuousOn (radiusCylinderIncomingTimeInverse F C)
      (Set.Icc (radiusCylinderIncomingTimeExtension F C C.a0)
        (radiusCylinderBoundaryTime F C C.a1)) := by
  have hBoundaryTime := radiusCylinder_boundaryTime_calculus hSource hC
  have hNorm := radiusCylinder_chart_boundary_normalization hSource hC
  have hOff := (hC.2.2 C.a0 ⟨le_rfl, hC.1.le⟩).1
  have hAxisOrder := hOff.2
  change C.a0 < C.boundary C.a0 at hAxisOrder
  have hInitialBeforeEntry : C.a0 < C.boundary C.a0 := by
    exact hAxisOrder
  have hBoundaryLabels := (radiusCylinder_boundary_label_inverse hSource hC).1
    ⟨le_rfl, hC.1.le⟩ ⟨hC.1.le, le_rfl⟩ hC.1
  have hIncomingDomain : C.a0 < C.boundary C.a1 :=
    lt_trans hInitialBeforeEntry hBoundaryLabels
  have hIncomingProps := radiusCylinder_incomingTime_extension_properties hSource hC
  have hIncomingStrict := radiusCylinder_incomingTimeExtension_strictMono hSource hC
  have hIncomingContinuous :
      ContinuousOn (radiusCylinderIncomingTimeExtension F C)
        (Set.Icc C.a0 (C.boundary C.a1)) :=
    hIncomingProps.2.2.continuousOn.mono (fun t ht => ht.2)
  have hIncomingStrictOn : StrictMonoOn (radiusCylinderIncomingTimeExtension F C)
      (Set.Icc C.a0 (C.boundary C.a1)) :=
    hIncomingStrict.1.mono (fun t ht => ht.2)
  have hOutContinuous := closedIntervalCoordinateInverse_continuousOn hC.1
    hBoundaryTime.2.1.continuousOn hBoundaryTime.2.2
  have hInContinuous := closedIntervalCoordinateInverse_continuousOn hIncomingDomain
    hIncomingContinuous hIncomingStrictOn
  have hNormEnd := (hNorm.2.2 C.a1 ⟨hC.1.le, le_rfl⟩).1
  have hOutContinuousNormalized :
      ContinuousOn (closedIntervalCoordinateInverse C.a0 C.a1
        (radiusCylinderBoundaryTime F C))
        (Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1)) := by
    rw [← hNorm.1]
    exact hOutContinuous
  have hInContinuousNormalized :
      ContinuousOn (closedIntervalCoordinateInverse C.a0 (C.boundary C.a1)
        (radiusCylinderIncomingTimeExtension F C))
        (Set.Icc (radiusCylinderIncomingTimeExtension F C C.a0)
          (radiusCylinderBoundaryTime F C C.a1)) := by
    rw [← hNormEnd]
    exact hInContinuous
  change ContinuousOn
      (closedIntervalCoordinateInverse C.a0 C.a1 (radiusCylinderBoundaryTime F C))
        (Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1)) ∧
    ContinuousOn
      (closedIntervalCoordinateInverse C.a0 (C.boundary C.a1)
        (radiusCylinderIncomingTimeExtension F C))
        (Set.Icc (radiusCylinderIncomingTimeExtension F C C.a0)
          (radiusCylinderBoundaryTime F C C.a1))
  exact ⟨hOutContinuousNormalized, hInContinuousNormalized⟩

end ExtensionPrinciple.Proofs
