import ExtensionPrinciple.Proofs.IncomingTimeExtension

/-! P07 concrete chart boundary matching, sole source TeX824–850.
Rescaled null rates are literal source-lapse quotients. Their boundary values
are proved here; derivative transport and measure invariance are separate steps. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- Null outgoing radius rate after rescaling by the boundary time density. -/
def radiusCylinderOutgoingRate (F : NullFields) (C : Internal.RadiusCylinder)
    (u v : ℝ) : ℝ := F.nu u v / (-F.nu u (C.boundary u))

/-- Null incoming radius rate after rescaling by the constructed positive density. -/
def radiusCylinderIncomingRate (F : NullFields) (C : Internal.RadiusCylinder)
    (u v : ℝ) : ℝ := F.lambda u v / radiusCylinderEntryDensityExtension F C v

/-- The actual boundary is t=s, with its source-derived normalized lapse rates. -/
theorem radiusCylinder_chart_boundary_normalization {D : TriangleDomain}
    {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution D F) (hC : Internal.IsRadiusCylinder D F C) :
    radiusCylinderBoundaryTime F C C.a0 = 0 ∧
    0 < radiusCylinderBoundaryTime F C C.a1 ∧
    ∀ u ∈ Set.Icc C.a0 C.a1,
      radiusCylinderIncomingTimeExtension F C (C.boundary u) =
        radiusCylinderBoundaryTime F C u ∧
      radiusCylinderEntryDensityExtension F C (C.boundary u) =
        F.lambda u (C.boundary u) ∧
      radiusCylinderOutgoingRate F C u (C.boundary u) = -1 ∧
      radiusCylinderIncomingRate F C u (C.boundary u) = 1 := by
  have hZero : radiusCylinderBoundaryTime F C C.a0 = 0 := by
    simp [radiusCylinderBoundaryTime]
  have hStrictTime := (radiusCylinder_boundaryTime_calculus hSource hC).2.2
  have hTimePos : 0 < radiusCylinderBoundaryTime F C C.a1 := by
    have h := hStrictTime ⟨le_rfl,hC.1.le⟩ ⟨hC.1.le,le_rfl⟩ hC.1
    simpa only [hZero] using h
  have hData := radiusCylinder_boundary_label_inverse hSource hC
  have hExt := radiusCylinder_incomingTime_extension_properties hSource hC
  refine ⟨hZero,hTimePos,?_⟩
  intro u hu
  have hLabel : C.boundary u ∈ Set.Icc (C.boundary C.a0) (C.boundary C.a1) :=
    ⟨hData.1.monotoneOn ⟨le_rfl,hC.1.le⟩ hu hu.1,
      hData.1.monotoneOn hu ⟨hC.1.le,le_rfl⟩ hu.2⟩
  have hLeft := hData.2.2.2.1 u hu
  have hTimeEq := hExt.1 (C.boundary u) hLabel
  have hTime : radiusCylinderIncomingTimeExtension F C (C.boundary u) =
      radiusCylinderBoundaryTime F C u := by
    simpa only [radiusCylinderIncomingTime,hLeft] using hTimeEq
  have hDensity : radiusCylinderEntryDensityExtension F C (C.boundary u) =
      F.lambda u (C.boundary u) := by
    simp only [radiusCylinderEntryDensityExtension,positiveDensityExtension,
      if_neg (not_lt.mpr hLabel.1),radiusCylinderEntryDensity,hLeft]
  have hSigns := hSource.2.2.1 (u,C.boundary u) (hC.2.2 u hu).1.1
  refine ⟨hTime,hDensity,?_,?_⟩
  · dsimp [radiusCylinderOutgoingRate]
    field_simp [ne_of_lt hSigns.2.1]
  · dsimp [radiusCylinderIncomingRate]
    rw [hDensity]
    exact div_self (ne_of_gt hSigns.1)

end ExtensionPrinciple.Proofs
