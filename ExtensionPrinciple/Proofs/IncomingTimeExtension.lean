import ExtensionPrinciple.Proofs.PositiveDensityExtension
import ExtensionPrinciple.Proofs.PositiveTimeAgreement
import ExtensionPrinciple.Proofs.BoundaryInverseRegularity

/-! Earlier-label incoming time from an explicitly extended positive density.

Source: latest TeX 824–850. The density on the certified entry interval is
the source lapse at the concrete inverse boundary label. Its continuation to
earlier labels is the explicit exponential extension from P07h; no source field
is evaluated outside the certified interval. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open scoped ContDiff

/-- The source lapse evaluated at the concrete entry label on the radius boundary. -/
def radiusCylinderEntryDensity (F : NullFields) (C : Internal.RadiusCylinder)
    (v : ℝ) : ℝ :=
  F.lambda (radiusCylinderBoundaryInverse C v) v

/-- Earlier-label positive density, extended from the actual entry interval. -/
def radiusCylinderEntryDensityExtension (F : NullFields)
    (C : Internal.RadiusCylinder) (v : ℝ) : ℝ :=
  positiveDensityExtension (C.boundary C.a0) (C.boundary C.a1)
    (radiusCylinderEntryDensity F C) v

/-- Incoming time continued to earlier labels by integrating the extended density. -/
def radiusCylinderIncomingTimeExtension (F : NullFields)
    (C : Internal.RadiusCylinder) (v : ℝ) : ℝ :=
  densityTimePrimitive (C.boundary C.a0)
    (radiusCylinderIncomingTime F C (C.boundary C.a0))
    (radiusCylinderEntryDensityExtension F C) v

/-- The explicit earlier-label extension agrees with the source incoming time
on the certified entry interval, has strictly positive within-derivative on
the earlier half-line, and is C² there. -/
theorem radiusCylinder_incomingTime_extension_properties {D : TriangleDomain}
    {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution D F)
    (hC : Internal.IsRadiusCylinder D F C) :
    (∀ v ∈ Set.Icc (C.boundary C.a0) (C.boundary C.a1),
      radiusCylinderIncomingTimeExtension F C v =
        radiusCylinderIncomingTime F C v) ∧
    (∀ v ∈ Set.Iic (C.boundary C.a1),
      HasDerivWithinAt (radiusCylinderIncomingTimeExtension F C)
        (radiusCylinderEntryDensityExtension F C v)
        (Set.Iic (C.boundary C.a1)) v ∧
      0 < radiusCylinderEntryDensityExtension F C v) ∧
    ContDiffOn ℝ 2 (radiusCylinderIncomingTimeExtension F C)
      (Set.Iic (C.boundary C.a1)) := by
  let a := C.boundary C.a0
  let b := C.boundary C.a1
  let J := Set.Icc a b
  let entry := radiusCylinderBoundaryInverse C
  let density := radiusCylinderEntryDensity F C
  let densityExt := radiusCylinderEntryDensityExtension F C
  let timeExt := radiusCylinderIncomingTimeExtension F C

  have hData := radiusCylinder_boundary_label_inverse hSource hC
  have hMap := hData.2.2.1
  have hRight := hData.2.2.2.2
  have hab : a < b := hData.1
    ⟨le_rfl, hC.1.le⟩ ⟨hC.1.le, le_rfl⟩ hC.1
  have hPoints : ∀ v ∈ J, (entry v, v) ∈ D.points := by
    intro v hv
    have hp := (hC.2.2 _ (hMap v hv)).1.1
    simpa only [hRight v hv] using hp

  have hInverseC1 := radiusCylinder_boundaryInverse_calculus hSource hC
  have hCurve : ContDiffOn ℝ 1 (fun v => (entry v, v)) J :=
    hInverseC1.2.prodMk contDiffOn_id
  have hDensityC1 : ContDiffOn ℝ 1 density J := by
    change ContDiffOn ℝ 1
      (fun v => (fun p : Point => F.lambda p.1 p.2) (entry v, v)) J
    exact hSource.1.1.comp hCurve hPoints
  have hDensityPositive : ∀ v ∈ J, 0 < density v := by
    intro v hv
    exact (hSource.2.2.1 (entry v, v) (hPoints v hv)).1

  have hDensityExtension :=
    positiveDensityExtension_properties hab hDensityC1 hDensityPositive
  have hPrimitive := densityTimePrimitive_calculus
    (a := a) (b := b) (t0 := radiusCylinderIncomingTime F C a)
    (d := positiveDensityExtension a b density) hab.le hDensityExtension.2.2
  have hIncoming := radiusCylinder_incomingTime_calculus hSource hC
  have hDensityExtensionContinuous :
      ContinuousOn (positiveDensityExtension a b density) J := by
    apply hDensityExtension.2.2.continuousOn.mono
    intro v hv
    exact hv.2
  have hAgreement := densityTimePrimitive_agrees hIncoming.1
    hDensityExtensionContinuous hDensityExtension.1
  have hAgree : ∀ v ∈ J, timeExt v = radiusCylinderIncomingTime F C v := by
    intro v hv
    exact hAgreement v hv

  have hDerivativePositive : ∀ v ∈ Set.Iic b,
      HasDerivWithinAt timeExt (densityExt v) (Set.Iic b) v ∧ 0 < densityExt v := by
    intro v hv
    exact ⟨hPrimitive.1 v hv, hDensityExtension.2.1 v hv⟩

  exact ⟨hAgree, hDerivativePositive, hPrimitive.2⟩

end ExtensionPrinciple.Proofs
