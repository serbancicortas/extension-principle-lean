import ExtensionPrinciple.Proofs.SmallMassVolterraRegion
import ExtensionPrinciple.Proofs.SidewaysChartFirstDerivatives
import ExtensionPrinciple.Proofs.CylinderChartBijection
import ExtensionPrinciple.Proofs.IncomingTimeExtension

/-! Concrete radial scalar identities on the actual small-mass chart region,
latest TeX1349–1351 and 1378–1384. The identities use only source fields at
the certified inverse image; no radial quotient is postulated. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

theorem source_smallMassVolterraRegion_scalar_radial_value
    {ui K b0 s t : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hb0 : 0 < b0) (c : ℝ)
    (hp : (s,t) ∈ smallMassVolterraRegion ui F C K b0) :
    let u := radiusCylinderOutgoingTimeInverse F C s
    let v := radiusCylinderIncomingTimeInverse F C t
    radiusCylinderChartShiftedScalarT F C c s t /
      radiusCylinderIncomingRate F C u v = alphaRatio F u v - c ∧
    (radiusCylinderChartShiftedScalarT F C c s t /
      radiusCylinderIncomingRate F C u v) -
        radiusCylinderChartShiftedScalar F C c s t /
          radiusCylinderChartRadius F C s t =
      F.theta u v / F.lambda u v := by
  let u := radiusCylinderOutgoingTimeInverse F C s
  let v := radiusCylinderIncomingTimeInverse F C t
  change radiusCylinderChartShiftedScalarT F C c s t /
      radiusCylinderIncomingRate F C u v = alphaRatio F u v-c ∧
    (radiusCylinderChartShiftedScalarT F C c s t /
      radiusCylinderIncomingRate F C u v) -
        radiusCylinderChartShiftedScalar F C c s t /
          radiusCylinderChartRadius F C s t =
      F.theta u v/F.lambda u v

  have hOld := (radiusCylinder_chart_bijection hSource hC).2 (s,t) hp.1
  have hSigns := hSource.2.2.1 (u,v) hOld.1.1
  have hDensityRange :=
    (radiusCylinder_coordinate_inverse_properties hSource hC).2.2.2.1 t
      hp.1.2.1
  have hDensityPos := (radiusCylinder_incomingTime_extension_properties hSource hC).2.1
    v hDensityRange.2 |>.2
  have hRadiusPos : 0 < F.r u v := by
    have hLower : b0 ≤ radiusCylinderChartRadius F C s t := hp.2.2
    have hRadius : radiusCylinderChartRadius F C s t = F.r u v := by
      rfl
    rw [hRadius] at hLower
    exact hb0.trans_le hLower

  have hQuotient :
      radiusCylinderChartShiftedScalarT F C c s t /
        radiusCylinderIncomingRate F C u v = alphaRatio F u v-c := by
    change ((F.lambda u v*(F.phi u v-c)+F.theta u v) /
        radiusCylinderEntryDensityExtension F C v) /
      (F.lambda u v / radiusCylinderEntryDensityExtension F C v) =
        alphaRatio F u v-c
    dsimp [alphaRatio, alpha]
    field_simp [ne_of_gt hSigns.1, ne_of_gt hDensityPos] <;> ring
  have hScalarRadius :
      radiusCylinderChartShiftedScalar F C c s t /
        radiusCylinderChartRadius F C s t = F.phi u v-c := by
    change (F.r u v*(F.phi u v-c))/F.r u v = F.phi u v-c
    field_simp [ne_of_gt hRadiusPos] <;> ring
  refine ⟨hQuotient,?_⟩
  rw [hQuotient, hScalarRadius]
  dsimp [alphaRatio, alpha]
  field_simp [ne_of_gt hSigns.1]
  ring

end ExtensionPrinciple.Proofs
