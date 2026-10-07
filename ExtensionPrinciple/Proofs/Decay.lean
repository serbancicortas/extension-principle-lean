import ExtensionPrinciple.Proofs.Geometry
import ExtensionPrinciple.Proofs.ScalarBounds
import ExtensionPrinciple.Proofs.RadialInterpolation
import ExtensionPrinciple.Proofs.TerminalCone
import ExtensionPrinciple.Proofs.CylinderDecay
import ExtensionPrinciple.Proofs.CylinderSelection
import ExtensionPrinciple.Proofs.BoundaryEnergyPositivity

/-! R-decay source-level closure, latest TeX 119–128 and 1886–1922.
All estimates are consumed from their source-facing producers; no BV extension
or uniqueness theorem is used in this root proposition. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open Set

/-- Uniform complete blueshift forces uniform smallness of the mass ratio on
late portions of the original punctured triangle. -/
theorem uniformly_bounded_blueshift_implies_mu_decay_proved
    (ui : ℝ) (F : NullFields) :
    ExtensionPrinciple.uniformly_bounded_blueshift_implies_mu_decay ui F := by
  intro hui hRegularity hCentre hGauge hSigns hDatum
    hRu hRv hPhiU hPhiV hLambdaU hNuV hMassU hMassV hThetaU hZetaV
    hBV410 hBV52 hBlueshift
  let hData : Internal.OriginalData ui F :=
    ⟨hui,⟨hRegularity,hCentre,hSigns,
      ⟨hRu,hRv,hPhiU,hPhiV,hLambdaU,hNuV,hMassU,hMassV,hThetaU,hZetaV⟩⟩,
      hGauge,hDatum⟩
  obtain ⟨B,hB,hBlueshiftBound⟩ := hBlueshift
  have hP03 := uniformGeometry_proved ui F hData B hB hBlueshiftBound
  have hP03ForUse := hP03
  obtain ⟨ℓ,Λ,κ,hGeometryWitness⟩ := hP03
  have hGeometry : Internal.PointwiseGeometry ui F ℓ Λ κ := hGeometryWitness.1
  have hEllPos : 0 < ℓ := hGeometry.1
  have hCylinderGeometry : ∀ C : Internal.RadiusCylinder,
      Internal.IsRadiusCylinder (originalTriangle ui) F C →
      Internal.CylinderGeometry (originalTriangle ui) F C κ (Λ/ℓ) :=
    hGeometryWitness.2.2.2
  have hAxis : (ui,ui) ∈ (originalTriangle ui).points :=
    (originalTriangle_mem_iff ui (ui,ui)).mpr
      ⟨le_rfl,le_rfl,hui,le_of_lt hui⟩
  have hLambdaAxis := hGeometry.2.2.2.1 (ui,ui) hAxis
  have hK : 1 ≤ Λ/ℓ := by
    apply (le_div_iff₀ hGeometry.1).2
    calc
      (1:ℝ)*ℓ = ℓ := by ring
      _ ≤ Λ := hLambdaAxis.1.trans hLambdaAxis.2.1
  have hP05 := uniformScalarBounds_proved ui F hData B hB hBlueshiftBound hBV410 hP03ForUse
  have hP06 := radialDerivativeAndInterpolation_proved ui F hData B hB
    hBlueshiftBound hBV52 hP03ForUse hP05
  have hP18 := terminalConeMassDecay_proved hData B hB hBlueshiftBound hP03ForUse
  have hEnergyDecay := source_radiusCylinder_endpoint_energy_decay
    hData hBV410 hBV52 hGeometry hP05 hP06 hK hCylinderGeometry
  obtain ⟨H,η,hH,hη,hEnergyDecay⟩ := hEnergyDecay
  by_contra hFailure
  have hSelection := longCylinderSelection_proved ui F
    hData B hB hBlueshiftBound hP03ForUse hP18 hFailure η hη
  obtain ⟨ε,late,_ℓSelected,_ΛSelected,_κSelected,b₀,
    hε,hεη,hLate,hLate0,hBad,_hCone,_hSelectedGeometry,
    hEnvelope,hb₀,hInitial,hCross,_hSelectedLong⟩ := hSelection
  obtain ⟨N,hEnergyDecay⟩ := hEnergyDecay ε hε hεη
  have hLong := source_longCylinder_conclusion hData hε hLate hBad
    hGeometry hb₀ hEnvelope hCross
  let waiting : ℝ := 1/(ℓ*ε)
  have hWaiting : 0 ≤ waiting := by
    dsimp [waiting]
    positivity
  obtain ⟨n,vb,times,hn,hCylinderPackage⟩ :=
    hLong waiting H N 0 hWaiting hH
  let C : Internal.RadiusCylinder :=
    ⟨Internal.firstCrossing ui F ε late (Internal.dyadicRadius b₀ n),
     Internal.firstCrossing ui F ε late (Internal.dyadicRadius b₀ (n+1)),
     Internal.dyadicRadius b₀ n,vb⟩
  change Internal.IsRadiusCylinder (originalTriangle ui) F C ∧
    (∀ t v : ℝ, (t,v) ∈ (originalTriangle ui).points →
      t ∈ Set.Icc C.a0 C.a1 → C.radius ≤ F.r t v → mu F t v ≤ ε) ∧
    Internal.FitsDurationBudget F C ℓ waiting H N times ∧
    (∀ uStar ∈ Set.Ico (times N) C.a1,
      Internal.LateHighMassWitness ui F C ε uStar) at hCylinderPackage
  rcases hCylinderPackage with ⟨hC,hExterior,hFits,hHighMass⟩
  have hLastStrict : times N ≤ times N := le_rfl
  have hLastIn : times N ∈ Ico (times N) C.a1 :=
    ⟨hLastStrict,hFits.2.2.2.2.2⟩
  rcases hHighMass (times N) hLastIn with
    ⟨t,v,hPoint,hTimeLower,hTimeUpper,hRadiusLower,hRadiusUpper,hMuBad,hMassLower⟩
  have hStartRange : times N ∈ Icc C.a0 C.a1 := hFits.2.2.1 N le_rfl
  have ht : t ∈ Icc C.a0 C.a1 :=
    ⟨hStartRange.1.trans hTimeLower,hTimeUpper.le⟩
  have hEnergy := hEnergyDecay C hC hExterior times hFits t
    ⟨hTimeLower,hTimeUpper.le⟩
  have hMassUpper :=
    (radiusCylinder_boundaryEnergy_lower_bounds hData.2.1 hC 0 ht).2.1
  have hRadiusPos : 0 < C.radius := hC.2.1
  have hContradiction : ε*C.radius/4 < ε*C.radius/8 :=
    lt_of_lt_of_le hMassLower (le_trans hMassUpper hEnergy)
  have hεRadius : 0 < ε*C.radius := mul_pos hε hRadiusPos
  linarith

end ExtensionPrinciple.Proofs
