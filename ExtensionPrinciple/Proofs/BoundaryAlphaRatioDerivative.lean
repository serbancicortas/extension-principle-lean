import ExtensionPrinciple.Proofs.CharacteristicJointDerivative
import ExtensionPrinciple.Proofs.CylinderBoundaryRegularity
import ExtensionPrinciple.Proofs.RadialCalculus
import ExtensionPrinciple.Internal.BoundaryEnergy

/-! Trace derivative for `alphaRatio` on an actual radius cylinder.
This is source equation (1783), latest TeX 1745–1793. BV 4.10a is an
explicit input; no imported BV identity is proved here. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

/-- Differentiate the alpha-ratio trace along the actual cylinder. The
incoming derivative is the explicit BV 4.10a hypothesis; the outgoing
derivative is recovered from source C¹ regularity and the definition of the
weighted alpha derivative. -/
theorem radiusCylinder_boundaryAlphaRatio_hasDerivWithinAt {ui : ℝ}
    {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hBV410 : AlphaRatioULaw (originalTriangle ui) F)
    {u : ℝ} (hu : u ∈ Set.Icc C.a0 C.a1) :
    HasDerivWithinAt (Internal.boundaryTrace C (alphaRatio F))
      ((-F.nu u (C.boundary u) / C.radius) *
        (weightedAlphaDerivative (originalTriangle ui) F u (C.boundary u) +
          mu F u (C.boundary u) / (1 - mu F u (C.boundary u)) *
            scalarRatio F u (C.boundary u)))
      (Set.Icc C.a0 C.a1) u := by
  let Q := originalTriangle ui
  let A := fun p : Point => alphaRatio F p.1 p.2
  have hOff := (hC.2.2 u hu).1
  have hRatios := source_ratios_C1On hSource
  have hVC1 := C1On_vSlice hRatios.2 u
  have hPoint : (u, C.boundary u) ∈ Q.points := hOff.1
  have hVPoint : C.boundary u ∈ Q.vSlice u := hPoint
  have hVDerivative : HasDerivWithinAt (alphaRatio F u)
      (derivWithin (alphaRatio F u) (Q.vSlice u) (C.boundary u))
      (Q.vSlice u) (C.boundary u) := by
    exact (hVC1.differentiableOn_one (C.boundary u) hVPoint).hasDerivWithinAt
  have hVFormula : derivWithin (alphaRatio F u) (Q.vSlice u) (C.boundary u) =
      weightedAlphaDerivative Q F u (C.boundary u) *
        F.lambda u (C.boundary u) / F.r u (C.boundary u) := by
    simp only [weightedAlphaDerivative, radialDerivative]
    field_simp [ne_of_gt (hSource.2.1.2.2.2.2 (u, C.boundary u) hOff),
      ne_of_gt (hSource.2.2.1 (u, C.boundary u) hPoint).1] <;> ring
  have hULaw : HasULaw Q (alphaRatio F)
      (fun x y => -mu F x y * F.nu x y /
        ((1 - mu F x y) * F.r x y) * scalarRatio F x y) Q.offAxis := hBV410
  have hVLaw : HasVLaw Q (alphaRatio F)
      (fun x y => weightedAlphaDerivative Q F x y * F.lambda x y / F.r x y)
      Q.offAxis := by
    intro p hp
    have hpPoints : p ∈ Q.points := hp.1
    have hSlice := C1On_vSlice hRatios.2 p.1
    have hDiff := (hSlice.differentiableOn_one p.2 hpPoints).hasDerivWithinAt
    have hEq : derivWithin (alphaRatio F p.1) (Q.vSlice p.1) p.2 =
        weightedAlphaDerivative Q F p.1 p.2 * F.lambda p.1 p.2 / F.r p.1 p.2 := by
      simp only [weightedAlphaDerivative, radialDerivative]
      field_simp [ne_of_gt (hSource.2.1.2.2.2.2 p hp),
        ne_of_gt (hSource.2.2.1 p hpPoints).1] <;> ring
    exact hDiff.congr_deriv hEq
  have hGradient := C1On_hasFDerivWithinAt_of_characteristicLaws
    hRatios.2 hULaw hVLaw hOff
  have hBoundary := radiusCylinder_boundary_hasDerivWithinAt hSource hC hu
  have hCurve := (hasDerivWithinAt_id (x := u) (s := Set.Icc C.a0 C.a1)).prodMk
    hBoundary
  have hComp := hGradient.comp_hasDerivWithinAt u hCurve
    (fun w hw => (hC.2.2 w hw).1.1)
  change HasDerivWithinAt (Internal.boundaryTrace C (alphaRatio F)) _ _ _ at hComp
  have hRadius : F.r u (C.boundary u) = C.radius := (hC.2.2 u hu).2
  have hLambda := (hSource.2.2.1 (u, C.boundary u) hOff.1).1
  have hNu := (hSource.2.2.1 (u, C.boundary u) hOff.1).2.1
  have hMuLt := (hSource.2.2.1 (u, C.boundary u) hOff.1).2.2.2
  apply hComp.congr_deriv
  rw [characteristicScalarGradient, ContinuousLinearMap.coprod_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  dsimp [A]
  rw [hRadius]
  field_simp [ne_of_gt hLambda, ne_of_gt hC.2.1,
    ne_of_lt hNu, ne_of_gt (sub_pos.mpr hMuLt)]
  ring

end ExtensionPrinciple.Proofs
