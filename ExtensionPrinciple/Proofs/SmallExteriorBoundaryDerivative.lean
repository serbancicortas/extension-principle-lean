import ExtensionPrinciple.Proofs.BoundaryAlphaRatioDerivative
import ExtensionPrinciple.Proofs.SmallExteriorBoundaryAlpha

/-! Small exterior control of the tangential boundary derivative of
`alphaRatio`, source TeX 1779–1787. The BV 4.10a transport remains an
explicit hypothesis; all smallness and scalar bounds are derived from the
preceding source-facing packets. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

/-- Along a sufficiently late point of an actual radius cylinder, the
alpha-ratio trace has a small derivative. The constant is fixed before the
cylinder, exterior threshold, and boundary point are chosen. -/
theorem source_smallExterior_boundaryAlphaRatio_derivative_bound
    {ui ℓ Λ κ : ℝ} {F : NullFields}
    (hData : Internal.OriginalData ui F)
    (hBV410 : AlphaRatioULaw (originalTriangle ui) F)
    (hBV52 : WeightedAlphaDerivativeULaw (originalTriangle ui) F)
    (hGeometry : Internal.PointwiseGeometry ui F ℓ Λ κ)
    (hScalar : Internal.ScalarConclusion ui F)
    (hInterpolation : Internal.RadialInterpolationConclusion ui F) :
    ∃ D : ℝ, 0 < D ∧ ∀ (C : Internal.RadiusCylinder) (ε : ℝ),
      0 < ε →
      Internal.IsRadiusCylinder (originalTriangle ui) F C →
      (∀ t v, (t,v) ∈ (originalTriangle ui).points →
        t ∈ Set.Icc C.a0 C.a1 → C.radius ≤ F.r t v → mu F t v ≤ ε) →
      ∀ u, u ∈ Set.Icc C.a0 C.a1 →
        C.radius / (ℓ * ε) ≤ u-C.a0 →
        HasDerivWithinAt (Internal.boundaryTrace C (alphaRatio F))
          ((-F.nu u (C.boundary u) / C.radius) *
            (weightedAlphaDerivative (originalTriangle ui) F u (C.boundary u) +
              mu F u (C.boundary u) / (1-mu F u (C.boundary u)) *
                scalarRatio F u (C.boundary u)))
          (Set.Icc C.a0 C.a1) u ∧
        |(-F.nu u (C.boundary u) / C.radius) *
            (weightedAlphaDerivative (originalTriangle ui) F u (C.boundary u) +
              mu F u (C.boundary u) / (1-mu F u (C.boundary u)) *
                scalarRatio F u (C.boundary u))|
          ≤ D * ε * ((-F.nu u (C.boundary u)) / C.radius) := by
  obtain ⟨Cα,hCαpos,hAlphaBound⟩ :=
    source_smallExterior_boundary_weightedAlpha_bound
      hData hBV52 hGeometry hScalar hInterpolation
  obtain ⟨Cscalar,hCscalarPos,hScalarBound⟩ := hScalar
  have hκpos : 0 < κ := hGeometry.2.2.1
  let D := Cα + Cscalar / κ
  have hDpos : 0 < D := by
    dsimp [D]
    positivity
  refine ⟨D,hDpos,?_⟩
  intro C ε hε hC hExterior u hu hWait
  let hSource := hData.2.1
  have hBoundary := hC.2.2 u hu
  have hOff := hBoundary.1
  have hPoint : (u,C.boundary u) ∈ (originalTriangle ui).points := hOff.1
  have hSigns := hSource.2.2.1 (u,C.boundary u) hPoint
  have hGeometryBounds := hGeometry.2.2.2.1 (u,C.boundary u) hPoint
  have hMargin : κ ≤ 1-mu F u (C.boundary u) := hGeometryBounds.2.2.1
  have hMarginPos : 0 < 1-mu F u (C.boundary u) := lt_of_lt_of_le hκpos hMargin
  have hMuSmall :=
    (source_smallExterior_cylinder_incoming_segment hSource hGeometry hC hExterior)
      u hu |>.1 u ⟨hu.1,le_rfl⟩ |>.2.2
  have hAlphaSmall := hAlphaBound C ε hε hC hExterior u hu hWait
  have hScalarAt : |scalarRatio F u (C.boundary u)| ≤ Cscalar := by
    have hSum := hScalarBound (u,C.boundary u) hPoint
    linarith only [hSum,abs_nonneg (alphaRatio F u (C.boundary u)),
      abs_nonneg (F.phi u (C.boundary u))]
  have hMuRatio : mu F u (C.boundary u) /
      (1-mu F u (C.boundary u)) ≤ ε / κ := by
    have hMuOverMargin := div_le_div_of_nonneg_right hMuSmall hMarginPos.le
    calc
      mu F u (C.boundary u) / (1-mu F u (C.boundary u)) ≤
          ε / (1-mu F u (C.boundary u)) := hMuOverMargin
      _ ≤ ε / κ := div_le_div₀ hε.le le_rfl hκpos hMargin
  have hMuRatioNonneg : 0 ≤ mu F u (C.boundary u) /
      (1-mu F u (C.boundary u)) :=
    div_nonneg hSigns.2.2.1 hMarginPos.le
  have hCorrection :
      |mu F u (C.boundary u) / (1-mu F u (C.boundary u)) *
          scalarRatio F u (C.boundary u)| ≤ (ε/κ)*Cscalar := by
    rw [abs_mul, abs_of_nonneg hMuRatioNonneg]
    calc
      mu F u (C.boundary u) / (1-mu F u (C.boundary u)) *
          |scalarRatio F u (C.boundary u)| ≤
        mu F u (C.boundary u) / (1-mu F u (C.boundary u)) * Cscalar :=
          mul_le_mul_of_nonneg_left hScalarAt hMuRatioNonneg
      _ ≤ (ε/κ)*Cscalar :=
        mul_le_mul_of_nonneg_right hMuRatio hCscalarPos.le
  have hInside :
      |weightedAlphaDerivative (originalTriangle ui) F u (C.boundary u) +
        mu F u (C.boundary u) / (1-mu F u (C.boundary u)) *
          scalarRatio F u (C.boundary u)| ≤ ε*D := by
    dsimp [D]
    calc
      _ ≤ |weightedAlphaDerivative (originalTriangle ui) F u (C.boundary u)| +
          |mu F u (C.boundary u) / (1-mu F u (C.boundary u)) *
            scalarRatio F u (C.boundary u)| := abs_add_le _ _
      _ ≤ Cα*ε + (ε/κ)*Cscalar := add_le_add hAlphaSmall hCorrection
      _ = ε*(Cα+Cscalar/κ) := by ring
  have hRhoNonneg : 0 ≤ (-F.nu u (C.boundary u)) / C.radius :=
    div_nonneg (neg_nonneg.mpr hSigns.2.1.le) hC.2.1.le
  have hDerivative := radiusCylinder_boundaryAlphaRatio_hasDerivWithinAt
    hSource hC hBV410 hu
  refine ⟨hDerivative,?_⟩
  rw [abs_mul, abs_of_nonneg hRhoNonneg]
  calc
    (-F.nu u (C.boundary u)) / C.radius *
        |weightedAlphaDerivative (originalTriangle ui) F u (C.boundary u) +
          mu F u (C.boundary u) / (1-mu F u (C.boundary u)) *
            scalarRatio F u (C.boundary u)| ≤
      (-F.nu u (C.boundary u)) / C.radius * (ε*D) :=
        mul_le_mul_of_nonneg_left hInside hRhoNonneg
    _ = D*ε*((-F.nu u (C.boundary u))/C.radius) := by ring

end ExtensionPrinciple.Proofs
