import ExtensionPrinciple.Proofs.SmallExteriorBoundaryDerivative
import ExtensionPrinciple.Proofs.CoordinateDerivativeTransport
import ExtensionPrinciple.Proofs.CylinderCoordinateInverseCalculus

/-! Transport the late small derivative of the actual cylinder alpha-ratio
through the proved outgoing-time inverse, latest TeX 1780–1793. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

/-- In normalized boundary time, the alpha-ratio trace has derivative bounded
by a fixed constant times `epsilon / radius` at every point whose inverse
outgoing label lies sufficiently far along the actual incoming ray. -/
theorem source_smallExterior_boundary_chartAlphaRatio_derivative_bound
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
      ∀ s ∈ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1),
        C.radius / (ℓ*ε) ≤ radiusCylinderOutgoingTimeInverse F C s-C.a0 →
        HasDerivWithinAt
          (fun t => alphaRatio F (radiusCylinderOutgoingTimeInverse F C t)
            (C.boundary (radiusCylinderOutgoingTimeInverse F C t)))
          ((weightedAlphaDerivative (originalTriangle ui) F
              (radiusCylinderOutgoingTimeInverse F C s)
              (C.boundary (radiusCylinderOutgoingTimeInverse F C s)) +
            mu F (radiusCylinderOutgoingTimeInverse F C s)
              (C.boundary (radiusCylinderOutgoingTimeInverse F C s)) /
                (1-mu F (radiusCylinderOutgoingTimeInverse F C s)
                  (C.boundary (radiusCylinderOutgoingTimeInverse F C s))) *
              scalarRatio F (radiusCylinderOutgoingTimeInverse F C s)
                (C.boundary (radiusCylinderOutgoingTimeInverse F C s))) / C.radius)
          (Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1)) s ∧
        |(weightedAlphaDerivative (originalTriangle ui) F
              (radiusCylinderOutgoingTimeInverse F C s)
              (C.boundary (radiusCylinderOutgoingTimeInverse F C s)) +
            mu F (radiusCylinderOutgoingTimeInverse F C s)
              (C.boundary (radiusCylinderOutgoingTimeInverse F C s)) /
                (1-mu F (radiusCylinderOutgoingTimeInverse F C s)
                  (C.boundary (radiusCylinderOutgoingTimeInverse F C s))) *
              scalarRatio F (radiusCylinderOutgoingTimeInverse F C s)
                (C.boundary (radiusCylinderOutgoingTimeInverse F C s))) / C.radius|
          ≤ D*ε/C.radius := by
  obtain ⟨D,hDpos,hBoundaryBound⟩ :=
    source_smallExterior_boundaryAlphaRatio_derivative_bound
      hData hBV410 hBV52 hGeometry hScalar hInterpolation
  refine ⟨D,hDpos,?_⟩
  intro C ε hε hC hExterior s hs hWait
  let hSource := hData.2.1
  let τ := radiusCylinderBoundaryTime F C
  let g := Internal.boundaryTrace C (alphaRatio F)
  let u := radiusCylinderOutgoingTimeInverse F C s
  have hTime := radiusCylinder_boundaryTime_calculus hSource hC
  have hNormalization := radiusCylinder_chart_boundary_normalization hSource hC
  have hs' : s ∈ Set.Icc (τ C.a0) (τ C.a1) := by
    dsimp [τ]
    rw [hNormalization.1]
    exact hs
  have hOutData := (radiusCylinder_coordinate_inverse_properties hSource hC).2.1
  have hu : u ∈ Set.Icc C.a0 C.a1 := by
    dsimp [u]
    exact hOutData.2.1 s hs
  have hDerivativeAtBoundary : ∀ x ∈ Set.Icc C.a0 C.a1,
      HasDerivWithinAt g
        ((-F.nu x (C.boundary x) / C.radius) *
          (weightedAlphaDerivative (originalTriangle ui) F x (C.boundary x) +
            mu F x (C.boundary x) / (1-mu F x (C.boundary x)) *
              scalarRatio F x (C.boundary x)))
        (Set.Icc C.a0 C.a1) x := by
    intro x hx
    exact radiusCylinder_boundaryAlphaRatio_hasDerivWithinAt hSource hC hBV410 hx
  have hNuTrace := radiusCylinder_trace_continuousOn hSource hC
    hSource.1.2.1.continuousOn
  have hDensityContinuous : ContinuousOn (fun x => -F.nu x (C.boundary x))
      (Set.Icc C.a0 C.a1) := by
    change ContinuousOn (fun x => -(Internal.boundaryTrace C F.nu x)) _
    exact hNuTrace.neg
  have hDensityNonzero : ∀ x ∈ Set.Icc C.a0 C.a1,
      -F.nu x (C.boundary x) ≠ 0 := by
    intro x hx
    exact neg_ne_zero.mpr
      (hSource.2.2.1 (x,C.boundary x) (hC.2.2 x hx).1.1).2.1.ne
  have hTransport := coordinate_inverse_derivative_transport hC.1
    hTime.2.1.continuousOn hTime.2.2 hTime.1 hDensityContinuous hDensityNonzero
    hDerivativeAtBoundary hs'
  have hTransport' : HasDerivWithinAt
      (fun t => g (radiusCylinderOutgoingTimeInverse F C t))
      (((-F.nu u (C.boundary u) / C.radius) *
          (weightedAlphaDerivative (originalTriangle ui) F u (C.boundary u) +
            mu F u (C.boundary u) / (1-mu F u (C.boundary u)) *
              scalarRatio F u (C.boundary u))) /
        (-F.nu u (C.boundary u)))
      (Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1)) s := by
    dsimp [u,τ,g,radiusCylinderOutgoingTimeInverse] at hTransport ⊢
    rw [hNormalization.1] at hTransport
    exact hTransport
  have hSigns := hSource.2.2.1 (u,C.boundary u) (hC.2.2 u hu).1.1
  have hNuPos : 0 < -F.nu u (C.boundary u) := neg_pos.mpr hSigns.2.1
  have hNuNe : -F.nu u (C.boundary u) ≠ 0 := ne_of_gt hNuPos
  have hRadiusPos : 0 < C.radius := hC.2.1
  let B := weightedAlphaDerivative (originalTriangle ui) F u (C.boundary u) +
    mu F u (C.boundary u) / (1-mu F u (C.boundary u)) * scalarRatio F u (C.boundary u)
  have hCoefficient :
      ((-F.nu u (C.boundary u) / C.radius) * B) /
          (-F.nu u (C.boundary u)) = B/C.radius := by
    dsimp [B]
    field_simp [hSigns.2.1.ne, hNuNe,ne_of_gt hRadiusPos] <;> ring
  have hChartDerivative := hTransport'.congr_deriv hCoefficient
  change HasDerivWithinAt
    (fun t => alphaRatio F (radiusCylinderOutgoingTimeInverse F C t)
      (C.boundary (radiusCylinderOutgoingTimeInverse F C t))) _ _ _ at hChartDerivative
  have hWaitU : C.radius / (ℓ*ε) ≤ u-C.a0 := by
    simpa [u] using hWait
  obtain ⟨_,hSlopeBound⟩ := hBoundaryBound C ε hε hC hExterior u hu hWaitU
  have hRhoPos : 0 < (-F.nu u (C.boundary u))/C.radius :=
    div_pos hNuPos hRadiusPos
  have hBracketBound : |B| ≤ D*ε := by
    dsimp [B] at hSlopeBound ⊢
    rw [abs_mul,abs_of_pos hRhoPos] at hSlopeBound
    have hScaled :
        ((-F.nu u (C.boundary u))/C.radius) *
            |weightedAlphaDerivative (originalTriangle ui) F u (C.boundary u) +
              mu F u (C.boundary u) / (1-mu F u (C.boundary u)) *
                scalarRatio F u (C.boundary u)| ≤
          ((-F.nu u (C.boundary u))/C.radius) * (D*ε) := by
      convert hSlopeBound using 1 <;> ring
    exact le_of_mul_le_mul_left hScaled hRhoPos
  have hChartBound : |B/C.radius| ≤ D*ε/C.radius := by
    rw [abs_div,abs_of_pos hRadiusPos]
    exact div_le_div_of_nonneg_right hBracketBound hRadiusPos.le
  simpa [B] using And.intro hChartDerivative hChartBound

end ExtensionPrinciple.Proofs
