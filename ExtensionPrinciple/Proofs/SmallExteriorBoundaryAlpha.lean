import ExtensionPrinciple.Proofs.SmallExteriorWeightedAlphaBound
import ExtensionPrinciple.Proofs.SmallExteriorCylinderRays

/-! Small weighted-alpha data on a cylinder boundary after waiting long
enough along the incoming ray. Source: latest TeX 1774–1779. The local
exterior condition is discharged by the later crossing argument. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

/-- The linear incoming-radius lower bound turns a sufficiently long wait
into a small endpoint radius ratio. The weighted-alpha ray estimate then
gives a small boundary trace, with its constant fixed before the cylinder,
epsilon, and boundary coordinate are chosen. -/
theorem source_smallExterior_boundary_weightedAlpha_bound
    {ui ℓ Λ κ : ℝ} {F : NullFields}
    (hData : Internal.OriginalData ui F)
    (hBV52 : WeightedAlphaDerivativeULaw (originalTriangle ui) F)
    (hGeometry : Internal.PointwiseGeometry ui F ℓ Λ κ)
    (hScalar : Internal.ScalarConclusion ui F)
    (hInterpolation : Internal.RadialInterpolationConclusion ui F) :
    ∃ C0 : ℝ, 0 < C0 ∧ ∀ (C : Internal.RadiusCylinder) (ε : ℝ),
      0 < ε →
      Internal.IsRadiusCylinder (originalTriangle ui) F C →
      (∀ t v, (t,v) ∈ (originalTriangle ui).points →
        t ∈ Set.Icc C.a0 C.a1 → C.radius ≤ F.r t v → mu F t v ≤ ε) →
      ∀ u, u ∈ Set.Icc C.a0 C.a1 →
        C.radius / (ℓ * ε) ≤ u-C.a0 →
        |weightedAlphaDerivative (originalTriangle ui) F u (C.boundary u)| ≤ C0 * ε := by
  obtain ⟨C0,hC0pos,hRayBound⟩ :=
    source_smallExterior_weightedAlpha_ray_bound hData hBV52 hGeometry hScalar hInterpolation
  refine ⟨2*C0,mul_pos (by norm_num) hC0pos,?_⟩
  intro C ε hε hC hExterior u hu hWait
  let hSource := hData.2.1
  have hStart := hC.2.2 C.a0 ⟨le_rfl,hC.1.le⟩
  have hStartCoords :=
    (originalTriangle_offAxis_mem_iff ui (C.a0,C.boundary C.a0)).mp hStart.1
  have hBoundary := hC.2.2 u hu
  have hBoundaryCoords :=
    (originalTriangle_offAxis_mem_iff ui (u,C.boundary u)).mp hBoundary.1
  have hRays := source_smallExterior_cylinder_incoming_segment
    hSource hGeometry hC hExterior
  rcases hRays u hu with ⟨hSegment,hGrowth⟩
  have hRadiusAtStart : 0 < F.r C.a0 (C.boundary u) :=
    hSource.2.1.2.2.2.2 (C.a0,C.boundary u) (hSegment C.a0 ⟨le_rfl,hu.1⟩).1
  have hWaitProduct : C.radius ≤ ε * (ℓ * (u-C.a0)) := by
    have h := (div_le_iff₀ (mul_pos hGeometry.1 hε)).mp hWait
    nlinarith only [h]
  have hGrowthScaled := mul_le_mul_of_nonneg_left hGrowth hε.le
  have hRadiusNumerator : C.radius ≤ ε * F.r C.a0 (C.boundary u) := by
    calc
      C.radius ≤ ε * (C.radius + ℓ * (u-C.a0)) := by
        have hNonneg := mul_nonneg hε.le hC.2.1.le
        nlinarith only [hWaitProduct,hNonneg]
      _ ≤ ε * F.r C.a0 (C.boundary u) := hGrowthScaled
  have hRadiusRatio : F.r u (C.boundary u) / F.r C.a0 (C.boundary u) ≤ ε := by
    apply (div_le_iff₀ hRadiusAtStart).2
    calc
      F.r u (C.boundary u) = C.radius := hBoundary.2
      _ ≤ ε * F.r C.a0 (C.boundary u) := hRadiusNumerator
  have hSmallMu : ∀ s ∈ Set.Icc C.a0 u, mu F s (C.boundary u) ≤ ε :=
    fun s hs => (hSegment s hs).2.2
  have hAlpha := hRayBound hε.le hStartCoords.1 hu.1
    hBoundaryCoords.2.1 hBoundaryCoords.2.2 hSmallMu
  calc
    |weightedAlphaDerivative (originalTriangle ui) F u (C.boundary u)| ≤
        C0 * (F.r u (C.boundary u) / F.r C.a0 (C.boundary u) + ε) := hAlpha
    _ ≤ C0 * (2*ε) := by
      apply mul_le_mul_of_nonneg_left _ hC0pos.le
      nlinarith only [hRadiusRatio]
    _ = (2*C0) * ε := by ring

end ExtensionPrinciple.Proofs
