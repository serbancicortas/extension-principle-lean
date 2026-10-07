import ExtensionPrinciple.Proofs.CylinderGeometryTranslation

/-! Complete internal transport of the conditional cylinder geometry used by
P11, latest TeX801–850,859–891,1030–1150. The same constants control every
contained smaller cylinder after endpoint normalization. -/
namespace ExtensionPrinciple.Proofs

private theorem normalized_point_shift_mem {D : TriangleDomain} {p : Point}
    (hp : p ∈ (originalTriangle (D.initial-D.endpoint)).points) :
    shiftPoint D.endpoint p ∈ D.points := by
  rcases D with ⟨a,b,future⟩
  cases future <;>
    dsimp [originalTriangle,puncturedTriangle,TriangleDomain.points,shiftPoint] at hp ⊢ <;>
    rcases hp with ⟨h₁,h₂,h₃,h₄⟩ <;>
    refine ⟨?_,?_,?_,?_⟩ <;> linarith

/-- Transport both the margin and the ray geometry for every contained smaller cylinder. -/
theorem cylinderGeometry_original_normalization {D : TriangleDomain} {F : NullFields}
    {C : Internal.RadiusCylinder} {κ K : ℝ}
    (hGeometry : Internal.CylinderGeometry D F C κ K) :
    Internal.CylinderGeometry (originalTriangle (D.initial-D.endpoint))
      (translatedFields D.endpoint F) (translatedCylinder D.endpoint C) κ K := by
  let a := D.endpoint
  constructor
  · intro p hp
    have hpOld : shiftPoint a p ∈ Internal.cylinderPoints D F C := by
      refine ⟨normalized_point_shift_mem hp.1,?_,?_⟩
      · dsimp [shiftPoint]
        have hInterval := hp.2.1
        dsimp [translatedCylinder] at hInterval
        constructor <;> linarith only [hInterval.1,hInterval.2]
      · exact hp.2.2
    have hMargin := hGeometry.1 _ hpOld
    simpa only [mu_translatedFields,shiftPoint] using hMargin
  · intro C' hC' hStart hEnd hRadius
    have hOldCylinder := radiusCylinder_from_original_normalization hC'
    have hStartOld : C.a0 ≤ (translatedCylinder (-a) C').a0 := by
      dsimp [translatedCylinder] at hStart ⊢
      linarith only [hStart]
    have hEndOld : (translatedCylinder (-a) C').a1 ≤ C.a1 := by
      dsimp [translatedCylinder] at hEnd ⊢
      linarith only [hEnd]
    have hRay := hGeometry.2 _ hOldCylinder hStartOld hEndOld hRadius
    have hTranslated := rayGeometry_translatedCylinder a hRay
    have hRound := translatedCylinder_roundtrip (-a) C'
    simp only [neg_neg,a] at hRound
    simpa only [a,hRound] using hTranslated

end ExtensionPrinciple.Proofs
