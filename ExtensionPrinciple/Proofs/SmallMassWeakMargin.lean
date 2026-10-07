import ExtensionPrinciple.Proofs.SmallObservationInteriorMass

/-! First weak-collar bound, latest TeX1241–1248. The mass envelope is
produced by P12 under the temporary small-observation condition. No margin
bound is assumed. Lapse/rate weak-collar bounds are separate proof tasks. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

theorem source_radiusCylinder_small_observation_weak_margin
    {ui κ K δ : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hGeometry : Internal.CylinderGeometry (originalTriangle ui) F C κ K)
    (hκ : 0 < κ) (hK : 1 ≤ K) (c : ℝ)
    (hMass : 0 < Internal.boundaryTrace C F.m C.a0)
    (hBudget : K*C.radius ≤ Internal.boundaryDuration F C C.a0 C.a1)
    (hδ : δ ≤ 1/(16*K))
    (hObservation : Internal.boundaryObservation F C c C.a0 C.a1 ≤
      δ*Internal.boundaryTrace C F.m C.a0)
    {p : Point} (hp : p ∈ Internal.cylinderPoints (originalTriangle ui) F C)
    (hCollar : 32*((2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0) ≤ F.r p.1 p.2) :
    (1:ℝ)/2 ≤ 1-mu F p.1 p.2 ∧ 1-mu F p.1 p.2 ≤ 1 := by
  let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
  have hM : 0 < M := mul_pos (by positivity) hMass
  have hRadius : 0 < F.r p.1 p.2 := (mul_pos (by norm_num : (0:ℝ)<32) hM).trans_le hCollar
  have hMassBound := source_radiusCylinder_small_observation_interior_mass_bound
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation p hp
  have hMu := mu_eq_mass_ratio_on hSource hp.1
  have hMuBound : mu F p.1 p.2 ≤ (1:ℝ)/2 := by
    rw [hMu]
    apply (div_le_iff₀ hRadius).2
    nlinarith only [hMassBound.2,hCollar,hM.le]
  exact ⟨by linarith only [hMuBound],
    sub_le_self _ (hSource.2.2.1 p hp.1).2.2.1⟩

end ExtensionPrinciple.Proofs
