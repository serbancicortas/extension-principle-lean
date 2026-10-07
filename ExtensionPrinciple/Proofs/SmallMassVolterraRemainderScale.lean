import ExtensionPrinciple.Proofs.SmallMassVolterraRemainderBound

/-! Source-scale form of the actual R estimate, latest TeX1337–1340.
The displayed constant is a literal function of K alone, fixed independently
of source fields, radius, mass, observation, and the selected cylinder. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

def smallMassVolterraRemainderConstant (K : ℝ) : ℝ :=
  2*((32/3:ℝ)*Real.sqrt K+16*Real.sqrt 2*Real.sqrt (3*(1+K)))

theorem smallMassVolterraRemainderConstant_pos {K : ℝ} (hK : 1 ≤ K) :
    0 < smallMassVolterraRemainderConstant K := by
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  dsimp [smallMassVolterraRemainderConstant]
  positivity

theorem source_smallMassVolterraRegion_remainder_source_scale
    {ui κ K δ s t : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hGeometry : Internal.CylinderGeometry (originalTriangle ui) F C κ K)
    (hκ : 0 < κ) (hK : 1 ≤ K) (c : ℝ)
    (hMass : 0 < Internal.boundaryTrace C F.m C.a0)
    (hBudget : K*C.radius ≤ Internal.boundaryDuration F C C.a0 C.a1)
    (hδ : δ ≤ 1/(16*K))
    (hObservation : Internal.boundaryObservation F C c C.a0 C.a1 ≤
      δ*Internal.boundaryTrace C F.m C.a0)
    (hp : (s,t) ∈ smallMassVolterraRegion ui F C K
      (32*((2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0))) :
    |smallMassVolterraRemainder hSource hC hGeometry hκ hK c
      hMass hBudget hδ hObservation ⟨(s,t),hp⟩| ≤
    smallMassVolterraRemainderConstant K *
      ((2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0)/
      Real.sqrt (radiusCylinderChartRadius F C s t)*
      Real.sqrt (Internal.boundaryObservation F C c C.a0 C.a1) := by
  let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
  let E := Internal.boundaryObservation F C c C.a0 C.a1
  let r := radiusCylinderChartRadius F C s t
  have hBound := source_smallMassVolterraRegion_remainder_bound
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation ⟨(s,t),hp⟩
  change |smallMassVolterraRemainder hSource hC hGeometry hκ hK c
    hMass hBudget hδ hObservation ⟨(s,t),hp⟩| ≤
    2*M*((32/3:ℝ)*Real.sqrt (K*E)+16*Real.sqrt 2*Real.sqrt (3*(1+K)*E))*
      r^(-(1:ℝ)/2) at hBound
  have hA : 0 ≤ 3*(1+K) := by have := zero_le_one.trans hK; positivity
  rw [Real.sqrt_mul (zero_le_one.trans hK),Real.sqrt_mul hA] at hBound
  have hM : 0 < M := mul_pos (by positivity) hMass
  have hb0 : 0 < 32*M := by positivity
  have hr : 0 < r := lt_of_lt_of_le hb0 hp.2.2
  have hPower : r^(-(1:ℝ)/2) = 1/Real.sqrt r := by
    have hExp : -(1:ℝ)/2 = -((1:ℝ)/2) := by ring
    rw [hExp,Real.rpow_neg hr.le,← Real.sqrt_eq_rpow r]
    simp only [one_div]
  calc
    |smallMassVolterraRemainder hSource hC hGeometry hκ hK c
        hMass hBudget hδ hObservation ⟨(s,t),hp⟩| ≤
      2*M*((32/3:ℝ)*(Real.sqrt K*Real.sqrt E)+
        16*Real.sqrt 2*(Real.sqrt (3*(1+K))*Real.sqrt E))*r^(-(1:ℝ)/2) := hBound
    _ = smallMassVolterraRemainderConstant K*M/Real.sqrt r*Real.sqrt E := by
      rw [hPower]
      dsimp [smallMassVolterraRemainderConstant]
      ring

end ExtensionPrinciple.Proofs
