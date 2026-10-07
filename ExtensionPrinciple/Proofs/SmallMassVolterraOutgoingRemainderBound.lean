import ExtensionPrinciple.Proofs.SmallMassVolterraOutgoingDomination
import ExtensionPrinciple.Proofs.SmallMassVolterraRemainderBound

/-! The literal remainder contribution to the outgoing scalar derivative error,
latest TeX1367–1373. The constructed remainder bound and the proved q=-1/2
outgoing kernel estimate are consumed internally. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

theorem source_smallMassVolterraRegion_outgoing_remainder_bound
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
    let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
    let E := Internal.boundaryObservation F C c C.a0 C.a1
    let S := smallMassVolterraRegion ui F C K (32*M)
    let Rem := smallMassVolterraRemainder hSource hC hGeometry hκ hK c
      hMass hBudget hδ hObservation
    let Re := closedRegionContinuousExtension
      (smallMassVolterraRegion_isCompact hSource hC hK).isClosed Rem
    |∫ σ in t..s, radiusCylinderChartWavePotential F C s σ*Re (s,σ)| ≤
      (16/5:ℝ)*M^2*((32/3:ℝ)*Real.sqrt (K*E)+
        16*Real.sqrt 2*Real.sqrt (3*(1+K)*E))*
        (radiusCylinderChartRadius F C s t)^(-(5:ℝ)/2) := by
  let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
  let b0 := 32*M
  let S := smallMassVolterraRegion ui F C K b0
  let E := Internal.boundaryObservation F C c C.a0 C.a1
  let Rem := smallMassVolterraRemainder hSource hC hGeometry hκ hK c
    hMass hBudget hδ hObservation
  let hClosed : IsClosed S := (smallMassVolterraRegion_isCompact hSource hC hK).isClosed
  let Re := closedRegionContinuousExtension hClosed Rem
  let B := (32/3:ℝ)*Real.sqrt (K*E)+16*Real.sqrt 2*Real.sqrt (3*(1+K)*E)
  let N := 2*M*B
  change |∫ σ in t..s, radiusCylinderChartWavePotential F C s σ*Re (s,σ)| ≤
    (16/5:ℝ)*M^2*B*(radiusCylinderChartRadius F C s t)^(-(5:ℝ)/2)
  have hM : 0 < M := mul_pos (by positivity) hMass
  have hN : 0 ≤ N := by dsimp [N,B]; positivity
  have hRe : ContinuousOn (fun p : Point => Re p) S := Re.continuous.continuousOn
  have hBound : ∀ p ∈ S,
      |Re p| ≤ N*(radiusCylinderChartRadius F C p.1 p.2)^(-(1:ℝ)/2) := by
    intro p hpS
    have hRem := source_smallMassVolterraRegion_remainder_bound
      hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation
    change ∀ p : S, |Rem p| ≤ 2*M*B*
      (radiusCylinderChartRadius F C p.1.1 p.1.2)^(-(1:ℝ)/2) at hRem
    rw [closedRegionContinuousExtension_apply_eq hClosed Rem p hpS]
    exact hRem ⟨p,hpS⟩
  have hDom := source_smallMassVolterraRegion_outgoing_weighted_domination
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hp
    (q := -(1:ℝ)/2) (by norm_num) hN hRe hBound
  have hExp : -(1:ℝ)/2-2 = -(5:ℝ)/2 := by norm_num
  rw [hExp] at hDom
  convert hDom using 1 <;> ring

end ExtensionPrinciple.Proofs
