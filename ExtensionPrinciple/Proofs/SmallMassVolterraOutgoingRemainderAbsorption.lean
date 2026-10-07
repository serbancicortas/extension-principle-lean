import ExtensionPrinciple.Proofs.SmallMassVolterraOutgoingRemainderBound
import ExtensionPrinciple.Proofs.SmallMassPowerAbsorption

/-! The actual cutoff absorption in the outgoing remainder derivative error,
latest TeX1367–1373. Region membership supplies the radius cutoff and all
positivity data for the shared real-power absorption lemma internally. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

theorem source_smallMassVolterraRegion_outgoing_remainder_absorbed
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
      (1/10:ℝ)*M*((32/3:ℝ)*Real.sqrt (K*E)+
        16*Real.sqrt 2*Real.sqrt (3*(1+K)*E))*
        (radiusCylinderChartRadius F C s t)^(-(3:ℝ)/2) := by
  let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
  let b0 := 32*M
  let S := smallMassVolterraRegion ui F C K b0
  let E := Internal.boundaryObservation F C c C.a0 C.a1
  let Rem := smallMassVolterraRemainder hSource hC hGeometry hκ hK c
    hMass hBudget hδ hObservation
  let hClosed : IsClosed S := (smallMassVolterraRegion_isCompact hSource hC hK).isClosed
  let Re := closedRegionContinuousExtension hClosed Rem
  let B := (32/3:ℝ)*Real.sqrt (K*E)+16*Real.sqrt 2*Real.sqrt (3*(1+K)*E)
  let r := radiusCylinderChartRadius F C s t
  change |∫ σ in t..s, radiusCylinderChartWavePotential F C s σ*Re (s,σ)| ≤
    (1/10:ℝ)*M*B*r^(-(3:ℝ)/2)
  have hM : 0 < M := mul_pos (by positivity) hMass
  have hCutoff : 32*M ≤ r := hp.2.2
  have hr : 0 < r := (mul_pos (by norm_num : (0:ℝ)<32) hM).trans_le hCutoff
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hRaw := source_smallMassVolterraRegion_outgoing_remainder_bound
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hp
  change |∫ σ in t..s, radiusCylinderChartWavePotential F C s σ*Re (s,σ)| ≤
    (16/5:ℝ)*M^2*B*r^(-(5:ℝ)/2) at hRaw
  have hAbsorb := smallMass_remainder_power_absorption
    (A := (16/5:ℝ)*B) hM.le hr (mul_nonneg (by norm_num) hB) hCutoff
  calc
    |∫ σ in t..s, radiusCylinderChartWavePotential F C s σ*Re (s,σ)| ≤
        (16/5:ℝ)*M^2*B*r^(-(5:ℝ)/2) := hRaw
    _ = ((16/5:ℝ)*B)*M^2*r^(-(5:ℝ)/2) := by ring
    _ ≤ (((16/5:ℝ)*B)/32)*M*r^(-(3:ℝ)/2) := hAbsorb
    _ = (1/10:ℝ)*M*B*r^(-(3:ℝ)/2) := by ring

end ExtensionPrinciple.Proofs
