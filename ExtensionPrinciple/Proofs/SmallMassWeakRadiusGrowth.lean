import ExtensionPrinciple.Proofs.SmallMassWeakChartRates
import ExtensionPrinciple.Proofs.SmallMassVolterraInvariance
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The quantitative weak-collar incoming radius growth, latest
TeX1273–1277. Every comparison point lies in the same entered source region.
The half-rate bound is produced from P12, never assumed as a root estimate. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

theorem source_radiusCylinder_small_observation_weak_radius_growth
    {ui κ K δ s t σ : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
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
      (32*((2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0)))
    (hσ : σ ∈ Set.Icc t s) :
    radiusCylinderChartRadius F C s t+(s-σ)/2 ≤ radiusCylinderChartRadius F C σ t := by
  let I := Set.Icc σ s
  let f := fun x => radiusCylinderChartRadius F C x t+x/2
  let rate := fun x => radiusCylinderOutgoingRate F C
    (radiusCylinderOutgoingTimeInverse F C x) (radiusCylinderIncomingTimeInverse F C t)
  have hPoints : ∀ x ∈ I, (x,t) ∈ smallMassVolterraRegion ui F C K
      (32*((2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0)) := by
    intro x hx
    exact (smallMassVolterraRegion_integration_points hSource hC hK hp
      ⟨hσ.1.trans hx.1,hx.2⟩ ⟨le_rfl,hσ.1.trans hx.1⟩).1
  have hDerivative : ∀ x ∈ I, HasDerivWithinAt f (rate x+(1:ℝ)/2) I x := by
    intro x hx
    have hPartial := (radiusCylinder_chartRadius_partialDerivatives hSource hC x t (hPoints x hx).1).1
    have hRestricted := hPartial.mono (fun y hy => (hPoints y hy).1)
    exact hRestricted.add ((hasDerivWithinAt_id (x := x) (s := I)).div_const 2)
  have hContinuous : ContinuousOn f I := fun x hx => (hDerivative x hx).continuousWithinAt
  have hSign : ∀ x ∈ I, rate x+(1:ℝ)/2 ≤ 0 := by
    intro x hx
    have hCert := hPoints x hx
    have hBounds := source_radiusCylinder_small_observation_weak_chart_rates
      hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hCert.1
      (hp.2.1.trans (hσ.1.trans hx.1)) hCert.2.2
    have hLower := hBounds.2.2.1
    change (1:ℝ)/2 ≤ -rate x at hLower
    linarith only [hLower]
  have hAnti : AntitoneOn f I := antitoneOn_of_hasDerivWithinAt_nonpos
    (f' := fun x => rate x+(1:ℝ)/2) (convex_Icc σ s) hContinuous
    (fun x hx => (hDerivative x (interior_subset hx)).mono interior_subset)
    (fun x hx => hSign x (interior_subset hx))
  have hComparison := hAnti ⟨le_rfl,hσ.2⟩ ⟨hσ.2,le_rfl⟩ hσ.2
  dsimp [f] at hComparison
  linarith only [hComparison]

end ExtensionPrinciple.Proofs
