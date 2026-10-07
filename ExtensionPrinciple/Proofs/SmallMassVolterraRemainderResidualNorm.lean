import ExtensionPrinciple.Proofs.SmallMassVolterraRemainderForcingBound
import ExtensionPrinciple.Proofs.SmallMassVolterraWeightConjugacy
import ExtensionPrinciple.Proofs.SmallMassWeightedVolterraLinearOperator
import ExtensionPrinciple.Proofs.SidewaysBoundaryObservation

/-! The source-derived forcing estimate gives the weighted residual bound
for the actual remainder, latest TeX 1337–1340. Compactness and the weight
conjugacy are constructed internally on the actual source region. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

theorem source_smallMassVolterraRegion_remainder_residual_norm_bound
    {ui κ K δ : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hGeometry : Internal.CylinderGeometry (originalTriangle ui) F C κ K)
    (hκ : 0 < κ) (hK : 1 ≤ K) (c : ℝ)
    (hMass : 0 < Internal.boundaryTrace C F.m C.a0)
    (hBudget : K*C.radius ≤ Internal.boundaryDuration F C C.a0 C.a1)
    (hδ : δ ≤ 1/(16*K))
    (hObservation : Internal.boundaryObservation F C c C.a0 C.a1 ≤
      δ*Internal.boundaryTrace C F.m C.a0) :
    let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
    let E := Internal.boundaryObservation F C c C.a0 C.a1
    let b0 := 32*M
    let S := smallMassVolterraRegion ui F C K b0
    letI : CompactSpace S :=
      isCompact_iff_compactSpace.mp (smallMassVolterraRegion_isCompact hSource hC hK)
    let hClosed : IsClosed S := (smallMassVolterraRegion_isCompact hSource hC hK).isClosed
    let Rem := smallMassVolterraRemainder hSource hC hGeometry hκ hK c
      hMass hBudget hδ hObservation
    let Re := closedRegionContinuousExtension hClosed Rem
    let q := -(1:ℝ)/2
    let hq : q = 0 ∨ q = (1:ℝ)/2 ∨ q = -(1:ℝ)/2 := Or.inr (Or.inr rfl)
    let f := smallMassVolterraWeight hSource hC
      (by positivity) q Rem
    let A := smallMassWeightedVolterraLinearOperator hSource hC hGeometry hκ hK c
      hMass hBudget hδ hObservation hq
    ‖f-A f‖ ≤ M*((32/3:ℝ)*Real.sqrt (K*E)+
      16*Real.sqrt 2*Real.sqrt (3*(1+K)*E)) := by
  let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
  let E := Internal.boundaryObservation F C c C.a0 C.a1
  let b0 := 32*M
  have hb0 : 0 < b0 := by dsimp [b0]; positivity
  let S := smallMassVolterraRegion ui F C K b0
  letI : CompactSpace S :=
    isCompact_iff_compactSpace.mp (smallMassVolterraRegion_isCompact hSource hC hK)
  let hClosed : IsClosed S := (smallMassVolterraRegion_isCompact hSource hC hK).isClosed
  let Rem := smallMassVolterraRemainder hSource hC hGeometry hκ hK c
    hMass hBudget hδ hObservation
  let Re := closedRegionContinuousExtension hClosed Rem
  let q := -(1:ℝ)/2
  let hq : q = 0 ∨ q = (1:ℝ)/2 ∨ q = -(1:ℝ)/2 := Or.inr (Or.inr rfl)
  let f := smallMassVolterraWeight hSource hC hb0 q Rem
  let A := smallMassWeightedVolterraLinearOperator hSource hC hGeometry hκ hK c
    hMass hBudget hδ hObservation hq
  let V : Point → ℝ := fun p => radiusCylinderChartWavePotential F C p.1 p.2
  have hTime : 0 ≤ radiusCylinderBoundaryTime F C C.a1 :=
    (radiusCylinder_coordinate_inverse_properties hSource hC).1.1.le
  have hE0 : (∫ x in 0..radiusCylinderBoundaryTime F C C.a1,
      (radiusCylinderChartRadialBoundary F C c x)^2) ≤ E :=
    radiusCylinder_chartObservation_partial_radial_budget hSource hC c
      ⟨hTime,le_rfl⟩
  have hE : 0 ≤ E :=
    (intervalIntegral.integral_nonneg hTime
      (fun x _ => sq_nonneg (radiusCylinderChartRadialBoundary F C c x))).trans hE0
  have hCoeff : 0 ≤ M*((32/3:ℝ)*Real.sqrt (K*E)+
      16*Real.sqrt 2*Real.sqrt (3*(1+K)*E)) := by positivity
  have hPoint : ∀ p : S,
      |(f-A f) p| ≤ M*((32/3:ℝ)*Real.sqrt (K*E)+
        16*Real.sqrt 2*Real.sqrt (3*(1+K)*E)) := by
    intro p
    let r : ℝ := radiusCylinderChartRadius F C p.1.1 p.1.2
    have hp := p.property
    have hr : 0 < r := lt_of_lt_of_le hb0 p.property.2.2
    have hRePoint : Re p.1 = Rem p := by
      exact closedRegionContinuousExtension_apply_eq hClosed Rem p.1 hp
    have hWeightValue : f p = r^(-q)*Rem p := by
      dsimp [f,r]
      exact smallMassVolterraWeight_apply hSource hC hb0 q Rem p
    have hOperatorValue : A f p = r^(-q)*
        sidewaysVolterraOperator V Re p.1.1 p.1.2 := by
      change smallMassWeightedVolterraLinearOperator hSource hC hGeometry hκ hK c
        hMass hBudget hδ hObservation hq f p = _
      rw [smallMassWeightedVolterraLinearOperator_apply
        hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hq f]
      rw [smallMassWeightedVolterraContinuousMap_weight_conjugacy
        hSource hC hK hb0 q Rem p]
    have hForcing := source_smallMassVolterraRegion_remainder_forcing_bound
      hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation
      (s := p.1.1) (t := p.1.2) hp
    change |Re p.1-sidewaysVolterraOperator V Re p.1.1 p.1.2| ≤
      M*((32/3:ℝ)*Real.sqrt (K*E)+
        16*Real.sqrt 2*Real.sqrt (3*(1+K)*E))*r^(-(1:ℝ)/2) at hForcing
    have hResidual : (f-A f) p =
        r^(-q)*(Re p.1-sidewaysVolterraOperator V Re p.1.1 p.1.2) := by
      change f p-A f p = _
      rw [hWeightValue,hOperatorValue,← hRePoint]
      ring
    have hNegQ : -q = (1:ℝ)/2 := by dsimp [q]; ring
    have hWeightNonneg : 0 ≤ r^(-q) := Real.rpow_nonneg hr.le (-q)
    have hCancel : r^(-q)*r^(-(1:ℝ)/2) = 1 := by
      have hExponent : (1:ℝ)/2+(-(1:ℝ)/2) = 0 := by ring
      rw [hNegQ,← Real.rpow_add hr,hExponent]
      exact Real.rpow_zero r
    calc
      |(f-A f) p| = r^(-q)*
          |Re p.1-sidewaysVolterraOperator V Re p.1.1 p.1.2| := by
        rw [hResidual,abs_mul,abs_of_nonneg hWeightNonneg]
      _ ≤ r^(-q)*(M*((32/3:ℝ)*Real.sqrt (K*E)+
          16*Real.sqrt 2*Real.sqrt (3*(1+K)*E))*r^(-(1:ℝ)/2)) :=
        mul_le_mul_of_nonneg_left hForcing hWeightNonneg
      _ = M*((32/3:ℝ)*Real.sqrt (K*E)+
          16*Real.sqrt 2*Real.sqrt (3*(1+K)*E)) := by
        calc
          _ = (M*((32/3:ℝ)*Real.sqrt (K*E)+
              16*Real.sqrt 2*Real.sqrt (3*(1+K)*E)))*
              (r^(-q)*r^(-(1:ℝ)/2)) := by ring
          _ = _ := by rw [hCancel,mul_one]
  exact (ContinuousMap.norm_le _ hCoeff).mpr (fun p => by
    simpa only [Real.norm_eq_abs] using hPoint p)

end ExtensionPrinciple.Proofs
