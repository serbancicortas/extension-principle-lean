import ExtensionPrinciple.Internal.ThresholdObservation
import ExtensionPrinciple.Proofs.ThresholdDomainObservation
import ExtensionPrinciple.Proofs.ThresholdQuantitativeOrders

/-! Exact frozen P11 closure, latest TeX1030–1150. Literal constants are
chosen before epsilon, fields and cylinders. All observation and order estimates
are proved internally; no imported BV continuation or uniqueness is used. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

theorem thresholdBoundaryObservation_proved : Internal.thresholdBoundaryObservation := by
  intro κ K hκ hK
  let δ := κ/8
  let c0 := thresholdPreliminaryFluxConstant δ
  let Cε := fun ε => thresholdObservationDuration δ K ε
  let eε := fun ε => thresholdObservationScale c0 ε K (Cε ε)
    (thresholdObservationAmplitude c0 ε (Cε ε))
  let Corder := thresholdObservationOrderCoefficient δ c0 K
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hc0 : 0 < c0 := (threshold_preliminary_flux_constant_bounds hδ).1
  have hOrders := thresholdObservationConstants_quantitative_orders hδ hc0 hK
  refine ⟨Cε,eε,Corder,1,hOrders.1,zero_lt_one,?_,?_⟩
  · intro ε hε
    obtain ⟨_,hD,_,_,_,_,_,he,_,_,_⟩ :=
      thresholdObservationConstants_properties hδ hc0 hK hε
    refine ⟨hD,he,?_⟩
    intro D F C hSource hC hGeometry hLower hUpper hDuration c
    exact source_radiusCylinder_threshold_observation_any_domain
      hSource hC hGeometry hκ hK hε hLower hUpper hDuration c
  · intro ε hε hεOne
    exact hOrders.2 ε hε hεOne

end ExtensionPrinciple.Proofs
