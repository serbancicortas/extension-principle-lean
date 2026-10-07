import ExtensionPrinciple.Proofs.SmallMassWeakChartRates
import ExtensionPrinciple.Proofs.SmallMassVolterraRegion
import ExtensionPrinciple.Proofs.SidewaysNormalizedFields

/-! The weak-collar potential bound for radial integration, latest
TeX1273–1283. Mass, margin and lapse bounds are source-produced outputs.
The kernel is the existing literal wave potential, not an abstract operator. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

theorem source_radiusCylinder_small_observation_weak_potential_bound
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
    0 ≤ radiusCylinderChartWavePotential F C s t ∧
    radiusCylinderChartWavePotential F C s t ≤
      4*((2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0)*
        radiusCylinderIncomingRate F C (radiusCylinderOutgoingTimeInverse F C s)
          (radiusCylinderIncomingTimeInverse F C t)/(radiusCylinderChartRadius F C s t)^3 := by
  let u := radiusCylinderOutgoingTimeInverse F C s
  let v := radiusCylinderIncomingTimeInverse F C t
  let r := F.r u v
  let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
  let A := -radiusCylinderOutgoingRate F C u v
  let B := radiusCylinderIncomingRate F C u v
  let Q := 1-mu F u v
  have hM : 0 < M := mul_pos (by positivity) hMass
  have hRadius : 0 < r := (mul_pos (by norm_num : (0:ℝ)<32) hM).trans_le hp.2.2
  have hOld := ((radiusCylinder_chart_bijection hSource hC).2 (s,t) hp.1).1
  have hm := source_radiusCylinder_small_observation_interior_mass_bound
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation _ hOld
  have hRates := source_radiusCylinder_small_observation_weak_chart_rates
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hp.1
      (hp.2.1.trans ((radiusCylinder_chartPoints_iff_axis_le_incoming_le_boundary hSource hC s t).mp hp.1).2.2)
      hp.2.2
  have hQ : 0 < Q := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) hRates.1
  have hA : 0 ≤ A := (by norm_num : (0:ℝ)≤1/2).trans hRates.2.2.1
  have hB : 0 ≤ B := (by norm_num : (0:ℝ)≤1/2).trans hRates.2.2.2.2.1
  have hFactor : A/Q ≤ 2 := by
    apply (div_le_iff₀ hQ).2
    have hUpper := hRates.2.2.2.1
    have hLower := hRates.1
    change A ≤ 1 at hUpper
    change (1:ℝ)/2 ≤ Q at hLower
    linarith only [hUpper,hLower]
  have hFactorNonneg : 0 ≤ A/Q := div_nonneg hA hQ.le
  have hFormula : radiusCylinderChartWavePotential F C s t =
      (2*F.m u v/r^3)*(A/Q)*B := by
    rw [radiusCylinderChartWavePotential_eq_rates]
    change -(mu F u v*radiusCylinderOutgoingRate F C u v*B)/
      (Q*r^2) = (2*F.m u v/r^3)*(A/Q)*B
    have hMu : mu F u v = 2*F.m u v/r := mu_eq_mass_ratio_on hSource hOld.1
    rw [hMu]
    dsimp [A]
    field_simp [hRadius.ne',hQ.ne']
  have hMassFactor : 0 ≤ 2*F.m u v/r^3 := div_nonneg (mul_nonneg (by norm_num) hm.1) (pow_nonneg hRadius.le 3)
  have hFirst : (2*F.m u v/r^3)*(A/Q) ≤ (2*M/r^3)*2 :=
    mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm.2 (by norm_num))
      (pow_nonneg hRadius.le 3)) hFactor hFactorNonneg
      (div_nonneg (mul_nonneg (by norm_num) hM.le) (pow_nonneg hRadius.le 3))
  rw [hFormula]
  refine ⟨mul_nonneg (mul_nonneg hMassFactor hFactorNonneg) hB,?_⟩
  calc
    (2*F.m u v/r^3)*(A/Q)*B ≤ ((2*M/r^3)*2)*B := mul_le_mul_of_nonneg_right hFirst hB
    _ = 4*M*B/r^3 := by ring

end ExtensionPrinciple.Proofs
