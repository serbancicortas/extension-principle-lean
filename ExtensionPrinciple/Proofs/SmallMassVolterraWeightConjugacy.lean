import ExtensionPrinciple.Proofs.SmallMassWeightedVolterraMap
import ExtensionPrinciple.Proofs.SmallMassVolterraInvariance
import ExtensionPrinciple.Proofs.ClosedRegionVolterraCongruence

/-! Literal weighted-coordinate change for the resolvent norm at latest
TeX1284–1305,1337–1340. Ordinary continuous test functions are weighted on
actual S only; extension agreement certifies every operator value consumed. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

def smallMassVolterraWeight
    {ui K b0 : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hb0 : 0 < b0) (q : ℝ)
    (f : C(smallMassVolterraRegion ui F C K b0,ℝ)) :
    C(smallMassVolterraRegion ui F C K b0,ℝ) := by
  let S := smallMassVolterraRegion ui F C K b0
  let r : Point → ℝ := fun p => radiusCylinderChartRadius F C p.1 p.2
  have hRadius : ContinuousOn r S :=
    (source_smallMassVolterraRegion_fields_continuousOn (K := K) hSource hC hb0 0).2.2.1
  have hPositive : ∀ p ∈ S, 0 < r p := fun p hp => lt_of_lt_of_le hb0 hp.2.2
  have hWeight : ContinuousOn (fun p => r p^(-q)) S :=
    hRadius.rpow_const (fun p hp => Or.inl (hPositive p hp).ne')
  exact ⟨fun p => r p.1^(-q)*f p,
    (continuousOn_iff_continuous_restrict.mp hWeight).mul f.continuous⟩

theorem smallMassVolterraWeight_apply
    {ui K b0 : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hb0 : 0 < b0) (q : ℝ)
    (f : C(smallMassVolterraRegion ui F C K b0,ℝ))
    (p : smallMassVolterraRegion ui F C K b0) :
    smallMassVolterraWeight hSource hC hb0 q f p =
      (radiusCylinderChartRadius F C p.1.1 p.1.2)^(-q)*f p := by
  rfl

theorem smallMassWeightedVolterraContinuousMap_weight_conjugacy
    {ui K b0 : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hK : 1 ≤ K) (hb0 : 0 < b0) (q : ℝ)
    (f : C(smallMassVolterraRegion ui F C K b0,ℝ))
    (p : smallMassVolterraRegion ui F C K b0) :
    smallMassWeightedVolterraContinuousMap hSource hC hK hb0 q
      (smallMassVolterraWeight hSource hC hb0 q f) p =
      (radiusCylinderChartRadius F C p.1.1 p.1.2)^(-q)*
        sidewaysVolterraOperator
          (fun z : Point => radiusCylinderChartWavePotential F C z.1 z.2)
          (closedRegionContinuousExtension
            (smallMassVolterraRegion_isCompact hSource hC hK).isClosed f)
          p.1.1 p.1.2 := by
  let S := smallMassVolterraRegion ui F C K b0
  let r : Point → ℝ := fun z => radiusCylinderChartRadius F C z.1 z.2
  let V : Point → ℝ := fun z => radiusCylinderChartWavePotential F C z.1 z.2
  let hClosed : IsClosed S := (smallMassVolterraRegion_isCompact hSource hC hK).isClosed
  let wf := smallMassVolterraWeight hSource hC hb0 q f
  let fe := closedRegionContinuousExtension hClosed wf
  let Re := closedRegionContinuousExtension hClosed f
  have hAgreement : ∀ z ∈ S, r z^q*fe z = Re z := by
    intro z hz
    have hFe : fe z = r z^(-q)*f ⟨z,hz⟩ := by
      change closedRegionContinuousExtension hClosed wf z = r z^(-q)*f ⟨z,hz⟩
      rw [closedRegionContinuousExtension_apply_eq hClosed wf z hz]
      exact smallMassVolterraWeight_apply hSource hC hb0 q f ⟨z,hz⟩
    have hRe : Re z = f ⟨z,hz⟩ :=
      closedRegionContinuousExtension_apply_eq hClosed f z hz
    have hr : 0 < r z := lt_of_lt_of_le hb0 hz.2.2
    rw [hFe,hRe]
    calc
      r z^q*(r z^(-q)*f ⟨z,hz⟩) = (r z^q*r z^(-q))*f ⟨z,hz⟩ := by ring
      _ = f ⟨z,hz⟩ := by rw [← Real.rpow_add hr]; simp only [add_neg_cancel,Real.rpow_zero,one_mul]
  have hChart := (radiusCylinder_chartPoints_iff_axis_le_incoming_le_boundary
    hSource hC p.1.1 p.1.2).mp p.2.1
  have hPoints : ∀ σ ∈ Set.Icc p.1.2 p.1.1,
      ∀ z ∈ Set.Icc p.1.2 σ, (σ,z) ∈ S := by
    intro σ hσ z hz
    exact (smallMassVolterraRegion_integration_points hSource hC hK p.2 hσ hz).1
  have hOperator := closedRegion_sidewaysVolterraOperator_congr
    (K := V) hChart.2.2 hPoints hAgreement
  rw [smallMassWeightedVolterraContinuousMap_apply]
  change r p.1^(-q)*sidewaysVolterraOperator V (fun z => r z^q*fe z) p.1.1 p.1.2 =
    r p.1^(-q)*sidewaysVolterraOperator V Re p.1.1 p.1.2
  rw [hOperator]

end ExtensionPrinciple.Proofs
