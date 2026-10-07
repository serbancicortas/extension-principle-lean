import ExtensionPrinciple.Proofs.SmallMassWeightedVolterraMap
import ExtensionPrinciple.Proofs.SmallMassWeightedVolterraDomination

/-! The source-produced contraction bound in the three weighted norms,
latest TeX1284–1288. Compactness is supplied internally. The test-function
size premise of domination is discharged from the actual continuous-map norm.
No operator norm, scalar estimate, or resolvent witness is assumed. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

theorem source_smallMassWeightedVolterraContinuousMap_pointwise_bound
    {ui κ K δ q : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hGeometry : Internal.CylinderGeometry (originalTriangle ui) F C κ K)
    (hκ : 0 < κ) (hK : 1 ≤ K) (c : ℝ)
    (hMass : 0 < Internal.boundaryTrace C F.m C.a0)
    (hBudget : K*C.radius ≤ Internal.boundaryDuration F C C.a0 C.a1)
    (hδ : δ ≤ 1/(16*K))
    (hObservation : Internal.boundaryObservation F C c C.a0 C.a1 ≤
      δ*Internal.boundaryTrace C F.m C.a0)
    (hq : q = 0 ∨ q = (1:ℝ)/2 ∨ q = -(1:ℝ)/2) :
    let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
    let b0 := 32*M
    letI : CompactSpace (smallMassVolterraRegion ui F C K b0) :=
      isCompact_iff_compactSpace.mp (smallMassVolterraRegion_isCompact hSource hC hK)
    ∀ g : C(smallMassVolterraRegion ui F C K b0,ℝ),
      ∀ p : smallMassVolterraRegion ui F C K b0,
      |smallMassWeightedVolterraContinuousMap hSource hC hK
          (by dsimp [b0,M]; positivity) q g p| ≤ (1:ℝ)/3*‖g‖ := by
  let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
  let b0 := 32*M
  let S := smallMassVolterraRegion ui F C K b0
  letI : CompactSpace S :=
    isCompact_iff_compactSpace.mp (smallMassVolterraRegion_isCompact hSource hC hK)
  have hM : 0 < M := mul_pos (by positivity) hMass
  have hb0 : 0 < b0 := by dsimp [b0]; positivity
  change ∀ (g : C(S,ℝ)) (p : S),
    |smallMassWeightedVolterraContinuousMap hSource hC hK hb0 q g p| ≤ (1:ℝ)/3*‖g‖
  intro g p
  have hClosed : IsClosed S := (smallMassVolterraRegion_isCompact hSource hC hK).isClosed
  let e := closedRegionContinuousExtension hClosed g
  let r : Point → ℝ := fun z => radiusCylinderChartRadius F C z.1 z.2
  let f : Point → ℝ := fun z => r z^q * e z
  have hPositive : ∀ z ∈ S, 0 < r z := fun z hz => hb0.trans_le hz.2.2
  have hRadius : ContinuousOn r S :=
    (source_smallMassVolterraRegion_fields_continuousOn (K := K) hSource hC hb0 c).2.2.1
  have hWeight : ContinuousOn (fun z => r z^q) S :=
    hRadius.rpow_const (fun z hz => Or.inl (hPositive z hz).ne')
  have hf : ContinuousOn f S := hWeight.mul e.continuous.continuousOn
  have hSize : ∀ z ∈ S, |f z| ≤ ‖g‖*r z^q := by
    intro z hz
    have he : e z = g ⟨z,hz⟩ := closedRegionContinuousExtension_apply_eq hClosed g z hz
    have hValue : |e z| ≤ ‖g‖ := by
      rw [he]
      exact (ContinuousMap.norm_coe_le_norm g ⟨z,hz⟩)
    have hPow : 0 ≤ r z^q := Real.rpow_nonneg (hPositive z hz).le q
    calc
      |f z| = r z^q*|e z| := by dsimp [f]; rw [abs_mul,abs_of_nonneg hPow]
      _ ≤ r z^q*‖g‖ := mul_le_mul_of_nonneg_left hValue hPow
      _ = ‖g‖*r z^q := mul_comm _ _
  have hqOne : q < 1 := by rcases hq with rfl | rfl | rfl <;> norm_num
  have hDom := source_radiusCylinder_small_observation_weighted_volterra_domination
    hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation p.property
      hqOne (norm_nonneg g) hf hSize
  have hr : 0 < r p := hPositive p p.property
  let d := (2-q)*(1-q)
  have hDenLower : (3:ℝ)/4 ≤ d := by
    rcases hq with rfl | rfl | rfl <;> norm_num [d]
  have hDen : 0 < d := lt_of_lt_of_le (by norm_num : (0:ℝ)<3/4) hDenLower
  have hCut : 32*M ≤ r p := p.property.2.2
  have hFirst : 24*M ≤ (3:ℝ)/4*r p := by nlinarith only [hCut]
  have hProd : 24*M ≤ d*r p :=
    hFirst.trans (mul_le_mul_of_nonneg_right hDenLower hr.le)
  have hCoef : 8*M/(d*r p) ≤ (1:ℝ)/3 := by
    apply (div_le_iff₀ (mul_pos hDen hr)).mpr
    nlinarith only [hProd]
  have hPower : (r p)^(-q)*(r p)^(q-1) = (r p)^(-1:ℝ) := by
    rw [← Real.rpow_add hr]
    congr 1
    ring
  rw [smallMassWeightedVolterraContinuousMap_apply]
  change |(r p)^(-q)*sidewaysVolterraOperator
    (fun z : Point => radiusCylinderChartWavePotential F C z.1 z.2) f p.1.1 p.1.2| ≤
    (1:ℝ)/3*‖g‖
  rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg hr.le (-q))]
  calc
    (r p)^(-q)*|sidewaysVolterraOperator
        (fun z : Point => radiusCylinderChartWavePotential F C z.1 z.2) f p.1.1 p.1.2|
      ≤ (r p)^(-q)*(‖g‖*(8*M/d)*(r p)^(q-1)) :=
        mul_le_mul_of_nonneg_left hDom (Real.rpow_nonneg hr.le (-q))
    _ = ‖g‖*(8*M/d)*((r p)^(-q)*(r p)^(q-1)) := by ring
    _ = ‖g‖*(8*M/(d*r p)) := by
      rw [hPower,Real.rpow_neg_one]
      field_simp [hDen.ne',hr.ne'] <;> ring
    _ ≤ ‖g‖*((1:ℝ)/3) := mul_le_mul_of_nonneg_left hCoef (norm_nonneg g)
    _ = (1:ℝ)/3*‖g‖ := mul_comm _ _

end ExtensionPrinciple.Proofs
