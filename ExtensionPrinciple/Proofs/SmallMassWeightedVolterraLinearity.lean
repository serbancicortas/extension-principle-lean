import ExtensionPrinciple.Proofs.SmallMassWeightedVolterraMap
import ExtensionPrinciple.Proofs.ClosedRegionVolterraCongruence
import ExtensionPrinciple.Proofs.ClosedRegionVolterraLinearity
import ExtensionPrinciple.Proofs.SmallMassVolterraRegularity
import ExtensionPrinciple.Proofs.SmallMassVolterraInvariance

/-! Linearity of the concrete weighted Volterra action on continuous
functions on the actual source region, latest TeX1284–1305. The chosen
ambient extensions need agree only at certified integration points. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- The concrete weighted source action is additive. Its selected extensions
are compared only on the closed source region traversed by the integrals. -/
theorem smallMassWeightedVolterraContinuousMap_add
    {ui K b0 : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hK : 1 ≤ K) (hb0 : 0 < b0) (q : ℝ)
    (f g : C(smallMassVolterraRegion ui F C K b0,ℝ)) :
    smallMassWeightedVolterraContinuousMap hSource hC hK hb0 q (f+g) =
      smallMassWeightedVolterraContinuousMap hSource hC hK hb0 q f +
        smallMassWeightedVolterraContinuousMap hSource hC hK hb0 q g := by
  let S := smallMassVolterraRegion ui F C K b0
  let hClosed : IsClosed S := (smallMassVolterraRegion_isCompact hSource hC hK).isClosed
  let V : Point → ℝ := fun z => radiusCylinderChartWavePotential F C z.1 z.2
  let R : Point → ℝ := fun z => radiusCylinderChartRadius F C z.1 z.2
  let W : Point → ℝ := fun z => R z^q
  let ExtSum : Point → ℝ := closedRegionContinuousExtension hClosed (f+g)
  let ExtF : Point → ℝ := closedRegionContinuousExtension hClosed f
  let ExtG : Point → ℝ := closedRegionContinuousExtension hClosed g
  let HSum : Point → ℝ := fun z => W z*ExtSum z
  let HF : Point → ℝ := fun z => W z*ExtF z
  let HG : Point → ℝ := fun z => W z*ExtG z
  have hFields := source_smallMassVolterraRegion_fields_continuousOn
    (K := K) hSource hC hb0 0
  have hRcontinuous : ContinuousOn R S := by
    change ContinuousOn (fun z : Point => radiusCylinderChartRadius F C z.1 z.2) S
    exact hFields.2.2.1
  have hVcontinuous : ContinuousOn V S := by
    change ContinuousOn (fun z : Point => radiusCylinderChartWavePotential F C z.1 z.2) S
    exact hFields.2.2.2.2.1
  have hRpositive : ∀ z ∈ S, 0 < R z := by
    intro z hz
    exact hb0.trans_le hz.2.2
  have hWcontinuous : ContinuousOn W S :=
    hRcontinuous.rpow_const (fun z hz => Or.inl (ne_of_gt (hRpositive z hz)))
  have hExtFcontinuous : ContinuousOn ExtF S :=
    (closedRegionContinuousExtension hClosed f).continuous.continuousOn
  have hExtGcontinuous : ContinuousOn ExtG S :=
    (closedRegionContinuousExtension hClosed g).continuous.continuousOn
  have hHFcontinuous : ContinuousOn HF S := hWcontinuous.mul hExtFcontinuous
  have hHGcontinuous : ContinuousOn HG S := hWcontinuous.mul hExtGcontinuous
  have hts : ∀ p : S, p.1.2 ≤ p.1.1 := by
    intro p
    exact ((radiusCylinder_chartPoints_iff_axis_le_incoming_le_boundary
      hSource hC p.1.1 p.1.2).mp p.2.1).2.2
  have hPoints : ∀ p : S, ∀ σ ∈ Set.Icc p.1.2 p.1.1,
      ∀ z ∈ Set.Icc p.1.2 σ, (σ,z) ∈ S := by
    intro p σ hσ z hz
    exact (smallMassVolterraRegion_integration_points hSource hC hK p.2 hσ hz).1
  have hAgree : ∀ z ∈ S, HSum z = HF z + HG z := by
    intro z hz
    have hExtSum := closedRegionContinuousExtension_apply_eq hClosed (f+g) z hz
    have hExtF := closedRegionContinuousExtension_apply_eq hClosed f z hz
    have hExtG := closedRegionContinuousExtension_apply_eq hClosed g z hz
    calc
      HSum z = W z*((f+g) ⟨z,hz⟩) := by
        exact congrArg (fun x : ℝ => W z*x) hExtSum
      _ = W z*(f ⟨z,hz⟩+g ⟨z,hz⟩) := by rw [ContinuousMap.add_apply]
      _ = W z*(ExtF z+ExtG z) := by rw [←hExtF,←hExtG]
      _ = HF z+HG z := by dsimp [HF,HG]; ring
  ext p
  have hts' := hts p
  have hPoints' : ∀ σ ∈ Set.Icc p.1.2 p.1.1,
      ∀ z ∈ Set.Icc p.1.2 σ, (σ,z) ∈ S := hPoints p
  have hAgree' : ∀ z ∈ S, HSum z = HF z+HG z := hAgree
  have hCong := closedRegion_sidewaysVolterraOperator_congr (K := V) hts' hPoints' hAgree'
  have hAdd := closedRegion_sidewaysVolterraOperator_add (K := V) hClosed hVcontinuous
    hHFcontinuous hHGcontinuous hts' hPoints'
  have hMapF := smallMassWeightedVolterraContinuousMap_apply hSource hC hK hb0 q f p
  have hMapG := smallMassWeightedVolterraContinuousMap_apply hSource hC hK hb0 q g p
  change radiusCylinderChartRadius F C p.1.1 p.1.2 ^ (-q) *
      sidewaysVolterraOperator V HSum p.1.1 p.1.2 =
    (radiusCylinderChartRadius F C p.1.1 p.1.2 ^ (-q) *
      sidewaysVolterraOperator V HF p.1.1 p.1.2) +
    (radiusCylinderChartRadius F C p.1.1 p.1.2 ^ (-q) *
      sidewaysVolterraOperator V HG p.1.1 p.1.2)
  calc
    radiusCylinderChartRadius F C p.1.1 p.1.2 ^ (-q) *
        sidewaysVolterraOperator V HSum p.1.1 p.1.2 =
      radiusCylinderChartRadius F C p.1.1 p.1.2 ^ (-q) *
        sidewaysVolterraOperator V (fun z => HF z+HG z) p.1.1 p.1.2 :=
          congrArg (fun x : ℝ => radiusCylinderChartRadius F C p.1.1 p.1.2 ^ (-q)*x) hCong
    _ = radiusCylinderChartRadius F C p.1.1 p.1.2 ^ (-q) *
        sidewaysVolterraOperator V HF p.1.1 p.1.2 +
        radiusCylinderChartRadius F C p.1.1 p.1.2 ^ (-q) *
        sidewaysVolterraOperator V HG p.1.1 p.1.2 := by
          rw [hAdd]
          ring
    _ = (smallMassWeightedVolterraContinuousMap hSource hC hK hb0 q f) p +
        (smallMassWeightedVolterraContinuousMap hSource hC hK hb0 q g) p := by
          rw [←hMapF,←hMapG]

/-- The concrete weighted source action is homogeneous over the real
scalars; its chosen extension agrees with the scaled test function throughout
the actual integration region. -/
theorem smallMassWeightedVolterraContinuousMap_smul
    {ui K b0 : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hK : 1 ≤ K) (hb0 : 0 < b0) (q a : ℝ)
    (f : C(smallMassVolterraRegion ui F C K b0,ℝ)) :
    smallMassWeightedVolterraContinuousMap hSource hC hK hb0 q (a • f) =
      a • smallMassWeightedVolterraContinuousMap hSource hC hK hb0 q f := by
  let S := smallMassVolterraRegion ui F C K b0
  let hClosed : IsClosed S := (smallMassVolterraRegion_isCompact hSource hC hK).isClosed
  let V : Point → ℝ := fun z => radiusCylinderChartWavePotential F C z.1 z.2
  let R : Point → ℝ := fun z => radiusCylinderChartRadius F C z.1 z.2
  let W : Point → ℝ := fun z => R z^q
  let ExtScaled : Point → ℝ := closedRegionContinuousExtension hClosed (a • f)
  let ExtF : Point → ℝ := closedRegionContinuousExtension hClosed f
  let HScaled : Point → ℝ := fun z => W z*ExtScaled z
  let HF : Point → ℝ := fun z => W z*ExtF z
  have hts : ∀ p : S, p.1.2 ≤ p.1.1 := by
    intro p
    exact ((radiusCylinder_chartPoints_iff_axis_le_incoming_le_boundary
      hSource hC p.1.1 p.1.2).mp p.2.1).2.2
  have hPoints : ∀ p : S, ∀ σ ∈ Set.Icc p.1.2 p.1.1,
      ∀ z ∈ Set.Icc p.1.2 σ, (σ,z) ∈ S := by
    intro p σ hσ z hz
    exact (smallMassVolterraRegion_integration_points hSource hC hK p.2 hσ hz).1
  have hAgree : ∀ z ∈ S, HScaled z = a*HF z := by
    intro z hz
    have hExtScaled := closedRegionContinuousExtension_apply_eq hClosed (a • f) z hz
    have hExtF := closedRegionContinuousExtension_apply_eq hClosed f z hz
    calc
      HScaled z = W z*((a • f) ⟨z,hz⟩) :=
        congrArg (fun x : ℝ => W z*x) hExtScaled
      _ = W z*(a*f ⟨z,hz⟩) := by rw [ContinuousMap.smul_apply,smul_eq_mul]
      _ = W z*(a*ExtF z) := by rw [←hExtF]
      _ = a*HF z := by dsimp [HF]; ring
  ext p
  have hts' := hts p
  have hPoints' : ∀ σ ∈ Set.Icc p.1.2 p.1.1,
      ∀ z ∈ Set.Icc p.1.2 σ, (σ,z) ∈ S := hPoints p
  have hAgree' : ∀ z ∈ S, HScaled z = a*HF z := hAgree
  have hCong := closedRegion_sidewaysVolterraOperator_congr (K := V) hts' hPoints' hAgree'
  have hScale := sidewaysVolterraOperator_const_mul (K := V) (f := HF) a p.1.1 p.1.2
  have hMapF := smallMassWeightedVolterraContinuousMap_apply hSource hC hK hb0 q f p
  change radiusCylinderChartRadius F C p.1.1 p.1.2 ^ (-q) *
      sidewaysVolterraOperator V HScaled p.1.1 p.1.2 =
    a • (radiusCylinderChartRadius F C p.1.1 p.1.2 ^ (-q) *
      sidewaysVolterraOperator V HF p.1.1 p.1.2)
  calc
    radiusCylinderChartRadius F C p.1.1 p.1.2 ^ (-q) *
        sidewaysVolterraOperator V HScaled p.1.1 p.1.2 =
      radiusCylinderChartRadius F C p.1.1 p.1.2 ^ (-q) *
        sidewaysVolterraOperator V (fun z => a*HF z) p.1.1 p.1.2 :=
          congrArg (fun x : ℝ => radiusCylinderChartRadius F C p.1.1 p.1.2 ^ (-q)*x) hCong
    _ = radiusCylinderChartRadius F C p.1.1 p.1.2 ^ (-q) *
        (a*sidewaysVolterraOperator V HF p.1.1 p.1.2) := by rw [hScale]
    _ = a • (radiusCylinderChartRadius F C p.1.1 p.1.2 ^ (-q) *
        sidewaysVolterraOperator V HF p.1.1 p.1.2) := by rw [smul_eq_mul]; ring
    _ = a • (smallMassWeightedVolterraContinuousMap hSource hC hK hb0 q f p) := by
          rw [←hMapF]

end ExtensionPrinciple.Proofs
