import ExtensionPrinciple.Proofs.SidewaysSourceRegion
import ExtensionPrinciple.Proofs.SidewaysWavePotential
import ExtensionPrinciple.Internal.BoundaryEnergy
import ExtensionPrinciple.Proofs.BoundaryLabelInverse
import Mathlib.Analysis.Normed.Group.Bounded

/-! Compactness and qualitative coefficient bounds for an actual stopped
sideways source region. Source correspondence: latest TeX 1119–1132. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

/-- Globally continuous clamp of the actual cylinder boundary to the interval
from its initial label through `U`. -/
def radiusCylinderSidewaysBoundaryClamp (C : Internal.RadiusCylinder)
    (U x : ℝ) : ℝ := C.boundary (min U (max C.a0 x))

private theorem radiusCylinderSidewaysBoundaryClamp_mem
    {C : Internal.RadiusCylinder} {U x : ℝ}
    (hU : U ∈ Set.Icc C.a0 C.a1) :
    min U (max C.a0 x) ∈ Set.Icc C.a0 U := by
  constructor
  · exact le_min hU.1 (le_max_left _ _)
  · exact min_le_left _ _

private theorem radiusCylinderSidewaysBoundaryClamp_continuous
    {ui : ℝ} {F : NullFields} {C : Internal.RadiusCylinder} {U : ℝ}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hU : U ∈ Set.Icc C.a0 C.a1) :
    Continuous (radiusCylinderSidewaysBoundaryClamp C U) := by
  have hBoundary : ContinuousOn C.boundary (Set.Icc C.a0 U) :=
    (radiusCylinder_boundary_continuousOn hSource hC).mono
      (Set.Icc_subset_Icc le_rfl hU.2)
  have hClamp : Continuous (fun x : ℝ => min U (max C.a0 x)) :=
    continuous_const.min (continuous_const.max continuous_id)
  exact hBoundary.comp_continuous hClamp
    (fun x => radiusCylinderSidewaysBoundaryClamp_mem hU)

private theorem radiusCylinderSidewaysBoundaryClamp_eq
    {C : Internal.RadiusCylinder} {U x : ℝ}
    (hx : x ∈ Set.Icc C.a0 U) :
    min U (max C.a0 x) = x := by
  rw [max_eq_right hx.1, min_eq_right hx.2]

/-- The concrete stopped sideways source region is compact. -/
theorem source_radiusCylinder_sidewaysRegion_isCompact
    {ui U : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hU : U ∈ Set.Icc C.a0 C.a1) :
    IsCompact (radiusCylinderSidewaysRegion C U) := by
  have hBoundaryMonotone := (radiusCylinder_boundary_label_inverse hSource hC).1.monotoneOn
  have hBoundaryOrder : C.boundary C.a0 ≤ C.boundary U :=
    hBoundaryMonotone ⟨le_rfl, hC.1.le⟩ hU hU.1
  let B : Set (ℝ × ℝ) :=
    Set.Icc C.a0 U ×ˢ Set.Icc (C.boundary C.a0) (C.boundary U)
  let G : Set (ℝ × ℝ) :=
    {p | p.2 ≤ radiusCylinderSidewaysBoundaryClamp C U p.1}
  have hBBox : IsCompact B := isCompact_Icc.prod isCompact_Icc
  have hBClosed : IsClosed B := isClosed_Icc.prod isClosed_Icc
  have hGClosed : IsClosed G := by
    apply isClosed_le continuous_snd
    exact (radiusCylinderSidewaysBoundaryClamp_continuous hSource hC hU).comp
      continuous_fst
  have hRegionEq : radiusCylinderSidewaysRegion C U = B ∩ G := by
    ext p
    constructor
    · intro hp
      change p.1 ∈ Set.Icc C.a0 U ∧
        C.boundary C.a0 ≤ p.2 ∧ p.2 ≤ C.boundary p.1 at hp
      have hpInterval : p.1 ∈ Set.Icc C.a0 C.a1 :=
        ⟨hp.1.1, hp.1.2.trans hU.2⟩
      have hOrder := hBoundaryMonotone hpInterval hU hp.1.2
      have hClamp := radiusCylinderSidewaysBoundaryClamp_eq hp.1
      refine ⟨⟨hp.1, ⟨hp.2.1, hp.2.2.trans hOrder⟩⟩, ?_⟩
      change p.2 ≤ radiusCylinderSidewaysBoundaryClamp C U p.1
      simpa [radiusCylinderSidewaysBoundaryClamp, hClamp] using hp.2.2
    · rintro ⟨hpBox, hpG⟩
      change p.1 ∈ Set.Icc C.a0 U ∧
        p.2 ∈ Set.Icc (C.boundary C.a0) (C.boundary U) at hpBox
      have hClamp := radiusCylinderSidewaysBoundaryClamp_eq hpBox.1
      refine ⟨hpBox.1, hpBox.2.1, ?_⟩
      change p.2 ≤ radiusCylinderSidewaysBoundaryClamp C U p.1 at hpG
      simpa [radiusCylinderSidewaysBoundaryClamp, hClamp] using hpG
  have hRegionClosed : IsClosed (radiusCylinderSidewaysRegion C U) := by
    rw [hRegionEq]
    exact hBClosed.inter hGClosed
  apply IsCompact.of_isClosed_subset hBBox hRegionClosed
  rw [hRegionEq]
  exact Set.inter_subset_left

/-- On the actual stopped source region, the concrete potential and shifted
scalar have finite, nonnegative compactness bounds. The constants are produced
from the source fields and the actual cylinder endpoint, not assumed. -/
theorem source_radiusCylinder_sidewaysRegion_coefficient_bounds
    {ui U c : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hU : U ∈ Set.Icc C.a0 C.a1)
    (hEnd : (U, C.boundary C.a0) ∈
      Internal.cylinderPoints (originalTriangle ui) F C)
    (hEndOff : (U, C.boundary C.a0) ∈ (originalTriangle ui).offAxis) :
    ∃ A M : ℝ, 0 ≤ A ∧ 0 ≤ M ∧
      (∀ p ∈ radiusCylinderSidewaysRegion C U,
        0 ≤ sidewaysWavePotential0 F p.1 p.2 ∧
          sidewaysWavePotential0 F p.1 p.2 ≤ A) ∧
      (∀ p ∈ radiusCylinderSidewaysRegion C U,
        |Internal.shiftedScalar F c p.1 p.2| ≤ M) := by
  let R := radiusCylinderSidewaysRegion C U
  have hCompact : IsCompact R := source_radiusCylinder_sidewaysRegion_isCompact hSource hC hU
  have hGeometry := source_radiusCylinder_sideways_region_geometry hSource hC hEnd hEndOff
  have hRegionPoints : ∀ p ∈ R, p ∈ (originalTriangle ui).points :=
    fun p hp => (hGeometry p hp).1.1
  have hRegionOffAxis : ∀ p ∈ R, p ∈ (originalTriangle ui).offAxis :=
    fun p hp => (hGeometry p hp).1
  have hPotentialContinuous :
      ContinuousOn (fun p : Point => sidewaysWavePotential0 F p.1 p.2) R :=
    (source_sidewaysWavePotential0_continuousOn_original_offAxis hSource).mono
      hRegionOffAxis
  obtain ⟨A₀, hA₀⟩ := hCompact.exists_bound_of_continuousOn hPotentialContinuous
  let A := max A₀ 0
  have hANonneg : 0 ≤ A := le_max_right _ _
  have hPotentialAbs : ∀ p ∈ R, |sidewaysWavePotential0 F p.1 p.2| ≤ A := by
    intro p hp
    simpa only [Real.norm_eq_abs] using (hA₀ p hp).trans (le_max_left _ _)
  have hPotentialNonneg : ∀ p ∈ R, 0 ≤ sidewaysWavePotential0 F p.1 p.2 := by
    intro p hp
    exact source_sidewaysWavePotential0_nonneg_original_offAxis hSource
      (hRegionOffAxis p hp)
  have hPotentialUpper : ∀ p ∈ R, sidewaysWavePotential0 F p.1 p.2 ≤ A := by
    intro p hp
    exact (le_abs_self _).trans (hPotentialAbs p hp)
  have hRadiusContinuous :
      ContinuousOn (fun p : Point => F.r p.1 p.2) R :=
    hSource.2.1.1.mono hRegionPoints
  have hPhiContinuous :
      ContinuousOn (fun p : Point => F.phi p.1 p.2) R :=
    hSource.1.2.2.1.continuousOn.mono hRegionPoints
  have hShiftedContinuous :
      ContinuousOn (fun p : Point => Internal.shiftedScalar F c p.1 p.2) R := by
    change ContinuousOn
      (fun p : Point => F.r p.1 p.2 * (F.phi p.1 p.2 - c)) R
    exact hRadiusContinuous.mul (hPhiContinuous.sub continuousOn_const)
  obtain ⟨M₀, hM₀⟩ := hCompact.exists_bound_of_continuousOn hShiftedContinuous
  let M := max M₀ 0
  have hMNonneg : 0 ≤ M := le_max_right _ _
  have hShiftedAbs : ∀ p ∈ R,
      |Internal.shiftedScalar F c p.1 p.2| ≤ M := by
    intro p hp
    simpa only [Real.norm_eq_abs] using (hM₀ p hp).trans (le_max_left _ _)
  exact ⟨A, M, hANonneg, hMNonneg,
    fun p hp => ⟨hPotentialNonneg p hp, hPotentialUpper p hp⟩,
    hShiftedAbs⟩

end ExtensionPrinciple.Proofs
