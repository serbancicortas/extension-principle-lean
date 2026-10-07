import ExtensionPrinciple.Proofs.CollarDeficitRegularity
import ExtensionPrinciple.Proofs.CollarForcingBudget
import ExtensionPrinciple.Proofs.CollarCoefficientBudget
import ExtensionPrinciple.Proofs.CollarGronwall

/-! The actual stopped-ray deficit bounds in latest TeX 973–977,
1020–1028. All continuity, signs, differential inequalities and integrated
coefficient/forcing estimates are internally produced, not hypotheses. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- Exact source D_*; its H is the integral of the literal radial kernel. -/
def collarDeficitBudget (F : NullFields) (C : Internal.RadiusCylinder) (b : ℝ) : ℝ :=
  Real.exp (∫ x in b..C.radius,
    collarCoefficientKernel (radiusCylinderIncomingMassCap F C) C.radius x)*
      (radiusCylinderIncomingFluxTotal F C+
        (2/(1-2*radiusCylinderIncomingMassCap F C/b)-1)*
          radiusCylinderOutgoingFluxTotal F C)

/-- Both source collar-deficit bounds on any certified initial-ray segment
whose endpoint has not fallen below b. -/
theorem source_radiusCylinder_collar_deficit_bounds
    {ui u b : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hp : (u,C.boundary C.a0) ∈ Internal.cylinderPoints (originalTriangle ui) F C)
    (hGap : 2*radiusCylinderIncomingMassCap F C < b)
    (hb : b ≤ F.r u (C.boundary C.a0)) :
    collarMassDeficit F C u ≤ collarDeficitBudget F C b ∧
      Internal.boundaryTrace C F.m C.a0-collarDeficitBudget F C b-
        radiusCylinderOutgoingFluxTotal F C ≤ F.m u (C.boundary C.a0) := by
  let M := radiusCylinderIncomingMassCap F C
  let v₀ := C.boundary C.a0
  let I := Set.Icc C.a0 u
  have hu := hp.2.1
  have hFacts := source_radiusCylinder_initialRay_segment_geometry hSource hC hp
  have hMass := source_radiusCylinder_interiorMass_collar_bound hSource hC hp
  have hM : 0 ≤ M := hMass.1.trans hMass.2
  have hGapM : 2*M < b := hGap
  have hbPos : 0 < b := by nlinarith only [hM,hGapM]
  have hRpos : ∀ s ∈ I, 0 < F.r s v₀ :=
    fun s hs => hbPos.trans_le (hb.trans (hFacts s hs).2.2.1)
  have hOff : ∀ s ∈ I, (s,v₀) ∈ (originalTriangle ui).offAxis := by
    intro s hs
    have hPoint := (hFacts s hs).1
    change (s,v₀) ∈ (originalTriangle ui).points at hPoint
    have hCoords := (originalTriangle_mem_iff ui (s,v₀)).mp hPoint
    have hsv : s < v₀ := by
      by_contra hn
      have he : s=v₀ := le_antisymm hCoords.2.1 (le_of_not_gt hn)
      have hDiag : (s,s) ∈ (originalTriangle ui).points := by
        simpa only [← he] using hPoint
      have hZero := (hSource.2.1.2.2.2.1 s hDiag).1
      have hZero' : F.r s v₀=0 := by simpa only [← he] using hZero
      exact (ne_of_gt (hRpos s hs)) hZero'
    exact ⟨hPoint,hsv⟩
  obtain ⟨hD,hq,hh,hhNonneg⟩ :=
    source_radiusCylinder_collar_deficit_regularities hSource hC hp hGap hb
  obtain ⟨hg,hgNonneg,hForcingBudget⟩ :=
    source_radiusCylinder_incomingRay_forcing_budget hSource hC hp hGap hb
  have hDerivative : ∀ s ∈ Set.Ioo C.a0 u,
      HasDerivAt (collarMassDeficit F C) (collarDeficitDifferentialDensity F C s) s := by
    intro s hs
    exact (source_radiusCylinder_deficit_derivative_bound hSource hC
      ⟨hs.1,hs.2.trans_le hu.2⟩ (hFacts s ⟨hs.1.le,hs.2.le⟩).2.1
      (hOff s ⟨hs.1.le,hs.2.le⟩)
      (hGap.trans_le (hb.trans (hFacts s ⟨hs.1.le,hs.2.le⟩).2.2.1))).1
  have hInequality : ∀ s ∈ Set.Ioo C.a0 u,
      collarDeficitDifferentialDensity F C s ≤
        radiusCylinderIncomingRayForcing F C v₀ s+
          collarDeficitCoefficient F C s*collarMassDeficit F C s := by
    intro s hs
    exact (source_radiusCylinder_deficit_derivative_bound hSource hC
      ⟨hs.1,hs.2.trans_le hu.2⟩ (hFacts s ⟨hs.1.le,hs.2.le⟩).2.1
      (hOff s ⟨hs.1.le,hs.2.le⟩)
      (hGap.trans_le (hb.trans (hFacts s ⟨hs.1.le,hs.2.le⟩).2.2.1))).2
  have hInitial : collarMassDeficit F C C.a0=0 := sub_self _
  have hGronwall := collar_forced_gronwall hu.1 hD hq hh hg
    hDerivative hInequality hhNonneg hgNonneg hInitial
  have hCoefficientBudget :=
    source_radiusCylinder_collar_coefficient_integral_bound hSource hC hp hGap hb
  have hForcingNonneg : 0 ≤ ∫ s in C.a0..u,
      radiusCylinderIncomingRayForcing F C v₀ s :=
    intervalIntegral.integral_nonneg hu.1 hgNonneg
  have hDeficit : collarMassDeficit F C u ≤ collarDeficitBudget F C b := by
    calc
      _ ≤ _ := hGronwall
      _ ≤ Real.exp (∫ x in b..C.radius,
          collarCoefficientKernel M C.radius x)*
          (∫ s in C.a0..u, radiusCylinderIncomingRayForcing F C v₀ s) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hCoefficientBudget) hForcingNonneg
      _ ≤ _ := mul_le_mul_of_nonneg_left hForcingBudget (Real.exp_pos _).le
  have hBoundaryLower := (radiusCylinder_boundaryMass_cumulative_bounds hSource hC).2.2 u hu
  refine ⟨hDeficit,?_⟩
  change Internal.boundaryTrace C F.m u-F.m u v₀ ≤ collarDeficitBudget F C b at hDeficit
  linarith only [hBoundaryLower.1,hDeficit]

end ExtensionPrinciple.Proofs
