import ExtensionPrinciple.Proofs.CollarDeficitDerivative
import ExtensionPrinciple.Proofs.CollarRayGeometry

/-! Internal continuity certificates for the collar Gronwall argument,
latest TeX 1020–1027. Every certificate is obtained from the actual source
solution on the stopped initial ray, including both closed endpoints. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- Concrete deficit, differential density and coefficient on the original
cylinder parameter, with the initial incoming label fixed. -/
def collarMassDeficit (F : NullFields) (C : Internal.RadiusCylinder) (s : ℝ) : ℝ :=
  Internal.boundaryTrace C F.m s-F.m s (C.boundary C.a0)

def collarDeficitDifferentialDensity (F : NullFields) (C : Internal.RadiusCylinder)
    (s : ℝ) : ℝ :=
  radiusCylinderIncomingFluxDensity F C s-radiusCylinderOutgoingFluxDensity F C s-
    massGradientU F (s,C.boundary C.a0)

def collarDeficitCoefficient (F : NullFields) (C : Internal.RadiusCylinder)
    (s : ℝ) : ℝ :=
  (-Internal.boundaryTrace C F.nu s)*
    (2*((F.r s (C.boundary C.a0))⁻¹-C.radius⁻¹)/
      (1-2*(Internal.boundaryTrace C F.m C.a0+
        radiusCylinderIncomingFluxTotal F C)/F.r s (C.boundary C.a0)))

/-- Source regularity and the source gap produce all closed-interval
continuity and coefficient-sign hypotheses needed by internal Gronwall. -/
theorem source_radiusCylinder_collar_deficit_regularities
    {ui u b : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hp : (u,C.boundary C.a0) ∈ Internal.cylinderPoints (originalTriangle ui) F C)
    (hGap : 2*(Internal.boundaryTrace C F.m C.a0+
        radiusCylinderIncomingFluxTotal F C) < b)
    (hb : b ≤ F.r u (C.boundary C.a0)) :
    ContinuousOn (collarMassDeficit F C) (Set.Icc C.a0 u) ∧
      ContinuousOn (collarDeficitDifferentialDensity F C) (Set.Icc C.a0 u) ∧
      ContinuousOn (collarDeficitCoefficient F C) (Set.Icc C.a0 u) ∧
      ∀ s ∈ Set.Icc C.a0 u, 0 ≤ collarDeficitCoefficient F C s := by
  let M := Internal.boundaryTrace C F.m C.a0+radiusCylinderIncomingFluxTotal F C
  let v₀ := C.boundary C.a0
  let I := Set.Icc C.a0 u
  have hu := hp.2.1
  have hFacts := source_radiusCylinder_initialRay_segment_geometry hSource hC hp
  have hStart := hC.2.2 C.a0 ⟨le_rfl,hC.1.le⟩
  have hStartCoords := (originalTriangle_offAxis_mem_iff ui (C.a0,v₀)).mp hStart.1
  have hEndCoords := (originalTriangle_mem_iff ui (u,v₀)).mp hp.1
  have hMass := source_radiusCylinder_interiorMass_collar_bound hSource hC hp
  have hM : 0 ≤ M := hMass.1.trans hMass.2
  have hGapM : 2*M < b := hGap
  have hbPos : 0 < b := by nlinarith only [hM,hGapM]
  have hRpos : ∀ s ∈ I, 0 < F.r s v₀ :=
    fun s hs => hbPos.trans_le (hb.trans (hFacts s hs).2.2.1)
  have hSub : I ⊆ Set.Icc C.a0 C.a1 := fun s hs => ⟨hs.1,hs.2.trans hu.2⟩
  have hMassB := (radiusCylinder_trace_continuousOn hSource hC
    hSource.2.1.2.1).mono hSub
  have hMassRay := source_mass_continuousOn_uSegment hSource hStartCoords.1
    hEndCoords.2.2.1 hEndCoords.2.1 hStartCoords.2.2
  have hRadius := source_radius_continuousOn_uSegment hSource hStartCoords.1
    hEndCoords.2.2.1 hEndCoords.2.1 hStartCoords.2.2
  have hGradient : ContinuousOn (fun s => massGradientU F (s,v₀)) I :=
    (source_massGradientU_continuousOn hSource).comp
      (continuousOn_id.prodMk continuousOn_const) (fun s hs => (hFacts s hs).1)
  have hFlux := radiusCylinder_boundaryFlux_densities_continuous_nonnegative hSource hC
  have hQ := ((hFlux.1.mono hSub).sub (hFlux.2.1.mono hSub)).sub hGradient
  have hNuB := (radiusCylinder_trace_continuousOn hSource hC
    hSource.1.2.1.continuousOn).neg.mono hSub
  let d : ℝ → ℝ := fun s => 1-2*M/F.r s v₀
  have hdPos : ∀ s ∈ I, 0 < d s := by
    intro s hs
    exact sub_pos.mpr ((div_lt_one (hRpos s hs)).mpr
      (hGapM.trans_le (hb.trans (hFacts s hs).2.2.1)))
  have hd : ContinuousOn d I :=
    (continuousOn_const (c := (1:ℝ))).sub
      ((continuousOn_const (c := 2*M)).div hRadius (fun s hs => ne_of_gt (hRpos s hs)))
  have hInv := hRadius.inv₀ (fun s hs => ne_of_gt (hRpos s hs))
  have hA : ContinuousOn
      (fun s => 2*((F.r s v₀)⁻¹-C.radius⁻¹)/d s) I :=
    (continuousOn_const.mul (hInv.sub continuousOn_const)).div hd
      (fun s hs => ne_of_gt (hdPos s hs))
  refine ⟨hMassB.sub hMassRay,hQ,hNuB.mul hA,?_⟩
  intro s hs
  have hNuSign : 0 < -Internal.boundaryTrace C F.nu s :=
    neg_pos.mpr (hSource.2.2.1 (s,C.boundary s) (hC.2.2 s (hSub hs)).1.1).2.1
  have hInvOrder : C.radius⁻¹ ≤ (F.r s v₀)⁻¹ :=
    (inv_le_inv₀ hC.2.1 (hRpos s hs)).mpr (hFacts s hs).2.2.2
  exact mul_nonneg hNuSign.le (div_nonneg
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sub_nonneg.mpr hInvOrder)) (hdPos s hs).le)

end ExtensionPrinciple.Proofs
