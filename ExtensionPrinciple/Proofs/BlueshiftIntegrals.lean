import ExtensionPrinciple.Proofs.InitialDataCalculus

/-! Measurability, sign, and finite-real integral consequences of the source
blueshift density and the stated complete-blueshift bound.
Source: bounded-blueshift-extension.tex:58–117,119–147,397–420. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- The blueshift density is continuous away from the regular axis. -/
theorem source_blueshiftDensity_continuousOn_offAxis {D : TriangleDomain}
    {F : NullFields} (hSource : Internal.SourceSolution D F) :
    ContinuousOn (fun p : Point => blueshiftDensity F p.1 p.2) D.offAxis := by
  rcases hSource with ⟨hRegularity, hCentre, hSigns, _⟩
  have hRadiusCont : ContinuousOn (fun p : Point => F.r p.1 p.2) D.points := hCentre.1
  have hMuCont : ContinuousOn (fun p : Point => mu F p.1 p.2) D.points := hCentre.2.2.1
  have hNuC1 : C1On D F.nu := hRegularity.2.1
  change ContDiffOn ℝ 1 (fun p : Point => F.nu p.1 p.2) D.points at hNuC1
  have hNuCont : ContinuousOn (fun p : Point => F.nu p.1 p.2) D.points :=
    hNuC1.continuousOn
  have hRadiusOff : ContinuousOn (fun p : Point => F.r p.1 p.2) D.offAxis :=
    hRadiusCont.mono fun _ hp => hp.1
  have hMuOff : ContinuousOn (fun p : Point => mu F p.1 p.2) D.offAxis :=
    hMuCont.mono fun _ hp => hp.1
  have hNuOff : ContinuousOn (fun p : Point => F.nu p.1 p.2) D.offAxis :=
    hNuCont.mono fun _ hp => hp.1
  change ContinuousOn
    (fun p : Point => mu F p.1 p.2 * (-F.nu p.1 p.2) /
      ((1 - mu F p.1 p.2) * F.r p.1 p.2)) D.offAxis
  have hNumerator : ContinuousOn
      (fun p : Point => mu F p.1 p.2 * (-F.nu p.1 p.2)) D.offAxis :=
    hMuOff.mul hNuOff.neg
  have hDenominator : ContinuousOn
      (fun p : Point => (1 - mu F p.1 p.2) * F.r p.1 p.2) D.offAxis := by
    exact (continuousOn_const.sub hMuOff).mul hRadiusOff
  refine hNumerator.div hDenominator ?_
  intro p hp
  have hMuLt := (hSigns p hp.1).2.2.2
  have hRadiusPos := hCentre.2.2.2.2 p hp
  exact ne_of_gt (mul_pos (sub_pos.mpr hMuLt) hRadiusPos)

/-- The source sign assumptions make the blueshift density nonnegative away
from the axis. -/
theorem source_blueshiftDensity_nonneg_on_offAxis {D : TriangleDomain}
    {F : NullFields} (hSource : Internal.SourceSolution D F) {p : Point}
    (hp : p ∈ D.offAxis) : 0 ≤ blueshiftDensity F p.1 p.2 := by
  rcases hSource with ⟨_, hCentre, hSigns, _⟩
  have hSign := hSigns p hp.1
  have hMu : 0 ≤ mu F p.1 p.2 := hSign.2.2.1
  have hNu : F.nu p.1 p.2 < 0 := hSign.2.1
  have hMuLt : mu F p.1 p.2 < 1 := hSign.2.2.2
  have hRadiusPos := hCentre.2.2.2.2 p hp
  change 0 ≤ mu F p.1 p.2 * (-F.nu p.1 p.2) /
    ((1 - mu F p.1 p.2) * F.r p.1 p.2)
  exact div_nonneg (mul_nonneg hMu (le_of_lt (neg_pos.mpr hNu)))
    (le_of_lt (mul_pos (sub_pos.mpr hMuLt) hRadiusPos))

/-- Restricting the joint density to an incoming ray gives continuity on its
open interval, without requiring endpoint continuity at the missing centre. -/
theorem source_blueshiftDensity_continuousOn_incomingRay {ui v : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hv : v ≤ 0) :
    ContinuousOn (fun u => blueshiftDensity F u v) (Set.Ioo ui v) := by
  have hJoint := source_blueshiftDensity_continuousOn_offAxis hSource
  refine hJoint.comp (continuousOn_id.prodMk continuousOn_const) ?_
  intro u hu
  exact (originalTriangle_offAxis_mem_iff ui (u, v)).mpr
    ⟨hu.1.le, hu.2, hv⟩

/-- The complete-blueshift hypothesis makes each incoming-ray density
integrable and bounds its ordinary real integral by the same finite constant. -/
theorem original_blueshift_ray_integrable_and_bound {ui v B : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hB : 0 ≤ B)
    (hBound : Internal.CompleteBlueshiftBound ui F B)
    (hv : v ∈ Set.Ioo ui 0) :
    Integrable (fun u => blueshiftDensity F u v)
        (volume.restrict (Set.Ioo ui v)) ∧
      (∫ u in Set.Ioo ui v, blueshiftDensity F u v) ≤ B := by
  let I := Set.Ioo ui v
  let f : ℝ → ℝ := fun u => blueshiftDensity F u v
  have hContinuous : ContinuousOn f I := by
    simpa [f, I] using source_blueshiftDensity_continuousOn_incomingRay hSource hv.2.le
  have hMeasurable : AEStronglyMeasurable f (volume.restrict I) :=
    hContinuous.aestronglyMeasurable measurableSet_Ioo
  have hNonneg : 0 ≤ᵐ[volume.restrict I] f := by
    filter_upwards [self_mem_ae_restrict (μ := volume) (s := I) measurableSet_Ioo]
      with u hu
    exact source_blueshiftDensity_nonneg_on_offAxis hSource
      ((originalTriangle_offAxis_mem_iff ui (u, v)).mpr
        ⟨hu.1.le, hu.2, hv.2.le⟩)
  have hExtendedBound : (∫⁻ u in I, ENNReal.ofReal (f u)) ≤ ENNReal.ofReal B := by
    simpa [I, f, Internal.CompleteBlueshiftBound] using hBound v hv
  have hFinite : (∫⁻ u in I, ENNReal.ofReal (f u)) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) hExtendedBound
  have hIntegrable : Integrable f (volume.restrict I) :=
    (lintegral_ofReal_ne_top_iff_integrable hMeasurable hNonneg).mp hFinite
  have hOfRealBound : ENNReal.ofReal (∫ u in I, f u) ≤ ENNReal.ofReal B := by
    rw [ofReal_integral_eq_lintegral_ofReal hIntegrable hNonneg]
    exact hExtendedBound
  refine ⟨?_, ?_⟩
  · simpa [f, I] using hIntegrable
  · exact (ENNReal.ofReal_le_ofReal_iff hB).mp (by simpa [f, I] using hOfRealBound)

end ExtensionPrinciple.Proofs
