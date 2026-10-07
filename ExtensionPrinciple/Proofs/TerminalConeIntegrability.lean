import ExtensionPrinciple.Internal.TerminalCone
import ExtensionPrinciple.Proofs.BlueshiftIntegrals

/-! Integrability of the blueshift density on the regular terminal cone,
source TeX1722–1727. The bound is supplied by proved P03; no sign assumption
on its finite real upper bound is needed for integrability. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- The P03 limiting-cone bound and source regularity imply ordinary
integrability up to the terminal face, without assuming `B ≥ 0`. -/
theorem source_terminal_blueshift_integrable {ui B : ℝ} {F : NullFields}
    (hOriginal : Internal.OriginalData ui F)
    (hP03 : Internal.GeometryConclusion ui F B) :
    Integrable (fun u => blueshiftDensity F u 0)
      (volume.restrict (Set.Ioo ui 0)) := by
  rcases hP03 with ⟨ℓ,Λ,κ,hGeometry⟩
  let I := Set.Ioo ui 0
  let f : ℝ → ℝ := fun u => blueshiftDensity F u 0
  have hSource : Internal.SourceSolution (originalTriangle ui) F := hOriginal.2.1
  have hTerminal :
      (∫⁻ u in I, ENNReal.ofReal (f u)) ≤ ENNReal.ofReal B := by
    simpa [I,f,Internal.LimitingConeBlueshiftBound] using hGeometry.2.1
  have hContinuous : ContinuousOn f I := by
    simpa [f,I] using source_blueshiftDensity_continuousOn_incomingRay hSource le_rfl
  have hMeasurable : AEStronglyMeasurable f (volume.restrict I) :=
    hContinuous.aestronglyMeasurable measurableSet_Ioo
  have hNonneg : 0 ≤ᵐ[volume.restrict I] f := by
    filter_upwards [self_mem_ae_restrict (μ := volume) (s := I) measurableSet_Ioo]
      with u hu
    exact source_blueshiftDensity_nonneg_on_offAxis hSource
      ((originalTriangle_offAxis_mem_iff ui (u,0)).mpr
        ⟨hu.1.le,hu.2,le_rfl⟩)
  have hFinite : (∫⁻ u in I, ENNReal.ofReal (f u)) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) hTerminal
  exact (lintegral_ofReal_ne_top_iff_integrable hMeasurable hNonneg).mp hFinite

end ExtensionPrinciple.Proofs
