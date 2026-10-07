import ExtensionPrinciple.Proofs.RadialCalculus
import ExtensionPrinciple.Proofs.BlueshiftIntegrals
import ExtensionPrinciple.Proofs.CharacteristicCalculus

/-! Initial compact-slice control and the incoming-ray integral identity for
alpha/lambda. The latter takes the imported BV 4.10a law explicitly as input.
Latest TeX 700–709. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- Source regularity bounds alpha/lambda on the compact initial label interval. -/
theorem source_initial_alphaRatio_uniform_bound
    {ui : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F) (hui : ui < 0) :
    ∃ A0 : ℝ, 0 < A0 ∧ ∀ v ∈ Set.Icc ui 0, |alphaRatio F ui v| ≤ A0 := by
  have hRatios := source_ratios_C1On hSource
  have hAlphaContJoint : ContinuousOn
      (fun p : Point => alphaRatio F p.1 p.2) (originalTriangle ui).points :=
    hRatios.2.continuousOn
  have hInitialPoints : ∀ v ∈ Set.Icc ui 0, (ui, v) ∈ (originalTriangle ui).points := by
    intro v hv
    exact (originalTriangle_mem_iff ui (ui, v)).mpr
      ⟨le_rfl, hv.1, hui, hv.2⟩
  have hAlphaCont : ContinuousOn (fun v => alphaRatio F ui v) (Set.Icc ui 0) :=
    hAlphaContJoint.comp (continuousOn_const.prodMk continuousOn_id) hInitialPoints
  obtain ⟨C, hBound⟩ := isCompact_Icc.exists_bound_of_continuousOn hAlphaCont
  have hCNonneg : 0 ≤ C := by
    have hAtInitial := hBound ui ⟨le_rfl, hui.le⟩
    exact le_trans (norm_nonneg _) hAtInitial
  refine ⟨C + 1, by linarith, ?_⟩
  intro v hv
  have hAtV := hBound v hv
  have hAbs : |alphaRatio F ui v| ≤ C := by
    simpa only [Real.norm_eq_abs] using hAtV
  linarith

/-- Integrating the explicit BV 4.10a alpha-ratio law along an actual incoming
ray gives its blueshift-density times scalar-ratio integral. -/
theorem source_alphaRatio_ray_integral_closed
    {ui u v : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hBV410 : AlphaRatioULaw (originalTriangle ui) F)
    (hui : ui ≤ u) (huv : u < v) (hv0 : v ≤ 0) :
    alphaRatio F u v - alphaRatio F ui v =
      ∫ s in ui..u, blueshiftDensity F s v * scalarRatio F s v := by
  let Q := originalTriangle ui
  let I := Set.Icc ui u
  have hPoints : ∀ s ∈ I, (s, v) ∈ Q.points := by
    intro s hs
    exact (originalTriangle_mem_iff ui (s, v)).mpr
      ⟨hs.1, hs.2.trans huv.le,
        lt_of_le_of_lt hs.2 (lt_of_lt_of_le huv hv0), hv0⟩
  have hOff : ∀ s ∈ I, (s, v) ∈ Q.offAxis := by
    intro s hs
    exact (originalTriangle_offAxis_mem_iff ui (s, v)).mpr
      ⟨hs.1, lt_of_le_of_lt hs.2 huv, hv0⟩
  have hAlphaContJoint := (source_ratios_C1On hSource).2.continuousOn
  have hAlphaCont : ContinuousOn (fun s => alphaRatio F s v) I :=
    hAlphaContJoint.comp (continuousOn_id.prodMk continuousOn_const) hPoints
  have hScalarContJoint := (source_ratios_C1On hSource).1.continuousOn
  have hScalarCont : ContinuousOn (fun s => scalarRatio F s v) I :=
    hScalarContJoint.comp (continuousOn_id.prodMk continuousOn_const) hPoints
  have hDensityContJoint := source_blueshiftDensity_continuousOn_offAxis hSource
  have hDensityCont : ContinuousOn (fun s => blueshiftDensity F s v) I :=
    hDensityContJoint.comp (continuousOn_id.prodMk continuousOn_const) hOff
  have hRhsCont : ContinuousOn
      (fun s => blueshiftDensity F s v * scalarRatio F s v) I :=
    hDensityCont.mul hScalarCont
  have hLaw : HasULaw Q (alphaRatio F)
      (fun x y => blueshiftDensity F x y * scalarRatio F x y) Q.offAxis := by
    intro p hp
    have h := hBV410 p hp
    convert h using 1
    dsimp [blueshiftDensity]
    ring
  exact intervalIntegral_of_hasULaw (D := Q) (f := alphaRatio F)
    (rhs := fun x y => blueshiftDensity F x y * scalarRatio F x y)
    (S := Q.offAxis) (a := ui) (b := u) (v := v) hui hPoints hOff
    hAlphaCont hRhsCont hLaw

end ExtensionPrinciple.Proofs
