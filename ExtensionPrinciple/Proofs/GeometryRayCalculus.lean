import ExtensionPrinciple.Proofs.LapseIdentities
import ExtensionPrinciple.Proofs.BlueshiftIntegrals
import ExtensionPrinciple.Proofs.CharacteristicCalculus

/-! Ray integration identities for the lapse and source blueshift density.
The mathematical source is TeX lines 397–463. The finite-ray estimates consume
only the explicit CompleteBlueshiftBound; all characteristic continuity and
integrability facts are derived from the source hypotheses. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open Filter MeasureTheory Topology

theorem source_logLambda_uLaw_on_domain {D : TriangleDomain} {F : NullFields}
    (hSource : Internal.SourceSolution D F) {p : Point}
    (hp : p ∈ D.offAxis) :
    HasDerivWithinAt (fun u => Real.log (F.lambda u p.2))
      (-blueshiftDensity F p.1 p.2) (D.uSlice p.2) p.1 := by
  have hpPoints : p ∈ D.points := hp.1
  rcases hSource with ⟨_, hCentre, hSigns, hEquations⟩
  rcases hEquations with ⟨_, _, _, _, hLambdaU, _, _, _, _, _⟩
  rcases hSigns p hpPoints with ⟨hLambdaPos, _, _, hMuLt⟩
  have hRadiusPos := hCentre.2.2.2.2 p hp
  have hOneMinusPos : 0 < 1 - mu F p.1 p.2 := sub_pos.mpr hMuLt
  have hLambdaWithin := hLambdaU p hp
  have hLog := hLambdaWithin.log (ne_of_gt hLambdaPos)
  have hValue :
      focusingCoefficient F p.1 p.2 / F.lambda p.1 p.2 =
        -blueshiftDensity F p.1 p.2 := by
    dsimp [focusingCoefficient, blueshiftDensity]
    field_simp [ne_of_gt hLambdaPos, ne_of_gt hOneMinusPos,
      ne_of_gt hRadiusPos]
  rw [hValue] at hLog
  exact hLog

private theorem original_ray_segment_points {ui u v : ℝ}
    (huv : u < v) (hv0 : v < 0) :
    ∀ s ∈ Set.Icc ui u, (s, v) ∈ (originalTriangle ui).points := by
  intro s hs
  exact (originalTriangle_mem_iff ui (s, v)).mpr
    ⟨hs.1, hs.2.trans huv.le, lt_of_le_of_lt hs.2 (lt_trans huv hv0),
      le_of_lt hv0⟩

private theorem original_ray_segment_offAxis {ui u v : ℝ}
    (huv : u < v) (hv0 : v < 0) :
    ∀ s ∈ Set.Icc ui u, (s, v) ∈ (originalTriangle ui).offAxis := by
  intro s hs
  exact (originalTriangle_offAxis_mem_iff ui (s, v)).mpr
    ⟨hs.1, lt_of_le_of_lt hs.2 huv, le_of_lt hv0⟩

theorem source_logLambda_ray_integral {ui u v : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hui : ui ≤ u) (huv : u < v) (hv0 : v < 0) :
    Real.log (F.lambda u v) - Real.log (F.lambda ui v) =
      - ∫ s in ui..u, blueshiftDensity F s v := by
  let Q := originalTriangle ui
  let I := Set.Icc ui u
  have hPoints := original_ray_segment_points (ui := ui) huv hv0
  have hOff := original_ray_segment_offAxis (ui := ui) huv hv0
  have hSlice : I ⊆ Q.uSlice v := by
    intro s hs
    exact hPoints s hs
  have hLambdaCont : ContinuousOn (fun s => F.lambda s v) I := by
    have hJoint := hSource.1.1.continuousOn
    exact hJoint.comp (continuousOn_id.prodMk continuousOn_const) hPoints
  have hLambdaPositive : ∀ s ∈ I, 0 < F.lambda s v := by
    intro s hs
    exact (hSource.2.2.1 (s, v) (hPoints s hs)).1
  have hLogLambdaCont : ContinuousOn (fun s => Real.log (F.lambda s v)) I :=
    hLambdaCont.log (fun s hs => ne_of_gt (hLambdaPositive s hs))
  have hDensityCont : ContinuousOn (fun s => blueshiftDensity F s v) I := by
    have hJoint := source_blueshiftDensity_continuousOn_offAxis hSource
    exact hJoint.comp (continuousOn_id.prodMk continuousOn_const) hOff
  have hLaw : HasULaw Q
      (fun u v => Real.log (F.lambda u v))
      (fun u v => -blueshiftDensity F u v) Q.offAxis := by
    intro p hp
    exact source_logLambda_uLaw_on_domain hSource hp
  have hFTC := intervalIntegral_of_hasULaw
    (D := Q) (f := fun u v => Real.log (F.lambda u v))
    (rhs := fun u v => -blueshiftDensity F u v) (S := Q.offAxis)
    (a := ui) (b := u) (v := v) hui hSlice hOff hLogLambdaCont
    hDensityCont.neg hLaw
  change Real.log (F.lambda u v) - Real.log (F.lambda ui v) = _ at hFTC
  simpa [intervalIntegral.integral_neg] using hFTC

theorem source_blueshift_subsegment_integral_bound
    {ui u v B : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hBlueshift : Internal.CompleteBlueshiftBound ui F B)
    (hB : 0 ≤ B) (hui : ui ≤ u) (huv : u < v) (hv0 : v < 0) :
    0 ≤ ∫ s in ui..u, blueshiftDensity F s v ∧
      (∫ s in ui..u, blueshiftDensity F s v) ≤ B := by
  have hv : v ∈ Set.Ioo ui 0 := ⟨lt_of_le_of_lt hui huv, hv0⟩
  have hRay := original_blueshift_ray_integrable_and_bound
    hSource hB hBlueshift hv
  have hNonnegSegment : ∀ s ∈ Set.Icc ui u,
      0 ≤ blueshiftDensity F s v := by
    intro s hs
    exact source_blueshiftDensity_nonneg_on_offAxis hSource
      (original_ray_segment_offAxis huv hv0 s hs)
  have hNonneg : 0 ≤ ∫ s in ui..u, blueshiftDensity F s v :=
    intervalIntegral.integral_nonneg hui hNonnegSegment
  have hNonnegOpen :
      0 ≤ᵐ[volume.restrict (Set.Ioo ui v)] (fun s => blueshiftDensity F s v) := by
    filter_upwards [self_mem_ae_restrict (μ := volume) (s := Set.Ioo ui v)
      measurableSet_Ioo] with s hs
    exact source_blueshiftDensity_nonneg_on_offAxis hSource
      ((originalTriangle_offAxis_mem_iff ui (s, v)).mpr
        ⟨hs.1.le, hs.2, le_of_lt hv0⟩)
  have hSub : Set.Ioc ui u ⊆ Set.Ioo ui v := by
    intro s hs
    exact ⟨hs.1, lt_of_le_of_lt hs.2 huv⟩
  have hSubIntegral :
      (∫ s in Set.Ioc ui u, blueshiftDensity F s v) ≤
        ∫ s in Set.Ioo ui v, blueshiftDensity F s v := by
    apply setIntegral_mono_set hRay.1 hNonnegOpen
    exact ae_of_all _ hSub
  have hUpper :
      (∫ s in ui..u, blueshiftDensity F s v) ≤ B := by
    calc
      (∫ s in ui..u, blueshiftDensity F s v) =
          ∫ s in Set.Ioc ui u, blueshiftDensity F s v :=
        intervalIntegral.integral_of_le hui
      _ ≤ ∫ s in Set.Ioo ui v, blueshiftDensity F s v := hSubIntegral
      _ ≤ B := hRay.2
  exact ⟨hNonneg, hUpper⟩

end ExtensionPrinciple.Proofs
