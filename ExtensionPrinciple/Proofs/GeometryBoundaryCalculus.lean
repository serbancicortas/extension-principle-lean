import ExtensionPrinciple.Proofs.ClippedDomains
import ExtensionPrinciple.Proofs.AxisCalculus
import ExtensionPrinciple.Proofs.ReducedIdentities

/-! P03 regular-boundary transfer and outgoing nu monotonicity.
Source: latest TeX lines 464 and 478–484. All regular faces are included;
the missing origin is excluded. Generic closed-set transfer is a calculus
helper whose interior premise is discharged by the ray estimates. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open Filter Topology

theorem originalTriangle_mapsTo_closed_of_interior
    {ui : ℝ} {f : Point → ℝ} {T : Set ℝ}
    (hCont : ContinuousOn f (originalTriangle ui).points)
    (hClosed : IsClosed T)
    (hMaps : Set.MapsTo f (strictTriangleInterior ui) T) :
    Set.MapsTo f (originalTriangle ui).points T := by
  intro p hp
  rcases (originalTriangle_mem_iff ui p).mp hp with ⟨hui, huv, hu0, hv0⟩
  let b := p.1 / 2
  have hub : p.1 < b := by dsimp [b]; linarith
  have huiB : ui < b := lt_of_le_of_lt hui hub
  have hb0 : b < 0 := by dsimp [b]; linarith
  have hpK : p ∈ clippedTriangle ui b := ⟨hui, huv, hv0, hub.le⟩
  have hpClosure : p ∈ closure (strictClippedTriangle ui b) := by
    rw [strictClippedTriangle_closure_eq_clippedTriangle huiB hb0]
    exact hpK
  have hAt : ContinuousWithinAt f (strictClippedTriangle ui b) p :=
    (hCont p hp).mono ((strictClippedTriangle_subset_strictTriangleInterior ui b).trans
      (strictTriangleInterior_subset_originalTriangle (ui := ui)))
  have hResult := hAt.mem_closure hpClosure
    (fun q hq => hMaps (strictClippedTriangle_subset_strictTriangleInterior ui b hq))
  simpa only [hClosed.closure_eq] using hResult

theorem source_nu_outgoing_antitoneOn {ui u : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hui : ui ≤ u) (hu0 : u < 0) :
    AntitoneOn (F.nu u) (Set.Icc u 0) := by
  have hCont : ContinuousOn (F.nu u) (Set.Icc u 0) := by
    have hSlice := (C1On_vSlice hSource.1.2.1 u).continuousOn
    simpa only [originalTriangle_vSlice_eq_Icc ui u hui hu0] using hSlice
  refine antitoneOn_of_hasDerivWithinAt_nonpos
    (D := Set.Icc u 0) (f' := fun v => focusingCoefficient F u v)
    (convex_Icc u 0) hCont ?_ ?_
  · intro v hv
    have hv' : v ∈ Set.Ioo u 0 := by simpa only [interior_Icc] using hv
    have hp : (u, v) ∈ (originalTriangle ui).offAxis :=
      (originalTriangle_offAxis_mem_iff ui (u, v)).mpr ⟨hui, hv'.1, hv'.2.le⟩
    have hWithin := hSource.2.2.2.2.2.2.2.2.1 (u, v) hp
    rw [originalTriangle_vSlice_eq_Icc ui u hui hu0] at hWithin
    exact hWithin.mono interior_subset
  · intro v hv
    have hv' : v ∈ Set.Ioo u 0 := by simpa only [interior_Icc] using hv
    have hp : (u, v) ∈ (originalTriangle ui).offAxis :=
      (originalTriangle_offAxis_mem_iff ui (u, v)).mpr ⟨hui, hv'.1, hv'.2.le⟩
    have hSigns := hSource.2.2.1 (u, v) hp.1
    have hr := hSource.2.1.2.2.2.2 (u, v) hp
    dsimp [focusingCoefficient]
    apply div_nonpos_of_nonpos_of_nonneg
    · exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg hSigns.2.2.1 hSigns.1.le) hSigns.2.1.le
    · exact (mul_pos (sub_pos.mpr hSigns.2.2.2) hr).le

theorem source_negNu_ge_axisLambda {ui u v : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hui : ui ≤ u) (hu0 : u < 0) (hv : v ∈ Set.Icc u 0) :
    F.lambda u u ≤ -F.nu u v := by
  have hMono := source_nu_outgoing_antitoneOn hSource hui hu0
  have hLe := hMono ⟨le_rfl, hu0.le⟩ hv hv.1
  have hAxis := source_axis_nu_add_lambda hSource hui hu0
  linarith

end ExtensionPrinciple.Proofs
