import ExtensionPrinciple.Proofs.CollarMassBounds
import ExtensionPrinciple.Proofs.CoordinateInverseIntegralTransport
import ExtensionPrinciple.Proofs.CylinderCoordinateInverse

/-! Original-parameter boundary mass fluxes in normalized boundary time.
Source correspondence: latest TeX 897–929 (the boundary mass flux
identities) and 1086–1103 for the threshold energy quantities. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- Incoming mass-flux density after changing from the original label to
normalized boundary time. -/
def radiusCylinderChartIncomingFluxDensity (F : NullFields)
    (C : Internal.RadiusCylinder) (s : ℝ) : ℝ :=
  let u := radiusCylinderOutgoingTimeInverse F C s
  ((1 - Internal.boundaryTrace C (mu F) u) / 2) *
    (Internal.boundaryTrace C (scalarRatio F) u) ^ 2

/-- Outgoing mass-flux density after changing from the original label to
normalized boundary time. -/
def radiusCylinderChartOutgoingFluxDensity (F : NullFields)
    (C : Internal.RadiusCylinder) (s : ℝ) : ℝ :=
  let u := radiusCylinderOutgoingTimeInverse F C s
  ((1 - Internal.boundaryTrace C (mu F) u) / 2) *
    (Internal.boundaryTrace C F.zeta u /
      (-Internal.boundaryTrace C F.nu u)) ^ 2

private theorem incoming_flux_rescaling (N M T : ℝ) (hN : N ≠ 0) :
    (N * M * T ^ 2) / N = M * T ^ 2 := by
  field_simp [hN]

private theorem outgoing_flux_rescaling (N M Z : ℝ) (hN : N ≠ 0) :
    (M * Z ^ 2 / N) / N = M * (Z / N) ^ 2 := by
  field_simp [hN]

/-- Both chart fluxes are source-continuous, and their full chart integrals
equal the concrete original-label flux totals. The chart densities are the
original densities divided by the positive boundary-time speed `-nu`. -/
theorem radiusCylinder_boundaryFlux_chart
    {ui : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C) :
    ContinuousOn (radiusCylinderChartIncomingFluxDensity F C)
        (Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1)) ∧
      ContinuousOn (radiusCylinderChartOutgoingFluxDensity F C)
        (Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1)) ∧
      (∫ s in 0..radiusCylinderBoundaryTime F C C.a1,
        radiusCylinderChartIncomingFluxDensity F C s) =
          radiusCylinderIncomingFluxTotal F C ∧
      (∫ s in 0..radiusCylinderBoundaryTime F C C.a1,
        radiusCylinderChartOutgoingFluxDensity F C s) =
          radiusCylinderOutgoingFluxTotal F C := by
  let I := Set.Icc C.a0 C.a1
  let S := Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1)
  let d := fun u => -Internal.boundaryTrace C F.nu u
  have hTime := radiusCylinder_boundaryTime_calculus hSource hC
  have hNorm := radiusCylinder_chart_boundary_normalization hSource hC
  have hInverse := radiusCylinder_coordinate_inverse_properties hSource hC
  have hInverseContinuous := radiusCylinder_coordinate_inverse_continuousOn hSource hC
  have hOutMap : ∀ s ∈ S,
      radiusCylinderOutgoingTimeInverse F C s ∈ I := hInverse.2.1.2.1
  have hNuTrace : ContinuousOn (Internal.boundaryTrace C F.nu) I :=
    radiusCylinder_trace_continuousOn hSource hC hSource.1.2.1.continuousOn
  have hMuTrace : ContinuousOn (Internal.boundaryTrace C (mu F)) I :=
    radiusCylinder_trace_continuousOn hSource hC hSource.2.1.2.2.1
  have hScalarTrace : ContinuousOn (Internal.boundaryTrace C (scalarRatio F)) I :=
    (radiusCylinder_trace_contDiffOn hSource hC
      (source_ratios_C1On hSource).1).continuousOn
  have hZetaTrace : ContinuousOn (Internal.boundaryTrace C F.zeta) I :=
    radiusCylinder_trace_continuousOn hSource hC
      hSource.1.2.2.2.2.continuousOn
  have hNuChart : ContinuousOn
      (fun s => Internal.boundaryTrace C F.nu
        (radiusCylinderOutgoingTimeInverse F C s)) S :=
    hNuTrace.comp hInverseContinuous.1 hOutMap
  have hMuChart : ContinuousOn
      (fun s => Internal.boundaryTrace C (mu F)
        (radiusCylinderOutgoingTimeInverse F C s)) S :=
    hMuTrace.comp hInverseContinuous.1 hOutMap
  have hScalarChart : ContinuousOn
      (fun s => Internal.boundaryTrace C (scalarRatio F)
        (radiusCylinderOutgoingTimeInverse F C s)) S :=
    hScalarTrace.comp hInverseContinuous.1 hOutMap
  have hZetaChart : ContinuousOn
      (fun s => Internal.boundaryTrace C F.zeta
        (radiusCylinderOutgoingTimeInverse F C s)) S :=
    hZetaTrace.comp hInverseContinuous.1 hOutMap
  have hMarginChart : ContinuousOn
      (fun s => (1 - Internal.boundaryTrace C (mu F)
        (radiusCylinderOutgoingTimeInverse F C s)) / 2) S :=
    (continuousOn_const.sub hMuChart).div_const 2
  have hDNonzero : ∀ u ∈ I, d u ≠ 0 := by
    intro u hu
    have hOff := (hC.2.2 u hu).1
    have hSigns := hSource.2.2.1 (u, C.boundary u) hOff.1
    dsimp [d]
    exact ne_of_gt (neg_pos.mpr hSigns.2.1)
  have hIncomingChart :
      ContinuousOn (radiusCylinderChartIncomingFluxDensity F C) S := by
    change ContinuousOn (fun s =>
      ((1 - Internal.boundaryTrace C (mu F)
        (radiusCylinderOutgoingTimeInverse F C s)) / 2) *
        (Internal.boundaryTrace C (scalarRatio F)
          (radiusCylinderOutgoingTimeInverse F C s)) ^ 2) S
    exact hMarginChart.mul (hScalarChart.pow 2)
  have hOutgoingChart :
      ContinuousOn (radiusCylinderChartOutgoingFluxDensity F C) S := by
    have hDChartNonzero : ∀ s ∈ S,
        -Internal.boundaryTrace C F.nu
          (radiusCylinderOutgoingTimeInverse F C s) ≠ 0 := by
      intro s hs
      exact hDNonzero _ (hOutMap s hs)
    change ContinuousOn (fun s =>
      ((1 - Internal.boundaryTrace C (mu F)
        (radiusCylinderOutgoingTimeInverse F C s)) / 2) *
        (Internal.boundaryTrace C F.zeta
          (radiusCylinderOutgoingTimeInverse F C s) /
          (-Internal.boundaryTrace C F.nu
            (radiusCylinderOutgoingTimeInverse F C s))) ^ 2) S
    exact hMarginChart.mul
      ((hZetaChart.div hNuChart.neg hDChartNonzero).pow 2)
  have hOldFlux := radiusCylinder_boundaryFlux_densities_continuous_nonnegative
    hSource hC
  have hSubIn := coordinate_inverse_integral_transport hC.1
    hTime.2.1.continuousOn hTime.2.2 hNuTrace.neg hTime.1 hDNonzero
    hOldFlux.1
  have hSubOut := coordinate_inverse_integral_transport hC.1
    hTime.2.1.continuousOn hTime.2.2 hNuTrace.neg hTime.1 hDNonzero
    hOldFlux.2.1
  rw [hNorm.1] at hSubIn hSubOut
  have hIncomingPointwise :
      (∫ s in 0..radiusCylinderBoundaryTime F C C.a1,
        radiusCylinderChartIncomingFluxDensity F C s) =
       ∫ s in 0..radiusCylinderBoundaryTime F C C.a1,
        radiusCylinderIncomingFluxDensity F C
          (radiusCylinderOutgoingTimeInverse F C s) /
          d (radiusCylinderOutgoingTimeInverse F C s) := by
    apply intervalIntegral.integral_congr
    intro s hs
    have hs' : s ∈ S := by
      simpa only [Set.uIcc_of_le hNorm.2.1.le] using hs
    have hu := hOutMap s hs'
    have hAlg := incoming_flux_rescaling (d (radiusCylinderOutgoingTimeInverse F C s))
      ((1 - Internal.boundaryTrace C (mu F)
        (radiusCylinderOutgoingTimeInverse F C s)) / 2)
      (Internal.boundaryTrace C (scalarRatio F)
        (radiusCylinderOutgoingTimeInverse F C s))
      (hDNonzero _ hu)
    dsimp [radiusCylinderChartIncomingFluxDensity,
      radiusCylinderIncomingFluxDensity, d, Internal.boundaryTrace] at hAlg ⊢
    exact hAlg.symm
  have hOutgoingPointwise :
      (∫ s in 0..radiusCylinderBoundaryTime F C C.a1,
        radiusCylinderChartOutgoingFluxDensity F C s) =
       ∫ s in 0..radiusCylinderBoundaryTime F C C.a1,
        radiusCylinderOutgoingFluxDensity F C
          (radiusCylinderOutgoingTimeInverse F C s) /
          d (radiusCylinderOutgoingTimeInverse F C s) := by
    apply intervalIntegral.integral_congr
    intro s hs
    have hs' : s ∈ S := by
      simpa only [Set.uIcc_of_le hNorm.2.1.le] using hs
    have hu := hOutMap s hs'
    have hAlg := outgoing_flux_rescaling (d (radiusCylinderOutgoingTimeInverse F C s))
      ((1 - Internal.boundaryTrace C (mu F)
        (radiusCylinderOutgoingTimeInverse F C s)) / 2)
      (Internal.boundaryTrace C F.zeta
        (radiusCylinderOutgoingTimeInverse F C s))
      (hDNonzero _ hu)
    dsimp [radiusCylinderChartOutgoingFluxDensity,
      radiusCylinderOutgoingFluxDensity, d, Internal.boundaryTrace] at hAlg ⊢
    exact hAlg.symm
  have hInIntegral :
      (∫ s in 0..radiusCylinderBoundaryTime F C C.a1,
        radiusCylinderChartIncomingFluxDensity F C s) =
          radiusCylinderIncomingFluxTotal F C := by
    exact hIncomingPointwise.trans (hSubIn.trans rfl)
  have hOutIntegral :
      (∫ s in 0..radiusCylinderBoundaryTime F C C.a1,
        radiusCylinderChartOutgoingFluxDensity F C s) =
          radiusCylinderOutgoingFluxTotal F C := by
    exact hOutgoingPointwise.trans (hSubOut.trans rfl)
  exact ⟨hIncomingChart, hOutgoingChart, hInIntegral, hOutIntegral⟩

end ExtensionPrinciple.Proofs
