import ExtensionPrinciple.Proofs.BoundaryMassDerivative
import ExtensionPrinciple.Proofs.CylinderTraceContinuity
import ExtensionPrinciple.Proofs.BoundaryTraceRegularity
import ExtensionPrinciple.Proofs.RadialCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Original-u boundary mass fluxes on an actual radius cylinder.
Source correspondence: latest TeX 897–929, 949–979; P09 consumes the exact
P08 mass balance, while cumulative collar estimates remain subsequent work. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- Incoming mass-flux density in the original cylinder parameter u. -/
def radiusCylinderIncomingFluxDensity (F : NullFields)
    (C : Internal.RadiusCylinder) (u : ℝ) : ℝ :=
  (-Internal.boundaryTrace C F.nu u) *
    ((1 - Internal.boundaryTrace C (mu F) u) / 2) *
      (Internal.boundaryTrace C (scalarRatio F) u) ^ 2

/-- Outgoing mass-flux density in the original cylinder parameter u. -/
def radiusCylinderOutgoingFluxDensity (F : NullFields)
    (C : Internal.RadiusCylinder) (u : ℝ) : ℝ :=
  ((1 - Internal.boundaryTrace C (mu F) u) / 2) *
    (Internal.boundaryTrace C F.zeta u) ^ 2 /
      (-Internal.boundaryTrace C F.nu u)

/-- Both actual boundary flux densities are continuous and nonnegative on the
closed cylinder interval. -/
theorem radiusCylinder_boundaryFlux_densities_continuous_nonnegative
    {ui : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C) :
    ContinuousOn (radiusCylinderIncomingFluxDensity F C)
        (Set.Icc C.a0 C.a1) ∧
      ContinuousOn (radiusCylinderOutgoingFluxDensity F C)
        (Set.Icc C.a0 C.a1) ∧
      (∀ u ∈ Set.Icc C.a0 C.a1,
        0 ≤ radiusCylinderIncomingFluxDensity F C u ∧
        0 ≤ radiusCylinderOutgoingFluxDensity F C u) := by
  have hNu := radiusCylinder_trace_continuousOn hSource hC
    hSource.1.2.1.continuousOn
  have hMu := radiusCylinder_trace_continuousOn hSource hC
    hSource.2.1.2.2.1
  have hZeta := radiusCylinder_trace_continuousOn hSource hC
    hSource.1.2.2.2.2.continuousOn
  have hRatio := (radiusCylinder_trace_contDiffOn hSource hC
    (source_ratios_C1On hSource).1).continuousOn
  have hT := hRatio
  have hMarginHalf : ContinuousOn
      (fun u => (1 - Internal.boundaryTrace C (mu F) u) / 2)
      (Set.Icc C.a0 C.a1) :=
    (continuousOn_const.sub hMu).div_const 2
  have hIncomingContinuous : ContinuousOn
      (radiusCylinderIncomingFluxDensity F C) (Set.Icc C.a0 C.a1) := by
    change ContinuousOn
      (fun u => (-Internal.boundaryTrace C F.nu u) *
        ((1 - Internal.boundaryTrace C (mu F) u) / 2) *
          (Internal.boundaryTrace C (scalarRatio F) u) ^ 2)
      (Set.Icc C.a0 C.a1)
    exact (hNu.neg.mul hMarginHalf).mul (hT.pow 2)
  have hOutgoingContinuous : ContinuousOn
      (radiusCylinderOutgoingFluxDensity F C) (Set.Icc C.a0 C.a1) := by
    change ContinuousOn
      (fun u => ((1 - Internal.boundaryTrace C (mu F) u) / 2) *
        (Internal.boundaryTrace C F.zeta u) ^ 2 /
          (-Internal.boundaryTrace C F.nu u))
      (Set.Icc C.a0 C.a1)
    refine (hMarginHalf.mul (hZeta.pow 2)).div hNu.neg ?_
    intro u hu
    have hOff := (hC.2.2 u hu).1
    have hNuNegative := (hSource.2.2.1 (u, C.boundary u) hOff.1).2.1
    have hTrace : Internal.boundaryTrace C F.nu u = F.nu u (C.boundary u) := rfl
    rw [hTrace]
    exact ne_of_gt (neg_pos.mpr hNuNegative)
  refine ⟨hIncomingContinuous, hOutgoingContinuous, ?_⟩
  intro u hu
  have hOff := (hC.2.2 u hu).1
  have hSigns := hSource.2.2.1 (u, C.boundary u) hOff.1
  have hNuPositive : 0 < -Internal.boundaryTrace C F.nu u := by
    simpa [Internal.boundaryTrace] using neg_pos.mpr hSigns.2.1
  have hMarginPositive :
      0 < 1 - Internal.boundaryTrace C (mu F) u := by
    simpa [Internal.boundaryTrace] using sub_pos.mpr hSigns.2.2.2
  constructor
  · dsimp [radiusCylinderIncomingFluxDensity]
    exact mul_nonneg
      (mul_nonneg hNuPositive.le
        (div_nonneg hMarginPositive.le (by norm_num))) (sq_nonneg _)
  · dsimp [radiusCylinderOutgoingFluxDensity]
    exact div_nonneg
      (mul_nonneg (div_nonneg hMarginPositive.le (by norm_num)) (sq_nonneg _))
      hNuPositive.le

/-- Exact boundary mass balance on every actual closed cylinder subinterval.
The incoming and outgoing fluxes are integrated in the original u parameter. -/
theorem radiusCylinder_boundaryMass_balance
    {ui : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    {a b : ℝ} (ha : a ∈ Set.Icc C.a0 C.a1)
    (hb : b ∈ Set.Icc C.a0 C.a1) (hab : a ≤ b) :
    Internal.boundaryTrace C F.m b - Internal.boundaryTrace C F.m a =
      (∫ u in a..b, radiusCylinderIncomingFluxDensity F C u) -
        (∫ u in a..b, radiusCylinderOutgoingFluxDensity F C u) := by
  let I := Set.Icc C.a0 C.a1
  have hSub : Set.Icc a b ⊆ I := by
    intro u hu
    exact ⟨ha.1.trans hu.1, hu.2.trans hb.2⟩
  obtain ⟨hIncomingContinuous, hOutgoingContinuous, _⟩ :=
    radiusCylinder_boundaryFlux_densities_continuous_nonnegative hSource hC
  have hIncomingOn := hIncomingContinuous.mono hSub
  have hOutgoingOn := hOutgoingContinuous.mono hSub
  have hFluxContinuous : ContinuousOn
      (fun u => radiusCylinderIncomingFluxDensity F C u -
        radiusCylinderOutgoingFluxDensity F C u) (Set.Icc a b) :=
    hIncomingOn.sub hOutgoingOn
  have hMassContinuous : ContinuousOn (Internal.boundaryTrace C F.m)
      (Set.Icc a b) :=
    (radiusCylinder_trace_continuousOn hSource hC
      hSource.2.1.2.1).mono hSub
  have hMassDerivative : ∀ u ∈ I,
      HasDerivWithinAt (Internal.boundaryTrace C F.m)
        (radiusCylinderIncomingFluxDensity F C u -
          radiusCylinderOutgoingFluxDensity F C u) I u := by
    intro u hu
    have hMass := radiusCylinder_boundaryMass_hasDerivWithinAt hSource hC hu
    have hOff := (hC.2.2 u hu).1
    have hSigns := hSource.2.2.1 (u, C.boundary u) hOff.1
    have hFluxIdentity :
        (1 - mu F u (C.boundary u)) / 2 *
          ((F.zeta u (C.boundary u)) ^ 2 / F.nu u (C.boundary u) -
            F.nu u (C.boundary u) * (scalarRatio F u (C.boundary u)) ^ 2) =
        radiusCylinderIncomingFluxDensity F C u -
          radiusCylinderOutgoingFluxDensity F C u := by
      dsimp [radiusCylinderIncomingFluxDensity, radiusCylinderOutgoingFluxDensity,
        Internal.boundaryTrace]
      field_simp [ne_of_lt hSigns.2.1]
      ring
    exact hMass.congr_deriv hFluxIdentity
  have hDensityIntegrable : IntervalIntegrable
      (fun u => radiusCylinderIncomingFluxDensity F C u -
        radiusCylinderOutgoingFluxDensity F C u) volume a b :=
    hFluxContinuous.intervalIntegrable_of_Icc hab
  have hDerivativeAt : ∀ u ∈ Set.Ioo a b,
      HasDerivAt (Internal.boundaryTrace C F.m)
        (radiusCylinderIncomingFluxDensity F C u -
          radiusCylinderOutgoingFluxDensity F C u) u := by
    intro u hu
    have huI : u ∈ I := hSub ⟨hu.1.le, hu.2.le⟩
    have huInterior : C.a0 < u ∧ u < C.a1 :=
      ⟨lt_of_le_of_lt ha.1 hu.1,
        lt_of_lt_of_le hu.2 hb.2⟩
    exact (hMassDerivative u huI).hasDerivAt
      (Icc_mem_nhds huInterior.1 huInterior.2)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    hab hMassContinuous hDerivativeAt hDensityIntegrable
  have hIncomingIntegrable :
      IntervalIntegrable (radiusCylinderIncomingFluxDensity F C) volume a b :=
    hIncomingOn.intervalIntegrable_of_Icc hab
  have hOutgoingIntegrable :
      IntervalIntegrable (radiusCylinderOutgoingFluxDensity F C) volume a b :=
    hOutgoingOn.intervalIntegrable_of_Icc hab
  calc
    Internal.boundaryTrace C F.m b - Internal.boundaryTrace C F.m a =
        ∫ u in a..b,
          radiusCylinderIncomingFluxDensity F C u -
            radiusCylinderOutgoingFluxDensity F C u := hFTC.symm
    _ = (∫ u in a..b, radiusCylinderIncomingFluxDensity F C u) -
          (∫ u in a..b, radiusCylinderOutgoingFluxDensity F C u) := by
      rw [intervalIntegral.integral_sub hIncomingIntegrable hOutgoingIntegrable]

end ExtensionPrinciple.Proofs
