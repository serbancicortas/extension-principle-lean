import ExtensionPrinciple.Proofs.BoundaryTimeDuration
import ExtensionPrinciple.Proofs.PointwiseGeometry

/-! A pointwise geometric lower bound on the null lapse gives a lower bound
on source boundary duration. Source: latest TeX lines 1893–1901, where
`-nu_b ≥ ℓ` is integrated over a boundary interval. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- The actual duration on an ordered cylinder subinterval dominates its
coordinate length times the pointwise lower geometry constant. -/
theorem source_radiusCylinder_boundaryDuration_lower_bound
    {ui ℓ Λ κ : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    {a b : ℝ}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hGeometry : Internal.PointwiseGeometry ui F ℓ Λ κ)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (ha : a ∈ Set.Icc C.a0 C.a1) (hb : b ∈ Set.Icc C.a0 C.a1)
    (hab : a ≤ b) :
    ℓ * (b - a) ≤ Internal.boundaryDuration F C a b := by
  have hSegment : Set.Icc a b ⊆ Set.Icc C.a0 C.a1 := by
    intro u hu
    exact ⟨ha.1.trans hu.1, hu.2.trans hb.2⟩
  have hDensityContinuous : ContinuousOn
      (fun u => -F.nu u (C.boundary u)) (Set.Icc a b) :=
    (radiusCylinder_boundaryDensity_contDiffOn hSource hC).continuousOn.mono hSegment
  have hDensityIntegrable : IntervalIntegrable
      (fun u => -F.nu u (C.boundary u)) volume a b :=
    hDensityContinuous.intervalIntegrable_of_Icc hab
  have hDensityLower : ∀ u ∈ Set.Icc a b,
      ℓ ≤ -F.nu u (C.boundary u) := by
    intro u hu
    have huCylinder : u ∈ Set.Icc C.a0 C.a1 := hSegment hu
    have hBoundary := hC.2.2 u huCylinder
    rcases hGeometry.2.2.2.1 (u, C.boundary u) hBoundary.1.1 with
      ⟨_, _, _, _, hNuLower⟩
    exact hNuLower
  have hIntegralLower := intervalIntegral.integral_mono_on hab
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => ℓ) volume a b)
    hDensityIntegrable hDensityLower
  have hDurationEq : Internal.boundaryDuration F C a b =
      ∫ u in a..b, -F.nu u (C.boundary u) := by
    change (∫ u in Set.Icc a b, -Internal.boundaryTrace C F.nu u) = _
    rw [integral_Icc_eq_integral_Ioc]
    exact (intervalIntegral.integral_of_le hab).symm
  rw [hDurationEq]
  calc
    ℓ * (b - a) = ∫ u in a..b, ℓ := by
      simp only [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ u in a..b, -F.nu u (C.boundary u) := hIntegralLower

end ExtensionPrinciple.Proofs
