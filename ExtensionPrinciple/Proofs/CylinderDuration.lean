import ExtensionPrinciple.Proofs.CylinderTraceContinuity
import ExtensionPrinciple.Proofs.CylinderBoundaryInterior
import ExtensionPrinciple.Internal.CylinderChart

/-! Finite boundary-duration control on a valid source radius cylinder.
The upper lapse certificate is an ordinary conditional premise for this
calculus helper; downstream geometry must derive it from source estimates.
Source: latest TeX lines 487–505. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory Topology

/-- The change in boundary label is the integral of the source lapse ratio.
The derivative is used only on the open interval between the endpoints. -/
theorem radiusCylinder_boundary_displacement_eq_integral_lapseRatio
    {D : TriangleDomain} {F : NullFields} {C : Internal.RadiusCylinder}
    {a b : ℝ}
    (hSource : Internal.SourceSolution D F)
    (hC : Internal.IsRadiusCylinder D F C)
    (ha : a ∈ Set.Icc C.a0 C.a1) (hb : b ∈ Set.Icc C.a0 C.a1)
    (hab : a ≤ b) :
    (∫ u in a..b,
      -F.nu u (C.boundary u) / F.lambda u (C.boundary u)) =
      C.boundary b - C.boundary a := by
  have hSegment : Set.Icc a b ⊆ Set.Icc C.a0 C.a1 := by
    intro u hu
    exact ⟨ha.1.trans hu.1, hu.2.trans hb.2⟩
  have hBoundaryContinuous :=
    (radiusCylinder_boundary_continuousOn hSource hC).mono hSegment
  have hRatioContinuous :=
    (radiusCylinder_lapseRatio_continuousOn hSource hC).mono hSegment
  have hRatioIntegrable : IntervalIntegrable
      (fun u => -F.nu u (C.boundary u) / F.lambda u (C.boundary u))
      volume a b := hRatioContinuous.intervalIntegrable_of_Icc hab
  have hDerivative : ∀ u ∈ Set.Ioo a b,
      HasDerivAt C.boundary
        (-F.nu u (C.boundary u) / F.lambda u (C.boundary u)) u := by
    intro u hu
    have huCylinder : u ∈ Set.Ioo C.a0 C.a1 :=
      ⟨lt_of_le_of_lt ha.1 hu.1,
        lt_of_lt_of_le hu.2 hb.2⟩
    exact radiusCylinder_boundary_hasDerivAt_interior hSource hC huCylinder
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    hab hBoundaryContinuous hDerivative hRatioIntegrable

/-- A uniform upper lapse on the cylinder boundary controls the integrated
boundary duration by the corresponding change in boundary label. -/
theorem radiusCylinder_boundaryDuration_le_lapse_mul
    {D : TriangleDomain} {F : NullFields} {C : Internal.RadiusCylinder}
    {Λ a b : ℝ}
    (hSource : Internal.SourceSolution D F)
    (hC : Internal.IsRadiusCylinder D F C)
    (hLambdaUpper : ∀ u ∈ Set.Icc C.a0 C.a1,
      F.lambda u (C.boundary u) ≤ Λ)
    (ha : a ∈ Set.Icc C.a0 C.a1) (hb : b ∈ Set.Icc C.a0 C.a1)
    (hab : a ≤ b) :
    Internal.boundaryDuration F C a b ≤
      Λ * (C.boundary b - C.boundary a) := by
  have hNuContinuous := radiusCylinder_trace_continuousOn hSource hC
    hSource.1.2.1.continuousOn
  have hRatioContinuous := radiusCylinder_lapseRatio_continuousOn hSource hC
  have hSegment : Set.Icc a b ⊆ Set.Icc C.a0 C.a1 := by
    intro u hu
    exact ⟨ha.1.trans hu.1, hu.2.trans hb.2⟩
  have hNuOnSegment := hNuContinuous.mono hSegment
  have hRatioOnSegment := hRatioContinuous.mono hSegment
  have hDurationEq : Internal.boundaryDuration F C a b =
      ∫ u in a..b, -Internal.boundaryTrace C F.nu u := by
    change (∫ u in Set.Icc a b, -Internal.boundaryTrace C F.nu u) = _
    rw [integral_Icc_eq_integral_Ioc]
    exact (intervalIntegral.integral_of_le hab).symm
  have hNuIntegrable : IntervalIntegrable
      (fun u => -Internal.boundaryTrace C F.nu u) volume a b :=
    hNuOnSegment.neg.intervalIntegrable_of_Icc hab
  have hUpperIntegrable : IntervalIntegrable
      (fun u => Λ * (-F.nu u (C.boundary u) / F.lambda u (C.boundary u)))
      volume a b :=
    (continuousOn_const.mul hRatioOnSegment).intervalIntegrable_of_Icc hab
  have hPointwise : ∀ u ∈ Set.Icc a b,
      -Internal.boundaryTrace C F.nu u ≤
        Λ * (-F.nu u (C.boundary u) / F.lambda u (C.boundary u)) := by
    intro u hu
    have huCylinder : u ∈ Set.Icc C.a0 C.a1 :=
      ⟨ha.1.trans hu.1, hu.2.trans hb.2⟩
    have hFace := hC.2.2 u huCylinder
    have hSigns := hSource.2.2.1 (u, C.boundary u) hFace.1.1
    have hLambdaPos : 0 < F.lambda u (C.boundary u) := hSigns.1
    have hNuNeg : F.nu u (C.boundary u) < 0 := hSigns.2.1
    have hRatioNonneg : 0 ≤ -F.nu u (C.boundary u) / F.lambda u (C.boundary u) :=
      div_nonneg (le_of_lt (neg_pos.mpr hNuNeg)) hLambdaPos.le
    have hProduct : F.lambda u (C.boundary u) *
        (-F.nu u (C.boundary u) / F.lambda u (C.boundary u)) =
          -F.nu u (C.boundary u) := by
      field_simp [ne_of_gt hLambdaPos]
    calc
      -Internal.boundaryTrace C F.nu u =
          F.lambda u (C.boundary u) *
            (-F.nu u (C.boundary u) / F.lambda u (C.boundary u)) := by
        change -F.nu u (C.boundary u) = _
        rw [hProduct]
      _ ≤ Λ * (-F.nu u (C.boundary u) / F.lambda u (C.boundary u)) :=
        mul_le_mul_of_nonneg_right (hLambdaUpper u huCylinder) hRatioNonneg
  have hIntegralUpper := intervalIntegral.integral_mono_on hab
    hNuIntegrable hUpperIntegrable hPointwise
  have hDurationIntegral :
      Internal.boundaryDuration F C a b ≤
        Λ * (∫ u in a..b,
          -F.nu u (C.boundary u) / F.lambda u (C.boundary u)) := by
    rw [hDurationEq]
    calc
      (∫ u in a..b, -Internal.boundaryTrace C F.nu u) ≤
          ∫ u in a..b,
            Λ * (-F.nu u (C.boundary u) / F.lambda u (C.boundary u)) := hIntegralUpper
      _ = Λ * (∫ u in a..b,
          -F.nu u (C.boundary u) / F.lambda u (C.boundary u)) :=
        intervalIntegral.integral_const_mul Λ _
  calc
    Internal.boundaryDuration F C a b ≤
        Λ * (∫ u in a..b,
          -F.nu u (C.boundary u) / F.lambda u (C.boundary u)) := hDurationIntegral
    _ = Λ * (C.boundary b - C.boundary a) :=
      congrArg (fun x : ℝ => Λ * x)
        (radiusCylinder_boundary_displacement_eq_integral_lapseRatio
          hSource hC ha hb hab)

end ExtensionPrinciple.Proofs
