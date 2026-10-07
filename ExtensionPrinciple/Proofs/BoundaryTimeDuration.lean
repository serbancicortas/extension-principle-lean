import ExtensionPrinciple.Proofs.BoundaryTime
import ExtensionPrinciple.Proofs.BoundaryTraceRegularity

/-! The literal source boundary duration is exactly elapsed boundary time,
sourceTeX801–850. All compact integrability is internal. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- Elapsed time equals the source boundary measure on every ordered compact
subinterval, including a degenerate subinterval. -/
theorem radiusCylinder_boundaryDuration_eq_time_difference {D : TriangleDomain}
    {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution D F) (hC : Internal.IsRadiusCylinder D F C)
    {a b : ℝ} (ha : a ∈ Set.Icc C.a0 C.a1) (hb : b ∈ Set.Icc C.a0 C.a1)
    (hab : a ≤ b) :
    Internal.boundaryDuration F C a b =
      radiusCylinderBoundaryTime F C b - radiusCylinderBoundaryTime F C a := by
  let d := fun u => -F.nu u (C.boundary u)
  have hd : ContinuousOn d (Set.Icc C.a0 C.a1) :=
    (radiusCylinder_boundaryDensity_contDiffOn hSource hC).continuousOn
  have hFirst : Set.Icc C.a0 a ⊆ Set.Icc C.a0 C.a1 :=
    fun _ hx => ⟨hx.1,hx.2.trans ha.2⟩
  have hSecond : Set.Icc a b ⊆ Set.Icc C.a0 C.a1 :=
    fun _ hx => ⟨ha.1.trans hx.1,hx.2.trans hb.2⟩
  have hIntFirst : IntervalIntegrable d volume C.a0 a := (hd.mono hFirst).intervalIntegrable_of_Icc ha.1
  have hIntSecond : IntervalIntegrable d volume a b := (hd.mono hSecond).intervalIntegrable_of_Icc hab
  have hAdd := intervalIntegral.integral_add_adjacent_intervals hIntFirst hIntSecond
  have hDuration : Internal.boundaryDuration F C a b = ∫ u in a..b, d u := by
    change (∫ u in Set.Icc a b, d u) = _
    rw [integral_Icc_eq_integral_Ioc]
    exact (intervalIntegral.integral_of_le hab).symm
  rw [hDuration]
  change (∫ u in a..b, d u) = (∫ u in C.a0..b,d u) - (∫ u in C.a0..a,d u)
  linarith only [hAdd]

end ExtensionPrinciple.Proofs
