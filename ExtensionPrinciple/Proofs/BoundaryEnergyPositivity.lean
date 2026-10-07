import ExtensionPrinciple.Proofs.CylinderTraceContinuity
import ExtensionPrinciple.Internal.BoundaryEnergy

/-! P08: literal boundary energies control mass and intrinsic scalar energy.
Source: latest TeX223–235,278–285,920–922. No balance estimate is assumed. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

/-- The source logarithmic multiplier dominates the mass ratio. -/
theorem neg_log_one_sub_ge {x : ℝ} (hx : x < 1) :
    x ≤ -Real.log (1-x) := by
  have hLog := Real.log_le_sub_one_of_pos (sub_pos.mpr hx)
  linarith only [hLog]

/-- Both energies dominate the enclosed mass, and the intrinsic energy controls
its scalar square, on every certified point of a regular cylinder boundary. -/
theorem radiusCylinder_boundaryEnergy_lower_bounds {D : TriangleDomain}
    {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution D F) (hC : Internal.IsRadiusCylinder D F C)
    (c : ℝ) {u : ℝ} (hu : u ∈ Set.Icc C.a0 C.a1) :
    Internal.boundaryTrace C F.m u ≤ Internal.shiftedBoundaryEnergy F C c u ∧
    Internal.boundaryTrace C F.m u ≤ Internal.intrinsicBoundaryEnergy F C u ∧
    C.radius / 2 * (Internal.boundaryTrace C (scalarRatio F) u)^2 ≤
      Internal.intrinsicBoundaryEnergy F C u := by
  have hPoint := (hC.2.2 u hu).1.1
  have hSigns := hSource.2.2.1 _ hPoint
  have hRadius := (hC.2.2 u hu).2
  have hLog := neg_log_one_sub_ge hSigns.2.2.2
  have hLogNonneg : 0 ≤ -Real.log (1-mu F u (C.boundary u)) :=
    le_trans hSigns.2.2.1 hLog
  have hMass : C.radius / 2 * mu F u (C.boundary u) = F.m u (C.boundary u) := by
    have hOff := (hC.2.2 u hu).1.2
    have hNe : u ≠ C.boundary u := ne_of_lt hOff
    rw [mu, if_neg hNe, hRadius]
    field_simp [ne_of_gt hC.2.1]
  have hScale : 0 ≤ C.radius / 2 := (div_pos hC.2.1 (by norm_num)).le
  have hMassLog := mul_le_mul_of_nonneg_left hLog hScale
  rw [hMass] at hMassLog
  have hSquareShift := sq_nonneg (F.phi u (C.boundary u)-c)
  have hSquareRatio := sq_nonneg (scalarRatio F u (C.boundary u))
  have hShift := mul_nonneg hScale hSquareShift
  have hRatio := mul_nonneg hScale hSquareRatio
  have hLogScale := mul_nonneg hScale hLogNonneg
  dsimp [Internal.boundaryTrace,Internal.shiftedBoundaryEnergy,Internal.intrinsicBoundaryEnergy]
  constructor
  · nlinarith only [hMassLog,hShift]
  constructor
  · nlinarith only [hMassLog,hRatio]
  · nlinarith only [hLogScale]

end ExtensionPrinciple.Proofs
