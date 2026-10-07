import ExtensionPrinciple.Proofs.BoundaryInverseContinuity
import ExtensionPrinciple.Proofs.BoundaryTime
import ExtensionPrinciple.Proofs.BoundaryLabelInverse
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Topology.Order.IntermediateValue

/-! Interior derivatives of the concrete entry-label inverse and its time
coordinate. Source: latest TeX 824–850. No endpoint or extension derivative is
asserted here. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open Filter Topology

/-- On the interior entry interval, the inverse boundary label is differentiable
and has derivative `lambda / (-nu)` at its actual entry point. -/
theorem radiusCylinder_boundaryInverse_hasDerivAt_interior {D : TriangleDomain}
    {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution D F)
    (hC : Internal.IsRadiusCylinder D F C) {v : ℝ}
    (hv : v ∈ Set.Ioo (C.boundary C.a0) (C.boundary C.a1)) :
    radiusCylinderBoundaryInverse C v ∈ Set.Ioo C.a0 C.a1 ∧
    HasDerivAt (radiusCylinderBoundaryInverse C)
      (F.lambda (radiusCylinderBoundaryInverse C v) v /
        (-F.nu (radiusCylinderBoundaryInverse C v) v)) v := by
  let I := Set.Icc C.a0 C.a1
  let J := Set.Icc (C.boundary C.a0) (C.boundary C.a1)
  obtain ⟨hStrict, _, _, hLeft, hRight⟩ :=
    radiusCylinder_boundary_label_inverse hSource hC
  have hBoundaryContinuous : ContinuousOn C.boundary I :=
    radiusCylinder_boundary_continuousOn hSource hC
  have hImageIoo : C.boundary '' Set.Ioo C.a0 C.a1 =
      Set.Ioo (C.boundary C.a0) (C.boundary C.a1) :=
    hBoundaryContinuous.image_Ioo_of_strictMonoOn hC.1.le hStrict
  have hvImage : v ∈ C.boundary '' Set.Ioo C.a0 C.a1 := by
    rw [hImageIoo]
    exact hv
  obtain ⟨u, hu, hBoundaryValue⟩ := hvImage
  have huInv : radiusCylinderBoundaryInverse C v = u := by
    have h := hLeft u (Set.Ioo_subset_Icc_self hu)
    rw [hBoundaryValue] at h
    exact h
  have huInvIoo : radiusCylinderBoundaryInverse C v ∈ Set.Ioo C.a0 C.a1 := by
    rw [huInv]
    exact hu
  have hOff := (hC.2.2 u (Set.Ioo_subset_Icc_self hu)).1
  have hSigns := hSource.2.2.1 (u, C.boundary u) hOff.1
  have hBoundaryDeriv :=
    radiusCylinder_boundary_hasDerivAt_interior hSource hC hu
  have hBoundaryDerivAtInv : HasDerivAt C.boundary
      (-F.nu u (C.boundary u) / F.lambda u (C.boundary u))
      (radiusCylinderBoundaryInverse C v) := by
    rw [huInv]
    exact hBoundaryDeriv
  have hBoundaryDerivNe :
      -F.nu u (C.boundary u) / F.lambda u (C.boundary u) ≠ 0 := by
    exact div_ne_zero (neg_ne_zero.mpr hSigns.2.1.ne) (ne_of_gt hSigns.1)
  have hInvContinuousOn := radiusCylinder_boundaryInverse_continuousOn hSource hC
  have hInvContinuousAt : ContinuousAt (radiusCylinderBoundaryInverse C) v :=
    hInvContinuousOn.continuousAt (Icc_mem_nhds hv.1 hv.2)
  have hRightLocal : ∀ᶠ w in 𝓝 v,
      C.boundary (radiusCylinderBoundaryInverse C w) = w := by
    filter_upwards [Icc_mem_nhds hv.1 hv.2] with w hw
    exact hRight w hw
  have hInvDeriv := HasDerivAt.of_local_left_inverse hInvContinuousAt
    hBoundaryDerivAtInv hBoundaryDerivNe hRightLocal
  have hInvCoefficient :
      (-F.nu u (C.boundary u) / F.lambda u (C.boundary u))⁻¹ =
        F.lambda u v / (-F.nu u v) := by
    rw [hBoundaryValue]
    field_simp [ne_of_gt hSigns.1, ne_of_lt hSigns.2.1]
  have hInvDeriv' := hInvDeriv.congr_deriv hInvCoefficient
  have hTargetCoefficient : F.lambda u v / (-F.nu u v) =
      F.lambda (radiusCylinderBoundaryInverse C v) v /
        (-F.nu (radiusCylinderBoundaryInverse C v) v) := by
    rw [← huInv]
  exact ⟨huInvIoo, hInvDeriv'.congr_deriv hTargetCoefficient⟩

/-- Incoming time is the composition of boundary time with the entry-label
inverse; its interior derivative is the source lapse at the entry point. -/
theorem radiusCylinder_incomingTime_hasDerivAt_interior {D : TriangleDomain}
    {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution D F)
    (hC : Internal.IsRadiusCylinder D F C) {v : ℝ}
    (hv : v ∈ Set.Ioo (C.boundary C.a0) (C.boundary C.a1)) :
    HasDerivAt (radiusCylinderIncomingTime F C)
      (F.lambda (radiusCylinderBoundaryInverse C v) v) v := by
  have hInverse :=
    radiusCylinder_boundaryInverse_hasDerivAt_interior hSource hC hv
  let u := radiusCylinderBoundaryInverse C v
  have huI : u ∈ Set.Icc C.a0 C.a1 := (Set.Ioo_subset_Icc_self hInverse.1)
  have huInterior : u ∈ Set.Ioo C.a0 C.a1 := hInverse.1
  have hBoundaryValue : C.boundary u = v := by
    exact (radiusCylinder_boundary_label_inverse hSource hC).2.2.2.2
      v (Set.Ioo_subset_Icc_self hv)
  have hTimeWithin := (radiusCylinder_boundaryTime_calculus hSource hC).1 u huI
  have hTimeDeriv : HasDerivAt (radiusCylinderBoundaryTime F C)
      (-F.nu u (C.boundary u)) u :=
    hTimeWithin.hasDerivAt (Icc_mem_nhds huInterior.1 huInterior.2)
  have hInverseDeriv := hInverse.2
  have hSigns := hSource.2.2.1
    (u, C.boundary u) ((hC.2.2 u huI).1.1)
  have hCoefficient :
      -F.nu u (C.boundary u) *
        (F.lambda u v / (-F.nu u v)) = F.lambda u v := by
    rw [hBoundaryValue]
    rw [div_eq_mul_inv]
    have hNuNegV : F.nu u v < 0 := by simpa [hBoundaryValue] using hSigns.2.1
    have hNuNe : -F.nu u v ≠ 0 := neg_ne_zero.mpr hNuNegV.ne
    calc
      (-F.nu u v) * (F.lambda u v * (-F.nu u v)⁻¹) =
          F.lambda u v * ((-F.nu u v) * (-F.nu u v)⁻¹) := by ring
      _ = F.lambda u v := by rw [mul_inv_cancel₀ hNuNe, mul_one]
  have hComposed := HasDerivAt.comp (hh₂ := hTimeDeriv) (hh := hInverseDeriv)
  have hComposed' := hComposed.congr_deriv hCoefficient
  change HasDerivAt (fun w => radiusCylinderBoundaryTime F C
    (radiusCylinderBoundaryInverse C w)) _ _
  exact hComposed'

end ExtensionPrinciple.Proofs
