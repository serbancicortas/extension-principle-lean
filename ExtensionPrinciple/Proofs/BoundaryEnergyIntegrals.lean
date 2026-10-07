import ExtensionPrinciple.Proofs.ShiftedBoundaryEnergyDerivative
import ExtensionPrinciple.Proofs.IntrinsicBoundaryEnergyDerivative
import ExtensionPrinciple.Proofs.NormalizedBoundaryEnergyDerivative
import ExtensionPrinciple.Proofs.BoundaryTraceRegularity
import ExtensionPrinciple.Proofs.RadialCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! P08: actual compact-interval energy balances from the proved exact derivatives.
Sole source latest TeX230–285,925–935. Integrability is derived internally. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

private theorem integrate_closed_derivative {l r a b : ℝ} {e d : ℝ → ℝ}
    (ha : l ≤ a) (hab : a ≤ b) (hb : b ≤ r)
    (hDeriv : ∀ u ∈ Set.Icc l r, HasDerivWithinAt e (d u) (Set.Icc l r) u)
    (hd : ContinuousOn d (Set.Icc l r)) :
    (∫ u in a..b, d u) = e b - e a := by
  have hSub : Set.Icc a b ⊆ Set.Icc l r := Set.Icc_subset_Icc ha hb
  have he : ContinuousOn e (Set.Icc a b) :=
    fun u hu => (hDeriv u (hSub hu)).continuousWithinAt.mono hSub
  have hOrdinary : ∀ u ∈ Set.Ioo a b, HasDerivAt e (d u) u := by
    intro u hu
    have hInterior : u ∈ Set.Ioo l r := ⟨ha.trans_lt hu.1, hu.2.trans_le hb⟩
    exact (hDeriv u (Set.Ioo_subset_Icc_self hInterior)).hasDerivAt
      (Icc_mem_nhds hInterior.1 hInterior.2)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab he hOrdinary
    ((hd.mono hSub).intervalIntegrable_of_Icc hab)

/-- Shifted boundary energy balance integrated over any actual compact boundary
subinterval; continuity and integrability of its flux are source consequences. -/
theorem radiusCylinder_shiftedBoundaryEnergy_integral {ui : ℝ}
    {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (c : ℝ) {a b : ℝ} (ha : C.a0 ≤ a) (hab : a ≤ b) (hb : b ≤ C.a1) :
    (∫ u in a..b,
      (Internal.boundaryTrace C (alphaRatio F) u-c) *
        (Internal.boundaryTrace C F.zeta u - Internal.boundaryTrace C F.nu u *
          Internal.boundaryTrace C (scalarRatio F) u) -
        (Internal.boundaryTrace C F.zeta u - Internal.boundaryTrace C F.nu u *
          Internal.boundaryTrace C (scalarRatio F) u)^2 /
          (2*(-Internal.boundaryTrace C F.nu u))) =
      Internal.shiftedBoundaryEnergy F C c b - Internal.shiftedBoundaryEnergy F C c a := by
  have hRatios := source_ratios_C1On hSource
  have hA := (radiusCylinder_trace_contDiffOn hSource hC hRatios.2).continuousOn
  have hT := (radiusCylinder_trace_contDiffOn hSource hC hRatios.1).continuousOn
  have hZ := radiusCylinder_trace_continuousOn hSource hC hSource.1.2.2.2.2.continuousOn
  have hN := radiusCylinder_trace_continuousOn hSource hC hSource.1.2.1.continuousOn
  have hQ := hZ.sub (hN.mul hT)
  have hD := ((hA.sub (continuousOn_const (c := c))).mul hQ).sub
    ((hQ.pow 2).div ((continuousOn_const (c := (2 : ℝ))).mul hN.neg) (by
      intro u hu
      have hNu : Internal.boundaryTrace C F.nu u < 0 :=
        (hSource.2.2.1 _ (hC.2.2 u hu).1.1).2.1
      exact mul_ne_zero (by norm_num) (neg_ne_zero.mpr hNu.ne)))
  exact integrate_closed_derivative ha hab hb
    (fun u hu => radiusCylinder_shiftedBoundaryEnergy_hasDerivWithinAt hSource hC c hu) hD

/-- The intrinsic energy work/dissipation balance integrated over every actual
compact subinterval. The alpha-trace derivative is continuous by proved C1
trace regularity, so its work is integrable without a new hypothesis. -/
theorem radiusCylinder_intrinsicBoundaryEnergy_integral {ui : ℝ}
    {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    {a b : ℝ} (ha : C.a0 ≤ a) (hab : a ≤ b) (hb : b ≤ C.a1) :
    (∫ u in a..b,
      C.radius * Internal.boundaryTrace C (scalarRatio F) u *
        derivWithin (Internal.boundaryTrace C (alphaRatio F)) (Set.Icc C.a0 C.a1) u -
      C.radius^2 / (2*(-Internal.boundaryTrace C F.nu u)) *
        ((Internal.boundaryTrace C F.zeta u - Internal.boundaryTrace C F.nu u *
          Internal.boundaryTrace C (scalarRatio F) u) / C.radius)^2) =
      Internal.intrinsicBoundaryEnergy F C b - Internal.intrinsicBoundaryEnergy F C a := by
  have hRatios := source_ratios_C1On hSource
  have hAC1 := radiusCylinder_trace_contDiffOn hSource hC hRatios.2
  have hAD := hAC1.continuousOn_derivWithin (uniqueDiffOn_Icc hC.1) (by norm_num)
  have hT := (radiusCylinder_trace_contDiffOn hSource hC hRatios.1).continuousOn
  have hZ := radiusCylinder_trace_continuousOn hSource hC hSource.1.2.2.2.2.continuousOn
  have hN := radiusCylinder_trace_continuousOn hSource hC hSource.1.2.1.continuousOn
  have hQ := hZ.sub (hN.mul hT)
  have hWork := ((continuousOn_const (c := C.radius)).mul hT).mul hAD
  have hLoss := ((continuousOn_const (c := C.radius^2)).div ((continuousOn_const (c := (2 : ℝ))).mul hN.neg) (by
    intro u hu
    have hNu : Internal.boundaryTrace C F.nu u < 0 :=
      (hSource.2.2.1 _ (hC.2.2 u hu).1.1).2.1
    exact mul_ne_zero (by norm_num) (neg_ne_zero.mpr hNu.ne))).mul
      ((hQ.div_const C.radius).pow 2)
  exact integrate_closed_derivative ha hab hb
    (fun u hu => radiusCylinder_intrinsicBoundaryEnergy_hasDerivWithinAt hSource hC hu)
    (hWork.sub hLoss)

/-- The normalized shifted-energy balance integrated over every compact
interval in the exact boundary-time image. -/
theorem radiusCylinder_chartShiftedEnergy_integral {ui : ℝ}
    {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (c : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ radiusCylinderBoundaryTime F C C.a1) :
    (∫ s in a..b,
      (Internal.boundaryTrace C (alphaRatio F) (radiusCylinderOutgoingTimeInverse F C s)-c) *
        (Internal.boundaryTrace C F.zeta (radiusCylinderOutgoingTimeInverse F C s) /
          (-Internal.boundaryTrace C F.nu (radiusCylinderOutgoingTimeInverse F C s)) +
          Internal.boundaryTrace C (scalarRatio F) (radiusCylinderOutgoingTimeInverse F C s)) -
        1/2 * (Internal.boundaryTrace C F.zeta (radiusCylinderOutgoingTimeInverse F C s) /
          (-Internal.boundaryTrace C F.nu (radiusCylinderOutgoingTimeInverse F C s)) +
          Internal.boundaryTrace C (scalarRatio F) (radiusCylinderOutgoingTimeInverse F C s))^2) =
      Internal.shiftedBoundaryEnergy F C c (radiusCylinderOutgoingTimeInverse F C b) -
      Internal.shiftedBoundaryEnergy F C c (radiusCylinderOutgoingTimeInverse F C a) := by
  have hMap := (radiusCylinder_coordinate_inverse_properties hSource hC).2.1.2.1
  have hInv := (radiusCylinder_coordinate_inverse_calculus hSource hC).1.2.continuousOn
  have hRatios := source_ratios_C1On hSource
  have hA := ((radiusCylinder_trace_contDiffOn hSource hC hRatios.2).continuousOn).comp hInv hMap
  have hT := ((radiusCylinder_trace_contDiffOn hSource hC hRatios.1).continuousOn).comp hInv hMap
  have hZ := (radiusCylinder_trace_continuousOn hSource hC hSource.1.2.2.2.2.continuousOn).comp hInv hMap
  have hN := (radiusCylinder_trace_continuousOn hSource hC hSource.1.2.1.continuousOn).comp hInv hMap
  have hQ := (hZ.div hN.neg (by
    intro s hs
    have hNu : Internal.boundaryTrace C F.nu (radiusCylinderOutgoingTimeInverse F C s) < 0 :=
      (hSource.2.2.1 _ (hC.2.2 _ (hMap s hs)).1.1).2.1
    exact neg_ne_zero.mpr hNu.ne)).add hT
  have hD := ((hA.sub (continuousOn_const (c := c))).mul hQ).sub
    ((continuousOn_const (c := (1/2 : ℝ))).mul (hQ.pow 2))
  exact integrate_closed_derivative ha hab hb
    (fun s hs => radiusCylinder_chartShiftedEnergy_hasDerivWithinAt hSource hC c hs) hD

end ExtensionPrinciple.Proofs
