import ExtensionPrinciple.Proofs.CollarCoefficientKernel
import ExtensionPrinciple.Proofs.CollarLapseComparison
import ExtensionPrinciple.Proofs.CoordinateIntegralTransport

/-! Internal radial coefficient integral budget, latest TeX 968–972,
1025–1027. Change of variables uses the actual incoming ray and the proved
source radius law, not an assumed ray or coefficient estimate. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- The original-u coefficient integrates to at most the exact radial H
budget before the incoming ray falls below the prescribed collar radius. -/
theorem source_radiusCylinder_collar_coefficient_integral_bound
    {ui u b : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hp : (u,C.boundary C.a0) ∈ Internal.cylinderPoints (originalTriangle ui) F C)
    (hGap : 2*(Internal.boundaryTrace C F.m C.a0+
        radiusCylinderIncomingFluxTotal F C) < b)
    (hb : b ≤ F.r u (C.boundary C.a0)) :
    (∫ s in C.a0..u, (-F.nu s (C.boundary s))*
      (2*((F.r s (C.boundary C.a0))⁻¹-C.radius⁻¹)/
        (1-2*(Internal.boundaryTrace C F.m C.a0+
          radiusCylinderIncomingFluxTotal F C)/F.r s (C.boundary C.a0)))) ≤
      ∫ x in b..C.radius,
        collarCoefficientKernel (Internal.boundaryTrace C F.m C.a0+
          radiusCylinderIncomingFluxTotal F C) C.radius x := by
  let M := Internal.boundaryTrace C F.m C.a0+radiusCylinderIncomingFluxTotal F C
  let v₀ := C.boundary C.a0
  let I := Set.Icc C.a0 u
  have hu := hp.2.1
  have hFacts := source_radiusCylinder_initialRay_segment_geometry hSource hC hp
  have hStart := hC.2.2 C.a0 ⟨le_rfl,hC.1.le⟩
  have hStartCoords := (originalTriangle_offAxis_mem_iff ui (C.a0,v₀)).mp hStart.1
  have hEndCoords := (originalTriangle_mem_iff ui (u,v₀)).mp hp.1
  have hMass := source_radiusCylinder_interiorMass_collar_bound hSource hC hp
  have hM : 0 ≤ M := hMass.1.trans hMass.2
  have hGapM : 2*M < b := hGap
  have hbPos : 0 < b := by nlinarith only [hM,hGapM]
  have hbL : b ≤ C.radius := hb.trans (hFacts u ⟨hu.1,le_rfl⟩).2.2.2
  obtain ⟨hKernel,hKernelNonneg⟩ := collarCoefficientKernel_continuous_nonnegative hM hGapM hbL
  have hTotalNonneg : 0 ≤ ∫ x in b..C.radius, collarCoefficientKernel M C.radius x :=
    intervalIntegral.integral_nonneg hbL hKernelNonneg
  by_cases heq : u=C.a0
  · subst u
    simpa only [intervalIntegral.integral_same] using hTotalNonneg
  have hau : C.a0 < u := lt_of_le_of_ne hu.1 (Ne.symm heq)
  have hRpos : ∀ s ∈ I, 0 < F.r s v₀ :=
    fun s hs => hbPos.trans_le (hb.trans (hFacts s hs).2.2.1)
  have hGapS : ∀ s ∈ I, 2*M < F.r s v₀ :=
    fun s hs => hGapM.trans_le (hb.trans (hFacts s hs).2.2.1)
  have hOff : ∀ s ∈ I, (s,v₀) ∈ (originalTriangle ui).offAxis := by
    intro s hs
    have hPoint := (hFacts s hs).1
    change (s,v₀) ∈ (originalTriangle ui).points at hPoint
    have hCoords := (originalTriangle_mem_iff ui (s,v₀)).mp hPoint
    have hsv : s < v₀ := by
      by_contra hn
      have he : s=v₀ := le_antisymm hCoords.2.1 (le_of_not_gt hn)
      have hDiag : (s,s) ∈ (originalTriangle ui).points := by simpa only [← he] using hPoint
      have hZero := (hSource.2.1.2.2.2.1 s hDiag).1
      have hZero' : F.r s v₀=0 := by simpa only [← he] using hZero
      exact (ne_of_gt (hRpos s hs)) hZero'
    exact ⟨hPoint,hsv⟩
  have hRadius := source_radius_continuousOn_uSegment hSource hStartCoords.1
    hEndCoords.2.2.1 hEndCoords.2.1 hStartCoords.2.2
  have hNu := source_nu_continuousOn_uSegment hSource hStartCoords.1
    hEndCoords.2.2.1 hEndCoords.2.1 hStartCoords.2.2
  let d : ℝ → ℝ := fun s => 1-2*M/F.r s v₀
  have hdPos : ∀ s ∈ I, 0 < d s :=
    fun s hs => sub_pos.mpr ((div_lt_one (hRpos s hs)).mpr (hGapS s hs))
  have hd : ContinuousOn d I :=
    (continuousOn_const (c := (1:ℝ))).sub
      ((continuousOn_const (c := 2*M)).div hRadius (fun s hs => ne_of_gt (hRpos s hs)))
  have hInv : ContinuousOn (fun s => (F.r s v₀)⁻¹) I :=
    hRadius.inv₀ (fun s hs => ne_of_gt (hRpos s hs))
  have hSub : I ⊆ Set.Icc C.a0 C.a1 := fun s hs => ⟨hs.1,hs.2.trans hu.2⟩
  have hBoundaryNu := (radiusCylinder_trace_continuousOn hSource hC
    hSource.1.2.1.continuousOn).neg.mono hSub
  let A : ℝ → ℝ := fun s => 2*((F.r s v₀)⁻¹-C.radius⁻¹)/d s
  have hA : ContinuousOn A I :=
    (continuousOn_const.mul (hInv.sub continuousOn_const)).div hd
      (fun s hs => ne_of_gt (hdPos s hs))
  have hImage : ∀ s ∈ I, F.r s v₀ ∈ Set.Icc b C.radius :=
    fun s hs => ⟨hb.trans (hFacts s hs).2.2.1,(hFacts s hs).2.2.2⟩
  have hKernelRay : ContinuousOn (fun s => collarCoefficientKernel M C.radius (F.r s v₀)) I :=
    hKernel.comp hRadius hImage
  have hActual : ContinuousOn (fun s => (-F.nu s (C.boundary s))*A s) I :=
    hBoundaryNu.mul hA
  have hModel : ContinuousOn
      (fun s => (-F.nu s v₀)*collarCoefficientKernel M C.radius (F.r s v₀)) I :=
    hNu.neg.mul hKernelRay
  have hPointwise : ∀ s ∈ I,
      (-F.nu s (C.boundary s))*A s ≤
        (-F.nu s v₀)*collarCoefficientKernel M C.radius (F.r s v₀) := by
    intro s hs
    have hLapse := source_radiusCylinder_normalizedLapse_collar_bound hSource hC
      (hFacts s hs).2.1 (hGapS s hs)
    have hNuB : 0 < -F.nu s (C.boundary s) :=
      neg_pos.mpr (hSource.2.2.1 (s,C.boundary s) (hC.2.2 s (hSub hs)).1.1).2.1
    have hTime : -F.nu s (C.boundary s) ≤ (-F.nu s v₀)/d s :=
      (le_div_iff₀ (hdPos s hs)).mpr
        (by simpa only [mul_comm] using (le_div_iff₀ hNuB).mp hLapse.1)
    have hInvOrder : C.radius⁻¹ ≤ (F.r s v₀)⁻¹ :=
      (inv_le_inv₀ hC.2.1 (hRpos s hs)).mpr (hImage s hs).2
    have hANonneg : 0 ≤ A s := div_nonneg
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sub_nonneg.mpr hInvOrder)) (hdPos s hs).le
    calc
      _ ≤ ((-F.nu s v₀)/d s)*A s := mul_le_mul_of_nonneg_right hTime hANonneg
      _ = _ := by
        dsimp [A,collarCoefficientKernel,d]
        field_simp [ne_of_gt (hdPos s hs)]
        <;> ring
  have hBound := intervalIntegral.integral_mono_on hu.1
    (hActual.intervalIntegrable_of_Icc (μ := volume) hu.1)
    (hModel.intervalIntegrable_of_Icc (μ := volume) hu.1) hPointwise
  have hRadiusLaw : ∀ s ∈ I,
      HasDerivWithinAt (fun s => F.r s v₀) (F.nu s v₀) I s := by
    intro s hs
    exact (hSource.2.2.2.1 (s,v₀) (hFacts s hs).1).mono
      (fun t ht => (hFacts t ht).1)
  have hKernelImage : ContinuousOn (collarCoefficientKernel M C.radius)
      ((fun s => F.r s v₀) '' I) := hKernel.mono (by
    rintro x ⟨s,hs,rfl⟩
    exact hImage s hs)
  have hSubstitution := coordinate_integral_transport hau hRadius hNu hRadiusLaw hKernelImage
  rw [hStart.2] at hSubstitution
  have hModelIntegral :
      (∫ s in C.a0..u, (-F.nu s v₀)*collarCoefficientKernel M C.radius (F.r s v₀)) =
      ∫ x in F.r u v₀..C.radius, collarCoefficientKernel M C.radius x := by
    calc
      _ = -(∫ s in C.a0..u, collarCoefficientKernel M C.radius (F.r s v₀)*F.nu s v₀) := by
        rw [← intervalIntegral.integral_neg]
        apply intervalIntegral.integral_congr
        intro s hs
        ring
      _ = -(∫ x in C.radius..F.r u v₀, collarCoefficientKernel M C.radius x) :=
        congrArg Neg.neg hSubstitution
      _ = _ := (intervalIntegral.integral_symm _ _).symm
  have hPartialNonneg : 0 ≤ ∫ x in b..F.r u v₀, collarCoefficientKernel M C.radius x :=
    intervalIntegral.integral_nonneg hb (fun x hx => hKernelNonneg x
      ⟨hx.1,hx.2.trans (hImage u ⟨hu.1,le_rfl⟩).2⟩)
  have hAdd := intervalIntegral.integral_add_adjacent_intervals
    ((hKernel.mono (Set.Icc_subset_Icc le_rfl (hImage u ⟨hu.1,le_rfl⟩).2)).intervalIntegrable_of_Icc
      (μ := volume) hb)
    ((hKernel.mono (Set.Icc_subset_Icc hb le_rfl)).intervalIntegrable_of_Icc
      (μ := volume) (hImage u ⟨hu.1,le_rfl⟩).2)
  rw [hModelIntegral] at hBound
  change (∫ s in C.a0..u, (-F.nu s (C.boundary s))*A s) ≤
    ∫ x in b..C.radius, collarCoefficientKernel M C.radius x
  linarith only [hBound,hPartialNonneg,hAdd]

end ExtensionPrinciple.Proofs
