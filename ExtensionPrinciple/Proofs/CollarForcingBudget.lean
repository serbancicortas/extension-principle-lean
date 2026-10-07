import ExtensionPrinciple.Proofs.CollarFluxBounds
import ExtensionPrinciple.Proofs.CollarMassBounds
import ExtensionPrinciple.Proofs.CollarInteriorMassBounds
import ExtensionPrinciple.Proofs.CollarRayGeometry
import ExtensionPrinciple.Proofs.BasicCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A weighted forcing integral on an actual incoming ray, latest TeX
949–979 and 1025–1028. The ray geometry, positive lapse denominator, and flux
signs are all derived from the source and the actual cylinder. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

/-- The collar mass cap `M_+ = m_b(a0) + J_in`. -/
def radiusCylinderIncomingMassCap (F : NullFields)
    (C : Internal.RadiusCylinder) : ℝ :=
  Internal.boundaryTrace C F.m C.a0 + radiusCylinderIncomingFluxTotal F C

/-- The concrete incoming-ray forcing density used in the collar deficit
inequality. It is evaluated only along an actual ray segment in the cylinder. -/
def radiusCylinderIncomingRayForcing (F : NullFields)
    (C : Internal.RadiusCylinder) (v₀ s : ℝ) : ℝ :=
  radiusCylinderIncomingFluxDensity F C s +
    (2 / (1 - 2 * radiusCylinderIncomingMassCap F C / F.r s v₀) - 1) *
      radiusCylinderOutgoingFluxDensity F C s

private theorem nonnegative_partial_integral_le_total {a u b : ℝ}
    {f : ℝ → ℝ} (hu : u ∈ Set.Icc a b)
    (hf : ContinuousOn f (Set.Icc a b))
    (hNonneg : ∀ x ∈ Set.Icc a b, 0 ≤ f x) :
    0 ≤ (∫ x in a..u, f x) ∧ (∫ x in a..u, f x) ≤ (∫ x in a..b, f x) := by
  have hLeft : Set.Icc a u ⊆ Set.Icc a b :=
    Set.Icc_subset_Icc le_rfl hu.2
  have hRight : Set.Icc u b ⊆ Set.Icc a b :=
    Set.Icc_subset_Icc hu.1 le_rfl
  have hLeftIntegrable : IntervalIntegrable f volume a u :=
    (hf.mono hLeft).intervalIntegrable_of_Icc hu.1
  have hRightIntegrable : IntervalIntegrable f volume u b :=
    (hf.mono hRight).intervalIntegrable_of_Icc hu.2
  have hLeftNonneg := intervalIntegral.integral_nonneg (μ := volume) hu.1
    (fun x hx => hNonneg x (hLeft hx))
  have hRightNonneg := intervalIntegral.integral_nonneg (μ := volume) hu.2
    (fun x hx => hNonneg x (hRight hx))
  have hAdd := intervalIntegral.integral_add_adjacent_intervals
    hLeftIntegrable hRightIntegrable
  exact ⟨hLeftNonneg, by linarith only [hAdd,hRightNonneg]⟩

/-- On an actual incoming-ray segment whose endpoint radius is at least `b`,
the source forcing is continuous and nonnegative, and its integral is
bounded by the full incoming flux plus the outer weight times the full
outgoing flux. No monotonicity or integral estimate is assumed. -/
theorem source_radiusCylinder_incomingRay_forcing_budget
    {ui u b : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hp : (u,C.boundary C.a0) ∈
      Internal.cylinderPoints (originalTriangle ui) F C)
    (hGap : 2 * radiusCylinderIncomingMassCap F C < b)
    (hb : b ≤ F.r u (C.boundary C.a0)) :
    ContinuousOn (radiusCylinderIncomingRayForcing F C (C.boundary C.a0))
        (Set.Icc C.a0 u) ∧
      (∀ s ∈ Set.Icc C.a0 u,
        0 ≤ radiusCylinderIncomingRayForcing F C (C.boundary C.a0) s) ∧
      (∫ s in C.a0..u,
        radiusCylinderIncomingRayForcing F C (C.boundary C.a0) s) ≤
        radiusCylinderIncomingFluxTotal F C +
          (2 / (1 - 2 * radiusCylinderIncomingMassCap F C / b) - 1) *
            radiusCylinderOutgoingFluxTotal F C := by
  let v₀ : ℝ := C.boundary C.a0
  let M : ℝ := radiusCylinderIncomingMassCap F C
  let I : Set ℝ := Set.Icc C.a0 u
  let d : ℝ → ℝ := fun s => 1 - 2 * M / F.r s v₀
  let d₀ : ℝ := 1 - 2 * M / b
  let w : ℝ → ℝ := fun s => 2 / d s - 1
  let w₀ : ℝ := 2 / d₀ - 1
  have hu : u ∈ Set.Icc C.a0 C.a1 := hp.2.1
  have hRay := source_radiusCylinder_initialRay_segment_geometry hSource hC hp
  have hRaySubset : I ⊆ Set.Icc C.a0 C.a1 :=
    fun s hs => ⟨hs.1,hs.2.trans hu.2⟩
  have hMass := source_radiusCylinder_interiorMass_collar_bound hSource hC hp
  have hMNonneg : 0 ≤ M := by
    change 0 ≤ Internal.boundaryTrace C F.m C.a0 +
      radiusCylinderIncomingFluxTotal F C
    exact hMass.1.trans hMass.2
  have hGapM : 2 * M < b := by simpa [M] using hGap
  have hFlux := radiusCylinder_boundaryFlux_densities_continuous_nonnegative
    hSource hC
  have hIncomingContinuous := hFlux.1.mono hRaySubset
  have hOutgoingContinuous := hFlux.2.1.mono hRaySubset
  have hIncomingNonneg : ∀ s ∈ I, 0 ≤ radiusCylinderIncomingFluxDensity F C s :=
    fun s hs => (hFlux.2.2 s (hRaySubset hs)).1
  have hOutgoingNonneg : ∀ s ∈ I, 0 ≤ radiusCylinderOutgoingFluxDensity F C s :=
    fun s hs => (hFlux.2.2 s (hRaySubset hs)).2
  have hStart := hC.2.2 C.a0 ⟨le_rfl,hC.1.le⟩
  have hStartCoords :=
    (originalTriangle_offAxis_mem_iff ui (C.a0,v₀)).mp (by simpa [v₀] using hStart.1)
  have hEndCoords :=
    (originalTriangle_mem_iff ui (u,v₀)).mp (by simpa [v₀] using hp.1)
  have hRadiusContinuous : ContinuousOn (fun s => F.r s v₀) I :=
    source_radius_continuousOn_uSegment hSource hStartCoords.1
      hEndCoords.2.2.1 hEndCoords.2.1 hStartCoords.2.2
  have hEndpointRadiusLower : ∀ s ∈ I, b ≤ F.r s v₀ := by
    intro s hs
    exact hb.trans (hRay s hs).2.2.1
  have hbPos : 0 < b := by nlinarith only [hMNonneg,hGapM]
  have hRadiusPos : ∀ s ∈ I, 0 < F.r s v₀ :=
    fun s hs => hbPos.trans_le (hEndpointRadiusLower s hs)
  have hTwoMNonneg : 0 ≤ 2 * M := by nlinarith only [hMNonneg]
  have hDPos : ∀ s ∈ I, 0 < d s := by
    intro s hs
    dsimp [d]
    exact sub_pos.mpr ((div_lt_one (hRadiusPos s hs)).mpr
      (hGapM.trans_le (hEndpointRadiusLower s hs)))
  have hDZeroPos : 0 < d₀ := by
    dsimp [d₀]
    exact sub_pos.mpr ((div_lt_one hbPos).mpr hGapM)
  have hDContinuous : ContinuousOn d I := by
    dsimp [d]
    exact (continuousOn_const (c := (1 : ℝ))).sub
      ((continuousOn_const (c := 2 * M)).div hRadiusContinuous
        (fun s hs => ne_of_gt (hRadiusPos s hs)))
  have hWeightContinuous : ContinuousOn w I := by
    dsimp [w]
    exact ((continuousOn_const (c := (2 : ℝ))).div hDContinuous
      (fun s hs => ne_of_gt (hDPos s hs))).sub continuousOn_const
  have hDOrder : ∀ s ∈ I, d₀ ≤ d s := by
    intro s hs
    have hFrac := (div_le_div_iff₀ (hRadiusPos s hs) hbPos).2
      (mul_le_mul_of_nonneg_left (hEndpointRadiusLower s hs) hTwoMNonneg)
    dsimp [d₀,d]
    linarith only [hFrac]
  have hDZeroLeOne : d₀ ≤ 1 := by
    have hRatio : 0 ≤ 2 * M / b := div_nonneg hTwoMNonneg hbPos.le
    dsimp [d₀]
    linarith only [hRatio]
  have hDBWeightNonneg : 0 ≤ w₀ := by
    have hOne : 1 ≤ 2 / d₀ := (le_div_iff₀ hDZeroPos).2
      (by nlinarith only [hDZeroLeOne])
    dsimp [w₀]
    linarith only [hOne]
  have hWeightNonneg : ∀ s ∈ I, 0 ≤ w s := by
    intro s hs
    have hRatio : 0 ≤ 2 * M / F.r s v₀ :=
      div_nonneg hTwoMNonneg (hRadiusPos s hs).le
    have hDLeOne : d s ≤ 1 := by
      dsimp [d]
      linarith only [hRatio]
    have hOne : 1 ≤ 2 / d s := (le_div_iff₀ (hDPos s hs)).2
      (by nlinarith only [hDLeOne])
    dsimp [w]
    linarith only [hOne]
  have hWeightBound : ∀ s ∈ I, w s ≤ w₀ := by
    intro s hs
    have hReciprocal := (div_le_div_iff₀ (hDPos s hs) hDZeroPos).2
      (mul_le_mul_of_nonneg_left (hDOrder s hs)
        (by norm_num : (0 : ℝ) ≤ 2))
    dsimp [w,w₀]
    linarith only [hReciprocal]
  have hForcingContinuous :
      ContinuousOn (radiusCylinderIncomingRayForcing F C v₀) I := by
    have hRaw : ContinuousOn
        (radiusCylinderIncomingFluxDensity F C +
          w * radiusCylinderOutgoingFluxDensity F C) I :=
      hIncomingContinuous.add (hWeightContinuous.mul hOutgoingContinuous)
    apply hRaw.congr
    intro s hs
    simp [radiusCylinderIncomingRayForcing, w, d, M, v₀]
  have hForcingNonneg : ∀ s ∈ I,
      0 ≤ radiusCylinderIncomingRayForcing F C v₀ s := by
    intro s hs
    have hIn := hIncomingNonneg s hs
    have hOut := hOutgoingNonneg s hs
    have hW := hWeightNonneg s hs
    change 0 ≤ radiusCylinderIncomingFluxDensity F C s +
      (2 / (1 - 2 * M / F.r s v₀) - 1) *
        radiusCylinderOutgoingFluxDensity F C s
    simpa only [d,w] using add_nonneg hIn (mul_nonneg hW hOut)
  let g : ℝ → ℝ := fun s => radiusCylinderIncomingFluxDensity F C s +
    w₀ * radiusCylinderOutgoingFluxDensity F C s
  have hGContinuous : ContinuousOn g I :=
    hIncomingContinuous.add (continuousOn_const.mul hOutgoingContinuous)
  have hPointwise : ∀ s ∈ I,
      radiusCylinderIncomingRayForcing F C v₀ s ≤ g s := by
    intro s hs
    have hOut := hOutgoingNonneg s hs
    have hWeights := hWeightBound s hs
    change radiusCylinderIncomingFluxDensity F C s +
        (2 / (1 - 2 * M / F.r s v₀) - 1) *
          radiusCylinderOutgoingFluxDensity F C s ≤
      radiusCylinderIncomingFluxDensity F C s +
        w₀ * radiusCylinderOutgoingFluxDensity F C s
    exact add_le_add le_rfl
      (mul_le_mul_of_nonneg_right hWeights hOut)
  have hForcingIntegrable :
      IntervalIntegrable (radiusCylinderIncomingRayForcing F C v₀)
        volume C.a0 u :=
    hForcingContinuous.intervalIntegrable_of_Icc hu.1
  have hGIntegrable : IntervalIntegrable g volume C.a0 u :=
    hGContinuous.intervalIntegrable_of_Icc hu.1
  have hIntegralCompare := intervalIntegral.integral_mono_on hu.1
    hForcingIntegrable hGIntegrable hPointwise
  have hIncomingPartial := nonnegative_partial_integral_le_total hu
    hFlux.1 (fun s hs => (hFlux.2.2 s hs).1)
  have hOutgoingPartial := nonnegative_partial_integral_le_total hu
    hFlux.2.1 (fun s hs => (hFlux.2.2 s hs).2)
  have hIncomingPartialBound :
      (∫ s in C.a0..u, radiusCylinderIncomingFluxDensity F C s) ≤
        radiusCylinderIncomingFluxTotal F C := by
    simpa [radiusCylinderIncomingFluxTotal] using hIncomingPartial.2
  have hOutgoingPartialBound :
      (∫ s in C.a0..u, radiusCylinderOutgoingFluxDensity F C s) ≤
        radiusCylinderOutgoingFluxTotal F C := by
    simpa [radiusCylinderOutgoingFluxTotal] using hOutgoingPartial.2
  have hIncomingIntegrable :
      IntervalIntegrable (radiusCylinderIncomingFluxDensity F C) volume C.a0 u :=
    hIncomingContinuous.intervalIntegrable_of_Icc hu.1
  have hOutgoingIntegrable :
      IntervalIntegrable (radiusCylinderOutgoingFluxDensity F C) volume C.a0 u :=
    hOutgoingContinuous.intervalIntegrable_of_Icc hu.1
  have hWeightedOutgoingIntegrable :
      IntervalIntegrable (fun s => w₀ * radiusCylinderOutgoingFluxDensity F C s)
        volume C.a0 u :=
    (continuousOn_const.mul hOutgoingContinuous).intervalIntegrable_of_Icc hu.1
  have hIntegralG :
      (∫ s in C.a0..u, g s) =
        (∫ s in C.a0..u, radiusCylinderIncomingFluxDensity F C s) +
          w₀ * (∫ s in C.a0..u, radiusCylinderOutgoingFluxDensity F C s) := by
    dsimp [g]
    rw [intervalIntegral.integral_add hIncomingIntegrable hWeightedOutgoingIntegrable,
      intervalIntegral.integral_const_mul]
  have hOutgoingWeightedBound :=
    mul_le_mul_of_nonneg_left hOutgoingPartialBound hDBWeightNonneg
  refine ⟨hForcingContinuous,hForcingNonneg,?_⟩
  calc
    (∫ s in C.a0..u,
        radiusCylinderIncomingRayForcing F C v₀ s) ≤
        ∫ s in C.a0..u, g s := hIntegralCompare
    _ = (∫ s in C.a0..u, radiusCylinderIncomingFluxDensity F C s) +
          w₀ * (∫ s in C.a0..u, radiusCylinderOutgoingFluxDensity F C s) := hIntegralG
    _ ≤ radiusCylinderIncomingFluxTotal F C +
          w₀ * radiusCylinderOutgoingFluxTotal F C :=
      add_le_add hIncomingPartialBound hOutgoingWeightedBound
    _ = radiusCylinderIncomingFluxTotal F C +
          (2 / (1 - 2 * M / b) - 1) * radiusCylinderOutgoingFluxTotal F C := by
      dsimp [w₀,d₀]

end ExtensionPrinciple.Proofs
