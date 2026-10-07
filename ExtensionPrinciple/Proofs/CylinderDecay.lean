import ExtensionPrinciple.Proofs.CylinderEndpointIteration
import ExtensionPrinciple.Proofs.BoundaryClockRemainder
import ExtensionPrinciple.Proofs.DurationBudgetClockLevels
import ExtensionPrinciple.Proofs.EnergyDecayThreshold
import ExtensionPrinciple.Proofs.BoundaryEnergyPositivity

/-! Uniform decay of the actual endpoint energy after the prescribed waiting
period, with one final partial boundary-clock interval. Latest TeX 1795–1819.
All clock, recurrence, variation, and energy bounds are consumed from their
source-facing producers. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open Set

/-- After a fixed waiting time, the actual intrinsic boundary energy is small
at every point of the remaining cylinder. -/
theorem source_radiusCylinder_endpoint_energy_decay
    {ui ℓ Λ κ K : ℝ} {F : NullFields}
    (hData : Internal.OriginalData ui F)
    (hBV410 : AlphaRatioULaw (originalTriangle ui) F)
    (hBV52 : WeightedAlphaDerivativeULaw (originalTriangle ui) F)
    (hGeometry : Internal.PointwiseGeometry ui F ℓ Λ κ)
    (hScalar : Internal.ScalarConclusion ui F)
    (hInterpolation : Internal.RadialInterpolationConclusion ui F)
    (hK : 1 ≤ K)
    (hCylinderGeometry : ∀ C : Internal.RadiusCylinder,
      Internal.IsRadiusCylinder (originalTriangle ui) F C →
      Internal.CylinderGeometry (originalTriangle ui) F C κ K) :
    ∃ H η : ℝ, 0 < H ∧ 0 < η ∧
      ∀ ε : ℝ, 0 < ε → ε < η →
        ∃ N : ℕ, ∀ (C : Internal.RadiusCylinder),
          Internal.IsRadiusCylinder (originalTriangle ui) F C →
          (∀ t v, (t,v) ∈ (originalTriangle ui).points →
            t ∈ Icc C.a0 C.a1 → C.radius ≤ F.r t v → mu F t v ≤ ε) →
          ∀ times : ℕ → ℝ,
            Internal.FitsDurationBudget F C ℓ (1/(ℓ*ε)) H N times →
            ∀ x ∈ Icc (times N) C.a1,
              Internal.intrinsicBoundaryEnergy F C x ≤ ε*C.radius/8 := by
  obtain ⟨H,q,Cwork,C_H,CQ,hH,hqPos,hqLt,hCworkPos,hCHPos,hCQPos,
      hEndpointBound⟩ :=
    source_radiusCylinder_endpoint_energy_finite_iteration
      hData hBV410 hBV52 hGeometry hScalar hInterpolation hK hCylinderGeometry
  obtain ⟨η,hη,hSmallness⟩ :=
    exists_endpoint_energy_smallness_threshold hqPos hqLt hCworkPos hCHPos
  refine ⟨H,η,hH,hη,?_⟩
  intro ε hε hεη
  obtain ⟨N,hCutoff⟩ :=
    exists_nat_geometric_cutoff (B := CQ) (ε := ε/64)
      hqPos.le hqLt (by positivity)
  have hThreshold := hSmallness ε hε hεη
  refine ⟨N,?_⟩
  intro C hC hExterior times hFits x hx
  let hSource : Internal.SourceSolution (originalTriangle ui) F := hData.2.1
  let σ : ℝ := H*C.radius
  have hℓ : 0 < ℓ := hGeometry.1
  have hRadiusPos : 0 < C.radius := hC.2.1
  have hDen : 0 < ℓ*ε := mul_pos hℓ hε
  have hStart : times 0 = C.a0+(1/(ℓ*ε))*C.radius := hFits.2.1
  have hWaitIdent : (1/(ℓ*ε))*C.radius = C.radius/(ℓ*ε) := by
    field_simp [ne_of_gt hDen]
    <;> ring
  have hWaitRhs : C.a0+(1/(ℓ*ε))*C.radius-C.a0 = C.radius/(ℓ*ε) := by
    rw [hWaitIdent]
    ring
  have hWait : C.radius/(ℓ*ε) ≤ times 0-C.a0 := by
    rw [hStart,hWaitRhs]
  have hTimesRange : ∀ k : ℕ, k ≤ N → times k ∈ Icc C.a0 C.a1 :=
    hFits.2.2.1
  have hTimesLevels := fitsDurationBudget_clock_levels hSource hC hFits
  have hTimesNLe : times 0 ≤ times N := (hTimesLevels N le_rfl).1
  have hTimesN : times N ∈ Icc C.a0 C.a1 := hTimesRange N le_rfl
  have hxC : x ∈ Icc C.a0 C.a1 := ⟨hTimesN.1.trans hx.1,hx.2⟩
  have hClock := radiusCylinder_boundaryTime_calculus hSource hC
  have hClockGap : (N:ℝ)*σ ≤
      radiusCylinderBoundaryTime F C x-radiusCylinderBoundaryTime F C (times 0) := by
    have hLevelN := (hTimesLevels N le_rfl).2
    have hMonotone := hClock.2.2.monotoneOn hTimesN hxC hx.1
    dsimp [σ] at hLevelN ⊢
    linarith only [hLevelN,hMonotone]
  have hPart := radiusCylinder_boundary_clock_remainder_partition
    hSource hC (hTimesRange 0 (Nat.zero_le N)) hxC (hTimesNLe.trans hx.1)
    (mul_pos hH hRadiusPos)
  rcases hPart with
    ⟨n,partTimes,hPartZero,hPartLevels,hPartSteps,hPartEndLe,
      hRemainderNonneg,hRemainderLt,hFloorLower,hFloorUpper⟩
  have hNLe : N ≤ n := by
    by_contra hNot
    have hnlt : n < N := Nat.lt_of_not_ge hNot
    have hSucc : n+1 ≤ N := Nat.succ_le_of_lt hnlt
    have hSuccCast : (n:ℝ)+1 ≤ (N:ℝ) := by exact_mod_cast hSucc
    have hIndex : ((n:ℝ)+1)*σ ≤ (N:ℝ)*σ :=
      mul_le_mul_of_nonneg_right hSuccCast (le_of_lt (mul_pos hH hRadiusPos))
    linarith only [hFloorUpper,hClockGap,hIndex]
  have hPartRange : ∀ k : ℕ, k ≤ n → partTimes k ∈ Icc C.a0 C.a1 := by
    intro k hk
    have h := (hPartLevels k hk).1
    have hPartStart := hTimesRange 0 (Nat.zero_le N)
    exact ⟨hPartStart.1.trans h.1,h.2.trans hxC.2⟩
  have hPartWait : C.radius/(ℓ*ε) ≤ partTimes 0-C.a0 := by
    rw [hPartZero]
    exact hWait
  have hPartDuration : ∀ k : ℕ, k < n →
      Internal.boundaryDuration F C (partTimes k) (partTimes (k+1)) = H*C.radius := by
    intro k hk
    simpa only [σ] using (hPartSteps k hk).2
  have hPartEnergy := (hEndpointBound C hC ε hε hExterior).2 n partTimes
    hPartRange hPartWait hPartDuration
  have hCutN : q^n*CQ < ε/64 := hCutoff n hNLe
  have hEndpointSmall :
      Internal.intrinsicBoundaryEnergy F C (partTimes n) ≤ ε*C.radius/32 := by
    calc
      Internal.intrinsicBoundaryEnergy F C (partTimes n) ≤
          C.radius*(q^n*CQ+Cwork*C_H^2*ε^2/(1-q)) := hPartEnergy
      _ ≤ C.radius*(ε/64+ε/64) := by
        apply mul_le_mul_of_nonneg_left _ hRadiusPos.le
        exact add_le_add hCutN.le hThreshold.1
      _ = ε*C.radius/32 := by ring
  have hPartNStart : times 0 ≤ partTimes n := by
    exact (hPartLevels n le_rfl).1.1
  have hPartNWait : C.radius/(ℓ*ε) ≤ partTimes n-C.a0 :=
    le_trans hWait (sub_le_sub_right hPartNStart _)
  have hRemainderDuration :
      Internal.boundaryDuration F C (partTimes n) x ≤ H*C.radius := by
    simpa only [σ] using hRemainderLt.le
  have hSqrtRemainder := (hEndpointBound C hC ε hε hExterior).1
    (partTimes n) x (hPartRange n le_rfl) hxC
    ((hPartLevels n le_rfl).1.2) hPartNWait hRemainderDuration
  have hEnergyNonneg : ∀ u ∈ Icc C.a0 C.a1,
      0 ≤ Internal.intrinsicBoundaryEnergy F C u := by
    intro u hu
    have hLower := radiusCylinder_boundaryEnergy_lower_bounds hSource hC 0 hu
    exact (mul_nonneg (by positivity : 0 ≤ C.radius/2) (sq_nonneg _)).trans
      hLower.2.2
  exact endpoint_energy_from_small_sqrt_bound hRadiusPos hε hCHPos
    (hEnergyNonneg (partTimes n) (hPartRange n le_rfl))
    (hEnergyNonneg x hxC) hEndpointSmall hSqrtRemainder hThreshold.2

end ExtensionPrinciple.Proofs
