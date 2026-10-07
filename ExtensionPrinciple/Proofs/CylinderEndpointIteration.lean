import ExtensionPrinciple.Proofs.IntrinsicStabilizationOriginal
import ExtensionPrinciple.Proofs.SmallExteriorVariation
import ExtensionPrinciple.Proofs.EndpointEnergyBound
import ExtensionPrinciple.Proofs.EnergyRecurrenceIteration
import ExtensionPrinciple.Proofs.BoundaryTimeDuration

/-! Finite iteration of the source endpoint-energy recurrence after the
small-exterior waiting time, latest TeX 1795–1810. Every interval estimate and
initial energy bound is produced from the accepted source-facing predecessors. -/

noncomputable section
namespace ExtensionPrinciple.Proofs
open Set
open scoped ENNReal

/-- On any certified finite sequence of full boundary-time intervals after
the waiting period, the actual endpoint energy obeys the iterated recurrence.
The constants are fixed before the cylinder, exterior threshold, and times. -/
theorem source_radiusCylinder_endpoint_energy_finite_iteration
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
    ∃ H q Cwork C_H CQ : ℝ,
      0 < H ∧ 0 < q ∧ q < 1 ∧ 0 < Cwork ∧ 0 < C_H ∧ 0 < CQ ∧
      ∀ (C : Internal.RadiusCylinder),
        Internal.IsRadiusCylinder (originalTriangle ui) F C →
        ∀ ε : ℝ, 0 < ε →
          (∀ t v, (t,v) ∈ (originalTriangle ui).points →
            t ∈ Icc C.a0 C.a1 → C.radius ≤ F.r t v → mu F t v ≤ ε) →
          (∀ a b, a ∈ Icc C.a0 C.a1 → b ∈ Icc C.a0 C.a1 → a ≤ b →
            C.radius/(ℓ*ε) ≤ a-C.a0 →
            Internal.boundaryDuration F C a b ≤ H*C.radius →
            Real.sqrt (Internal.intrinsicBoundaryEnergy F C b) ≤
              Real.sqrt (Internal.intrinsicBoundaryEnergy F C a) +
                Real.sqrt (C.radius/2)*(C_H*ε)) ∧
          ∀ N : ℕ, ∀ times : ℕ → ℝ,
            (∀ n, n ≤ N → times n ∈ Icc C.a0 C.a1) →
            C.radius / (ℓ*ε) ≤ times 0-C.a0 →
            (∀ n, n < N →
              Internal.boundaryDuration F C (times n) (times (n+1)) = H*C.radius) →
            Internal.intrinsicBoundaryEnergy F C (times N) ≤
              C.radius *
                (q^N*CQ + Cwork*C_H^2*ε^2/(1-q)) := by
  have hκ : 0 < κ := hGeometry.2.2.1
  obtain ⟨H,q,Cwork,hH,hqPos,hqLt,hCworkPos,hStabilization⟩ :=
    source_radiusCylinder_intrinsic_stabilization hκ hK
  obtain ⟨C_H,hC_Hpos,hVariationBound⟩ :=
    source_smallExterior_boundary_variation_bound hData hBV410 hBV52
      hGeometry hScalar hInterpolation hH
  obtain ⟨CQ,hCQpos,hEnergyBound⟩ :=
    source_intrinsicBoundaryEnergy_uniform_bound hGeometry hScalar
  refine ⟨H,q,Cwork,C_H,CQ,hH,hqPos,hqLt,hCworkPos,hC_Hpos,hCQpos,?_⟩
  intro C hC ε hε hExterior
  let hSource : Internal.SourceSolution (originalTriangle ui) F := hData.2.1
  let A : ℝ := Cwork*C.radius*(C_H*ε)^2
  have hRadiusPos : 0 < C.radius := hC.2.1
  have hGeomCylinder := hCylinderGeometry C hC
  have hSegment : ∀ a b, a ∈ Icc C.a0 C.a1 → b ∈ Icc C.a0 C.a1 → a ≤ b →
      C.radius/(ℓ*ε) ≤ a-C.a0 →
      Internal.boundaryDuration F C a b ≤ H*C.radius →
      (Real.sqrt (Internal.intrinsicBoundaryEnergy F C b) ≤
          Real.sqrt (Internal.intrinsicBoundaryEnergy F C a) +
            Real.sqrt (C.radius/2)*(C_H*ε)) ∧
        (Internal.boundaryDuration F C a b = H*C.radius →
          Internal.intrinsicBoundaryEnergy F C b ≤
            q*Internal.intrinsicBoundaryEnergy F C a+A) := by
    intro a b ha hb hab hWaitAt hDurationLe
    have hSmallVariation := hVariationBound C ε a b hε hC hExterior ha hb hab
      hWaitAt hDurationLe
    rcases hSmallVariation.2.2 with ⟨Vsmall,hVsmall,hVsmallBound⟩
    obtain ⟨V,hV,hSqrt,hRecurrence⟩ :=
      hStabilization hSource hC hGeomCylinder ha.1 hab hb.2
    have hVariationEq : ENNReal.ofReal V = ENNReal.ofReal Vsmall :=
      hV.2.symm.trans hVsmall.2
    have hVariationReal := congrArg ENNReal.toReal hVariationEq
    have hVeq : V = Vsmall := by
      simpa only [ENNReal.toReal_ofReal hV.1, ENNReal.toReal_ofReal hVsmall.1]
        using hVariationReal
    have hVBound : V ≤ C_H*ε := by simpa only [hVeq] using hVsmallBound
    have hSmallNonneg : 0 ≤ C_H*ε := mul_nonneg hC_Hpos.le hε.le
    have hVsquare : V^2 ≤ (C_H*ε)^2 :=
      (sq_le_sq₀ hV.1 hSmallNonneg).2 hVBound
    have hScaledVariation := mul_le_mul_of_nonneg_left hVBound
      (Real.sqrt_nonneg (C.radius/2))
    have hRecurrenceBound :
        Internal.boundaryDuration F C a b = H*C.radius →
          Internal.intrinsicBoundaryEnergy F C b ≤
            q*Internal.intrinsicBoundaryEnergy F C a+A := by
      intro hDurationEq
      have hRec := hRecurrence hDurationEq
      have hCoeffNonneg : 0 ≤ Cwork*C.radius := mul_nonneg hCworkPos.le hRadiusPos.le
      have hSquareTerm := mul_le_mul_of_nonneg_left hVsquare hCoeffNonneg
      change Internal.intrinsicBoundaryEnergy F C b ≤
        q*Internal.intrinsicBoundaryEnergy F C a+A
      dsimp [A]
      calc
        Internal.intrinsicBoundaryEnergy F C b ≤
            q*Internal.intrinsicBoundaryEnergy F C a+Cwork*C.radius*V^2 := hRec
        _ ≤ q*Internal.intrinsicBoundaryEnergy F C a+
            Cwork*C.radius*(C_H*ε)^2 := by
          have h := hSquareTerm
          linarith only [h]
    refine ⟨?_,hRecurrenceBound⟩
    calc
      Real.sqrt (Internal.intrinsicBoundaryEnergy F C b) ≤
          Real.sqrt (Internal.intrinsicBoundaryEnergy F C a)+Real.sqrt (C.radius/2)*V := hSqrt
      _ ≤ Real.sqrt (Internal.intrinsicBoundaryEnergy F C a)+
          Real.sqrt (C.radius/2)*(C_H*ε) := by
        have h := hScaledVariation
        linarith only [h]
  refine ⟨(fun a b ha hb hab hWaitAt hDurationLe =>
    (hSegment a b ha hb hab hWaitAt hDurationLe).1),?_⟩
  intro N times hTimes hStartWait hDuration
  let E : ℕ → ℝ := fun n => Internal.intrinsicBoundaryEnergy F C (times n)
  have hDurationPositive : 0 < H*C.radius := mul_pos hH hRadiusPos
  have hOrdered : ∀ n, n < N → times n ≤ times (n+1) := by
    intro n hn
    by_contra hNot
    have hReverse : times (n+1) < times n := lt_of_not_ge hNot
    have hEmpty : Icc (times n) (times (n+1)) = ∅ :=
      Set.Icc_eq_empty_of_lt hReverse
    have hDurationZero :
        Internal.boundaryDuration F C (times n) (times (n+1)) = 0 := by
      simp [Internal.boundaryDuration,hEmpty]
    have hDurationEq := hDuration n hn
    rw [hDurationZero] at hDurationEq
    linarith
  have hFromStart : ∀ n, n ≤ N → times 0 ≤ times n := by
    intro n
    induction n with
    | zero =>
        intro _
        exact le_rfl
    | succ n ih =>
        intro hn
        have hnlt : n < N := Nat.lt_of_succ_le hn
        exact (ih (Nat.le_of_lt hnlt)).trans (hOrdered n hnlt)
  have hWait : ∀ n, n ≤ N → C.radius/(ℓ*ε) ≤ times n-C.a0 := by
    intro n hn
    calc
      C.radius/(ℓ*ε) ≤ times 0-C.a0 := hStartWait
      _ ≤ times n-C.a0 := sub_le_sub_right (hFromStart n hn) _
  have hANonneg : 0 ≤ A := by
    dsimp [A]
    positivity
  have hStep : ∀ n, n < N → E (n+1) ≤ q*E n+A := by
    intro n hn
    have hn1 : n+1 ≤ N := Nat.succ_le_of_lt hn
    have ha : times n ∈ Icc C.a0 C.a1 := hTimes n (Nat.le_of_lt hn)
    have hb : times (n+1) ∈ Icc C.a0 C.a1 := hTimes (n+1) hn1
    have hab : times n ≤ times (n+1) := hOrdered n hn
    have hDurationLe :
        Internal.boundaryDuration F C (times n) (times (n+1)) ≤ H*C.radius :=
      le_of_eq (hDuration n hn)
    have hSegmentResult := hSegment (times n) (times (n+1)) ha hb hab
      (hWait n (Nat.le_of_lt hn)) hDurationLe
    exact hSegmentResult.2 (hDuration n hn)
  have hIteration := affine_recurrence_geometric_bound (E := E) (q := q) (A := A)
    N hqPos.le hqLt hANonneg hStep
  have hInitial : E 0 ≤ CQ*C.radius := by
    dsimp [E]
    exact hEnergyBound C hC (times 0) (hTimes 0 (Nat.zero_le N))
  have hPowerNonneg : 0 ≤ q^N := pow_nonneg hqPos.le N
  have hScaledInitial : q^N*E 0 ≤ C.radius*(q^N*CQ) := by
    calc
      q^N*E 0 ≤ q^N*(CQ*C.radius) := mul_le_mul_of_nonneg_left hInitial hPowerNonneg
      _ = C.radius*(q^N*CQ) := by ring
  have hTailIdentity : A/(1-q) =
      C.radius*(Cwork*C_H^2*ε^2/(1-q)) := by
    dsimp [A]
    ring
  calc
    E N ≤ q^N*E 0+A/(1-q) := hIteration
    _ ≤ C.radius*(q^N*CQ)+A/(1-q) := by
      linarith only [hScaledInitial]
    _ = C.radius*(q^N*CQ+Cwork*C_H^2*ε^2/(1-q)) := by
      rw [hTailIdentity]
      ring

end ExtensionPrinciple.Proofs
