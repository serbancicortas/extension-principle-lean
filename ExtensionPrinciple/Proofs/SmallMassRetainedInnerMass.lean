import ExtensionPrinciple.Proofs.SmallMassRetentionArithmetic
import ExtensionPrinciple.Proofs.SmallMassLateBoundaryMass
import ExtensionPrinciple.Proofs.SmallMassOuterMassIncrement
import ExtensionPrinciple.Proofs.CylinderBoundaryObservationTransport
import Mathlib.Tactic
open MeasureTheory

/-! The source-facing retained inner mass conclusion, latest TeX 1444–1454.
The outer scale remains free above a coefficient threshold for later choices.
The strict annulus inclusion is obtained from a halved small-mass ratio before
either source mass estimate is invoked. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

/-- For every sufficiently large coefficient `ell`, choose the smallness
parameters before the source data, then every sufficiently small source
observation leaves at least `κ*m₀/4` of mass at the actual inner chart radius
`b = ell*M`. -/
theorem source_smallMass_retained_inner_chart_mass
    {κ K : ℝ} (hκ : 0 < κ) (hK : 1 ≤ K) :
    ∃ ell₀ : ℝ, 64 ≤ ell₀ ∧
      ∀ ell : ℝ, ell₀ ≤ ell →
        ∃ ε₀ δ : ℝ, 0 < ε₀ ∧ 0 < δ ∧ δ ≤ 1/(16*K) ∧
          ∀ {ui : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
            (hSource : Internal.SourceSolution (originalTriangle ui) F)
            (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
            (hGeometry : Internal.CylinderGeometry (originalTriangle ui) F C κ K)
            (c : ℝ)
            (hMass : 0 < Internal.boundaryTrace C F.m C.a0)
            (hBudget : K*C.radius ≤ Internal.boundaryDuration F C C.a0 C.a1),
            Internal.boundaryTrace C F.m C.a0/C.radius ≤ ε₀ →
            Internal.boundaryObservation F C c C.a0 C.a1 ≤
              δ*Internal.boundaryTrace C F.m C.a0 →
            let m₀ := Internal.boundaryTrace C F.m C.a0
            let A := 2+κ⁻¹
            let M := A*m₀
            let b := ell*M
            b < C.radius ∧
              ∀ s ∈ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1),
                (K+2)*C.radius ≤ s →
                κ*m₀/4 ≤ radiusCylinderChartMass F C s
                  (closedIntervalCoordinateInverse
                    (radiusCylinderChartAxisTime F C s) s
                    (radiusCylinderChartRadius F C s) b) := by
  let A : ℝ := 2+κ⁻¹
  let Q : ℝ := smallMassAnnulusChargeConstant κ K
  let Cθ : ℝ := smallMassThetaDecompositionConstant K
  have hA : 0 < A := by dsimp [A]; positivity
  have hQ : 0 < Q := by
    dsimp [Q]
    exact smallMassAnnulusChargeConstant_pos hκ hK
  have hCθ : 0 < Cθ := by
    dsimp [Cθ]
    exact smallMassThetaDecompositionConstant_pos hK
  obtain ⟨ell₀, εbase, δbase, hell₀, hεbase, hδbase,
      hEllEpsilonBase, hChargeEpsilonBase, hChargeSmallBase,
      hDeltaBaseK, hDeltaBase⟩ :=
    smallMass_retention_parameters hκ hK hQ hCθ hA
  refine ⟨ell₀,hell₀,?_⟩
  intro ell hEll₀
  have hell : 64 ≤ ell := hell₀.trans hEll₀
  have hellPos : 0 < ell := lt_of_lt_of_le (by norm_num) hell
  have hell₀Pos : 0 < ell₀ := by linarith
  let ε₀ : ℝ := min (εbase/2) (1/(2*ell*A))
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀]
    exact lt_min (by positivity) (by positivity)
  have hεbaseLe : ε₀ ≤ εbase := by
    have hHalf : εbase/2 ≤ εbase := by linarith
    exact (min_le_left _ _).trans hHalf
  have hEllEpsilon : ell*A*ε₀ ≤ 1/2 := by
    calc
      ell*A*ε₀ ≤ ell*A*(1/(2*ell*A)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _)
          (mul_nonneg hellPos.le hA.le)
      _ = 1/2 := by
        field_simp [ne_of_gt hellPos,ne_of_gt hA]
        <;> ring
  have hEllEpsilonOne : ell*A*ε₀ ≤ 1 := by
    exact hEllEpsilon.trans (by norm_num)
  have hChargeEpsilon : Q^2*A^2*ε₀ ≤ 1/4 := by
    calc
      Q^2*A^2*ε₀ ≤ Q^2*A^2*εbase :=
        mul_le_mul_of_nonneg_left hεbaseLe (by positivity)
      _ ≤ 1/4 := hChargeEpsilonBase
  have hChargeSmall : 648*Q^2*A/ell ≤ κ/4 := by
    have hNumerator : 0 ≤ 648*Q^2*A := by positivity
    exact (div_le_div_of_nonneg_left hNumerator hell₀Pos hEll₀).trans
      hChargeSmallBase
  let D : ℝ := κ*(1+K)+4+8*K^2+Cθ^2/ell^2
  have hD : 0 < D := by dsimp [D]; positivity
  let δ : ℝ := min δbase ((κ/4)/D)
  have hδ : 0 < δ := by
    dsimp [δ]
    exact lt_min hδbase (div_pos (by positivity) hD)
  have hδK : δ ≤ 1/(16*K) := (min_le_left _ _).trans hDeltaBaseK
  have hDeltaSmall : δ*D ≤ κ/4 := by
    have hMin : δ ≤ (κ/4)/D := min_le_right _ _
    exact (le_div_iff₀ hD).1 hMin
  refine ⟨ε₀,δ,hε₀,hδ,hδK,?_⟩
  intro ui F C hSource hC hGeometry c hMass hBudget
  let m₀ : ℝ := Internal.boundaryTrace C F.m C.a0
  let M : ℝ := A*m₀
  let b : ℝ := ell*M
  let E : ℝ := Internal.boundaryObservation F C c C.a0 C.a1
  change m₀/C.radius ≤ ε₀ → E ≤ δ*m₀ →
    b < C.radius ∧
      ∀ s ∈ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1),
        (K+2)*C.radius ≤ s → κ*m₀/4 ≤
          radiusCylinderChartMass F C s
            (closedIntervalCoordinateInverse (radiusCylinderChartAxisTime F C s)
              s (radiusCylinderChartRadius F C s) b)
  intro hSmallRatio hObservation

  have hRadius : 0 < C.radius := hC.2.1
  have hm₀ : 0 < m₀ := by simpa only [m₀] using hMass
  have hM : 0 < M := mul_pos hA hm₀
  have hEpsilonRatio : ell*A*(m₀/C.radius) ≤ 1/2 := by
    calc
      ell*A*(m₀/C.radius) ≤ ell*A*ε₀ :=
        mul_le_mul_of_nonneg_left hSmallRatio (mul_nonneg hellPos.le hA.le)
      _ ≤ 1/2 := hEllEpsilon
  have hRatioIdentity : ell*A*(m₀/C.radius) = (ell*A*m₀)/C.radius := by
    field_simp [ne_of_gt hRadius]
    <;> ring
  rw [hRatioIdentity] at hEpsilonRatio
  have hScaleHalf : ell*A*m₀ ≤ C.radius/2 := by
    have hMul := (div_le_iff₀ hRadius).1 hEpsilonRatio
    nlinarith only [hMul]
  have hBScale : b ≤ C.radius/2 := by
    simpa only [b,M,mul_assoc] using hScaleHalf
  have hBStrict : b < C.radius := by
    have hHalf : C.radius/2 < C.radius := by linarith
    exact hBScale.trans_lt hHalf
  have hEllM : 64*M ≤ ell*M := mul_le_mul_of_nonneg_right hell hM.le
  have hSize : 64*M ≤ C.radius := by
    have hBound : 64*M ≤ C.radius/2 := by
      exact hEllM.trans hBScale
    linarith
  have hbLower : 32*M ≤ b := by
    dsimp [b]
    exact mul_le_mul_of_nonneg_right (by linarith : 32 ≤ ell) hM.le
  have hbUpper : b ≤ C.radius := hBStrict.le

  have hTimePositive := (radiusCylinder_chart_boundary_normalization hSource hC).2.1
  have hObservationChart := radiusCylinder_boundaryObservation_chart hSource hC c
  have hENonneg : 0 ≤ E := by
    change 0 ≤ Internal.boundaryObservation F C c C.a0 C.a1
    rw [← hObservationChart]
    apply intervalIntegral.integral_nonneg hTimePositive.le
    intro t ht
    simp only [radiusCylinderChartObservationDensity]
    positivity

  have hSizeExpanded : 64*((2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0) ≤ C.radius := by
    simpa only [m₀,M,A] using hSize
  have hδExpanded : δ ≤ 1/(16*K) := hδK
  refine ⟨hBStrict,?_⟩
  intro s hs hLate
  have hLateLower := source_radiusCylinder_small_observation_late_boundary_mass_lower_bound
    hSource hC hGeometry hκ hK c hMass hBudget hδExpanded hObservation hs hLate hSizeExpanded
  have hOuterBound := source_radiusCylinder_small_observation_outer_mass_increment
    hSource hC hGeometry hκ hK c hMass hBudget hδExpanded hObservation hs hLate
      hSizeExpanded hbLower hbUpper
  have hLateLower' :
      κ*(m₀-(1+K)*E-Q^2*M^2/C.radius) ≤ radiusCylinderChartMass F C s s := by
    simpa only [m₀,M,E,Q,A] using hLateLower
  have hOuterBound' :
      radiusCylinderChartMass F C s s - radiusCylinderChartMass F C s
        (closedIntervalCoordinateInverse (radiusCylinderChartAxisTime F C s) s
          (radiusCylinderChartRadius F C s) b) ≤
      648*Q^2*(A*m₀)^2/(ell*(A*m₀))+(4+8*K^2)*E+
        Cθ^2*(A*m₀)^2*E/(ell*(A*m₀))^2 := by
    simpa only [m₀,M,b,E,Q,Cθ,A] using hOuterBound
  have hRetained := smallMass_retention_from_outer_bounds
    hκ hK hQ hCθ hA hm₀ hRadius hell hε₀ hδ.le
    hEllEpsilonOne hChargeEpsilon hChargeSmall hDeltaSmall hSmallRatio
    hENonneg hObservation hLateLower' hOuterBound'
  exact hRetained.2

end ExtensionPrinciple.Proofs
