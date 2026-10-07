import ExtensionPrinciple.Proofs.SmallMassVolterraAnnulusCoverage
import ExtensionPrinciple.Proofs.ClosedCoordinateInverse
import ExtensionPrinciple.Proofs.SmallMassVolterraRegularity
import ExtensionPrinciple.Proofs.CylinderChartBijection

/-! Exact radial coordinates on a late small-observation annulus, latest
TeX1375–1398. The temporary size condition `32*M ≤ C.radius` belongs to this
source branch and is intended to be discharged by the later small-mass
argument; it is not a root or frozen theorem premise. -/

noncomputable section
namespace ExtensionPrinciple.Proofs

/-- On a late actual chart row, the entered-region fibre is exactly the
closed radial annulus. The canonical inverse is continuous there and its
actual source-chart inverse stays off the regular axis. -/
theorem source_radiusCylinder_small_observation_annulus_coordinates
    {ui κ K δ s : ℝ} {F : NullFields} {C : Internal.RadiusCylinder}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hC : Internal.IsRadiusCylinder (originalTriangle ui) F C)
    (hGeometry : Internal.CylinderGeometry (originalTriangle ui) F C κ K)
    (hκ : 0 < κ) (hK : 1 ≤ K) (c : ℝ)
    (hMass : 0 < Internal.boundaryTrace C F.m C.a0)
    (hBudget : K*C.radius ≤ Internal.boundaryDuration F C C.a0 C.a1)
    (hδ : δ ≤ 1/(16*K))
    (hObservation : Internal.boundaryObservation F C c C.a0 C.a1 ≤
      δ*Internal.boundaryTrace C F.m C.a0)
    (hs : s ∈ Set.Icc 0 (radiusCylinderBoundaryTime F C C.a1))
    (hLate : (K+2)*C.radius ≤ s)
    (hSize : 32*((2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0) ≤ C.radius) :
    let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
    let b0 := 32*M
    let γ := radiusCylinderChartAxisTime F C s
    let row := radiusCylinderChartRadius F C s
    let inv := closedIntervalCoordinateInverse γ s row
    let S := smallMassVolterraRegion ui F C K b0
    let Tfiber := {t : ℝ | (s,t) ∈ S}
    (Set.image row Tfiber = Set.Icc b0 C.radius) ∧
    (∀ R ∈ Set.Icc b0 C.radius,
      inv R ∈ Set.Icc γ s ∧ row (inv R) = R ∧ (s,inv R) ∈ S) ∧
    ContinuousOn inv (Set.Icc b0 C.radius) ∧
    ContinuousOn (fun R => radiusCylinderChartInverse F C (s,inv R))
      (Set.Icc b0 C.radius) ∧
    (∀ R ∈ Set.Icc b0 C.radius,
      radiusCylinderChartInverse F C (s,inv R) ∈ (originalTriangle ui).offAxis) := by
  let M := (2+κ⁻¹)*Internal.boundaryTrace C F.m C.a0
  let b0 := 32*M
  let γ := radiusCylinderChartAxisTime F C s
  let row := radiusCylinderChartRadius F C s
  let inv := closedIntervalCoordinateInverse γ s row
  let S := smallMassVolterraRegion ui F C K b0
  let Tfiber : Set ℝ := {t | (s,t) ∈ S}
  change (Set.image row Tfiber = Set.Icc b0 C.radius) ∧
    (∀ R ∈ Set.Icc b0 C.radius,
      inv R ∈ Set.Icc γ s ∧ row (inv R) = R ∧ (s,inv R) ∈ S) ∧
    ContinuousOn inv (Set.Icc b0 C.radius) ∧
    ContinuousOn (fun R => radiusCylinderChartInverse F C (s,inv R))
      (Set.Icc b0 C.radius) ∧
    (∀ R ∈ Set.Icc b0 C.radius,
      radiusCylinderChartInverse F C (s,inv R) ∈ (originalTriangle ui).offAxis)

  have hM : 0 < M := mul_pos (by positivity) hMass
  have hb0 : 0 < b0 := by dsimp [b0]; positivity
  have hb0L : b0 ≤ C.radius := by simpa only [b0, M] using hSize
  have hRadial := radiusCylinder_chart_radial_coordinate_calculus hSource hC hs
  have hγs : γ < s := by simpa only [γ] using hRadial.1
  have hZero : row γ = 0 := by simpa only [row,γ] using hRadial.2.1
  have hTop : row s = C.radius := by simpa only [row] using hRadial.2.2.1
  have hInverse := closedIntervalCoordinateInverse_properties hγs
    hRadial.2.2.2.1 hRadial.2.2.2.2.1
  have hInverseContinuous := closedIntervalCoordinateInverse_continuousOn hγs
    hRadial.2.2.2.1 hRadial.2.2.2.2.1
  have hSNonemptyBound : Set.Icc b0 C.radius ⊆ Set.Icc 0 C.radius := by
    intro R hR
    exact ⟨le_trans hb0.le hR.1, hR.2⟩
  have hInvFull : ContinuousOn inv (Set.Icc 0 C.radius) := by
    have hTmp := hInverseContinuous
    change ContinuousOn inv (Set.Icc (row γ) (row s)) at hTmp
    rw [hZero,hTop] at hTmp
    exact hTmp
  have hInvContinuous : ContinuousOn inv (Set.Icc b0 C.radius) :=
    hInvFull.mono hSNonemptyBound
  have hForward : ∀ t ∈ Tfiber, row t ∈ Set.Icc b0 C.radius := by
    intro t ht
    have hRegion : (s,t) ∈ S := ht
    have hChart := hRegion.1
    have htRow : t ∈ Set.Icc γ s := by
      have hCoords := (radiusCylinder_chartPoints_iff_axis_le_incoming_le_boundary
        hSource hC s t).mp hChart
      exact ⟨hCoords.2.1,hCoords.2.2⟩
    have hMonotone := hRadial.2.2.2.2.1.monotoneOn
    have hLower : b0 ≤ row t := hRegion.2.2
    have hUpper : row t ≤ C.radius := by
      rw [← hTop]
      exact hMonotone htRow ⟨hγs.le,le_rfl⟩ htRow.2
    exact ⟨hLower,hUpper⟩
  have hInverseRegion : ∀ R ∈ Set.Icc b0 C.radius,
      inv R ∈ Set.Icc γ s ∧ row (inv R) = R ∧ (s,inv R) ∈ S := by
    intro R hR
    have hRImage : R ∈ Set.Icc (row γ) (row s) := by
      rw [hZero,hTop]
      exact ⟨le_trans hb0.le hR.1,hR.2⟩
    have hInvIcc := hInverse.2.1 R hRImage
    have hInvRight := hInverse.2.2.2 R hRImage
    have hInvRight' : row (inv R) = R := by
      simpa only [row,inv] using hInvRight
    have hChart : (s,inv R) ∈ radiusCylinderChartPoints (originalTriangle ui) F C := by
      apply (radiusCylinder_chartPoints_iff_axis_le_incoming_le_boundary
        hSource hC s (inv R)).mpr
      exact ⟨hs,hInvIcc.1,hInvIcc.2⟩
    have hCollar : 32*M ≤ radiusCylinderChartRadius F C s (inv R) := by
      change 32*M ≤ row (inv R)
      rw [hInvRight']
      exact hR.1
    have hCovered := source_radiusCylinder_small_observation_annulus_coverage
      hSource hC hGeometry hκ hK c hMass hBudget hδ hObservation hChart hLate hCollar
    have hRegion : (s,inv R) ∈ S := by
      simpa only [S,b0,M] using hCovered
    exact ⟨hInvIcc,hInvRight,hRegion⟩
  have hImage : Set.image row Tfiber = Set.Icc b0 C.radius := by
    apply Set.Subset.antisymm
    · rintro R ⟨t,ht,rfl⟩
      exact hForward t ht
    · intro R hR
      refine ⟨inv R, (hInverseRegion R hR).2.2, ?_⟩
      exact (hInverseRegion R hR).2.1
  have hMap : ContinuousOn (fun R => (s,inv R)) (Set.Icc b0 C.radius) := by
    exact continuousOn_const.prodMk hInvContinuous
  have hMapS : Set.MapsTo (fun R => (s,inv R)) (Set.Icc b0 C.radius) S := by
    intro R hR
    exact (hInverseRegion R hR).2.2
  have hFields := source_smallMassVolterraRegion_fields_continuousOn
    (K := K) (b0 := b0) hSource hC hb0 c
  have hChartInverseContinuous :
      ContinuousOn (fun R => radiusCylinderChartInverse F C (s,inv R))
        (Set.Icc b0 C.radius) := by
    change ContinuousOn (radiusCylinderChartInverse F C ∘ (fun R => (s,inv R)))
      (Set.Icc b0 C.radius)
    exact hFields.1.comp hMap hMapS
  have hChartInverseOffAxis : ∀ R ∈ Set.Icc b0 C.radius,
      radiusCylinderChartInverse F C (s,inv R) ∈ (originalTriangle ui).offAxis := by
    intro R hR
    exact hFields.2.1 (s,inv R) (hMapS hR)
  exact ⟨hImage,hInverseRegion,hInvContinuous,hChartInverseContinuous,
    hChartInverseOffAxis⟩

end ExtensionPrinciple.Proofs
