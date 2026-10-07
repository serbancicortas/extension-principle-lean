import ExtensionPrinciple.Proofs.DyadicCylinderSelection
import ExtensionPrinciple.Proofs.DyadicCylinderHighMass
import ExtensionPrinciple.Proofs.DurationBudgetPartition

/-! One selected dyadic cylinder jointly supplies the duration partition,
exterior smallness and actual late high-mass witnesses. Latest TeX1888–1915.
All conditional predecessor conclusions are internally produced in P21. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

theorem source_longCylinder_conclusion {ui ε late b0 ℓ Λ κ : ℝ} {F : NullFields}
    (hOriginal : Internal.OriginalData ui F) (hε : 0 < ε) (hLate : ui ≤ late)
    (hBad : Internal.ArbitrarilyLateBadPoints ui F ε)
    (hGeometry : Internal.PointwiseGeometry ui F ℓ Λ κ)
    (hb0 : 0 < b0) (hEnvelope : Internal.EnvelopeConclusion ui F ε late)
    (hCross : Internal.DyadicCrossingConclusion ui F ε late b0) :
    Internal.LongCylinderConclusion ui F ε late b0 ℓ := by
  intro waiting H N n0 hWaiting hH
  have hℓ : 0 < ℓ := hGeometry.1
  let T := waiting+(N:ℝ)*H/ℓ+1
  have hT : 0 < T := by dsimp [T]; positivity
  obtain ⟨n,vb,hn,hGap,hC⟩ := source_dyadicCylinder_exists_long
    hOriginal.2.1 hGeometry hLate hb0 hCross hT n0
  let C : Internal.RadiusCylinder :=
    ⟨Internal.firstCrossing ui F ε late (Internal.dyadicRadius b0 n),
     Internal.firstCrossing ui F ε late (Internal.dyadicRadius b0 (n+1)),
     Internal.dyadicRadius b0 n,vb⟩
  have hBudget : waiting*C.radius+(N:ℝ)*H*C.radius/ℓ < C.a1-C.a0 := by
    have hIdentity : T*Internal.dyadicRadius b0 n =
        waiting*C.radius+(N:ℝ)*H*C.radius/ℓ+C.radius := by
      dsimp [T,C]
      ring
    rw [hIdentity] at hGap
    have hPositive : 0 < C.radius := hC.2.1
    change waiting*C.radius+(N:ℝ)*H*C.radius/ℓ+C.radius < C.a1-C.a0 at hGap
    linarith only [hGap,hPositive]
  obtain ⟨times,hFits⟩ := source_radiusCylinder_fitsDurationBudget N
    hOriginal.2.1 hGeometry hC hWaiting hH hBudget
  refine ⟨n,vb,times,hn,hC,?_,hFits,?_⟩
  · intro t v hp ht hRadius
    have hLeft : C.a0 ∈ Set.Ico late 0 :=
      ⟨(hCross.1 n).2.2.1.1.le,(hCross.1 n).2.2.1.2⟩
    exact hEnvelope.2.2.2.2 C.a0 hLeft t v hp ht.1
      ((hCross.1 n).2.2.2.1.trans hRadius)
  · intro uStar huStar
    have hStar : uStar ∈ Set.Ico C.a0 C.a1 :=
      ⟨((hFits.2.2.1 N le_rfl).1.trans huStar.1),huStar.2⟩
    exact source_dyadicCylinder_lateHighMassWitness hOriginal hε hLate hBad hCross n vb hC hStar

end ExtensionPrinciple.Proofs
