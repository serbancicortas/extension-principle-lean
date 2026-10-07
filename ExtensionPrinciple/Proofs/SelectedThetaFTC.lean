import ExtensionPrinciple.Proofs.CharacteristicCalculus
import ExtensionPrinciple.Proofs.GeometryRayCalculus

/-! Actual incoming theta FTC, latest TeX 632–654. The off-axis compact
segment includes a limiting-cone label v=0 without including the missing origin. -/
noncomputable section
namespace ExtensionPrinciple.Proofs
open MeasureTheory

theorem source_theta_ray_integral_closed
    {ui u v : ℝ} {F : NullFields}
    (hSource : Internal.SourceSolution (originalTriangle ui) F)
    (hui : ui ≤ u) (huv : u < v) (hv0 : v ≤ 0) :
    F.theta u v - F.theta ui v =
      ∫ s in ui..u, -F.lambda s v * F.zeta s v / F.r s v := by
  let Q := originalTriangle ui
  let I := Set.Icc ui u
  have hPoints : ∀ s ∈ I, (s, v) ∈ Q.points := by
    intro s hs
    exact (originalTriangle_mem_iff ui (s, v)).mpr
      ⟨hs.1, hs.2.trans huv.le,
        lt_of_le_of_lt hs.2 (lt_of_lt_of_le huv hv0), hv0⟩
  have hOff : ∀ s ∈ I, (s, v) ∈ Q.offAxis := by
    intro s hs
    exact (originalTriangle_offAxis_mem_iff ui (s, v)).mpr
      ⟨hs.1, lt_of_le_of_lt hs.2 huv, hv0⟩
  have hThetaCont : ContinuousOn (fun s => F.theta s v) I :=
    hSource.1.2.2.2.1.continuousOn.comp
      (continuousOn_id.prodMk continuousOn_const) hPoints
  have hLambdaCont : ContinuousOn (fun s => F.lambda s v) I :=
    hSource.1.1.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) hPoints
  have hZetaCont : ContinuousOn (fun s => F.zeta s v) I :=
    hSource.1.2.2.2.2.continuousOn.comp
      (continuousOn_id.prodMk continuousOn_const) hPoints
  have hRadiusCont : ContinuousOn (fun s => F.r s v) I :=
    hSource.2.1.1.comp (continuousOn_id.prodMk continuousOn_const) hPoints
  have hRhsCont : ContinuousOn (fun s => -F.lambda s v * F.zeta s v / F.r s v) I :=
    (hLambdaCont.neg.mul hZetaCont).div hRadiusCont
      (fun s hs => ne_of_gt (hSource.2.1.2.2.2.2 (s,v) (hOff s hs)))
  have hLaw : ThetaULaw Q F := by
    rcases hSource.2.2.2 with ⟨_, _, _, _, _, _, _, _, hThetaU, _⟩
    exact hThetaU
  exact intervalIntegral_of_hasULaw hui hPoints hOff hThetaCont hRhsCont hLaw

end ExtensionPrinciple.Proofs
