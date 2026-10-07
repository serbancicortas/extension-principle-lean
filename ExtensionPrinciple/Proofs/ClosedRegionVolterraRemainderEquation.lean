import ExtensionPrinciple.Proofs.ClosedRegionVolterraLinearity

/-! Exact remainder algebra at latest TeX1320–1333. These generic continuous
functions and integral equations are test data; the actual source consumer
must discharge them from its proved ψ equation and constructed W. -/
noncomputable section
namespace ExtensionPrinciple.Proofs

theorem closedRegion_volterra_remainder_equation
    {S : Set Point} (hClosed : IsClosed S) {V f w a d : Point → ℝ}
    (hV : ContinuousOn V S) (hf : ContinuousOn f S)
    (hw : ContinuousOn w S) (ha : ContinuousOn a S) (hd : ContinuousOn d S)
    {s t : ℝ} (hts : t ≤ s)
    (hPoints : ∀ σ ∈ Set.Icc t s, ∀ z ∈ Set.Icc t σ, (σ,z) ∈ S)
    (hSource : f (s,t) = a (s,t)+d (s,t)+sidewaysVolterraOperator V f s t)
    (hW : w (s,t) = 1+sidewaysVolterraOperator V w s t) :
    let R := fun p => f p-a p*w p-d p
    R (s,t)-sidewaysVolterraOperator V R s t =
      sidewaysVolterraOperator V
        (fun p => d p+(a p-a (s,t))*w p) s t := by
  let R : Point → ℝ := fun p => f p-a p*w p-d p
  let G : Point → ℝ := fun p => d p+(a p-a (s,t))*w p
  have hR : ContinuousOn R S := (hf.sub (ha.mul hw)).sub hd
  have hG : ContinuousOn G S := hd.add ((ha.sub continuousOn_const).mul hw)
  have hScaled : ContinuousOn (fun p => a (s,t)*w p) S := continuousOn_const.mul hw
  have hAlgebra : f = fun p => (R p+G p)+a (s,t)*w p := by
    funext p
    dsimp [R,G]
    ring
  have hAdd := closedRegion_sidewaysVolterraOperator_add hClosed hV
    (hR.add hG) hScaled hts hPoints
  have hRG := closedRegion_sidewaysVolterraOperator_add hClosed hV hR hG hts hPoints
  have hDecomp : sidewaysVolterraOperator V f s t =
      sidewaysVolterraOperator V R s t+sidewaysVolterraOperator V G s t+
        a (s,t)*sidewaysVolterraOperator V w s t := by
    calc
      sidewaysVolterraOperator V f s t =
        sidewaysVolterraOperator V (fun p => (R p+G p)+a (s,t)*w p) s t := by rw [hAlgebra]
      _ = sidewaysVolterraOperator V (fun p => R p+G p) s t+
        sidewaysVolterraOperator V (fun p => a (s,t)*w p) s t := hAdd
      _ = _ := by rw [hRG,sidewaysVolterraOperator_const_mul]
  change R (s,t)-sidewaysVolterraOperator V R s t = sidewaysVolterraOperator V G s t
  change f (s,t)-a (s,t)*w (s,t)-d (s,t)-sidewaysVolterraOperator V R s t =
    sidewaysVolterraOperator V G s t
  rw [hSource,hDecomp,hW]
  ring

end ExtensionPrinciple.Proofs
