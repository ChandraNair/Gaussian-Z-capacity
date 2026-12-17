import GaussianZ.Analysis.Intermediate.Gaussian.GaussianA

open Filter MeasureTheory ProbabilityTheory Real Set
open InformationTheory
open scoped ENNReal NNReal InnerProductSpace MeasureTheory

namespace GaussianZ.Analysis.Intermediate

noncomputable section

/-- Exact mutual-information log-likelihood ratio for an additive density
channel with the proved output density.  No entropy or finite-information
hypothesis is used. -/
theorem llr_translationJoint_eq_logNoise_sub_logOutput
    {G : Type*} [MeasurableSpace G] [AddCommGroup G]
    [MeasurableAdd₂ G] [MeasurableNeg G]
    (base : Measure G) [SigmaFinite base] [base.IsAddLeftInvariant]
    (ν γ : Measure G) [IsProbabilityMeasure ν] [IsProbabilityMeasure γ]
    (noiseDensity outDensity : G → ℝ≥0∞)
    (hnoise : Measurable noiseDensity) (hout : Measurable outDensity)
    (hγdensity : γ = base.withDensity noiseDensity)
    (hvolγ : base ≪ γ)
    (houtput : (GaussianZ.translationJoint ν γ).snd = base.withDensity outDensity) :
    let P := GaussianZ.translationJoint ν γ
    (fun p ↦ llr P (ν.prod P.snd) p) =ᵐ[P]
      fun p ↦ Real.log ((noiseDensity (p.2 - p.1)).toReal) -
        Real.log ((outDensity p.2).toReal) := by
  let P : Measure (G × G) := GaussianZ.translationJoint ν γ
  let B : Measure (G × G) := ν.prod base
  let R : Measure (G × G) := ν.prod P.snd
  have hγvol : γ ≪ base := by
    rw [hγdensity]
    exact withDensity_absolutelyContinuous _ _
  have hPbase : P ≪ B := by
    exact GaussianZ.translationJoint_absolutelyContinuous_prod_base base ν γ hγvol
  have hPR : P ≪ R := by
    exact GaussianZ.translationJoint_absolutelyContinuous_prod_marginals
      base ν γ hγvol hvolγ
  have houtAC : P.snd ≪ base := by
    rw [houtput]
    exact withDensity_absolutelyContinuous _ _
  have hchain : P.rnDeriv R * R.rnDeriv B =ᵐ[P] P.rnDeriv B :=
    hPbase.ae_le (Measure.rnDeriv_mul_rnDeriv hPR)
  have hRderiv : R.rnDeriv B =ᵐ[P] fun p ↦ P.snd.rnDeriv base p.2 :=
    hPbase.ae_le (GaussianZ.rnDeriv_prod_right_of_ac ν P.snd base houtAC)
  have hq : P.rnDeriv B =ᵐ[P] fun p ↦ noiseDensity (p.2 - p.1) :=
    hPbase.ae_le (GaussianZ.rnDeriv_translationJoint base ν γ noiseDensity
      hnoise hγdensity)
  have houtDerivBase : P.snd.rnDeriv base =ᵐ[base] outDensity := by
    rw [houtput]
    exact Measure.rnDeriv_withDensity _ hout
  have houtDerivSnd : P.snd.rnDeriv base =ᵐ[P.snd] outDensity :=
    houtAC houtDerivBase
  have hsnd : P.map Prod.snd = P.snd := rfl
  have houtDeriv : ∀ᵐ p ∂P, P.snd.rnDeriv base p.2 = outDensity p.2 := by
    have hm : P.snd.rnDeriv base =ᵐ[P.map Prod.snd] outDensity := by
      rw [hsnd]
      exact houtDerivSnd
    exact ae_of_ae_map (μ := P) (f := Prod.snd) measurable_snd.aemeasurable hm
  have houtpos : ∀ᵐ p ∂P, 0 < P.snd.rnDeriv base p.2 := by
    have hm : ∀ᵐ y ∂P.map Prod.snd, 0 < P.snd.rnDeriv base y := by
      rw [hsnd]
      exact Measure.rnDeriv_pos houtAC
    exact ae_of_ae_map (μ := P) (f := Prod.snd) measurable_snd.aemeasurable hm
  have houttop : ∀ᵐ p ∂P, P.snd.rnDeriv base p.2 ≠ ∞ := by
    have hm : ∀ᵐ y ∂P.map Prod.snd, P.snd.rnDeriv base y ≠ ∞ := by
      rw [hsnd]
      exact houtAC (Measure.rnDeriv_ne_top P.snd base)
    exact ae_of_ae_map (μ := P) (f := Prod.snd) measurable_snd.aemeasurable hm
  filter_upwards [hchain, hRderiv, hq, houtDeriv, houtpos, houttop,
    Measure.rnDeriv_pos hPR, hPR (Measure.rnDeriv_ne_top P R)] with p
    hmul hr hq0 ho houtpos0 houttop0 hpos htop
  have ha : (P.rnDeriv R p).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨hpos.ne', htop⟩
  have hb : (P.snd.rnDeriv base p.2).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨houtpos0.ne', houttop0⟩
  change Real.log ((P.rnDeriv R p).toReal) =
    Real.log ((noiseDensity (p.2 - p.1)).toReal) -
      Real.log ((outDensity p.2).toReal)
  rw [← hq0, ← hmul, Pi.mul_apply, hr, ENNReal.toReal_mul,
    Real.log_mul ha hb, ho]
  ring

end
end GaussianZ.Analysis.Intermediate
