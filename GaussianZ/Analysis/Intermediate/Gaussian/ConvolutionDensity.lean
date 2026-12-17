import GaussianZ.Analysis.Intermediate.Gaussian.Realizations

open Filter MeasureTheory ProbabilityTheory Real Set
open InformationTheory
open scoped ENNReal NNReal InnerProductSpace MeasureTheory

namespace GaussianZ.Analysis.Intermediate

noncomputable section

/-- Convolution with a density on the right has the expected translated-density
integral, even when the left measure is singular or atomic. -/
theorem conv_withDensity_right
    {G : Type*} [MeasurableSpace G] [AddCommGroup G]
    [MeasurableAdd₂ G] [MeasurableNeg G]
    (base : Measure G) [SigmaFinite base] [base.IsAddLeftInvariant]
    (ν : Measure G) [SFinite ν] (n : G → ℝ≥0∞) (hn : Measurable n) :
    ν ∗ (base.withDensity n) =
      base.withDensity (fun y ↦ ∫⁻ q, n (y - q) ∂ν) := by
  refine Measure.ext_of_lintegral _ (fun f hf ↦ ?_)
  calc
    (∫⁻ y, f y ∂(ν ∗ base.withDensity n)) =
        ∫⁻ q, ∫⁻ z, f (q + z) ∂(base.withDensity n) ∂ν :=
      Measure.lintegral_conv hf
    _ = ∫⁻ q, ∫⁻ z, n z * f (q + z) ∂base ∂ν := by
      apply lintegral_congr
      intro q
      rw [lintegral_withDensity_eq_lintegral_mul _ hn
        (g := fun z ↦ f (q + z)) (hf.comp (measurable_const_add q))]
      simp only [Pi.mul_apply]
    _ = ∫⁻ q, ∫⁻ y, n (y - q) * f y ∂base ∂ν := by
      apply lintegral_congr
      intro q
      have hshift : Measurable (fun y : G ↦ n (y - q)) := by
        simpa only [Function.comp_def, Pi.sub_apply, id_eq] using
          hn.comp (measurable_id.sub (measurable_const : Measurable (fun _ : G ↦ q)))
      simpa only [Pi.mul_apply, add_sub_cancel_left] using
        (measurePreserving_add_left base q).lintegral_comp (hshift.mul hf)
    _ = ∫⁻ y, ∫⁻ q, n (y - q) * f y ∂ν ∂base := by
      apply lintegral_lintegral_swap
      exact ((hn.comp (measurable_snd.sub measurable_fst)).mul
        (hf.comp measurable_snd)).aemeasurable
    _ = ∫⁻ y, (∫⁻ q, n (y - q) ∂ν) * f y ∂base := by
      apply lintegral_congr
      intro y
      have hshift : Measurable (fun q : G ↦ n (y - q)) := by
        simpa only [Function.comp_def, Pi.sub_apply, id_eq] using
          hn.comp (measurable_const.sub (measurable_id : Measurable (fun q : G ↦ q)))
      rw [lintegral_mul_const _ (f := fun q : G ↦ n (y - q)) hshift]
    _ = ∫⁻ y, f y ∂(base.withDensity (fun y ↦ ∫⁻ q, n (y - q) ∂ν)) := by
      have hjoint : Measurable (fun p : G × G ↦ n (p.1 - p.2)) := by
        exact hn.comp (measurable_fst.sub measurable_snd)
      have hout : Measurable (fun y ↦ ∫⁻ q, n (y - q) ∂ν) := by
        exact hjoint.lintegral_prod_right'
      rw [lintegral_withDensity_eq_lintegral_mul _ hout (g := f) hf]
      simp only [Pi.mul_apply]

end
end GaussianZ.Analysis.Intermediate
