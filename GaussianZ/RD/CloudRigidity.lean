import GaussianZ.RD.OriginalForward

/-!
# Forward-Gibbs rigidity from the original cloud comparison

The comparison hypothesis in the main theorem is exactly the real-valued
original RD objective being no larger than the cloud trial at the same output
reference.  It is proved later from original RD minimality; it is not cloud
optimality or self-consistency.  The conclusions are the actual conditional
kernel equality and output fixed point.
-/

namespace GaussianZ.RD.Forward

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open InformationTheory
open scoped ENNReal NNReal InnerProductSpace Topology

variable {ι : Type*} [Fintype ι]

/-- Original-law comparison forces zero forward Gibbs defect and zero cloud
output/reference KL, hence identifies both the conditional kernel and output. -/
theorem eq_cloudKernel_ae_and_cloudOutput_of_original_comparison
    (μ ξ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ]
    (κ : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)) [IsMarkovKernel κ]
    {ell : ℝ} (hell : 0 < ell)
    (hμ : Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) μ)
    (hξ : Integrable (fun q : EuclideanSpace ℝ ι ↦ ‖q‖ ^ 2) ξ)
    (hout : (μ ⊗ₘ κ).snd = ξ)
    (hinfo : klDiv (μ ⊗ₘ κ) (μ.prod ξ) ≠ ∞)
    (hdist : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      ‖p.1 - p.2‖ ^ 2 / (2 * ell)) (μ ⊗ₘ κ))
    (h_opt : (klDiv (μ ⊗ₘ κ) (μ.prod ξ)).toReal +
        (∫ p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
          ‖p.1 - p.2‖ ^ 2 / (2 * ell) ∂(μ ⊗ₘ κ)) ≤
      cloudTrialObjective μ ξ ell) :
    (∀ᵐ y ∂μ, κ y = cloudKernel ξ (gaussianWeight ell) y) ∧
      cloudOutput μ ξ (gaussianWeight ell) = ξ := by
  letI := isMarkovKernel_gaussianCloud ξ hell
  letI : IsProbabilityMeasure (cloudOutput μ ξ (gaussianWeight ell)) := by
    unfold cloudOutput
    infer_instance
  let Kξ := cloudKernel ξ (gaussianWeight ell)
  let C : ℝ := (Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi * ell)
  let K : EuclideanSpace ℝ ι → ℝ := fun y ↦ (klDiv (κ y) ξ).toReal
  let D : EuclideanSpace ℝ ι → ℝ := fun y ↦
    ∫ q, ‖y - q‖ ^ 2 / (2 * ell) ∂(κ y)
  let G : EuclideanSpace ℝ ι → ℝ := fun y ↦ (klDiv (κ y) (Kξ y)).toReal
  let L : EuclideanSpace ℝ ι → ℝ := fun y ↦ -Real.log (gaussianCloud ξ ell y) - C
  have href : klDiv (μ ⊗ₘ κ) (μ ⊗ₘ Kernel.const (EuclideanSpace ℝ ι) ξ) ≠ ∞ := by
    simpa only [Measure.compProd_const] using hinfo
  have hreg := kernel_kl_regular_of_compProd_ne_top μ κ
    (Kernel.const (EuclideanSpace ℝ ι) ξ) href
  have hKm : AEMeasurable (fun y ↦ klDiv (κ y) ξ) μ := by
    simpa only [Kernel.const_apply] using hreg.1
  have hKfin : ∀ᵐ y ∂μ, klDiv (κ y) ξ ≠ ∞ := by
    simpa only [Kernel.const_apply] using hreg.2.1
  have hK : Integrable K μ := by
    simpa only [K, Kernel.const_apply] using hreg.2.2
  have hac : μ ⊗ₘ κ ≪ μ ⊗ₘ Kernel.const (EuclideanSpace ℝ ι) ξ :=
    (klDiv_ne_top_iff.mp href).1
  have hchain := GaussianZ.RD.klDiv_compProd_right_eq_lintegral μ κ
    (Kernel.const (EuclideanSpace ℝ ι) ξ) hac
  have hK_integral : (∫ y, K y ∂μ) = (klDiv (μ ⊗ₘ κ) (μ.prod ξ)).toReal := by
    calc
      (∫ y, K y ∂μ) = (∫⁻ y, klDiv (κ y) ξ ∂μ).toReal := by
        exact integral_toReal hKm (hKfin.mono fun _ hy ↦ hy.lt_top)
      _ = (klDiv (μ ⊗ₘ κ) (μ.prod ξ)).toReal := by
        have hc : (∫⁻ y, klDiv (κ y) ξ ∂μ) = klDiv (μ ⊗ₘ κ) (μ.prod ξ) := by
          simpa only [Measure.compProd_const, Kernel.const_apply] using hchain.symm
        rw [hc]
  have hDm : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        ‖p.1 - p.2‖ ^ 2 / (2 * ell)) (μ ⊗ₘ κ) := by fun_prop
  have hDparts := (Measure.integrable_compProd_iff hDm).mp hdist
  have hDfiber : ∀ᵐ y ∂μ, Integrable (fun q ↦ ‖y - q‖ ^ 2 / (2 * ell)) (κ y) :=
    hDparts.1
  have hD : Integrable D μ := by
    have heq : (fun y ↦ ∫ q, ‖‖y - q‖ ^ 2 / (2 * ell)‖ ∂(κ y)) = D := by
      funext y
      apply integral_congr_ae
      filter_upwards [] with q
      rw [Real.norm_of_nonneg (by positivity)]
    rw [← heq]
    exact hDparts.2
  have hlog := integrable_log_gaussianCloud_of_secondMoment μ ξ hell hμ hξ
  have hL : Integrable L μ := hlog.neg.sub (integrable_const C)
  have hpoint : ∀ᵐ y ∂μ, K y + D y = G y + L y := by
    filter_upwards [hKfin, hDfiber] with y hky hdy
    have hr := klDiv_ne_top_iff.mp hky
    exact klDiv_reference_add_distortion_eq_cloud_defect ξ (κ y) hell y
      hr.1 hr.2 hdy
  have hGfin : ∀ᵐ y ∂μ, klDiv (κ y) (Kξ y) ≠ ∞ := by
    filter_upwards [hKfin, hDfiber] with y hky hdy
    have hr := klDiv_ne_top_iff.mp hky
    exact klDiv_gaussianCloud_defect_ne_top ξ (κ y) hell y hr.1 hr.2 hdy
  have hGac : μ ⊗ₘ κ ≪ μ ⊗ₘ Kξ :=
    Measure.absolutelyContinuous_compProd_right_iff.mpr
      (hGfin.mono fun _ hy ↦ (klDiv_ne_top_iff.mp hy).1)
  have hGm : AEMeasurable (fun y ↦ klDiv (κ y) (Kξ y)) μ :=
    aemeasurable_klDiv_kernel_of_compProd_ac μ κ Kξ hGac
  have hG : Integrable G μ := by
    apply Integrable.congr ((hK.add hD).sub hL)
    filter_upwards [hpoint] with y hy
    change K y + D y - L y = G y
    linarith
  have hL_integral : (∫ y, L y ∂μ) = gaussianReferenceValue μ ξ ell := by
    have hsub : (∫ y, (-Real.log (gaussianCloud ξ ell y) - C) ∂μ) =
        (∫ y, -Real.log (gaussianCloud ξ ell y) ∂μ) - ∫ _y : EuclideanSpace ℝ ι, C ∂μ :=
      integral_sub hlog.neg (integrable_const C)
    dsimp only [L]
    rw [hsub, integral_const]
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, mul_one,
      gaussianReferenceValue]
    simp only [one_mul, C]
  have horiginal : (klDiv (μ ⊗ₘ κ) (μ.prod ξ)).toReal +
      (∫ p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
        ‖p.1 - p.2‖ ^ 2 / (2 * ell) ∂(μ ⊗ₘ κ)) =
      gaussianReferenceValue μ ξ ell + ∫ y, G y ∂μ := by
    calc
      _ = (∫ y, K y ∂μ) + ∫ y, D y ∂μ := by
        rw [hK_integral, Measure.integral_compProd hdist]
      _ = ∫ y, (K y + D y) ∂μ := (integral_add hK hD).symm
      _ = ∫ y, (G y + L y) ∂μ := integral_congr_ae hpoint
      _ = (∫ y, G y ∂μ) + ∫ y, L y ∂μ := integral_add hG hL
      _ = _ := by rw [hL_integral]; ring
  have hcloud := gaussianReferenceValue_eq_cloudTrialObjective_add_output_kl_of_secondMoment
    μ ξ hell hμ hξ
  have hsum : (∫ y, G y ∂μ) +
      (klDiv (cloudOutput μ ξ (gaussianWeight ell)) ξ).toReal ≤ 0 := by
    linarith
  have hGnonneg : 0 ≤ᵐ[μ] G := ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg
  have hGint0 : 0 ≤ ∫ y, G y ∂μ := integral_nonneg_of_ae hGnonneg
  have houtnonneg : 0 ≤ (klDiv (cloudOutput μ ξ (gaussianWeight ell)) ξ).toReal :=
    ENNReal.toReal_nonneg
  have hGzero_integral : (∫ y, G y ∂μ) = 0 := by linarith
  have houtzero_real : (klDiv (cloudOutput μ ξ (gaussianWeight ell)) ξ).toReal = 0 := by
    linarith
  have hGzero : G =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hGnonneg hG).mp hGzero_integral
  have hker : ∀ᵐ y ∂μ, κ y = cloudKernel ξ (gaussianWeight ell) y := by
    filter_upwards [hGzero, hGfin] with y hz htop
    apply klDiv_eq_zero_iff.mp
    rcases (ENNReal.toReal_eq_zero_iff _).mp (show (klDiv (κ y) (Kξ y)).toReal = 0 from hz) with h | h
    · exact h
    · exact (htop h).elim
  have houtfin := (gaussianCloud_information_ne_top_of_secondMoment μ ξ hell hμ hξ).2
  have houtKL : klDiv (cloudOutput μ ξ (gaussianWeight ell)) ξ = 0 := by
    rcases (ENNReal.toReal_eq_zero_iff _).mp houtzero_real with h | h
    · exact h
    · exact (houtfin h).elim
  exact ⟨hker, klDiv_eq_zero_iff.mp houtKL⟩

end
end GaussianZ.RD.Forward

#print axioms GaussianZ.RD.Forward.eq_cloudKernel_ae_and_cloudOutput_of_original_comparison
