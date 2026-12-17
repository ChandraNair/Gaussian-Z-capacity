import GaussianZ.Analysis.OUNoncompact
import GaussianZ.Analysis.OUDissipation

namespace GaussianZ.OUModel.DeBruijn
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set
open scoped ENNReal NNReal RealInnerProductSpace Topology ContDiff BigOperators
open GaussianZ.OUModel GaussianZ.OUModel.Dissipation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Gaussian convolution makes the mixture density continuously differentiable,
with no moment assumption on the mixing measure. -/
lemma contDiff_one_vectorMixtureDensity_of_decay
    (μ : Measure E) [IsProbabilityMeasure μ] (a : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ContDiff ℝ 1 (vectorMixtureDensity μ a v) := by
  obtain ⟨C, hC⟩ := exists_bound_vectorGaussianDensity_mul_norm_sub (E := E) hv
  have hvpos : (0 : ℝ) < v := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  let F' : E → E → E →L[ℝ] ℝ := fun x h ↦
    vectorGaussianDensity v (a • h) x •
      innerSL ℝ (((v : ℝ)⁻¹) • (a • h - x))
  have hcont : Continuous (fun x ↦ ∫ h, F' x h ∂μ) := by
    apply continuous_of_dominated (bound := fun _ : E ↦ (v : ℝ)⁻¹ * C)
    · intro x
      have hg : Measurable (fun h : E ↦ vectorGaussianDensity v (a • h) x) :=
        (measurable_vectorGaussianDensity_left v x).comp (by fun_prop)
      have hi : Measurable (fun h : E ↦
          innerSL ℝ (((v : ℝ)⁻¹) • (a • h - x))) := by fun_prop
      exact (hg.smul hi).aestronglyMeasurable
    · intro x
      filter_upwards with h
      have hp : ‖F' x h‖ = (v : ℝ)⁻¹ *
          (vectorGaussianDensity v (a • h) x * ‖x - a • h‖) := by
        dsimp [F']
        rw [norm_smul, innerSL_apply_norm, norm_smul]
        simp only [Real.norm_eq_abs,
          abs_of_nonneg (vectorGaussianDensity_nonneg _ _ _),
          abs_of_pos (inv_pos.mpr hvpos), norm_sub_rev]
        ring
      rw [hp]
      exact mul_le_mul_of_nonneg_left (hC a x h) (inv_nonneg.mpr hvpos.le)
    · exact integrable_const _
    · filter_upwards with h
      exact (contDiff_vectorGaussianDensity v (a • h)).continuous.smul
        (by fun_prop)
  exact contDiff_one_iff_hasFDerivAt.mpr
    ⟨fun y ↦ ∫ h, F' y h ∂μ, hcont, fun y ↦
      hasFDerivAt_vectorMixtureDensity_of_decay μ a hv y⟩

/-- The genuine OU log-likelihood ratio is `C¹` in the output variable. -/
lemma contDiff_one_ouLogRatio (μ : Measure E) [IsProbabilityMeasure μ]
    {z : ℝ} (hz1 : z < 1) : ContDiff ℝ 1 (ouLogRatio μ z) := by
  have hq : ContDiff ℝ 1 (vectorMixtureDensity μ (Real.sqrt z) (ouNoiseVariance z)) :=
    contDiff_one_vectorMixtureDensity_of_decay μ _ (ouNoiseVariance_ne_zero hz1)
  have hlogq : ContDiff ℝ 1 (fun y ↦ Real.log
      (vectorMixtureDensity μ (Real.sqrt z) (ouNoiseVariance z) y)) :=
    hq.log (fun y ↦ (vectorMixtureDensity_pos μ _
      (ouNoiseVariance_ne_zero hz1) y).ne')
  have hlogg : ContDiff ℝ 1 (fun y : E ↦ Real.log (vectorGaussianDensity 1 0 y)) :=
    ((contDiff_vectorGaussianDensity (E := E) 1 0).of_le (by simp)).log
      (fun y ↦ (vectorGaussianDensity_pos one_ne_zero 0 y).ne')
  exact hlogq.sub hlogg

end
end GaussianZ.OUModel.DeBruijn

#print axioms GaussianZ.OUModel.DeBruijn.contDiff_one_vectorMixtureDensity_of_decay
#print axioms GaussianZ.OUModel.DeBruijn.contDiff_one_ouLogRatio

namespace GaussianZ.OUModel.DeBruijn
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set
open scoped ENNReal NNReal RealInnerProductSpace Topology ContDiff BigOperators
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma ouNoncompactTest_contDiff_one {L : E → ℝ} (hL : ContDiff ℝ 1 L) (n : ℕ) :
    ContDiff ℝ 1 (ouNoncompactTest L n) :=
  ((sobolevCutoff_contDiff_infty n).of_le (by simp)).mul
    (((ouAmpCutoff_contDiff n).of_le (by simp)).comp hL)

/-- The cutoff derivatives are eventually exactly right, locally at each point. -/
lemma tendsto_gradient_ouNoncompactTest {L : E → ℝ} (hL : ContDiff ℝ 1 L) (y : E) :
    Tendsto (fun n ↦ gradient (ouNoncompactTest L n) y) atTop
      (𝓝 (gradient L y)) := by
  apply tendsto_const_nhds.congr'
  have hn : ∀ᶠ n : ℕ in atTop,
      max (‖y‖ + 1) (|L y| + 1) ≤ (n : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (max (‖y‖ + 1) (|L y| + 1)))
  have hamp : ∀ᶠ x in 𝓝 y, |L x| < |L y| + 1 :=
    hL.continuous.continuousAt.abs.eventually
      (Iio_mem_nhds (lt_add_one |L y|))
  filter_upwards [hn] with n hnN
  have heq : ouNoncompactTest L n =ᶠ[𝓝 y] L := by
    filter_upwards [Metric.ball_mem_nhds y zero_lt_one, hamp] with x hx hxL
    apply ouNoncompactTest_eq_self
    · have hxy : ‖x - y‖ < 1 := by simpa [dist_eq_norm] using hx
      calc
        ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by simpa using norm_le_norm_sub_add x y
        _ ≤ (n : ℝ) := by
          have hy0 : ‖y‖ + 1 ≤ max (‖y‖ + 1) (|L y| + 1) := le_max_left _ _
          linarith
    · exact hxL.le.trans ((le_max_right _ _).trans hnN)
  unfold gradient
  rw [heq.fderiv_eq]

/-- A single constant controls all cutoff derivatives, up to the untruncated
log-ratio gradient. -/
lemma exists_gradient_bound_ouNoncompactTest :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {L : E → ℝ}, ContDiff ℝ 1 L → ∀ n y,
      ‖gradient (ouNoncompactTest L n) y‖ ≤ D + D * ‖gradient L y‖ := by
  obtain ⟨B, hB0, hB⟩ := sobolevCutoff_exists_deriv_bound_inv (E := E)
  obtain ⟨C, hC0, hC⟩ := ouAmpCutoff_exists_fderiv_bound
  refine ⟨2 * B + C, by positivity, fun {L} hL n y ↦ ?_⟩
  have hχ : DifferentiableAt ℝ (sobolevCutoff (E := E) n) y :=
    (sobolevCutoff_contDiff_infty n).differentiable (by simp) y
  have hA : DifferentiableAt ℝ (fun x ↦ ouAmpCutoff n (L x)) y :=
    ((ouAmpCutoff_contDiff n).differentiable (by simp) (L y)).comp y
      (hL.differentiable_one y)
  have hcomp : fderiv ℝ (fun x ↦ ouAmpCutoff n (L x)) y =
      (fderiv ℝ (ouAmpCutoff n) (L y)).comp (fderiv ℝ L y) :=
    fderiv_comp y ((ouAmpCutoff_contDiff n).differentiable (by simp) (L y))
      (hL.differentiable_one y)
  have hprod := hχ.hasFDerivAt.mul hA.hasFDerivAt
  have hderiv : fderiv ℝ (fun x ↦ sobolevCutoff (E := E) n x * ouAmpCutoff n (L x)) y =
      ouAmpCutoff n (L y) • fderiv ℝ (sobolevCutoff (E := E) n) y +
        sobolevCutoff n y • fderiv ℝ (fun x ↦ ouAmpCutoff n (L x)) y := by
    change fderiv ℝ ((sobolevCutoff (E := E) n) * (fun x ↦ ouAmpCutoff n (L x))) y = _
    rw [hprod.fderiv]
    abel
  change ‖(InnerProductSpace.toDual ℝ E).symm
    (fderiv ℝ (fun x ↦ sobolevCutoff (E := E) n x * ouAmpCutoff n (L x)) y)‖ ≤
      2 * B + C + (2 * B + C) * ‖(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ L y)‖
  rw [hderiv, hcomp, (InnerProductSpace.toDual ℝ E).symm.norm_map,
    (InnerProductSpace.toDual ℝ E).symm.norm_map]
  calc
    _ ≤ ‖ouAmpCutoff n (L y) • fderiv ℝ (sobolevCutoff (E := E) n) y‖ +
        ‖sobolevCutoff n y •
          (fderiv ℝ (ouAmpCutoff n) (L y)).comp (fderiv ℝ L y)‖ := norm_add_le _ _
    _ = |ouAmpCutoff n (L y)| * ‖fderiv ℝ (sobolevCutoff (E := E) n) y‖ +
        |sobolevCutoff n y| *
          ‖(fderiv ℝ (ouAmpCutoff n) (L y)).comp (fderiv ℝ L y)‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ (2 * ((n : ℝ) + 1)) * (B * ((n : ℝ) + 1)⁻¹) +
        1 * (C * ‖fderiv ℝ L y‖) := by
      apply add_le_add
      · exact mul_le_mul (abs_ouAmpCutoff_le_two_mul n (L y)) (hB n y)
          (norm_nonneg _) (by positivity)
      · apply mul_le_mul
        · exact (abs_of_nonneg (sobolevCutoff_nonneg n y)).trans_le
            (sobolevCutoff_le_one n y)
        · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_right (hC n (L y)) (norm_nonneg _))
        · exact norm_nonneg _
        · positivity
    _ ≤ (2 * B + C) + (2 * B + C) * ‖fderiv ℝ L y‖ := by
      have hN : (n : ℝ) + 1 ≠ 0 := by positivity
      have hgrad : 0 ≤ ‖fderiv ℝ L y‖ := norm_nonneg _
      have hBgrad : 0 ≤ B * ‖fderiv ℝ L y‖ := mul_nonneg hB0 hgrad
      have hCgrad : 0 ≤ C * ‖fderiv ℝ L y‖ := mul_nonneg hC0 hgrad
      field_simp
      nlinarith

end
end GaussianZ.OUModel.DeBruijn

#print axioms GaussianZ.OUModel.DeBruijn.tendsto_gradient_ouNoncompactTest
#print axioms GaussianZ.OUModel.DeBruijn.exists_gradient_bound_ouNoncompactTest

namespace GaussianZ.OUModel.DeBruijn
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set
open scoped ENNReal NNReal RealInnerProductSpace Topology ContDiff BigOperators
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Dominated convergence on the score side of the noncompact OU identity. -/
theorem tendsto_integral_ouNoncompactTest_score
    (μ : Measure E) [IsProbabilityMeasure μ]
    (s : SmoothFiniteRelativeFisherSetting μ) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    Tendsto (fun n : ℕ ↦ ∫ y : E,
      vectorMixtureDensity μ (Real.sqrt z) (ouNoiseVariance z) y *
        inner ℝ (vectorMixtureRelativeScore μ (Real.sqrt z) (ouNoiseVariance z) y)
          (gradient (ouNoncompactTest (ouLogRatio μ z) n) y) ∂volume) atTop
      (𝓝 (z * ouConditionalSourceScoreSq μ s z)) := by
  let q : E → ℝ := vectorMixtureDensity μ (Real.sqrt z) (ouNoiseVariance z)
  let S : E → E := vectorMixtureRelativeScore μ (Real.sqrt z) (ouNoiseVariance z)
  let L : E → ℝ := ouLogRatio μ z
  have hL : ContDiff ℝ 1 L := contDiff_one_ouLogRatio μ hz1
  obtain ⟨D, hD0, hD⟩ := exists_gradient_bound_ouNoncompactTest (E := E)
  have hSmeas : Measurable S := by
    change Measurable (fun y ↦ (InnerProductSpace.toDual ℝ E).symm
      (fderiv ℝ (fun x ↦ Real.log (vectorMixtureDensity μ (Real.sqrt z)
        (ouNoiseVariance z) x)) y) + y)
    exact ((InnerProductSpace.toDual ℝ E).symm.continuous.measurable.comp
      (measurable_fderiv ℝ _)).add measurable_id
  have hFmeas (n : ℕ) : AEStronglyMeasurable (fun y ↦ q y * inner ℝ (S y)
      (gradient (ouNoncompactTest L n) y)) volume := by
    have hg : Measurable (gradient (ouNoncompactTest L n)) :=
      (InnerProductSpace.toDual ℝ E).symm.continuous.measurable.comp
        (measurable_fderiv ℝ _)
    exact ((measurable_vectorMixtureDensity μ _ _).mul
      (hSmeas.inner hg)).aestronglyMeasurable
  have hSone : Integrable (fun y ↦ q y * ‖S y‖) volume :=
    integrable_volume_ouScore μ s hz0 hz1
  have hStwo : Integrable (fun y ↦ q y * ‖S y‖ ^ 2) volume :=
    integrable_volume_ouScore_sq μ s hz0 hz1
  have hboundInt : Integrable (fun y ↦ D * (q y * ‖S y‖) +
      D * (q y * ‖S y‖ ^ 2)) volume := (hSone.const_mul D).add (hStwo.const_mul D)
  have hdct := tendsto_integral_of_dominated_convergence
    (F := fun n : ℕ ↦ fun y : E ↦ q y * inner ℝ (S y)
      (gradient (ouNoncompactTest L n) y))
    (f := fun y : E ↦ q y * inner ℝ (S y) (gradient L y))
    (bound := fun y : E ↦ D * (q y * ‖S y‖) + D * (q y * ‖S y‖ ^ 2))
    (fun n ↦ hFmeas n) hboundInt ?_ ?_
  · have heq : (fun y : E ↦ q y * inner ℝ (S y) (gradient L y)) =
        (fun y ↦ q y * ‖S y‖ ^ 2) := by
      funext y
      rw [show gradient L y = S y from gradient_ouLogRatio μ hz0 hz1 y,
        real_inner_self_eq_norm_sq]
    rw [heq, integral_volume_ouScore_sq_eq_zMulConditional μ s hz0 hz1] at hdct
    exact hdct
  · intro n
    filter_upwards with y
    have hq : 0 ≤ q y := (vectorMixtureDensity_pos μ _
      (ouNoiseVariance_ne_zero hz1) y).le
    have hg := hD hL n y
    change ‖q y * inner ℝ (S y) (gradient (ouNoncompactTest L n) y)‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hq]
    calc
      q y * |inner ℝ (S y) (gradient (ouNoncompactTest L n) y)| ≤
          q y * (‖S y‖ * ‖gradient (ouNoncompactTest L n) y‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hq
      _ ≤ q y * (‖S y‖ * (D + D * ‖gradient L y‖)) := by
        gcongr
      _ = D * (q y * ‖S y‖) + D * (q y * ‖S y‖ ^ 2) := by
        rw [show gradient L y = S y from gradient_ouLogRatio μ hz0 hz1 y]
        ring
  · filter_upwards with y
    have ht := tendsto_gradient_ouNoncompactTest hL y
    have hc : ContinuousAt (fun G : E ↦ q y * inner ℝ (S y) G) (gradient L y) :=
      (continuous_const.mul (continuous_const.inner continuous_id)).continuousAt
    exact hc.tendsto.comp ht

end
end GaussianZ.OUModel.DeBruijn

#print axioms GaussianZ.OUModel.DeBruijn.tendsto_integral_ouNoncompactTest_score
