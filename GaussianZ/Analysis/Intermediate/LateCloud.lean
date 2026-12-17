import GaussianZ.Analysis.Intermediate.Split
import GaussianZ.Analysis.OUModel
import GaussianZ.Legacy.LateCloudAudit
import GaussianZ.Legacy.MGFSteps

/-!
# Joint-measure late-cloud Jensen step

This file derives the averaged late-cloud comparison for a genuine
composition-product joint law. Finite second moments replace the separately
postulated outer logarithmic integrability hypotheses.
-/

namespace GaussianZ.Analysis.Intermediate

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

omit [CompleteSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- The conditional-MGF step for the actual intermediate-B kernel.  The
`HasSubgaussianMGF` hypothesis supplies exponential integrability as well as
the directional bound, so neither the Bochner integrability nor the displayed
cloud comparison relies on Lean's integral-of-a-nonintegrable-function value. -/
theorem integrable_and_intermediateB_mgf_bound
    (μ : Measure E) [IsProbabilityMeasure μ]
    {θ α ℓ w : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hα : 0 ≤ α) (hℓ : 0 < ℓ) (hw : 0 < w)
    (h : 4 * α * (ℓ * (1 - θ)^2 + w * θ) ≤ (1 - θ) * (w - 4 * ℓ))
    (hMGF : OUModel.HasSubgaussianMGF μ ℓ) (q j : E) :
    Integrable (fun z => intermediateB ℓ θ α q z j) μ ∧
      (∫ z, intermediateB ℓ θ α q z j ∂μ) ≤
        gaussianKernel (wZero θ α ℓ) q j := by
  let d : E := q - j
  let t : E := (-uZero θ α / ℓ) • d
  let C : ℝ := -(vCoeff θ α - (uZero θ α)^2) * ‖d‖^2 / (2 * ℓ) -
    ℓ * ‖t‖^2 / 2
  have hfactor : (fun z : E => intermediateB ℓ θ α q z j) =
      fun z => Real.exp C * Real.exp (inner ℝ t z) := by
    funext z
    unfold intermediateB tiltedKernel
    rw [← Real.exp_add]
    congr 1
    dsimp [C, t, d]
    exact GaussianZIntermediate.centered_exponent_eq ℓ (vCoeff θ α) (uZero θ α) z (q - j)
  have hwidth : Real.exp (-(vCoeff θ α - (uZero θ α)^2) * ‖q - j‖^2 / (2 * ℓ)) =
      gaussianKernel (wZero θ α ℓ) q j := by
    have hdiff : vCoeff θ α - (uZero θ α)^2 ≠ 0 :=
      (v_sub_uZero_sq_pos_of_source_hypothesis hθ0 hθ1 hα hℓ hw h).ne'
    unfold gaussianKernel wZero
    congr 1
    field_simp
  constructor
  · rw [hfactor]
    exact (hMGF t).1.const_mul (Real.exp C)
  · calc
      (∫ z, intermediateB ℓ θ α q z j ∂μ) =
          ∫ z : E, Real.exp (-vCoeff θ α * ‖q - j‖^2 / (2 * ℓ) -
            uZero θ α * inner ℝ z (q - j) / ℓ) ∂μ := rfl
      _ ≤ Real.exp (-(vCoeff θ α - (uZero θ α)^2) * ‖q - j‖^2 / (2 * ℓ)) :=
        GaussianZIntermediate.integral_centered_mgf_bound μ (fun z : E => z)
          hℓ.ne' (q - j) (fun t => (hMGF t).2)
      _ = gaussianKernel (wZero θ α ℓ) q j := hwidth

omit [CompleteSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- At the degenerate reproduction `j=q`, both sides of the conditional-MGF
comparison are exactly one.  This computation remains valid when subsequent
width monotonicity hypotheses are not invoked. -/
theorem intermediateB_mgf_comparison_at_center
    (μ : Measure E) [IsProbabilityMeasure μ] (ℓ θ α : ℝ) (q : E) :
    (∫ z, intermediateB ℓ θ α q z q ∂μ) =
      gaussianKernel (wZero θ α ℓ) q q := by
  simp [intermediateB, tiltedKernel, gaussianKernel]

omit [CompleteSpace E] [BorelSpace E] [SecondCountableTopology E] in
lemma cloudValue_center_eq_cloudLog (ν : Measure E) (w : ℝ) (q : E) :
    LateCloud.cloudValue ν w q q = cloudLog ν w q := by
  simp [LateCloud.cloudValue, LateCloud.negLogPartition,
    LateCloud.partitionIntegral, LateCloud.cloudExponent,
    cloudLog, cloudIntegral, gaussianKernel]

omit [CompleteSpace E] in
lemma measurable_cloudValue_joint (ν : Measure E) [IsProbabilityMeasure ν] (w : ℝ) :
    Measurable (fun p : E × E => LateCloud.cloudValue ν w p.1 p.2) := by
  change Measurable (fun p : E × E =>
    -Real.log (∫ j, Real.exp (LateCloud.cloudExponent w p.1 p.2 j) ∂ν))
  exact (Real.measurable_log.comp (by
    exact (by fun_prop : Measurable (fun p : (E × E) × E =>
      Real.exp (-(‖p.1.1 - p.2‖ ^ 2) / (2 * w) -
        inner ℝ (p.1.2 - p.1.1) (p.1.1 - p.2) / w))).stronglyMeasurable.integral_prod_right'.measurable)).neg

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
lemma integrable_distanceIntegral (ν : Measure E) [IsProbabilityMeasure ν]
    {w : ℝ} (hw : 0 < w) (hsecond : Integrable (fun q : E => ‖q‖ ^ 2) ν) :
    Integrable (fun q => ∫ j, ‖q - j‖ ^ 2 / w ∂ν) ν := by
  have hmajor : Integrable
      (fun q : E => 2 * ((‖q‖ ^ 2 + ∫ j, ‖j‖ ^ 2 ∂ν) / w)) ν :=
    ((hsecond.add (integrable_const (∫ j, ‖j‖ ^ 2 ∂ν))).div_const w).const_mul 2
  apply Integrable.mono' hmajor
  · exact (by fun_prop : StronglyMeasurable
      (fun p : E × E => ‖p.1 - p.2‖ ^ 2 / w)).integral_prod_right'.aestronglyMeasurable
  · filter_upwards [] with q
    have hdist := integrable_norm_sub_sq ν hsecond q
    have hnonneg : 0 ≤ ∫ j, ‖q - j‖ ^ 2 / w ∂ν :=
      integral_nonneg fun j => div_nonneg (sq_nonneg _) hw.le
    rw [Real.norm_of_nonneg hnonneg]
    have hle := distance_integral_le ν hsecond hw q
    calc
      (∫ j, ‖q - j‖ ^ 2 / w ∂ν) =
          2 * (∫ j, ‖q - j‖ ^ 2 / (2 * w) ∂ν) := by
            rw [← integral_const_mul]
            apply integral_congr_ae
            filter_upwards [] with j
            ring
      _ ≤ 2 * ((‖q‖ ^ 2 + ∫ j, ‖j‖ ^ 2 ∂ν) / w) :=
        mul_le_mul_of_nonneg_left hle (by norm_num)

/-- The late-cloud logarithm is jointly integrable from the two raw second
moments: the reproduction second moment and the centered joint output second
moment.  No separate output-fiber log-integrability premise is used. -/
theorem integrable_cloudValue_joint_of_secondMoment
    (ν : Measure E) [IsProbabilityMeasure ν]
    (κ : Kernel E E) [IsMarkovKernel κ]
    {w : ℝ} (hw : 0 < w)
    (hsecond : Integrable (fun q : E => ‖q‖ ^ 2) ν)
    (hdiff : Integrable (fun p : E × E => ‖p.2 - p.1‖ ^ 2) (ν ⊗ₘ κ)) :
    Integrable (fun p : E × E => LateCloud.cloudValue ν w p.1 p.2) (ν ⊗ₘ κ) := by
  let S : E → ℝ := fun q => ∫ j, ‖q - j‖ ^ 2 / w ∂ν
  have hS : Integrable S ν := integrable_distanceIntegral ν hw hsecond
  have hmap : (ν ⊗ₘ κ).map Prod.fst = ν := Measure.fst_compProd ν κ
  have hiff := integrable_map_measure
    (μ := ν ⊗ₘ κ) (f := Prod.fst) (g := S)
    (by rw [hmap]; exact hS.aestronglyMeasurable) measurable_fst.aemeasurable
  rw [hmap] at hiff
  have hSfst : Integrable (fun p : E × E => S p.1) (ν ⊗ₘ κ) := by
    simpa only [Function.comp_def] using hiff.mp hS
  have hmajor : Integrable
      (fun p : E × E => S p.1 + ‖p.2 - p.1‖ ^ 2 / (2 * w)) (ν ⊗ₘ κ) :=
    hSfst.add (hdiff.div_const (2 * w))
  apply hmajor.mono' (measurable_cloudValue_joint ν w).aestronglyMeasurable
  filter_upwards [] with p
  rw [Real.norm_eq_abs]
  exact LateCloud.abs_cloudValue_le hw p.1 p.2
    (integrable_norm_sub_sq ν hsecond p.1)

/-- **Joint-measure late-cloud Jensen comparison.**  The conditional mean and
first-moment assumptions are only needed almost everywhere under the actual
first marginal.  All remaining integrability, including the outer logarithmic
integral, follows from `hsecond` and `hdiff`. -/
theorem integral_cloudValue_le_cloudInformation_of_secondMoment
    (ν : Measure E) [IsProbabilityMeasure ν]
    (κ : Kernel E E) [IsMarkovKernel κ]
    {w : ℝ} (hw : 0 < w)
    (hsecond : Integrable (fun q : E => ‖q‖ ^ 2) ν)
    (hdiff : Integrable (fun p : E × E => ‖p.2 - p.1‖ ^ 2) (ν ⊗ₘ κ))
    (hY : ∀ᵐ q ∂ν, Integrable (fun y : E => y) (κ q))
    (hmean : ∀ᵐ q ∂ν, (∫ y, y ∂κ q) = q) :
    (∫ p : E × E, LateCloud.cloudValue ν w p.1 p.2 ∂(ν ⊗ₘ κ)) ≤
      cloudInformation ν w := by
  have hcint := integrable_cloudValue_joint_of_secondMoment ν κ hw hsecond hdiff
  have hdiffmeas : AEStronglyMeasurable
      (fun p : E × E => ‖p.2 - p.1‖ ^ 2) (ν ⊗ₘ κ) := by fun_prop
  have hY2 : ∀ᵐ q ∂ν, Integrable (fun y : E => ‖y - q‖ ^ 2) (κ q) :=
    ((Measure.integrable_compProd_iff hdiffmeas).mp hdiff).1
  have hnormouter := ((Measure.integrable_compProd_iff
    (measurable_cloudValue_joint ν w).aestronglyMeasurable).mp hcint).2
  have hmeasouter : AEStronglyMeasurable
      (fun q => ∫ y, LateCloud.cloudValue ν w q y ∂κ q) ν :=
    (measurable_cloudValue_joint ν w).stronglyMeasurable.integral_kernel_prod_right'.aestronglyMeasurable
  have houter : Integrable
      (fun q => ∫ y, LateCloud.cloudValue ν w q y ∂κ q) ν := by
    apply Integrable.mono hnormouter hmeasouter
    filter_upwards [] with q
    calc
      ‖∫ y, LateCloud.cloudValue ν w q y ∂κ q‖ ≤
          ∫ y, ‖LateCloud.cloudValue ν w q y‖ ∂κ q :=
        norm_integral_le_integral_norm (fun y : E => LateCloud.cloudValue ν w q y)
      _ = ‖∫ y, ‖LateCloud.cloudValue ν w q y‖ ∂κ q‖ := by
        rw [Real.norm_of_nonneg (integral_nonneg fun y => norm_nonneg _)]
  calc
    (∫ p : E × E, LateCloud.cloudValue ν w p.1 p.2 ∂(ν ⊗ₘ κ)) =
        ∫ q, ∫ y, LateCloud.cloudValue ν w q y ∂κ q ∂ν :=
      Measure.integral_compProd hcint
    _ ≤ ∫ q, cloudLog ν w q ∂ν := by
      apply integral_mono_ae houter (integrable_cloudLog_of_secondMoment ν hw hsecond)
      filter_upwards [hY, hY2, hmean] with q hqY hqY2 hqmean
      rw [← cloudValue_center_eq_cloudLog, LateCloud.cloudValue_at_center]
      exact LateCloud.integral_cloudValue_le_center_of_second_moments hw q
        (fun y : E => y) hqY hqY2 (integrable_norm_sub_sq ν hsecond q) hqmean
    _ = cloudInformation ν w := rfl

/-- A centered joint second moment supplies the conditional first moments
needed by Bochner Jensen, almost everywhere under the first marginal. -/
theorem ae_integrable_id_of_joint_centered_secondMoment
    (ν : Measure E) [IsProbabilityMeasure ν]
    (κ : Kernel E E) [IsMarkovKernel κ]
    (hdiff : Integrable (fun p : E × E => ‖p.2 - p.1‖ ^ 2) (ν ⊗ₘ κ)) :
    ∀ᵐ q ∂ν, Integrable (fun y : E => y) (κ q) := by
  have hdiffmeas : AEStronglyMeasurable
      (fun p : E × E => ‖p.2 - p.1‖ ^ 2) (ν ⊗ₘ κ) := by fun_prop
  have hY2 : ∀ᵐ q ∂ν, Integrable (fun y : E => ‖y - q‖ ^ 2) (κ q) :=
    ((Measure.integrable_compProd_iff hdiffmeas).mp hdiff).1
  filter_upwards [hY2] with q hq
  have hn : Integrable (fun y : E => ‖y - q‖) (κ q) :=
    LateCloud.integrable_norm_of_integrable_sq (V := fun y : E => y - q)
      (by fun_prop) hq
  have hsub : Integrable (fun y : E => y - q) (κ q) :=
    (integrable_norm_iff (by fun_prop)).mp hn
  have heq : (fun y : E => y) = (fun y : E => y - q) + (fun _ : E => q) := by
    funext y
    simp
  rw [heq]
  exact hsub.add (integrable_const q)

/-- Raw-moment form of the joint late-cloud comparison: only the genuine
conditional center identity is assumed in addition to second moments. -/
theorem integral_cloudValue_le_cloudInformation_of_raw_moments
    (ν : Measure E) [IsProbabilityMeasure ν]
    (κ : Kernel E E) [IsMarkovKernel κ]
    {w : ℝ} (hw : 0 < w)
    (hsecond : Integrable (fun q : E => ‖q‖ ^ 2) ν)
    (hdiff : Integrable (fun p : E × E => ‖p.2 - p.1‖ ^ 2) (ν ⊗ₘ κ))
    (hmean : ∀ᵐ q ∂ν, (∫ y, y ∂κ q) = q) :
    (∫ p : E × E, LateCloud.cloudValue ν w p.1 p.2 ∂(ν ⊗ₘ κ)) ≤
      cloudInformation ν w :=
  integral_cloudValue_le_cloudInformation_of_secondMoment ν κ hw hsecond hdiff
    (ae_integrable_id_of_joint_centered_secondMoment ν κ hdiff) hmean

/-- The same comparison at the manuscript's physical width
`P_V + a⁻² + P₂'`.  The hypothesis `a ≠ 0` is essential: no statement is
made by formally evaluating the reciprocal at zero. -/
theorem integral_cloudValue_le_cloudInformation_physicalWidth
    (ν : Measure E) [IsProbabilityMeasure ν]
    (κ : Kernel E E) [IsMarkovKernel κ]
    {PV a P2' : ℝ} (ha : a ≠ 0) (hPV : 0 ≤ PV) (hP2' : 0 ≤ P2')
    (hsecond : Integrable (fun q : E => ‖q‖ ^ 2) ν)
    (hdiff : Integrable (fun p : E × E => ‖p.2 - p.1‖ ^ 2) (ν ⊗ₘ κ))
    (hmean : ∀ᵐ q ∂ν, (∫ y, y ∂κ q) = q) :
    (∫ p : E × E,
      LateCloud.cloudValue ν (physicalWidth PV a P2') p.1 p.2 ∂(ν ⊗ₘ κ)) ≤
        cloudInformation ν (physicalWidth PV a P2') :=
  integral_cloudValue_le_cloudInformation_of_raw_moments ν κ
    (physicalWidth_pos ha hPV hP2') hsecond hdiff hmean

/-- An atomic reproduction law is also covered: its cloud bound vanishes even
when the ambient space is nontrivial. -/
theorem integral_cloudValue_le_zero_dirac [MeasurableSingletonClass E]
    (a : E) (κ : Kernel E E) [IsMarkovKernel κ]
    {w : ℝ} (hw : 0 < w)
    (hsecond : Integrable (fun q : E => ‖q‖ ^ 2) (Measure.dirac a))
    (hdiff : Integrable (fun p : E × E => ‖p.2 - p.1‖ ^ 2)
      ((Measure.dirac a) ⊗ₘ κ))
    (hmean : ∀ᵐ q ∂(Measure.dirac a), (∫ y, y ∂κ q) = q) :
    (∫ p : E × E, LateCloud.cloudValue (Measure.dirac a) w p.1 p.2 ∂
      ((Measure.dirac a) ⊗ₘ κ)) ≤ 0 := by
  rw [← cloudInformation_dirac w a]
  exact integral_cloudValue_le_cloudInformation_of_raw_moments
    (Measure.dirac a) κ hw hsecond hdiff hmean

/-- Zero-dimensional/singleton state spaces are not vacuous: the raw-moment
comparison applies and its cloud bound is exactly zero. -/
theorem integral_cloudValue_le_zero_of_unique [Unique E]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (κ : Kernel E E) [IsMarkovKernel κ]
    {w : ℝ} (hw : 0 < w)
    (hsecond : Integrable (fun q : E => ‖q‖ ^ 2) ν)
    (hdiff : Integrable (fun p : E × E => ‖p.2 - p.1‖ ^ 2) (ν ⊗ₘ κ))
    (hmean : ∀ᵐ q ∂ν, (∫ y, y ∂κ q) = q) :
    (∫ p : E × E, LateCloud.cloudValue ν w p.1 p.2 ∂(ν ⊗ₘ κ)) ≤ 0 := by
  rw [← cloudInformation_of_unique ν w]
  exact integral_cloudValue_le_cloudInformation_of_raw_moments ν κ hw hsecond hdiff hmean

#print axioms GaussianZ.Analysis.Intermediate.integrable_and_intermediateB_mgf_bound
#print axioms GaussianZ.Analysis.Intermediate.intermediateB_mgf_comparison_at_center
#print axioms GaussianZ.Analysis.Intermediate.cloudValue_center_eq_cloudLog
#print axioms GaussianZ.Analysis.Intermediate.measurable_cloudValue_joint
#print axioms GaussianZ.Analysis.Intermediate.integrable_distanceIntegral
#print axioms GaussianZ.Analysis.Intermediate.integrable_cloudValue_joint_of_secondMoment
#print axioms GaussianZ.Analysis.Intermediate.integral_cloudValue_le_cloudInformation_of_secondMoment
#print axioms GaussianZ.Analysis.Intermediate.ae_integrable_id_of_joint_centered_secondMoment
#print axioms GaussianZ.Analysis.Intermediate.integral_cloudValue_le_cloudInformation_of_raw_moments
#print axioms GaussianZ.Analysis.Intermediate.integral_cloudValue_le_cloudInformation_physicalWidth
#print axioms GaussianZ.Analysis.Intermediate.integral_cloudValue_le_zero_dirac
#print axioms GaussianZ.Analysis.Intermediate.integral_cloudValue_le_zero_of_unique

end
end GaussianZ.Analysis.Intermediate
