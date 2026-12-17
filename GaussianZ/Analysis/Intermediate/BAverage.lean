import GaussianZ.Analysis.Intermediate.LateCloud
import GaussianZ.Analysis.Intermediate

/-!
# Conditional averaging of the intermediate-B logarithm

This file develops the Fubini/Jensen step from the pointwise conditional MGF
bound.  All logarithmic integrability is derived from second moments.
-/

namespace GaussianZ.Analysis.Intermediate

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- The upper logarithmic majorant of `tiltedLog` is integrable along an
output law as soon as the reference and output have finite second moments. -/
theorem integrable_tiltedLog_upper_of_secondMoment
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {ℓ : ℝ} (hℓ : 0 < ℓ) (c d : ℝ) (q : E)
    (hsecond : Integrable (fun j : E => ‖j‖ ^ 2) ν)
    (hZ2 : Integrable (fun z : E => ‖z‖ ^ 2) μ) :
    Integrable (fun z : E => ∫ j,
      (c * ‖q - j‖ ^ 2 / (2 * ℓ) + d * inner ℝ z (q - j) / ℓ) ∂ν) μ := by
  have hdist := integrable_norm_sub_sq ν hsecond q
  have hnorm : Integrable (fun j : E => ‖q - j‖) ν :=
    LateCloud.integrable_norm_of_integrable_sq (V := fun j : E => q - j)
      (by fun_prop) hdist
  have hZ1 : Integrable (fun z : E => ‖z‖) μ :=
    LateCloud.integrable_norm_of_integrable_sq (V := fun z : E => z)
      (by fun_prop) hZ2
  let A : ℝ := ∫ j, |c| * ‖q - j‖ ^ 2 / (2 * ℓ) ∂ν
  let B : ℝ := ∫ j, |d| * ‖q - j‖ / ℓ ∂ν
  have hAint : Integrable (fun j : E => |c| * ‖q - j‖ ^ 2 / (2 * ℓ)) ν :=
    (hdist.const_mul |c|).div_const (2 * ℓ)
  have hBint : Integrable (fun j : E => |d| * ‖q - j‖ / ℓ) ν :=
    (hnorm.const_mul |d|).div_const ℓ
  have hmajor : Integrable (fun z : E => A + ‖z‖ * B) μ :=
    (integrable_const A).add (hZ1.mul_const B)
  apply hmajor.mono'
  · exact (by fun_prop : StronglyMeasurable (fun p : E × E =>
      c * ‖q - p.2‖ ^ 2 / (2 * ℓ) +
        d * inner ℝ p.1 (q - p.2) / ℓ)).integral_prod_right'.aestronglyMeasurable
  · filter_upwards [] with z
    rw [Real.norm_eq_abs]
    have hinner := integrable_inner_of_secondMoment ν hsecond q z
    have hFint : Integrable (fun j : E =>
        c * ‖q - j‖ ^ 2 / (2 * ℓ) + d * inner ℝ z (q - j) / ℓ) ν :=
      ((hdist.const_mul c).div_const (2 * ℓ)).add ((hinner.const_mul d).div_const ℓ)
    have hmajorint : Integrable (fun j : E =>
        |c| * ‖q - j‖ ^ 2 / (2 * ℓ) + ‖z‖ * (|d| * ‖q - j‖ / ℓ)) ν :=
      hAint.add (hBint.const_mul ‖z‖)
    calc
      |∫ j, (c * ‖q - j‖ ^ 2 / (2 * ℓ) + d * inner ℝ z (q - j) / ℓ) ∂ν| ≤
          ∫ j, |c * ‖q - j‖ ^ 2 / (2 * ℓ) + d * inner ℝ z (q - j) / ℓ| ∂ν :=
        abs_integral_le_integral_abs
      _ ≤ ∫ j, (|c| * ‖q - j‖ ^ 2 / (2 * ℓ) +
          ‖z‖ * (|d| * ‖q - j‖ / ℓ)) ∂ν := by
        apply integral_mono hFint.abs hmajorint
        intro j
        calc
          |c * ‖q - j‖ ^ 2 / (2 * ℓ) + d * inner ℝ z (q - j) / ℓ| ≤
              |c * ‖q - j‖ ^ 2 / (2 * ℓ)| + |d * inner ℝ z (q - j) / ℓ| :=
            abs_add_le _ _
          _ = |c| * ‖q - j‖ ^ 2 / (2 * ℓ) +
              |d| * |inner ℝ z (q - j)| / ℓ := by
            simp [abs_div, abs_mul, abs_of_pos hℓ, abs_of_nonneg (sq_nonneg ‖q - j‖)]
          _ ≤ |c| * ‖q - j‖ ^ 2 / (2 * ℓ) +
              |d| * (‖z‖ * ‖q - j‖) / ℓ := by
            gcongr
            exact abs_real_inner_le_norm _ _
          _ = |c| * ‖q - j‖ ^ 2 / (2 * ℓ) +
              ‖z‖ * (|d| * ‖q - j‖ / ℓ) := by ring
      _ = A + ‖z‖ * B := by
        rw [integral_add hAint (hBint.const_mul ‖z‖), integral_const_mul]

omit [CompleteSpace E] in
/-- Product-measure integrability of intermediate B under the actual
conditional-MGF hypothesis and the exact source width domain. -/
theorem integrable_intermediateB_prod_of_source
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {θ α ℓ w : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hα : 0 ≤ α) (hℓ : 0 < ℓ) (hw : 0 < w)
    (h : 4 * α * (ℓ * (1 - θ)^2 + w * θ) ≤ (1 - θ) * (w - 4 * ℓ))
    (hMGF : OUModel.HasSubgaussianMGF μ ℓ) (q : E) :
    Integrable (fun p : E × E => intermediateB ℓ θ α q p.1 p.2) (μ.prod ν) := by
  have hmeas : AEStronglyMeasurable
      (fun p : E × E => intermediateB ℓ θ α q p.1 p.2) (μ.prod ν) := by
    unfold intermediateB tiltedKernel
    fun_prop
  apply (integrable_prod_iff' hmeas).2
  constructor
  · filter_upwards [] with j
    exact (integrable_and_intermediateB_mgf_bound μ
      hθ0 hθ1 hα hℓ hw h hMGF q j).1
  · have hw0 : 0 < wZero θ α ℓ :=
      wZero_pos_of_source_hypothesis hθ0 hθ1 hα hℓ hw h
    apply (integrable_gaussianKernel ν hw0 q).mono'
    · exact (by fun_prop : StronglyMeasurable (fun p : E × E =>
        ‖Real.exp (-vCoeff θ α * ‖q - p.2‖ ^ 2 / (2 * ℓ) -
          uZero θ α * inner ℝ p.1 (q - p.2) / ℓ)‖)).integral_prod_left'.aestronglyMeasurable
    · filter_upwards [] with j
      rw [Real.norm_of_nonneg (integral_nonneg fun z => norm_nonneg _)]
      calc
        (∫ z, ‖intermediateB ℓ θ α q z j‖ ∂μ) =
            ∫ z, intermediateB ℓ θ α q z j ∂μ := by
          apply integral_congr_ae
          filter_upwards [] with z
          exact Real.norm_of_nonneg (intermediateB_pos ℓ θ α q z j).le
        _ ≤ gaussianKernel (wZero θ α ℓ) q j :=
          (integrable_and_intermediateB_mgf_bound μ
            hθ0 hθ1 hα hℓ hw h hMGF q j).2

omit [CompleteSpace E] in
/-- Joint measurability of the tilted logarithm in its output variable. -/
lemma measurable_tiltedLog_right (ν : Measure E) [IsProbabilityMeasure ν]
    (ℓ c d : ℝ) (q : E) :
    Measurable (fun z => tiltedLog ν ℓ c d q z) := by
  change Measurable (fun z : E => -Real.log
    (∫ j, Real.exp (-c * ‖q - j‖ ^ 2 / (2 * ℓ) -
      d * inner ℝ z (q - j) / ℓ) ∂ν))
  exact (Real.measurable_log.comp (by
    exact (by fun_prop : Measurable (fun p : E × E =>
      Real.exp (-c * ‖q - p.2‖ ^ 2 / (2 * ℓ) -
        d * inner ℝ p.1 (q - p.2) / ℓ))).stronglyMeasurable.integral_prod_right'.measurable)).neg

/-- Output integrability of the complete tilted logarithm, combining the
public two-sided bounds with the preceding upper-majorant estimate. -/
theorem integrable_tiltedLog_output_of_secondMoment
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {ℓ c : ℝ} (hℓ : 0 < ℓ) (hc : 0 < c) (d : ℝ) (q : E)
    (hsecond : Integrable (fun j : E => ‖j‖ ^ 2) ν)
    (hZ2 : Integrable (fun z : E => ‖z‖ ^ 2) μ) :
    Integrable (fun z => tiltedLog ν ℓ c d q z) μ := by
  apply integrable_tiltedLog_of_outer_bounds μ (fun _ : E => q) (fun z : E => z)
    ν ℓ c d
  · exact (measurable_tiltedLog_right ν ℓ c d q).aestronglyMeasurable
  · exact (hZ2.const_mul (-d ^ 2)).div_const (2 * c * ℓ)
  · exact integrable_tiltedLog_upper_of_secondMoment μ ν hℓ c d q hsecond hZ2
  · filter_upwards [] with z
    exact tiltedLog_bounds ν hℓ hc hsecond q z

omit [CompleteSpace E] in
/-- Joint measurability of the tilted logarithm in both the reproduction and
output variables. -/
lemma measurable_tiltedLog_joint (ν : Measure E) [IsProbabilityMeasure ν]
    (ℓ c d : ℝ) :
    Measurable (fun p : E × E => tiltedLog ν ℓ c d p.1 p.2) := by
  change Measurable (fun p : E × E => -Real.log
    (∫ j, Real.exp (-c * ‖p.1 - j‖ ^ 2 / (2 * ℓ) -
      d * inner ℝ p.2 (p.1 - j) / ℓ) ∂ν))
  exact (Real.measurable_log.comp (by
    exact (by fun_prop : Measurable (fun p : (E × E) × E =>
      Real.exp (-c * ‖p.1.1 - p.2‖ ^ 2 / (2 * ℓ) -
        d * inner ℝ p.1.2 (p.1.1 - p.2) / ℓ))).stronglyMeasurable.integral_prod_right'.measurable)).neg

omit [CompleteSpace E] in
/-- Joint integrability of the tilted-log upper majorant on the actual centered
output composition product.  Young's inequality avoids any product-moment or
independence assumption between the reproduction and output. -/
theorem integrable_tiltedLog_upper_compProd_of_secondMoment
    (ν : Measure E) [IsProbabilityMeasure ν]
    (κ : Kernel E E) [IsMarkovKernel κ]
    {ℓ : ℝ} (hℓ : 0 < ℓ) (c d : ℝ)
    (hsecond : Integrable (fun j : E => ‖j‖ ^ 2) ν)
    (hZ2 : Integrable (fun p : E × E => ‖p.2‖ ^ 2) (ν ⊗ₘ κ)) :
    Integrable (fun p : E × E => ∫ j,
      (c * ‖p.1 - j‖ ^ 2 / (2 * ℓ) +
        d * inner ℝ p.2 (p.1 - j) / ℓ) ∂ν) (ν ⊗ₘ κ) := by
  let D : E → ℝ := fun q => ∫ j, ‖q - j‖ ^ 2 ∂ν
  let F : E → ℝ := fun q => (|c| + |d|) / (2 * ℓ) * D q
  have hD : Integrable D ν := by
    simpa only [D, div_one] using
      (integrable_distanceIntegral ν (w := 1) zero_lt_one hsecond)
  have hF : Integrable F ν := hD.const_mul ((|c| + |d|) / (2 * ℓ))
  have hmap : (ν ⊗ₘ κ).map Prod.fst = ν := Measure.fst_compProd ν κ
  have hiff := integrable_map_measure
    (μ := ν ⊗ₘ κ) (f := Prod.fst) (g := F)
    (by rw [hmap]; exact hF.aestronglyMeasurable) measurable_fst.aemeasurable
  rw [hmap] at hiff
  have hFfst : Integrable (fun p : E × E => F p.1) (ν ⊗ₘ κ) := by
    simpa only [Function.comp_def] using hiff.mp hF
  have hmajor : Integrable
      (fun p : E × E => F p.1 + |d| / (2 * ℓ) * ‖p.2‖ ^ 2) (ν ⊗ₘ κ) :=
    hFfst.add (hZ2.const_mul (|d| / (2 * ℓ)))
  apply hmajor.mono'
  · exact (by fun_prop : StronglyMeasurable (fun p : (E × E) × E =>
      c * ‖p.1.1 - p.2‖ ^ 2 / (2 * ℓ) +
        d * inner ℝ p.1.2 (p.1.1 - p.2) / ℓ)).integral_prod_right'.aestronglyMeasurable
  · filter_upwards [] with p
    rw [Real.norm_eq_abs]
    have hdist := integrable_norm_sub_sq ν hsecond p.1
    have hinner := integrable_inner_of_secondMoment ν hsecond p.1 p.2
    have hFint : Integrable (fun j : E =>
        c * ‖p.1 - j‖ ^ 2 / (2 * ℓ) + d * inner ℝ p.2 (p.1 - j) / ℓ) ν :=
      ((hdist.const_mul c).div_const (2 * ℓ)).add ((hinner.const_mul d).div_const ℓ)
    have hmajorint : Integrable (fun j : E =>
        |c| / (2 * ℓ) * ‖p.1 - j‖ ^ 2 +
          |d| / (2 * ℓ) * (‖p.2‖ ^ 2 + ‖p.1 - j‖ ^ 2)) ν :=
      ((hdist.const_mul (|c| / (2 * ℓ)))).add
        (((integrable_const (‖p.2‖ ^ 2)).add hdist).const_mul (|d| / (2 * ℓ)))
    calc
      |∫ j, (c * ‖p.1 - j‖ ^ 2 / (2 * ℓ) + d * inner ℝ p.2 (p.1 - j) / ℓ) ∂ν| ≤
          ∫ j, |c * ‖p.1 - j‖ ^ 2 / (2 * ℓ) + d * inner ℝ p.2 (p.1 - j) / ℓ| ∂ν :=
        abs_integral_le_integral_abs
      _ ≤ ∫ j, (|c| / (2 * ℓ) * ‖p.1 - j‖ ^ 2 +
          |d| / (2 * ℓ) * (‖p.2‖ ^ 2 + ‖p.1 - j‖ ^ 2)) ∂ν := by
        apply integral_mono hFint.abs hmajorint
        intro j
        calc
          |c * ‖p.1 - j‖ ^ 2 / (2 * ℓ) + d * inner ℝ p.2 (p.1 - j) / ℓ| ≤
              |c * ‖p.1 - j‖ ^ 2 / (2 * ℓ)| + |d * inner ℝ p.2 (p.1 - j) / ℓ| :=
            abs_add_le _ _
          _ = |c| / (2 * ℓ) * ‖p.1 - j‖ ^ 2 +
              |d| / ℓ * |inner ℝ p.2 (p.1 - j)| := by
            simp [abs_div, abs_mul, abs_of_pos hℓ,
              abs_of_nonneg (sq_nonneg ‖p.1 - j‖)] ; ring
          _ ≤ |c| / (2 * ℓ) * ‖p.1 - j‖ ^ 2 +
              |d| / ℓ * (‖p.2‖ * ‖p.1 - j‖) := by
            gcongr
            exact abs_real_inner_le_norm _ _
          _ ≤ |c| / (2 * ℓ) * ‖p.1 - j‖ ^ 2 +
              |d| / (2 * ℓ) * (‖p.2‖ ^ 2 + ‖p.1 - j‖ ^ 2) := by
            have hy : ‖p.2‖ * ‖p.1 - j‖ ≤ (‖p.2‖ ^ 2 + ‖p.1 - j‖ ^ 2) / 2 := by
              nlinarith [sq_nonneg (‖p.2‖ - ‖p.1 - j‖)]
            have hc : 0 ≤ |d| / ℓ := div_nonneg (abs_nonneg d) hℓ.le
            have hmul := mul_le_mul_of_nonneg_left hy hc
            ring_nf at hmul ⊢
            linarith
      _ = F p.1 + |d| / (2 * ℓ) * ‖p.2‖ ^ 2 := by
        have hA : Integrable (fun j : E => |c| / (2 * ℓ) * ‖p.1 - j‖ ^ 2) ν :=
          hdist.const_mul (|c| / (2 * ℓ))
        have hS : Integrable (fun j : E => ‖p.2‖ ^ 2 + ‖p.1 - j‖ ^ 2) ν :=
          (integrable_const (‖p.2‖ ^ 2)).add hdist
        have hB : Integrable (fun j : E =>
            |d| / (2 * ℓ) * (‖p.2‖ ^ 2 + ‖p.1 - j‖ ^ 2)) ν :=
          hS.const_mul (|d| / (2 * ℓ))
        rw [integral_add hA hB, integral_const_mul, integral_const_mul,
          integral_add (integrable_const (‖p.2‖ ^ 2)) hdist, integral_const]
        simp [F, D] ; ring

omit [CompleteSpace E] in
/-- Joint output integrability of the tilted logarithm on the actual centered
composition-product law. -/
theorem integrable_tiltedLog_compProd_of_secondMoment
    (ν : Measure E) [IsProbabilityMeasure ν]
    (κ : Kernel E E) [IsMarkovKernel κ]
    {ℓ c : ℝ} (hℓ : 0 < ℓ) (hc : 0 < c) (d : ℝ)
    (hsecond : Integrable (fun j : E => ‖j‖ ^ 2) ν)
    (hZ2 : Integrable (fun p : E × E => ‖p.2‖ ^ 2) (ν ⊗ₘ κ)) :
    Integrable (fun p : E × E => tiltedLog ν ℓ c d p.1 p.2) (ν ⊗ₘ κ) := by
  apply integrable_tiltedLog_of_outer_bounds (ν ⊗ₘ κ) Prod.fst Prod.snd ν ℓ c d
  · exact (measurable_tiltedLog_joint ν ℓ c d).aestronglyMeasurable
  · exact (hZ2.const_mul (-d ^ 2)).div_const (2 * c * ℓ)
  · exact integrable_tiltedLog_upper_compProd_of_secondMoment ν κ hℓ c d hsecond hZ2
  · filter_upwards [] with p
    exact tiltedLog_bounds ν hℓ hc hsecond p.1 p.2

/-- **Conditional-MGF/Jensen comparison for intermediate B.**  The statement
uses the actual conditional output law and the exact `wZero` cloud.  Both
Fubini integrability and logarithmic integrability are proved from the MGF and
second-moment hypotheses. -/
theorem cloudLog_le_integral_tiltedLog_intermediateB
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {θ α ℓ w : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hα : 0 ≤ α) (hℓ : 0 < ℓ) (hw : 0 < w)
    (h : 4 * α * (ℓ * (1 - θ)^2 + w * θ) ≤ (1 - θ) * (w - 4 * ℓ))
    (hsecond : Integrable (fun j : E => ‖j‖ ^ 2) ν)
    (hZ2 : Integrable (fun z : E => ‖z‖ ^ 2) μ)
    (hMGF : OUModel.HasSubgaussianMGF μ ℓ) (q : E) :
    cloudLog ν (wZero θ α ℓ) q ≤
      ∫ z, tiltedLog ν ℓ (vCoeff θ α) (uZero θ α) q z ∂μ := by
  have hv : 0 < vCoeff θ α := v_pos_of_source_hypothesis hθ0 hθ1 hα hℓ hw h
  have hw0 : 0 < wZero θ α ℓ := wZero_pos_of_source_hypothesis hθ0 hθ1 hα hℓ hw h
  have hBjoint := integrable_intermediateB_prod_of_source μ ν
    hθ0 hθ1 hα hℓ hw h hMGF q
  have hBint : Integrable
      (fun z => tiltedIntegral ν ℓ (vCoeff θ α) (uZero θ α) q z) μ := by
    exact hBjoint.integral_prod_left
  have hlogneg := integrable_tiltedLog_output_of_secondMoment μ ν
    hℓ hv (uZero θ α) q hsecond hZ2
  have hlogplain : Integrable
      (fun z => Real.log (tiltedIntegral ν ℓ (vCoeff θ α) (uZero θ α) q z)) μ := by
    have heq : (fun z => Real.log (tiltedIntegral ν ℓ (vCoeff θ α) (uZero θ α) q z)) =
        -(fun z => tiltedLog ν ℓ (vCoeff θ α) (uZero θ α) q z) := by
      funext z
      simp [tiltedLog]
    rw [heq]
    exact hlogneg.neg
  have hfpos : ∀ z, 0 < tiltedIntegral ν ℓ (vCoeff θ α) (uZero θ α) q z :=
    fun z => tiltedIntegral_pos ν hℓ hv q z
  have hsupp : Function.support
      (fun z => tiltedIntegral ν ℓ (vCoeff θ α) (uZero θ α) q z) = Set.univ :=
    Set.eq_univ_of_forall fun z => (hfpos z).ne'
  have hm : 0 < ∫ z, tiltedIntegral ν ℓ (vCoeff θ α) (uZero θ α) q z ∂μ :=
    (integral_pos_iff_support_of_nonneg (fun z => (hfpos z).le) hBint).2 (by
      rw [hsupp]
      simp)
  have hfubini :
      (∫ z, tiltedIntegral ν ℓ (vCoeff θ α) (uZero θ α) q z ∂μ) =
        ∫ j, ∫ z, intermediateB ℓ θ α q z j ∂μ ∂ν := by
    calc
      (∫ z, tiltedIntegral ν ℓ (vCoeff θ α) (uZero θ α) q z ∂μ) =
          ∫ p : E × E, intermediateB ℓ θ α q p.1 p.2 ∂(μ.prod ν) :=
        (integral_prod _ hBjoint).symm
      _ = ∫ j, ∫ z, intermediateB ℓ θ α q z j ∂μ ∂ν :=
        integral_prod_symm _ hBjoint
  have hint_le :
      (∫ z, tiltedIntegral ν ℓ (vCoeff θ α) (uZero θ α) q z ∂μ) ≤
        cloudIntegral ν (wZero θ α ℓ) q := by
    calc
      (∫ z, tiltedIntegral ν ℓ (vCoeff θ α) (uZero θ α) q z ∂μ) =
          ∫ j, ∫ z, intermediateB ℓ θ α q z j ∂μ ∂ν := hfubini
      _ ≤ ∫ j, gaussianKernel (wZero θ α ℓ) q j ∂ν := by
        exact integral_mono hBjoint.integral_prod_right
          (integrable_gaussianKernel ν hw0 q) (fun j =>
            (integrable_and_intermediateB_mgf_bound μ
              hθ0 hθ1 hα hℓ hw h hMGF q j).2)
      _ = cloudIntegral ν (wZero θ α ℓ) q := rfl
  have hcloud : cloudLog ν (wZero θ α ℓ) q ≤
      -Real.log (∫ z, tiltedIntegral ν ℓ (vCoeff θ α) (uZero θ α) q z ∂μ) := by
    exact neg_le_neg (Real.log_le_log hm hint_le)
  exact hcloud.trans (neg_log_integral_le_integral_neg_log μ _
    hfpos hBint hlogplain hm)

omit [CompleteSpace E] in
/-- Integration of the fixed-fiber Hölder comparison on the actual joint law.
Joint A, B, and post-noise logarithms are all integrable from the same two
second moments. -/
theorem weighted_AB_log_le_integral_postNoiseLog
    (ν : Measure E) [IsProbabilityMeasure ν]
    (κ : Kernel E E) [IsMarkovKernel κ]
    {θ α ℓ w : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hα : 0 ≤ α) (hℓ : 0 < ℓ) (hw : 0 < w)
    (h : 4 * α * (ℓ * (1 - θ)^2 + w * θ) ≤ (1 - θ) * (w - 4 * ℓ))
    (hsecond : Integrable (fun j : E => ‖j‖ ^ 2) ν)
    (hZ2 : Integrable (fun p : E × E => ‖p.2‖ ^ 2) (ν ⊗ₘ κ)) :
    θ * (∫ p : E × E, tiltedLog ν ℓ 1 1 p.1 p.2 ∂(ν ⊗ₘ κ)) +
        (1 - θ) * (∫ p : E × E,
          tiltedLog ν ℓ (vCoeff θ α) (uZero θ α) p.1 p.2 ∂(ν ⊗ₘ κ)) ≤
      ∫ p : E × E, tiltedLog ν ℓ (rStar θ α - α * (rStar θ α)^2)
        (rStar θ α) p.1 p.2 ∂(ν ⊗ₘ κ) := by
  have hv : 0 < vCoeff θ α := v_pos_of_source_hypothesis hθ0 hθ1 hα hℓ hw h
  have hr : 0 < rStar θ α - α * (rStar θ α)^2 :=
    r_sub_alpha_r_sq_pos_of_source_hypothesis hθ0 hθ1 hα hℓ hw h
  have hlogA := integrable_tiltedLog_compProd_of_secondMoment ν κ
    hℓ zero_lt_one 1 hsecond hZ2
  have hlogB := integrable_tiltedLog_compProd_of_secondMoment ν κ
    hℓ hv (uZero θ α) hsecond hZ2
  have hlogPost := integrable_tiltedLog_compProd_of_secondMoment ν κ
    hℓ hr (rStar θ α) hsecond hZ2
  calc
    θ * (∫ p : E × E, tiltedLog ν ℓ 1 1 p.1 p.2 ∂(ν ⊗ₘ κ)) +
        (1 - θ) * (∫ p : E × E,
          tiltedLog ν ℓ (vCoeff θ α) (uZero θ α) p.1 p.2 ∂(ν ⊗ₘ κ)) =
      ∫ p : E × E, (θ * tiltedLog ν ℓ 1 1 p.1 p.2 +
        (1 - θ) * tiltedLog ν ℓ (vCoeff θ α) (uZero θ α) p.1 p.2) ∂(ν ⊗ₘ κ) := by
      rw [integral_add (hlogA.const_mul θ) (hlogB.const_mul (1 - θ)),
        integral_const_mul, integral_const_mul]
    _ ≤ ∫ p : E × E, tiltedLog ν ℓ (rStar θ α - α * (rStar θ α)^2)
        (rStar θ α) p.1 p.2 ∂(ν ⊗ₘ κ) := by
      apply integral_mono ((hlogA.const_mul θ).add (hlogB.const_mul (1 - θ))) hlogPost
      intro p
      have hp := neg_log_postNoise_comparison ν hθ0 hθ1 hα hℓ hw h p.1 p.2
      change θ * (-Real.log (∫ j, intermediateA ℓ p.1 p.2 j ∂ν)) +
        (1 - θ) * (-Real.log (∫ j, intermediateB ℓ θ α p.1 p.2 j ∂ν)) ≤
          -Real.log (∫ j, postNoiseKernel ℓ θ α p.1 p.2 j ∂ν)
      convert hp using 1 ; ring

/-- Full averaged intermediate-B comparison on the genuine joint law.  The
second coordinate is the centered output appearing in `intermediateB`; no
product law between that output and `q` is imposed. -/
theorem cloudInformation_le_integral_tiltedLog_intermediateB
    (ν : Measure E) [IsProbabilityMeasure ν]
    (κ : Kernel E E) [IsMarkovKernel κ]
    {θ α ℓ w : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hα : 0 ≤ α) (hℓ : 0 < ℓ) (hw : 0 < w)
    (h : 4 * α * (ℓ * (1 - θ)^2 + w * θ) ≤ (1 - θ) * (w - 4 * ℓ))
    (hsecond : Integrable (fun j : E => ‖j‖ ^ 2) ν)
    (hZ2 : Integrable (fun p : E × E => ‖p.2‖ ^ 2) (ν ⊗ₘ κ))
    (hMGF : ∀ᵐ q ∂ν, OUModel.HasSubgaussianMGF (κ q) ℓ) :
    cloudInformation ν (wZero θ α ℓ) ≤
      ∫ p : E × E, tiltedLog ν ℓ (vCoeff θ α) (uZero θ α) p.1 p.2 ∂(ν ⊗ₘ κ) := by
  have hv : 0 < vCoeff θ α := v_pos_of_source_hypothesis hθ0 hθ1 hα hℓ hw h
  have hw0 : 0 < wZero θ α ℓ := wZero_pos_of_source_hypothesis hθ0 hθ1 hα hℓ hw h
  have hZ2meas : AEStronglyMeasurable (fun p : E × E => ‖p.2‖ ^ 2) (ν ⊗ₘ κ) := by
    fun_prop
  have hZ2fiber : ∀ᵐ q ∂ν, Integrable (fun z : E => ‖z‖ ^ 2) (κ q) :=
    ((Measure.integrable_compProd_iff hZ2meas).mp hZ2).1
  have hlogjoint := integrable_tiltedLog_compProd_of_secondMoment ν κ
    hℓ hv (uZero θ α) hsecond hZ2
  have hnormouter := ((Measure.integrable_compProd_iff
    (measurable_tiltedLog_joint ν ℓ (vCoeff θ α) (uZero θ α)).aestronglyMeasurable).mp
      hlogjoint).2
  have hmeasouter : AEStronglyMeasurable
      (fun q => ∫ z, tiltedLog ν ℓ (vCoeff θ α) (uZero θ α) q z ∂κ q) ν :=
    (measurable_tiltedLog_joint ν ℓ (vCoeff θ α)
      (uZero θ α)).stronglyMeasurable.integral_kernel_prod_right'.aestronglyMeasurable
  have houter : Integrable
      (fun q => ∫ z, tiltedLog ν ℓ (vCoeff θ α) (uZero θ α) q z ∂κ q) ν := by
    apply Integrable.mono hnormouter hmeasouter
    filter_upwards [] with q
    calc
      ‖∫ z, tiltedLog ν ℓ (vCoeff θ α) (uZero θ α) q z ∂κ q‖ ≤
          ∫ z, ‖tiltedLog ν ℓ (vCoeff θ α) (uZero θ α) q z‖ ∂κ q :=
        norm_integral_le_integral_norm _
      _ = ‖∫ z, ‖tiltedLog ν ℓ (vCoeff θ α) (uZero θ α) q z‖ ∂κ q‖ := by
        rw [Real.norm_of_nonneg (integral_nonneg fun z => norm_nonneg _)]
  calc
    cloudInformation ν (wZero θ α ℓ) = ∫ q, cloudLog ν (wZero θ α ℓ) q ∂ν := rfl
    _ ≤ ∫ q, ∫ z, tiltedLog ν ℓ (vCoeff θ α) (uZero θ α) q z ∂κ q ∂ν := by
      apply integral_mono_ae (integrable_cloudLog_of_secondMoment ν hw0 hsecond) houter
      filter_upwards [hMGF, hZ2fiber] with q hqMGF hqZ2
      exact cloudLog_le_integral_tiltedLog_intermediateB (κ q) ν
        hθ0 hθ1 hα hℓ hw h hsecond hqZ2 hqMGF q
    _ = ∫ p : E × E, tiltedLog ν ℓ (vCoeff θ α) (uZero θ α) p.1 p.2 ∂(ν ⊗ₘ κ) :=
      (Measure.integral_compProd hlogjoint).symm

/-- The source-width weakening follows only after the exact `wZero` theorem.
No comparison at an arbitrary smaller width is asserted. -/
theorem cloudInformation_sourceWidth_le_integral_tiltedLog_intermediateB
    (ν : Measure E) [IsProbabilityMeasure ν]
    (κ : Kernel E E) [IsMarkovKernel κ]
    {θ α ℓ w : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hα : 0 ≤ α) (hℓ : 0 < ℓ) (hw : 0 < w)
    (h : 4 * α * (ℓ * (1 - θ)^2 + w * θ) ≤ (1 - θ) * (w - 4 * ℓ))
    (hsecond : Integrable (fun j : E => ‖j‖ ^ 2) ν)
    (hZ2 : Integrable (fun p : E × E => ‖p.2‖ ^ 2) (ν ⊗ₘ κ))
    (hMGF : ∀ᵐ q ∂ν, OUModel.HasSubgaussianMGF (κ q) ℓ) :
    cloudInformation ν w ≤
      ∫ p : E × E, tiltedLog ν ℓ (vCoeff θ α) (uZero θ α) p.1 p.2 ∂(ν ⊗ₘ κ) := by
  have hw0 : 0 < wZero θ α ℓ := wZero_pos_of_source_hypothesis hθ0 hθ1 hα hℓ hw h
  exact (cloudInformation_le_of_le ν hw0 (wZero_le_w hθ0 hθ1 hα hℓ hw h)
    (integrable_cloudLog_of_secondMoment ν hw0 hsecond)).trans
      (cloudInformation_le_integral_tiltedLog_intermediateB ν κ
        hθ0 hθ1 hα hℓ hw h hsecond hZ2 hMGF)

/-- Combined post-noise/Hölder/cloud estimate at the exact generated width.
The two terms still requiring identification with source mutual informations
are the A-log average and the post-noise log average themselves. -/
theorem weighted_cloudInformation_le_integral_postNoiseLog
    (ν : Measure E) [IsProbabilityMeasure ν]
    (κ : Kernel E E) [IsMarkovKernel κ]
    {θ α ℓ w : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hα : 0 ≤ α) (hℓ : 0 < ℓ) (hw : 0 < w)
    (h : 4 * α * (ℓ * (1 - θ)^2 + w * θ) ≤ (1 - θ) * (w - 4 * ℓ))
    (hsecond : Integrable (fun j : E => ‖j‖ ^ 2) ν)
    (hZ2 : Integrable (fun p : E × E => ‖p.2‖ ^ 2) (ν ⊗ₘ κ))
    (hMGF : ∀ᵐ q ∂ν, OUModel.HasSubgaussianMGF (κ q) ℓ) :
    θ * (∫ p : E × E, tiltedLog ν ℓ 1 1 p.1 p.2 ∂(ν ⊗ₘ κ)) +
        (1 - θ) * cloudInformation ν (wZero θ α ℓ) ≤
      ∫ p : E × E, tiltedLog ν ℓ (rStar θ α - α * (rStar θ α)^2)
        (rStar θ α) p.1 p.2 ∂(ν ⊗ₘ κ) := by
  have hAB := weighted_AB_log_le_integral_postNoiseLog ν κ
    hθ0 hθ1 hα hℓ hw h hsecond hZ2
  have hB := cloudInformation_le_integral_tiltedLog_intermediateB ν κ
    hθ0 hθ1 hα hℓ hw h hsecond hZ2 hMGF
  have hmul := mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr hθ1.le)
  linarith

/-- The same combined estimate weakened monotonically to the source width. -/
theorem weighted_sourceWidth_cloudInformation_le_integral_postNoiseLog
    (ν : Measure E) [IsProbabilityMeasure ν]
    (κ : Kernel E E) [IsMarkovKernel κ]
    {θ α ℓ w : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hα : 0 ≤ α) (hℓ : 0 < ℓ) (hw : 0 < w)
    (h : 4 * α * (ℓ * (1 - θ)^2 + w * θ) ≤ (1 - θ) * (w - 4 * ℓ))
    (hsecond : Integrable (fun j : E => ‖j‖ ^ 2) ν)
    (hZ2 : Integrable (fun p : E × E => ‖p.2‖ ^ 2) (ν ⊗ₘ κ))
    (hMGF : ∀ᵐ q ∂ν, OUModel.HasSubgaussianMGF (κ q) ℓ) :
    θ * (∫ p : E × E, tiltedLog ν ℓ 1 1 p.1 p.2 ∂(ν ⊗ₘ κ)) +
        (1 - θ) * cloudInformation ν w ≤
      ∫ p : E × E, tiltedLog ν ℓ (rStar θ α - α * (rStar θ α)^2)
        (rStar θ α) p.1 p.2 ∂(ν ⊗ₘ κ) := by
  have hAB := weighted_AB_log_le_integral_postNoiseLog ν κ
    hθ0 hθ1 hα hℓ hw h hsecond hZ2
  have hB := cloudInformation_sourceWidth_le_integral_tiltedLog_intermediateB ν κ
    hθ0 hθ1 hα hℓ hw h hsecond hZ2 hMGF
  have hmul := mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr hθ1.le)
  linarith

/-- Zero-dimensional specialization of the averaged comparison. -/
theorem integral_tiltedLog_nonneg_of_unique [Unique E]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (κ : Kernel E E) [IsMarkovKernel κ]
    {θ α ℓ w : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hα : 0 ≤ α) (hℓ : 0 < ℓ) (hw : 0 < w)
    (h : 4 * α * (ℓ * (1 - θ)^2 + w * θ) ≤ (1 - θ) * (w - 4 * ℓ))
    (hsecond : Integrable (fun j : E => ‖j‖ ^ 2) ν)
    (hZ2 : Integrable (fun p : E × E => ‖p.2‖ ^ 2) (ν ⊗ₘ κ))
    (hMGF : ∀ᵐ q ∂ν, OUModel.HasSubgaussianMGF (κ q) ℓ) :
    0 ≤ ∫ p : E × E, tiltedLog ν ℓ (vCoeff θ α) (uZero θ α) p.1 p.2 ∂(ν ⊗ₘ κ) := by
  rw [← cloudInformation_of_unique ν (wZero θ α ℓ)]
  exact cloudInformation_le_integral_tiltedLog_intermediateB ν κ
    hθ0 hθ1 hα hℓ hw h hsecond hZ2 hMGF

#print axioms GaussianZ.Analysis.Intermediate.integrable_tiltedLog_upper_of_secondMoment
#print axioms GaussianZ.Analysis.Intermediate.integrable_intermediateB_prod_of_source
#print axioms GaussianZ.Analysis.Intermediate.measurable_tiltedLog_right
#print axioms GaussianZ.Analysis.Intermediate.integrable_tiltedLog_output_of_secondMoment
#print axioms GaussianZ.Analysis.Intermediate.measurable_tiltedLog_joint
#print axioms GaussianZ.Analysis.Intermediate.integrable_tiltedLog_upper_compProd_of_secondMoment
#print axioms GaussianZ.Analysis.Intermediate.integrable_tiltedLog_compProd_of_secondMoment
#print axioms GaussianZ.Analysis.Intermediate.cloudLog_le_integral_tiltedLog_intermediateB
#print axioms GaussianZ.Analysis.Intermediate.cloudInformation_le_integral_tiltedLog_intermediateB
#print axioms GaussianZ.Analysis.Intermediate.cloudInformation_sourceWidth_le_integral_tiltedLog_intermediateB
#print axioms GaussianZ.Analysis.Intermediate.weighted_AB_log_le_integral_postNoiseLog
#print axioms GaussianZ.Analysis.Intermediate.weighted_cloudInformation_le_integral_postNoiseLog
#print axioms GaussianZ.Analysis.Intermediate.weighted_sourceWidth_cloudInformation_le_integral_postNoiseLog
#print axioms GaussianZ.Analysis.Intermediate.integral_tiltedLog_nonneg_of_unique

end
end GaussianZ.Analysis.Intermediate
