import GaussianZ.Analysis.OUFiniteFisher
import GaussianZ.Analysis.FiniteFisherMoments

/-!
# Original-source score after positive-noise OU smoothing

This file proves the integration-by-parts step which relates the genuine OU
relative score to the posterior mean of the original relative score
`densityRelativeScore`. It is deliberately separate from the half-rotation
residual score. The positive Gaussian noise, rather than an unproved boundary
limit, supplies the weighted integrability needed by global integration by
parts.
-/

namespace GaussianZ.OUModel

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Derivative of the logarithm, cleared of its density denominator. -/
lemma density_mul_fderiv_log {p : E → ℝ} (hp : ContDiff ℝ ∞ p)
    (hppos : ∀ x, 0 < p x) (x w : E) :
    p x * fderiv ℝ (fun y ↦ Real.log (p y)) x w = fderiv ℝ p x w := by
  have hd : HasFDerivAt p (fderiv ℝ p x) x :=
    (hp.differentiable (by simp) x).hasFDerivAt
  have hlog := (hd.log (hppos x).ne').fderiv
  rw [hlog]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ (hppos x).ne', one_mul]

/-- The Gaussian kernel regarded as a function of the original input has the
expected derivative. We use symmetry in the mean/output arguments so that the
already checked output derivative applies. -/
lemma hasFDerivAt_vectorGaussianDensity_input {a : ℝ} {v : ℝ≥0}
    (hv : v ≠ 0) (y h : E) :
    HasFDerivAt (fun u : E ↦ vectorGaussianDensity v (a • u) y)
      (vectorGaussianDensity v (a • h) y •
        innerSL ℝ ((a * (v : ℝ)⁻¹) • (y - a • h))) h := by
  have hsymm (u : E) : vectorGaussianDensity v (a • u) y =
      vectorGaussianDensity v y (a • u) := by
    unfold vectorGaussianDensity
    congr 2
    rw [← norm_neg]
    congr 1
    abel
  have hlin : HasFDerivAt (fun u : E ↦ a • u)
      (a • ContinuousLinearMap.id ℝ E) h := by
    change HasFDerivAt (a • (id : E → E))
      (a • ContinuousLinearMap.id ℝ E) h
    exact (hasFDerivAt_id h).const_smul a
  have hd := (hasFDerivAt_vectorGaussianDensity hv y (a • h)).comp h hlin
  rw [← hsymm h] at hd
  convert hd using 1
  · ext u
    exact hsymm u
  · ext w
    simp only [ContinuousLinearMap.coe_comp', Function.comp_apply,
      ContinuousLinearMap.smul_apply, innerSL_apply_apply, real_inner_smul_left,
      real_inner_smul_right, ContinuousLinearMap.id_apply, smul_eq_mul]
    ring

/-- Evaluation of the preceding input derivative. -/
lemma fderiv_vectorGaussianDensity_input {a : ℝ} {v : ℝ≥0}
    (hv : v ≠ 0) (y h w : E) :
    fderiv ℝ (fun u : E ↦ vectorGaussianDensity v (a • u) y) h w =
      vectorGaussianDensity v (a • h) y * (a * (v : ℝ)⁻¹) *
        inner ℝ (y - a • h) w := by
  rw [(hasFDerivAt_vectorGaussianDensity_input hv y h).fderiv]
  simp only [ContinuousLinearMap.smul_apply, innerSL_apply_apply,
    real_inner_smul_left, smul_eq_mul]
  ring

/-- An elementary global bound for `r * exp (-r²/c)`, with no limit or
compactness argument left implicit. -/
lemma exists_bound_mul_exp_neg_sq_div {c : ℝ} (hc : 0 < c) :
    ∃ B : ℝ, ∀ r : ℝ, 0 ≤ r → r * Real.exp (-(r ^ 2) / c) ≤ B := by
  refine ⟨max 1 c, fun r hr ↦ ?_⟩
  have hexp : r * Real.exp (-(r ^ 2) / c) ≤ r / (1 + r ^ 2 / c) := by
    rw [show -(r ^ 2) / c = -(r ^ 2 / c) by ring, Real.exp_neg]
    have hpos : 0 < 1 + r ^ 2 / c := by positivity
    rw [← div_eq_mul_inv]
    apply (div_le_div_iff₀ (by positivity) hpos).2
    have h := Real.add_one_le_exp (r ^ 2 / c)
    have he : 0 ≤ Real.exp (r ^ 2 / c) := (Real.exp_pos _).le
    nlinarith
  apply hexp.trans
  by_cases hr1 : r ≤ 1
  · calc
      r / (1 + r ^ 2 / c) ≤ r := by
        apply (div_le_iff₀ (by positivity)).2
        have hn : 0 ≤ r * (r ^ 2 / c) := mul_nonneg hr (by positivity)
        nlinarith
      _ ≤ max 1 c := hr1.trans (le_max_left _ _)
  · have hr1' : 1 < r := lt_of_not_ge hr1
    have hdenpos : 0 < 1 + r ^ 2 / c := by positivity
    have hrpos : 0 < r := lt_trans zero_lt_one hr1'
    have hr2pos : 0 < r ^ 2 / c := by positivity
    calc
      r / (1 + r ^ 2 / c) ≤ r / (r ^ 2 / c) := by
        apply (div_le_div_iff₀ hdenpos hr2pos).2
        exact mul_le_mul_of_nonneg_left (by linarith) hr
      _ = c / r := by field_simp
      _ ≤ c := (div_le_iff₀ hrpos).2 (by nlinarith)
      _ ≤ max 1 c := le_max_right _ _


/-- As a function of the original input, a nondegenerate Gaussian kernel beats
one factor of `‖h‖`. The explicit bound is elementary and holds in every
finite dimension, including dimension zero. -/
lemma exists_bound_vectorGaussianDensity_input_mul_norm {a : ℝ} {v : ℝ≥0}
    (hv : v ≠ 0) (ha : a ≠ 0) (y : E) :
    ∃ C : ℝ, ∀ h : E, vectorGaussianDensity v (a • h) y * ‖h‖ ≤ C := by
  have hvpos : (0 : ℝ) < v := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  obtain ⟨B, hB⟩ := exists_bound_mul_exp_neg_sq_div
    (c := 2 * (v : ℝ)) (by positivity)
  let N : ℝ := vectorGaussianNormalizer (E := E) v
  have hN : 0 ≤ N := (vectorGaussianNormalizer_pos (E := E) hv).le
  have haabs : 0 < |a| := abs_pos.mpr ha
  refine ⟨N * |a|⁻¹ * (B + ‖y‖), fun h ↦ ?_⟩
  have htri : ‖a • h‖ ≤ ‖y - a • h‖ + ‖y‖ := by
    calc
      ‖a • h‖ = ‖y - (y - a • h)‖ := by congr 1; abel
      _ ≤ ‖y‖ + ‖y - a • h‖ := norm_sub_le _ _
      _ = _ := add_comm _ _
  have hnorm : ‖h‖ ≤ |a|⁻¹ * (‖y - a • h‖ + ‖y‖) := by
    calc
      ‖h‖ = |a|⁻¹ * ‖a • h‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr haabs.le)
  have hexp : Real.exp (-(‖y - a • h‖ ^ 2) / (2 * (v : ℝ))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  have hB' := hB ‖y - a • h‖ (norm_nonneg _)
  change N * Real.exp (-(‖y - a • h‖ ^ 2) / (2 * (v : ℝ))) * ‖h‖ ≤ _
  calc
    N * Real.exp (-(‖y - a • h‖ ^ 2) / (2 * (v : ℝ))) * ‖h‖ ≤
        N * Real.exp (-(‖y - a • h‖ ^ 2) / (2 * (v : ℝ))) *
          (|a|⁻¹ * (‖y - a • h‖ + ‖y‖)) :=
      mul_le_mul_of_nonneg_left hnorm (mul_nonneg hN (Real.exp_pos _).le)
    _ = N * |a|⁻¹ * ((‖y - a • h‖ *
          Real.exp (-(‖y - a • h‖ ^ 2) / (2 * (v : ℝ)))) +
        ‖y‖ * Real.exp (-(‖y - a • h‖ ^ 2) / (2 * (v : ℝ)))) := by ring
    _ ≤ N * |a|⁻¹ * (B + ‖y‖) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hN (inv_nonneg.mpr haabs.le))
      exact add_le_add hB' (by nlinarith [norm_nonneg y])
    _ = _ := rfl

section WeightedIntegrability

variable (μ : Measure E) [IsProbabilityMeasure μ]

/-- The Gaussian kernel is integrable under every probability source. -/
lemma integrable_gaussianDensity_input (a : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (y : E) :
    Integrable (fun h : E ↦ vectorGaussianDensity v (a • h) y) μ := by
  apply Integrable.of_bound
    (((measurable_vectorGaussianDensity_left v y).comp
      (by fun_prop : Measurable (fun h : E ↦ a • h))).aestronglyMeasurable)
    (vectorGaussianNormalizer (E := E) v)
  filter_upwards with h
  change ‖vectorGaussianDensity v (a • h) y‖ ≤ _
  rw [Real.norm_of_nonneg (vectorGaussianDensity_nonneg _ _ _)]
  exact vectorGaussianDensity_le_normalizer hv _ _

/-- The first weighted input moment exists without any moment hypothesis on
the source: Gaussian decay in the input supplies it. -/
lemma integrable_gaussianDensity_input_smul_id {a : ℝ} {v : ℝ≥0}
    (hv : v ≠ 0) (ha : a ≠ 0) (y : E) :
    Integrable (fun h : E ↦ vectorGaussianDensity v (a • h) y • h) μ := by
  obtain ⟨C, hC⟩ := exists_bound_vectorGaussianDensity_input_mul_norm
    (E := E) hv ha y
  apply Integrable.of_bound
    ((((measurable_vectorGaussianDensity_left v y).comp
      (by fun_prop : Measurable (fun h : E ↦ a • h))).smul measurable_id).aestronglyMeasurable)
    C
  filter_upwards with h
  change ‖vectorGaussianDensity v (a • h) y • h‖ ≤ C
  rw [norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (vectorGaussianDensity_nonneg _ _ _)]
  exact hC h

/-- Finite relative Fisher information gives a weighted first moment of the
original source score against any bounded Gaussian kernel. -/
lemma integrable_gaussianDensity_input_smul_relativeScore
    {p : E → ℝ} (hp : ContDiff ℝ ∞ p) (hppos : ∀ x, 0 < p x)
    (hF : FiniteRelativeFisher μ p) (a : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (y : E) :
    Integrable (fun h : E ↦ vectorGaussianDensity v (a • h) y •
      densityRelativeScore p h) μ := by
  let N : ℝ := vectorGaussianNormalizer (E := E) v
  have hN : 0 ≤ N := (vectorGaussianNormalizer_pos (E := E) hv).le
  have hdom : Integrable (fun h : E ↦ N * (1 + ‖densityRelativeScore p h‖ ^ 2)) μ :=
    ((integrable_const (1 : ℝ)).add hF).const_mul N
  apply Integrable.mono' hdom
    ((((measurable_vectorGaussianDensity_left v y).comp
      (by fun_prop : Measurable (fun h : E ↦ a • h))).smul
        (continuous_densityRelativeScore hp hppos).measurable).aestronglyMeasurable)
  filter_upwards with h
  change ‖vectorGaussianDensity v (a • h) y • densityRelativeScore p h‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (vectorGaussianDensity_nonneg _ _ _)]
  have hq := vectorGaussianDensity_le_normalizer (E := E) hv (a • h) y
  have hs : ‖densityRelativeScore p h‖ ≤ 1 + ‖densityRelativeScore p h‖ ^ 2 := by
    nlinarith [sq_nonneg (‖densityRelativeScore p h‖ - 1)]
  exact (mul_le_mul_of_nonneg_right hq (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_left hs hN)


/-- The shifted residual factor in the input derivative is also controlled by
the Gaussian kernel. -/
lemma exists_bound_vectorGaussianDensity_input_mul_norm_sub {a : ℝ} {v : ℝ≥0}
    (hv : v ≠ 0) (ha : a ≠ 0) (y : E) :
    ∃ C : ℝ, ∀ h : E,
      vectorGaussianDensity v (a • h) y * ‖y - a • h‖ ≤ C := by
  obtain ⟨C, hC⟩ := exists_bound_vectorGaussianDensity_input_mul_norm
    (E := E) hv ha y
  let N : ℝ := vectorGaussianNormalizer (E := E) v
  have hN : 0 ≤ N := (vectorGaussianNormalizer_pos (E := E) hv).le
  refine ⟨|a| * C + N * ‖y‖, fun h ↦ ?_⟩
  have htri : ‖y - a • h‖ ≤ |a| * ‖h‖ + ‖y‖ := by
    calc
      ‖y - a • h‖ ≤ ‖a • h‖ + ‖y‖ := by
        simpa [sub_eq_add_neg, add_comm] using norm_add_le (-a • h) y
      _ = _ := by rw [norm_smul, Real.norm_eq_abs]
  have hqnonneg := vectorGaussianDensity_nonneg (E := E) v (a • h) y
  have hq := vectorGaussianDensity_le_normalizer (E := E) hv (a • h) y
  calc
    vectorGaussianDensity v (a • h) y * ‖y - a • h‖ ≤
        vectorGaussianDensity v (a • h) y * (|a| * ‖h‖ + ‖y‖) :=
      mul_le_mul_of_nonneg_left htri hqnonneg
    _ = |a| * (vectorGaussianDensity v (a • h) y * ‖h‖) +
        vectorGaussianDensity v (a • h) y * ‖y‖ := by ring
    _ ≤ |a| * C + N * ‖y‖ := by
      exact add_le_add (mul_le_mul_of_nonneg_left (hC h) (abs_nonneg a))
        (mul_le_mul_of_nonneg_right hq (norm_nonneg y))

/-- Every directional input derivative of the Gaussian kernel is integrable
under an arbitrary probability source. -/
lemma integrable_fderiv_gaussianDensity_input {a : ℝ} {v : ℝ≥0}
    (hv : v ≠ 0) (ha : a ≠ 0) (y w : E) :
    Integrable (fun h : E ↦ fderiv ℝ
      (fun u : E ↦ vectorGaussianDensity v (a • u) y) h w) μ := by
  obtain ⟨C, hC⟩ := exists_bound_vectorGaussianDensity_input_mul_norm_sub
    (E := E) hv ha y
  apply Integrable.of_bound (C := |a * (v : ℝ)⁻¹| * ‖w‖ * C) (by
    simp_rw [fderiv_vectorGaussianDensity_input hv]
    exact (((((measurable_vectorGaussianDensity_left v y).comp
      (by fun_prop : Measurable (fun h : E ↦ a • h))).mul measurable_const).mul
        (by fun_prop)).aestronglyMeasurable))
  filter_upwards with h
  change ‖fderiv ℝ (fun u : E ↦ vectorGaussianDensity v (a • u) y) h w‖ ≤ _
  rw [fderiv_vectorGaussianDensity_input hv]
  have hi := abs_real_inner_le_norm (y - a • h) w
  have hqnonneg := vectorGaussianDensity_nonneg (E := E) v (a • h) y
  calc
    ‖vectorGaussianDensity v (a • h) y * (a * (v : ℝ)⁻¹) *
        inner ℝ (y - a • h) w‖ =
        vectorGaussianDensity v (a • h) y * |a * (v : ℝ)⁻¹| *
          |inner ℝ (y - a • h) w| := by
      simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg hqnonneg, abs_mul]
    _ ≤ vectorGaussianDensity v (a • h) y * |a * (v : ℝ)⁻¹| *
          (‖y - a • h‖ * ‖w‖) := by
      exact mul_le_mul_of_nonneg_left hi
        (mul_nonneg hqnonneg (abs_nonneg _))
    _ = |a * (v : ℝ)⁻¹| * ‖w‖ *
          (vectorGaussianDensity v (a • h) y * ‖y - a • h‖) := by ring
    _ ≤ |a * (v : ℝ)⁻¹| * ‖w‖ * C := by
      exact mul_le_mul_of_nonneg_left (hC h)
        (mul_nonneg (abs_nonneg _) (norm_nonneg _))

end WeightedIntegrability


section DensityIntegration

variable (μ : Measure E) [IsProbabilityMeasure μ]
variable (s : SmoothFiniteRelativeFisherSetting μ)

/-- Integrability against the genuine smooth-density law is exactly weighted
volume integrability. -/
lemma integrable_smoothDensity_iff {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : E → F) :
    Integrable f μ ↔ Integrable (fun h ↦ s.density h • f h) volume := by
  have hiff := integrable_withDensity_iff_integrable_smul'
    (μ := (volume : Measure E)) (f := fun h ↦ ENNReal.ofReal (s.density h))
    (g := f) (s.density_contDiff.continuous.measurable.ennreal_ofReal)
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)
  rw [← s.density_law] at hiff
  simpa only [ENNReal.toReal_ofReal (s.density_positive _).le] using hiff

/-- The corresponding Bochner-integral formula. -/
lemma integral_smoothDensity {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (f : E → F) :
    (∫ h, f h ∂μ) = ∫ h, s.density h • f h ∂volume := by
  have heq := integral_withDensity_eq_integral_toReal_smul
    (μ := (volume : Measure E)) (f := fun h ↦ ENNReal.ofReal (s.density h))
    (g := f) (s.density_contDiff.continuous.measurable.ennreal_ofReal)
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)
  rw [← s.density_law] at heq
  rw [heq]
  apply integral_congr_ae
  filter_upwards with h
  rw [ENNReal.toReal_ofReal (s.density_positive h).le]

/-- The logarithmic-gradient part of the weighted source score is integrable,
by subtracting the weighted input from the full weighted score. -/
lemma integrable_gaussianDensity_mul_fderiv_log (a : ℝ) {v : ℝ≥0}
    (hv : v ≠ 0) (ha : a ≠ 0) (y w : E) :
    Integrable (fun h : E ↦ vectorGaussianDensity v (a • h) y *
      fderiv ℝ (fun u ↦ Real.log (s.density u)) h w) μ := by
  let grad : E → E := fun h ↦ (InnerProductSpace.toDual ℝ E).symm
    (fderiv ℝ (fun u ↦ Real.log (s.density u)) h)
  have hS := integrable_gaussianDensity_input_smul_relativeScore μ
    s.density_contDiff s.density_positive s.finiteRelativeFisher a hv y
  have hH := integrable_gaussianDensity_input_smul_id μ hv ha y
  have hgrad : Integrable (fun h : E ↦ vectorGaussianDensity v (a • h) y • grad h) μ := by
    have heq : (fun h : E ↦ vectorGaussianDensity v (a • h) y • grad h) =
        fun h ↦ vectorGaussianDensity v (a • h) y • densityRelativeScore s.density h -
          vectorGaussianDensity v (a • h) y • h := by
      funext h
      rw [← smul_sub]
      simp [grad, densityRelativeScore]
    rw [heq]
    exact hS.sub hH
  have hc := (innerSL ℝ w).integrable_comp hgrad
  have heq : (fun h : E ↦ vectorGaussianDensity v (a • h) y *
      fderiv ℝ (fun u ↦ Real.log (s.density u)) h w) =
      fun h ↦ innerSL ℝ w (vectorGaussianDensity v (a • h) y • grad h) := by
    funext h
    simp only [innerSL_apply_apply, real_inner_smul_right]
    rw [← real_inner_comm w (grad h)]
    exact congrArg (fun r : ℝ ↦ vectorGaussianDensity v (a • h) y * r)
      InnerProductSpace.toDual_symm_apply.symm
  rw [heq]
  exact hc


/-- **Gaussian integration by parts for the original logarithmic score.**
All three global integrability hypotheses of Mathlib's theorem are discharged;
there is no unexamined boundary term. -/
lemma integral_gaussianDensity_mul_fderiv_log (a : ℝ) {v : ℝ≥0}
    (hv : v ≠ 0) (ha : a ≠ 0) (y w : E) :
    (∫ h : E, vectorGaussianDensity v (a • h) y *
      fderiv ℝ (fun u ↦ Real.log (s.density u)) h w ∂μ) =
    -(a * (v : ℝ)⁻¹) * ∫ h : E, vectorGaussianDensity v (a • h) y *
      inner ℝ (y - a • h) w ∂μ := by
  let q : E → ℝ := fun h ↦ vectorGaussianDensity v (a • h) y
  have hq : Integrable q μ := integrable_gaussianDensity_input μ a hv y
  have hq' : Integrable (fun h : E ↦ fderiv ℝ q h w) μ :=
    integrable_fderiv_gaussianDensity_input μ hv ha y w
  have hlog : Integrable (fun h : E ↦ q h *
      fderiv ℝ (fun u ↦ Real.log (s.density u)) h w) μ :=
    integrable_gaussianDensity_mul_fderiv_log μ s a hv ha y w
  have hfg : Integrable (fun h : E ↦ s.density h * q h) volume := by
    have hh := (integrable_smoothDensity_iff μ s q).mp hq
    simpa only [smul_eq_mul] using hh
  have hfg' : Integrable (fun h : E ↦ s.density h * fderiv ℝ q h w) volume := by
    have hh := (integrable_smoothDensity_iff μ s (fun h ↦ fderiv ℝ q h w)).mp hq'
    simpa only [smul_eq_mul] using hh
  have hf'g : Integrable (fun h : E ↦ fderiv ℝ s.density h w * q h) volume := by
    have hh := (integrable_smoothDensity_iff μ s
      (fun h : E ↦ q h * fderiv ℝ (fun u ↦ Real.log (s.density u)) h w)).mp hlog
    apply hh.congr
    filter_upwards with h
    simp only [smul_eq_mul]
    calc
      s.density h * (q h * fderiv ℝ (fun u ↦ Real.log (s.density u)) h w) =
          (s.density h * fderiv ℝ (fun u ↦ Real.log (s.density u)) h w) * q h := by ring
      _ = fderiv ℝ s.density h w * q h := by
        rw [density_mul_fderiv_log s.density_contDiff s.density_positive]
  have hpd : ∀ x ∈ tsupport q, DifferentiableAt ℝ s.density x := by
    intro x _
    exact s.density_contDiff.differentiable (by simp) x
  have hqd : ∀ x ∈ tsupport s.density, DifferentiableAt ℝ q x := by
    intro x _
    exact (hasFDerivAt_vectorGaussianDensity_input hv y x).differentiableAt
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure E)) (f := s.density) (g := q) (v := w)
    hf'g hfg' hfg hpd hqd
  have hrev : (∫ h : E, fderiv ℝ s.density h w * q h ∂volume) =
      -(∫ h : E, s.density h * fderiv ℝ q h w ∂volume) := by
    linear_combination hibp
  have hB : (∫ h : E, fderiv ℝ s.density h w * q h ∂volume) =
      ∫ h : E, q h * fderiv ℝ (fun u ↦ Real.log (s.density u)) h w ∂μ := by
    rw [integral_smoothDensity μ s]
    apply integral_congr_ae
    filter_upwards with h
    simp only [smul_eq_mul]
    calc
      fderiv ℝ s.density h w * q h =
          (s.density h * fderiv ℝ (fun u ↦ Real.log (s.density u)) h w) * q h := by
        rw [density_mul_fderiv_log s.density_contDiff s.density_positive]
      _ = _ := by ring
  have hA : (∫ h : E, s.density h * fderiv ℝ q h w ∂volume) =
      ∫ h : E, fderiv ℝ q h w ∂μ := by
    rw [integral_smoothDensity μ s]
    apply integral_congr_ae
    filter_upwards with h
    rfl
  have hA' : (∫ h : E, fderiv ℝ q h w ∂μ) =
      (a * (v : ℝ)⁻¹) * ∫ h : E, q h * inner ℝ (y - a • h) w ∂μ := by
    calc
      (∫ h : E, fderiv ℝ q h w ∂μ) =
          ∫ h : E, (a * (v : ℝ)⁻¹) * (q h * inner ℝ (y - a • h) w) ∂μ := by
        apply integral_congr_ae
        filter_upwards with h
        dsimp only [q]
        rw [fderiv_vectorGaussianDensity_input hv]
        ring
      _ = _ := integral_const_mul _ _
  change (∫ h : E, q h * fderiv ℝ (fun u ↦ Real.log (s.density u)) h w ∂μ) = _
  calc
    (∫ h : E, q h * fderiv ℝ (fun u ↦ Real.log (s.density u)) h w ∂μ) =
        ∫ h : E, fderiv ℝ s.density h w * q h ∂volume := hB.symm
    _ = -(∫ h : E, s.density h * fderiv ℝ q h w ∂volume) := hrev
    _ = -(∫ h : E, fderiv ℝ q h w ∂μ) := by rw [hA]
    _ = -((a * (v : ℝ)⁻¹) * ∫ h : E, q h * inner ℝ (y - a • h) w ∂μ) := by rw [hA']
    _ = -(a * (v : ℝ)⁻¹) * ∫ h : E, q h * inner ℝ (y - a • h) w ∂μ := by ring

end DensityIntegration


section OriginalScoreNumerator

variable (μ : Measure E) [IsProbabilityMeasure μ]
variable (s : SmoothFiniteRelativeFisherSetting μ)

/-- Unnormalized original-source score numerator after Gaussian smoothing.
This is the vector form of integration by parts, before Bayes normalization. -/
lemma integral_gaussianDensity_smul_relativeScore_eq (a : ℝ) {v : ℝ≥0}
    (hv : v ≠ 0) (ha : a ≠ 0) (hav : a ^ 2 + (v : ℝ) = 1) (y : E) :
    (∫ h : E, vectorGaussianDensity v (a • h) y • densityRelativeScore s.density h ∂μ) =
      (v : ℝ)⁻¹ • (∫ h : E, vectorGaussianDensity v (a • h) y • h ∂μ) -
        ((a * (v : ℝ)⁻¹) * vectorMixtureDensity μ a v y) • y := by
  apply ext_inner_left ℝ
  intro w
  let q : E → ℝ := fun h ↦ vectorGaussianDensity v (a • h) y
  have hvreal : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  have hS : Integrable (fun h : E ↦ q h • densityRelativeScore s.density h) μ :=
    integrable_gaussianDensity_input_smul_relativeScore μ s.density_contDiff
      s.density_positive s.finiteRelativeFisher a hv y
  have hH : Integrable (fun h : E ↦ q h • h) μ :=
    integrable_gaussianDensity_input_smul_id μ hv ha y
  have hq : Integrable q μ := integrable_gaussianDensity_input μ a hv y
  have hlog : Integrable (fun h : E ↦ q h *
      fderiv ℝ (fun u ↦ Real.log (s.density u)) h w) μ :=
    integrable_gaussianDensity_mul_fderiv_log μ s a hv ha y w
  have hHscalar : Integrable (fun h : E ↦ q h * inner ℝ w h) μ := by
    have hh := (innerSL ℝ w).integrable_comp hH
    apply hh.congr
    filter_upwards with h
    simp only [innerSL_apply_apply, real_inner_smul_right]
  have hsource : inner ℝ w (∫ h : E, q h • densityRelativeScore s.density h ∂μ) =
      (∫ h : E, q h * fderiv ℝ (fun u ↦ Real.log (s.density u)) h w ∂μ) +
        ∫ h : E, q h * inner ℝ w h ∂μ := by
    have hi := (innerSL ℝ w).integral_comp_comm hS
    simp only [innerSL_apply_apply] at hi
    rw [← hi]
    have heq : (fun h : E ↦ inner ℝ w (q h • densityRelativeScore s.density h)) =
        fun h ↦ q h * fderiv ℝ (fun u ↦ Real.log (s.density u)) h w +
          q h * inner ℝ w h := by
      funext h
      simp only [densityRelativeScore, inner_add_right, real_inner_smul_right]
      have hgrad : inner ℝ w ((InnerProductSpace.toDual ℝ E).symm
          (fderiv ℝ (fun u ↦ Real.log (s.density u)) h)) =
          fderiv ℝ (fun u ↦ Real.log (s.density u)) h w := by
        rw [← real_inner_comm w]
        exact InnerProductSpace.toDual_symm_apply
      rw [hgrad]
      ring
    rw [heq, integral_add hlog hHscalar]
  have hgrad := integral_gaussianDensity_mul_fderiv_log μ s a hv ha y w
  have hJ : (∫ h : E, q h * inner ℝ (y - a • h) w ∂μ) =
      vectorMixtureDensity μ a v y * inner ℝ w y -
        a * (∫ h : E, q h * inner ℝ w h ∂μ) := by
    have heq : (fun h : E ↦ q h * inner ℝ (y - a • h) w) =
        fun h ↦ q h * inner ℝ w y - a * (q h * inner ℝ w h) := by
      funext h
      simp only [inner_sub_left, real_inner_smul_left]
      rw [← real_inner_comm y w, ← real_inner_comm h w]
      ring
    rw [heq]
    have hcy : Integrable (fun h : E ↦ q h * inner ℝ w y) μ := hq.mul_const _
    have hah : Integrable (fun h : E ↦ a * (q h * inner ℝ w h)) μ := hHscalar.const_mul _
    rw [integral_sub hcy hah, integral_const_mul, integral_mul_const]
    simp only [vectorMixtureDensity, q]
  have hHinner : (∫ h : E, q h * inner ℝ w h ∂μ) =
      inner ℝ w (∫ h : E, q h • h ∂μ) := by
    have hi := (innerSL ℝ w).integral_comp_comm hH
    simp only [innerSL_apply_apply] at hi
    rw [← hi]
    apply integral_congr_ae
    filter_upwards with h
    simp only [real_inner_smul_right]
  simp only [real_inner_smul_right, inner_sub_right]
  rw [hsource, hgrad, hJ, hHinner]
  field_simp [hvreal]
  linear_combination (inner ℝ w (∫ h : E, q h • h ∂μ)) * hav

end OriginalScoreNumerator


section PosteriorOriginalScore

variable (μ : Measure E) [IsProbabilityMeasure μ]
variable (s : SmoothFiniteRelativeFisherSetting μ)

/-- The original relative score is genuinely integrable on every positive-noise
posterior fiber. -/
lemma integrable_densityRelativeScore_posterior (a : ℝ) {v : ℝ≥0} [NeZero v]
    (ha : a ≠ 0) (y : E) :
    Integrable (densityRelativeScore s.density)
      (vectorMixturePosteriorKernel μ a v y) := by
  have hm : Measurable (fun h : E ↦ ENNReal.ofReal
      (vectorGaussianDensity v (a • h) y / vectorMixtureDensity μ a v y)) := by
    apply Measurable.ennreal_ofReal
    exact ((measurable_vectorGaussianDensity_left v y).comp
      (by fun_prop : Measurable (fun h : E ↦ a • h))).div_const _
  rw [vectorMixturePosteriorKernel_apply, integrable_withDensity_iff_integrable_smul'
    hm (Filter.Eventually.of_forall fun h ↦ ENNReal.ofReal_lt_top)]
  have hn := (integrable_gaussianDensity_input_smul_relativeScore μ
    s.density_contDiff s.density_positive s.finiteRelativeFisher a (NeZero.ne v) y).smul
      (vectorMixtureDensity μ a v y)⁻¹
  refine (integrable_congr (Filter.Eventually.of_forall fun h ↦ ?_)).2 hn
  rw [ENNReal.toReal_ofReal (div_nonneg (vectorGaussianDensity_nonneg _ _ _)
    (vectorMixtureDensity_pos μ a (NeZero.ne v) y).le)]
  change (vectorGaussianDensity v (a • h) y / vectorMixtureDensity μ a v y) •
      densityRelativeScore s.density h =
    (vectorMixtureDensity μ a v y)⁻¹ •
      (vectorGaussianDensity v (a • h) y • densityRelativeScore s.density h)
  module

/-- Bayes normalization of the original-score numerator. -/
lemma integral_densityRelativeScore_posterior (a : ℝ) {v : ℝ≥0} [NeZero v]
    (y : E) :
    (∫ h, densityRelativeScore s.density h ∂vectorMixturePosteriorKernel μ a v y) =
      (vectorMixtureDensity μ a v y)⁻¹ •
        ∫ h, vectorGaussianDensity v (a • h) y • densityRelativeScore s.density h ∂μ := by
  have hm : Measurable (fun h : E ↦ ENNReal.ofReal
      (vectorGaussianDensity v (a • h) y / vectorMixtureDensity μ a v y)) := by
    apply Measurable.ennreal_ofReal
    exact ((measurable_vectorGaussianDensity_left v y).comp
      (by fun_prop : Measurable (fun h : E ↦ a • h))).div_const _
  rw [vectorMixturePosteriorKernel_apply,
    integral_withDensity_eq_integral_toReal_smul hm
      (Filter.Eventually.of_forall fun h ↦ ENNReal.ofReal_lt_top)]
  have heq : (fun h : E ↦ (ENNReal.ofReal (vectorGaussianDensity v (a • h) y /
      vectorMixtureDensity μ a v y)).toReal • densityRelativeScore s.density h) =
      (fun h ↦ (vectorMixtureDensity μ a v y)⁻¹ •
        (vectorGaussianDensity v (a • h) y • densityRelativeScore s.density h)) := by
    funext h
    rw [ENNReal.toReal_ofReal (div_nonneg (vectorGaussianDensity_nonneg _ _ _)
      (vectorMixtureDensity_pos μ a (NeZero.ne v) y).le)]
    module
  rw [heq, integral_smul]

/-- The genuine OU relative score is `a` times the posterior original-source
score. This intermediate statement retains the old mixture derivative's first
moment argument only while its derivative is being generalized below. -/
lemma vectorMixtureRelativeScore_eq_smul_integral_sourceScore_of_firstMoment
    (a : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (ha : a ≠ 0)
    (hav : a ^ 2 + (v : ℝ) = 1) (hid : Integrable (fun h : E ↦ h) μ) (y : E) :
    a • (∫ h, densityRelativeScore s.density h ∂vectorMixturePosteriorKernel μ a v y) =
      vectorMixtureRelativeScore μ a v y := by
  letI : NeZero v := ⟨hv⟩
  have hvreal : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  have hQ : vectorMixtureDensity μ a v y ≠ 0 :=
    (vectorMixtureDensity_pos μ a hv y).ne'
  rw [integral_densityRelativeScore_posterior,
    integral_gaussianDensity_smul_relativeScore_eq μ s a hv ha hav y,
    vectorMixtureRelativeScore_eq μ a hv hid y]
  unfold vectorMixturePosteriorMean vectorMixtureNumerator
  simp only [smul_sub, smul_smul]
  have hc : a * ((vectorMixtureDensity μ a v y)⁻¹ *
      (a * (v : ℝ)⁻¹ * vectorMixtureDensity μ a v y)) = a ^ 2 * (v : ℝ)⁻¹ := by
    field_simp [hQ]
  rw [hc]
  have hsign : a ^ 2 * (v : ℝ)⁻¹ = -(1 - (v : ℝ)⁻¹) := by
    field_simp [hvreal]
    nlinarith [hav]
  rw [hsign]
  module

end PosteriorOriginalScore


section MomentFreeMixtureScore

variable (μ : Measure E) [IsProbabilityMeasure μ]

/-- The factor appearing in the output derivative of a Gaussian kernel is
uniformly bounded, independently of the source and of the mean scale. -/
lemma exists_bound_vectorGaussianDensity_mul_norm_sub {v : ℝ≥0} (hv : v ≠ 0) :
    ∃ C : ℝ, ∀ (a : ℝ) (x h : E),
      vectorGaussianDensity v (a • h) x * ‖x - a • h‖ ≤ C := by
  have hvpos : (0 : ℝ) < v := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  obtain ⟨C, hC⟩ := exists_bound_mul_exp_neg_sq_div (c := 2 * (v : ℝ)) (by positivity)
  let N : ℝ := vectorGaussianNormalizer (E := E) v
  have hN : 0 ≤ N := (vectorGaussianNormalizer_pos (E := E) hv).le
  refine ⟨N * C, fun a x h ↦ ?_⟩
  change N * Real.exp (-(‖x - a • h‖ ^ 2) / (2 * (v : ℝ))) * ‖x - a • h‖ ≤ N * C
  calc
    N * Real.exp (-(‖x - a • h‖ ^ 2) / (2 * (v : ℝ))) * ‖x - a • h‖ =
        N * (‖x - a • h‖ * Real.exp (-(‖x - a • h‖ ^ 2) / (2 * (v : ℝ)))) := by ring
    _ ≤ N * C := mul_le_mul_of_nonneg_left (hC _ (norm_nonneg _)) hN

/-- Differentiation of a Gaussian mixture needs no source moment: the Gaussian
output derivative has a uniform integrable bound. -/
lemma hasFDerivAt_vectorMixtureDensity_of_decay (a : ℝ) {v : ℝ≥0}
    (hv : v ≠ 0) (y : E) :
    HasFDerivAt (vectorMixtureDensity μ a v)
      (∫ h, vectorGaussianDensity v (a • h) y •
        innerSL ℝ (((v : ℝ)⁻¹) • (a • h - y)) ∂μ) y := by
  obtain ⟨C, hC⟩ := exists_bound_vectorGaussianDensity_mul_norm_sub (E := E) hv
  have hvpos : (0 : ℝ) < v := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  let B : E → ℝ := fun _ ↦ (v : ℝ)⁻¹ * C
  have hBint : Integrable B μ := integrable_const _
  have hderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := μ)
    (F := fun x h ↦ vectorGaussianDensity v (a • h) x)
    (F' := fun x h ↦ vectorGaussianDensity v (a • h) x •
      innerSL ℝ (((v : ℝ)⁻¹) • (a • h - x)))
    (bound := B) (x₀ := y) (s := Metric.ball y 1)
    (Metric.ball_mem_nhds _ zero_lt_one)
    (Filter.Eventually.of_forall fun x ↦
      (((measurable_vectorGaussianDensity_left v x).comp
        (by fun_prop : Measurable (fun h : E ↦ a • h))).aestronglyMeasurable))
    (integrable_vectorMixture_integrand μ a hv y)
    (by
      have hg : Measurable (fun h : E ↦ vectorGaussianDensity v (a • h) y) :=
        (measurable_vectorGaussianDensity_left v y).comp (by fun_prop)
      have hi : Measurable (fun h : E ↦
          innerSL ℝ (((v : ℝ)⁻¹) • (a • h - y))) := by fun_prop
      exact (hg.smul hi).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun h x _ ↦ ?_)
    hBint (Filter.Eventually.of_forall fun h x _ ↦
      hasFDerivAt_vectorGaussianDensity hv (a • h) x)
  · exact hderiv
  · have hp : ‖vectorGaussianDensity v (a • h) x •
        innerSL ℝ (((v : ℝ)⁻¹) • (a • h - x))‖ =
        (v : ℝ)⁻¹ * (vectorGaussianDensity v (a • h) x * ‖x - a • h‖) := by
      rw [norm_smul, innerSL_apply_norm, norm_smul]
      simp only [Real.norm_eq_abs,
        abs_of_nonneg (vectorGaussianDensity_nonneg _ _ _),
        abs_of_pos (inv_pos.mpr hvpos), norm_sub_rev]
      ring
    rw [hp]
    exact mul_le_mul_of_nonneg_left (hC a x h) (inv_nonneg.mpr hvpos.le)

/-- The derivative integral is the dual of the expanded vector derivative;
only the decay-supplied weighted first moment is used. -/
lemma vectorMixtureDensity_deriv_dual_of_decay (a : ℝ) {v : ℝ≥0}
    (hv : v ≠ 0) (ha : a ≠ 0) (y : E) :
    (∫ h, vectorGaussianDensity v (a • h) y •
      innerSL ℝ (((v : ℝ)⁻¹) • (a • h - y)) ∂μ) =
      innerSL ℝ (vectorMixtureDerivativeVector μ a v y) := by
  have hg := integrable_vectorMixture_integrand μ a hv y
  have hn := integrable_gaussianDensity_input_smul_id μ hv ha y
  let U : E → E := fun h ↦ vectorGaussianDensity v (a • h) y •
    ((v : ℝ)⁻¹ • (a • h - y))
  have hUeq : U = fun h ↦
      (a * (v : ℝ)⁻¹) • (vectorGaussianDensity v (a • h) y • h) -
        (v : ℝ)⁻¹ • (vectorGaussianDensity v (a • h) y • y) := by
    funext h
    dsimp [U]
    module
  have hn' : Integrable (fun h ↦ (a * (v : ℝ)⁻¹) •
      (vectorGaussianDensity v (a • h) y • h)) μ := hn.smul _
  have hg' : Integrable (fun h ↦ (v : ℝ)⁻¹ •
      (vectorGaussianDensity v (a • h) y • y)) μ := (hg.smul_const y).smul _
  have hU : Integrable U μ := by
    rw [hUeq]
    exact hn'.sub hg'
  have hUint : (∫ h, U h ∂μ) = vectorMixtureDerivativeVector μ a v y := by
    rw [hUeq]
    change (∫ h, (a * (v : ℝ)⁻¹) • (vectorGaussianDensity v (a • h) y • h) -
      (v : ℝ)⁻¹ • (vectorGaussianDensity v (a • h) y • y) ∂μ) = _
    rw [integral_sub hn' hg', integral_smul, integral_smul, integral_smul_const]
    unfold vectorMixtureDerivativeVector vectorMixtureNumerator vectorMixtureDensity
    module
  have hFU : (fun h ↦ vectorGaussianDensity v (a • h) y •
      innerSL ℝ (((v : ℝ)⁻¹) • (a • h - y))) =
      (fun h ↦ innerSL ℝ (U h)) := by
    funext h
    dsimp [U]
    simp only [map_smul]
  have hFint : Integrable (fun h ↦ vectorGaussianDensity v (a • h) y •
      innerSL ℝ (((v : ℝ)⁻¹) • (a • h - y))) μ := by
    rw [hFU]
    exact ContinuousLinearMap.integrable_comp (innerSL ℝ) hU
  apply ContinuousLinearMap.ext
  intro z
  rw [ContinuousLinearMap.integral_apply hFint]
  have heval : (fun h ↦ (vectorGaussianDensity v (a • h) y •
      innerSL ℝ (((v : ℝ)⁻¹) • (a • h - y))) z) =
      (fun h ↦ innerSL ℝ z (U h)) := by
    funext h
    dsimp [U]
    simp only [ContinuousLinearMap.smul_apply, innerSL_apply_apply,
      real_inner_smul_right, smul_eq_mul]
    rw [real_inner_comm z]
    simp only [real_inner_smul_right]
  rw [heval, (innerSL ℝ z).integral_comp_comm hU, hUint]
  exact real_inner_comm _ _

lemma hasFDerivAt_vectorMixtureDensity_expanded_of_decay (a : ℝ) {v : ℝ≥0}
    (hv : v ≠ 0) (ha : a ≠ 0) (y : E) :
    HasFDerivAt (vectorMixtureDensity μ a v)
      (innerSL ℝ (vectorMixtureDerivativeVector μ a v y)) y := by
  rw [← vectorMixtureDensity_deriv_dual_of_decay μ a hv ha y]
  exact hasFDerivAt_vectorMixtureDensity_of_decay μ a hv y

/-- Moment-free genuine mixture relative score for nonzero signal scale. -/
lemma vectorMixtureRelativeScore_eq_of_decay (a : ℝ) {v : ℝ≥0}
    (hv : v ≠ 0) (ha : a ≠ 0) (y : E) :
    vectorMixtureRelativeScore μ a v y =
      (a * (v : ℝ)⁻¹) • vectorMixturePosteriorMean μ a v y +
        (1 - (v : ℝ)⁻¹) • y := by
  have hd := hasFDerivAt_vectorMixtureDensity_expanded_of_decay μ a hv ha y
  have hlog := hd.log (vectorMixtureDensity_pos μ a hv y).ne'
  have hfd : fderiv ℝ (fun x ↦ Real.log (vectorMixtureDensity μ a v x)) y =
      (vectorMixtureDensity μ a v y)⁻¹ •
        innerSL ℝ (vectorMixtureDerivativeVector μ a v y) := hlog.fderiv
  rw [vectorMixtureRelativeScore, hfd, map_smul, toDual_symm_innerSL]
  unfold vectorMixtureDerivativeVector vectorMixturePosteriorMean
  have hc : (vectorMixtureDensity μ a v y)⁻¹ *
      ((v : ℝ)⁻¹ * vectorMixtureDensity μ a v y) = (v : ℝ)⁻¹ := by
    calc
      _ = (vectorMixtureDensity μ a v y)⁻¹ * vectorMixtureDensity μ a v y *
          (v : ℝ)⁻¹ := by ring
      _ = _ := by rw [inv_mul_cancel₀ (vectorMixtureDensity_pos μ a hv y).ne', one_mul]
  simp only [smul_sub, smul_smul]
  rw [hc]
  module

/-- Full original-source OU score identity, with no additional source moment
or finite-KL premise. -/
theorem vectorMixtureRelativeScore_eq_smul_integral_sourceScore
    (s : SmoothFiniteRelativeFisherSetting μ) (a : ℝ) {v : ℝ≥0}
    (hv : v ≠ 0) (ha : a ≠ 0) (hav : a ^ 2 + (v : ℝ) = 1) (y : E) :
    a • (∫ h, densityRelativeScore s.density h ∂vectorMixturePosteriorKernel μ a v y) =
      vectorMixtureRelativeScore μ a v y := by
  letI : NeZero v := ⟨hv⟩
  have hvreal : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  have hQ : vectorMixtureDensity μ a v y ≠ 0 :=
    (vectorMixtureDensity_pos μ a hv y).ne'
  rw [integral_densityRelativeScore_posterior,
    integral_gaussianDensity_smul_relativeScore_eq μ s a hv ha hav y,
    vectorMixtureRelativeScore_eq_of_decay μ a hv ha y]
  unfold vectorMixturePosteriorMean vectorMixtureNumerator
  simp only [smul_sub, smul_smul]
  have hc : a * ((vectorMixtureDensity μ a v y)⁻¹ *
      (a * (v : ℝ)⁻¹ * vectorMixtureDensity μ a v y)) = a ^ 2 * (v : ℝ)⁻¹ := by
    field_simp [hQ]
  rw [hc]
  have hsign : a ^ 2 * (v : ℝ)⁻¹ = -(1 - (v : ℝ)⁻¹) := by
    field_simp [hvreal]
    nlinarith [hav]
  rw [hsign]
  module

end MomentFreeMixtureScore


section OUOriginalFisher

variable (μ : Measure E) [IsProbabilityMeasure μ]
variable (s : SmoothFiniteRelativeFisherSetting μ)

/-- Conditional second moment of the genuine original relative score at OU
parameter `z`. -/
def ouConditionalSourceScoreSq (z : ℝ) : ℝ :=
  ∫ y : E, ‖∫ h, densityRelativeScore s.density h ∂
    (vectorInputOutputLaw μ (Real.sqrt z) (ouNoiseVariance z)).condKernel y‖ ^ 2
    ∂(ouLaw μ z)

/-- The genuine OU score is the posterior original-source score, almost surely
for the actual output law. -/
lemma vectorOURelativeScore_ae_eq_smul_integral_sourceScore {z : ℝ}
    (hz0 : 0 < z) (hz1 : z < 1) :
    ∀ᵐ y ∂ouLaw μ z,
      vectorMixtureRelativeScore μ (Real.sqrt z) (ouNoiseVariance z) y =
        Real.sqrt z • (∫ h, densityRelativeScore s.density h ∂
          (vectorInputOutputLaw μ (Real.sqrt z) (ouNoiseVariance z)).condKernel y) := by
  letI : NeZero (ouNoiseVariance z) := ⟨ouNoiseVariance_ne_zero hz1⟩
  have ha : Real.sqrt z ≠ 0 := (Real.sqrt_pos.mpr hz0).ne'
  have hav : (Real.sqrt z) ^ 2 + (ouNoiseVariance z : ℝ) = 1 := by
    rw [Real.sq_sqrt hz0.le, ouNoiseVariance_coe hz1.le]
    ring
  have hbase : ∀ᵐ y ∂(vectorInputOutputLaw μ (Real.sqrt z) (ouNoiseVariance z)).fst,
      vectorMixtureRelativeScore μ (Real.sqrt z) (ouNoiseVariance z) y =
        Real.sqrt z • (∫ h, densityRelativeScore s.density h ∂
          (vectorInputOutputLaw μ (Real.sqrt z) (ouNoiseVariance z)).condKernel y) := by
    filter_upwards [vectorMixturePosteriorKernel_eq_condKernel μ (Real.sqrt z)
      (v := ouNoiseVariance z)] with y hy
    rw [← hy]
    exact (vectorMixtureRelativeScore_eq_smul_integral_sourceScore μ s
      (Real.sqrt z) (ouNoiseVariance_ne_zero hz1) ha hav y).symm
  rw [vectorInputOutputLaw_fst, vectorMixtureLaw_sqrt_eq_ouLaw μ hz1.le] at hbase
  exact hbase

/-- The conditional original score has a genuine second moment, the OU Fisher
formula is exactly `z * M(z)`, and conditional Jensen gives `M(z) ≤ F`. -/
theorem ouConditionalSourceScoreSq_integrable_and_vectorOURelativeFisher
    {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    Integrable (fun y : E ↦ ‖∫ h, densityRelativeScore s.density h ∂
      (vectorInputOutputLaw μ (Real.sqrt z) (ouNoiseVariance z)).condKernel y‖ ^ 2)
      (ouLaw μ z) ∧
    Integrable (fun y : E ↦ ‖vectorMixtureRelativeScore μ (Real.sqrt z)
      (ouNoiseVariance z) y‖ ^ 2) (ouLaw μ z) ∧
    vectorOURelativeFisher μ z = z * ouConditionalSourceScoreSq μ s z ∧
    ouConditionalSourceScoreSq μ s z ≤ relativeFisher μ s.density := by
  let a : ℝ := Real.sqrt z
  let v : ℝ≥0 := ouNoiseVariance z
  let ρ : Measure (E × E) := vectorInputOutputLaw μ a v
  let S : E → E := densityRelativeScore s.density
  have hScont : Continuous S := continuous_densityRelativeScore
    s.density_contDiff s.density_positive
  have hF : Integrable (fun h : E ↦ ‖S h‖ ^ 2) μ := s.finiteRelativeFisher
  have hSmem : MemLp S 2 μ :=
    (memLp_two_iff_integrable_sq_norm hScont.aestronglyMeasurable).mpr hF
  have hjoint : MemLp (fun q : E × E ↦ S q.2) 2 ρ := by
    dsimp only [ρ]
    unfold vectorInputOutputLaw
    apply (memLp_map_measure_iff
      ((hScont.measurable.comp measurable_snd).aestronglyMeasurable)
      (by fun_prop)).mpr
    simpa only [Function.comp_def] using hSmem.comp_fst (stdGaussian E)
  have hcondInt := integrable_sq_norm_integral_condKernel_of_memLp ρ
    (fun q : E × E ↦ S q.2) hjoint
  have hcondLe := integral_sq_norm_integral_condKernel_le_of_memLp ρ
    (fun q : E × E ↦ S q.2) hjoint
  have hlaw : ρ.fst = ouLaw μ z := by
    dsimp only [ρ, a, v]
    rw [vectorInputOutputLaw_fst, vectorMixtureLaw_sqrt_eq_ouLaw μ hz1.le]
  rw [hlaw] at hcondInt hcondLe
  have hae := vectorOURelativeScore_ae_eq_smul_integral_sourceScore μ s hz0 hz1
  have hae2 : (fun y : E ↦ ‖vectorMixtureRelativeScore μ a v y‖ ^ 2) =ᵐ[ouLaw μ z]
      (fun y ↦ z * ‖∫ h, S h ∂ρ.condKernel y‖ ^ 2) := by
    filter_upwards [hae] with y hy
    dsimp only [a, v] at hy ⊢
    rw [hy, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr hz0),
      mul_pow, Real.sq_sqrt hz0.le]
  have hscoreInt : Integrable (fun y : E ↦ ‖vectorMixtureRelativeScore μ a v y‖ ^ 2)
      (ouLaw μ z) := (hcondInt.const_mul z).congr hae2.symm
  have hformula : vectorOURelativeFisher μ z = z * ouConditionalSourceScoreSq μ s z := by
    unfold vectorOURelativeFisher ouConditionalSourceScoreSq
    dsimp only [a, v, ρ, S] at hae2 ⊢
    calc
      (∫ y, ‖vectorMixtureRelativeScore μ (Real.sqrt z) (ouNoiseVariance z) y‖ ^ 2
          ∂(ouLaw μ z)) =
          ∫ y, z * ‖∫ h, densityRelativeScore s.density h ∂
            (vectorInputOutputLaw μ (Real.sqrt z) (ouNoiseVariance z)).condKernel y‖ ^ 2
            ∂(ouLaw μ z) := integral_congr_ae hae2
      _ = _ := integral_const_mul _ _
  have hsourceInt : (∫ q : E × E, ‖S q.2‖ ^ 2 ∂ρ) = relativeFisher μ s.density := by
    dsimp only [ρ]
    unfold vectorInputOutputLaw
    rw [integral_map (μ := μ.prod (stdGaussian E))
      (φ := fun p : E × E ↦ (a • p.1 + Real.sqrt (v : ℝ) • p.2, p.1))
      (f := fun q : E × E ↦ ‖S q.2‖ ^ 2) (by fun_prop)
      (((hScont.norm.pow 2).measurable.comp measurable_snd).aestronglyMeasurable)]
    simp only [Function.comp_def]
    rw [integral_prod _ (hF.comp_fst (stdGaussian E))]
    simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
      one_smul]
    rfl
  have hMle : ouConditionalSourceScoreSq μ s z ≤ relativeFisher μ s.density := by
    rw [← hsourceInt]
    dsimp only [ouConditionalSourceScoreSq, a, v, ρ, S] at hcondLe ⊢
    exact hcondLe
  exact ⟨hcondInt, hscoreInt, hformula, hMle⟩

end OUOriginalFisher

end
end GaussianZ.OUModel

#print axioms GaussianZ.OUModel.integral_gaussianDensity_mul_fderiv_log
#print axioms GaussianZ.OUModel.integral_gaussianDensity_smul_relativeScore_eq
#print axioms GaussianZ.OUModel.vectorMixtureRelativeScore_eq_of_decay
#print axioms GaussianZ.OUModel.vectorMixtureRelativeScore_eq_smul_integral_sourceScore
#print axioms GaussianZ.OUModel.vectorOURelativeScore_ae_eq_smul_integral_sourceScore
#print axioms GaussianZ.OUModel.ouConditionalSourceScoreSq_integrable_and_vectorOURelativeFisher
