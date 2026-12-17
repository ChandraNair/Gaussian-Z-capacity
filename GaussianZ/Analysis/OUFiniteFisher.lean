import GaussianZ.Analysis.VectorRotatedScore

/-!
# Finite relative Fisher information after positive-noise OU smoothing

This file proves the finite-Fisher regularization estimate from the frozen OU
argument. The source law is an arbitrary probability law with a finite second
moment. At every `0 ≤ z < 1`, the genuine vector Gaussian-mixture relative
score is square-integrable under the actual OU output law and its second moment
is at most `z * E‖H‖² + z² / (1-z) * finrank E`.

The proof uses conditional `L²` contraction and the explicit Bayes residual;
it does not assume smoothness or absolute continuity of the source law.
-/

namespace GaussianZ.OUModel

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The standard Gaussian has second moment equal to the dimension, including
in dimension zero. -/
lemma integral_norm_sq_stdGaussian_vector :
    (∫ x : E, ‖x‖ ^ 2 ∂(stdGaussian E)) = Module.finrank ℝ E := by
  let b := stdOrthonormalBasis ℝ E
  have hG2 : Integrable (fun x : E ↦ ‖x‖ ^ 2) (stdGaussian E) := by
    simpa using (IsGaussian.memLp_two_id.norm.integrable_sq
      (μ := stdGaussian E))
  have hcoordint (i : Fin (Module.finrank ℝ E)) :
      Integrable (fun x : E ↦ (inner ℝ (b i) x) ^ 2) (stdGaussian E) := by
    apply Integrable.mono' hG2 (by fun_prop)
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hi := abs_real_inner_le_norm (b i) x
    have hbi : ‖b i‖ = 1 := b.orthonormal.1 i
    rw [hbi, one_mul] at hi
    have hs := mul_self_le_mul_self (abs_nonneg (inner ℝ (b i) x)) hi
    simpa only [← pow_two, sq_abs] using hs
  calc
    (∫ x : E, ‖x‖ ^ 2 ∂(stdGaussian E)) =
        ∫ x : E, ∑ i, (inner ℝ (b i) x) ^ 2 ∂(stdGaussian E) := by
      apply integral_congr_ae
      filter_upwards with x
      exact (b.sum_sq_inner_right x).symm
    _ = ∑ i, ∫ x : E, (inner ℝ (b i) x) ^ 2 ∂(stdGaussian E) := by
      rw [integral_finsetSum]
      exact fun i _ ↦ hcoordint i
    _ = ∑ _i : Fin (Module.finrank ℝ E), (1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hvar := variance_dual_stdGaussian (E := E) (innerSL ℝ (b i))
      rw [variance_of_integral_eq_zero (by fun_prop)
        (integral_strongDual_stdGaussian (innerSL ℝ (b i)))] at hvar
      simpa [innerSL_apply_apply, innerSL_apply_norm, b.orthonormal.1 i] using hvar
    _ = Module.finrank ℝ E := by simp

/-- Conditional means contract the second moment. This is the vector Jensen
step, with all global and fiber integrability derived from `MemLp f 2 ρ`. -/
lemma integrable_sq_norm_integral_condKernel_of_memLp
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {Y Ω : Type*} [MeasurableSpace Y] [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [Nonempty Ω]
    (ρ : Measure (Y × Ω)) [IsFiniteMeasure ρ] (f : Y × Ω → F)
    (hf : MemLp f 2 ρ) :
    Integrable (fun y ↦ ‖∫ ω, f (y, ω) ∂ρ.condKernel y‖ ^ 2) ρ.fst := by
  have hf2 : Integrable (fun p ↦ ‖f p‖ ^ 2) ρ :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hf1 : Integrable f ρ := hf.integrable (by norm_num)
  have hconv : ConvexOn ℝ (Set.univ : Set F) (fun x ↦ ‖x‖ ^ 2) := by
    change ConvexOn ℝ Set.univ ((Norm.norm : F → ℝ) ^ 2)
    exact convexOn_univ_norm.pow (fun x _ ↦ norm_nonneg x) 2
  have hcont : ContinuousOn (fun x : F ↦ ‖x‖ ^ 2) Set.univ :=
    (continuous_norm.pow 2).continuousOn
  have hj : ∀ᵐ y ∂ρ.fst,
      ‖∫ ω, f (y, ω) ∂ρ.condKernel y‖ ^ 2 ≤
        ∫ ω, ‖f (y, ω)‖ ^ 2 ∂ρ.condKernel y := by
    filter_upwards [hf1.condKernel_ae, hf2.condKernel_ae] with y hy hy2
    have h := hconv.map_integral_le hcont isClosed_univ
      (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _) hy hy2
    simpa only [Function.comp_def] using h
  apply Integrable.mono' hf2.integral_condKernel
    (hf.aestronglyMeasurable.integral_condKernel.norm.pow 2)
  filter_upwards [hj] with y hy
  simpa only [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)] using hy

/-- Integrated form of conditional-`L²` contraction. -/
lemma integral_sq_norm_integral_condKernel_le_of_memLp
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {Y Ω : Type*} [MeasurableSpace Y] [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [Nonempty Ω]
    (ρ : Measure (Y × Ω)) [IsFiniteMeasure ρ] (f : Y × Ω → F)
    (hf : MemLp f 2 ρ) :
    (∫ y, ‖∫ ω, f (y, ω) ∂ρ.condKernel y‖ ^ 2 ∂ρ.fst) ≤
      ∫ p, ‖f p‖ ^ 2 ∂ρ := by
  have hf2 : Integrable (fun p ↦ ‖f p‖ ^ 2) ρ :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hf1 : Integrable f ρ := hf.integrable (by norm_num)
  have hconv : ConvexOn ℝ (Set.univ : Set F) (fun x ↦ ‖x‖ ^ 2) := by
    change ConvexOn ℝ Set.univ ((Norm.norm : F → ℝ) ^ 2)
    exact convexOn_univ_norm.pow (fun x _ ↦ norm_nonneg x) 2
  have hcont : ContinuousOn (fun x : F ↦ ‖x‖ ^ 2) Set.univ :=
    (continuous_norm.pow 2).continuousOn
  have hj : ∀ᵐ y ∂ρ.fst,
      ‖∫ ω, f (y, ω) ∂ρ.condKernel y‖ ^ 2 ≤
        ∫ ω, ‖f (y, ω)‖ ^ 2 ∂ρ.condKernel y := by
    filter_upwards [hf1.condKernel_ae, hf2.condKernel_ae] with y hy hy2
    have h := hconv.map_integral_le hcont isClosed_univ
      (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _) hy hy2
    simpa only [Function.comp_def] using h
  calc
    (∫ y, ‖∫ ω, f (y, ω) ∂ρ.condKernel y‖ ^ 2 ∂ρ.fst) ≤
        ∫ y, ∫ ω, ‖f (y, ω)‖ ^ 2 ∂ρ.condKernel y ∂ρ.fst := by
      exact integral_mono_ae
        (integrable_sq_norm_integral_condKernel_of_memLp ρ f hf)
        hf2.integral_condKernel hj
    _ = ∫ p, ‖f p‖ ^ 2 ∂ρ := Measure.integral_condKernel hf2

/-- The residual whose conditional mean is the OU relative score.  Here the
output/input pair is `(y,h)`, with `y = a • h + √v • g`. -/
def ouResidualTest (a : ℝ) (v : ℝ≥0) (p : E × E) : E :=
  (a * (v : ℝ)⁻¹) • p.2 - (a ^ 2 * (v : ℝ)⁻¹) • p.1

variable (μ : Measure E) [IsProbabilityMeasure μ]

/-- Bayes' rule identifies the relative score as the residual posterior mean. -/
lemma integral_ouResidualTest_posterior {a : ℝ} {v : ℝ≥0} [NeZero v]
    (hid : Integrable (fun h : E ↦ h) μ) (hav : a ^ 2 + (v : ℝ) = 1) (y : E) :
    (∫ h, ouResidualTest a v (y, h) ∂vectorMixturePosteriorKernel μ a v y) =
      vectorMixtureRelativeScore μ a v y := by
  letI := vectorMixturePosteriorKernel_isMarkov μ a (v := v)
  have hvreal : (v : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne v)
  have hi := integrable_id_vectorMixturePosteriorKernel μ a (v := v) hid y
  have hcoeff : 1 - (v : ℝ)⁻¹ = -(a ^ 2 * (v : ℝ)⁻¹) := by
    field_simp [hvreal]
    linear_combination hav
  unfold ouResidualTest
  rw [integral_sub (μ := vectorMixturePosteriorKernel μ a v y)
      (f := fun h : E ↦ (a * (v : ℝ)⁻¹) • h)
      (g := fun _h : E ↦ (a ^ 2 * (v : ℝ)⁻¹) • y)
      (hi.smul _) ((integrable_const y).smul _),
    integral_smul, integral_smul, integral_const,
    integral_id_vectorMixturePosteriorKernel,
    vectorMixtureRelativeScore_eq μ a (NeZero.ne v) hid y]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  rw [hcoeff]
  module

/-- The same score/posterior identity for the canonical conditional kernel,
at almost every output. -/
lemma vectorMixtureRelativeScore_ae_eq_integral_ouResidualTest
    {a : ℝ} {v : ℝ≥0} [NeZero v]
    (hid : Integrable (fun h : E ↦ h) μ) (hav : a ^ 2 + (v : ℝ) = 1) :
    ∀ᵐ y ∂(vectorInputOutputLaw μ a v).fst,
      vectorMixtureRelativeScore μ a v y =
        ∫ h, ouResidualTest a v (y, h) ∂(vectorInputOutputLaw μ a v).condKernel y := by
  filter_upwards [vectorMixturePosteriorKernel_eq_condKernel μ a (v := v)] with y hy
  rw [← hy]
  exact (integral_ouResidualTest_posterior μ hid hav y).symm

/-- On the underlying independent product, the residual is
`a • H - (a² / √v) • G`. -/
lemma ouResidualTest_comp_outputInput {a : ℝ} {v : ℝ≥0}
    (hv : v ≠ 0) (hav : a ^ 2 + (v : ℝ) = 1) (p : E × E) :
    ouResidualTest a v (a • p.1 + Real.sqrt (v : ℝ) • p.2, p.1) =
      a • p.1 - (a ^ 2 / Real.sqrt (v : ℝ)) • p.2 := by
  have hvpos : (0 : ℝ) < v := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  have hvreal : (v : ℝ) ≠ 0 := ne_of_gt hvpos
  have hs : Real.sqrt (v : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hvpos).ne'
  have hcoef : a * (v : ℝ)⁻¹ - (a ^ 2 * (v : ℝ)⁻¹) * a = a := by
    field_simp [hvreal]
    linear_combination -a * hav
  have hnoise : (a ^ 2 * (v : ℝ)⁻¹) * Real.sqrt (v : ℝ) =
      a ^ 2 / Real.sqrt (v : ℝ) := by
    have hsq := Real.sq_sqrt hvpos.le
    field_simp [hvreal, hs]
    linear_combination a ^ 2 * hsq
  unfold ouResidualTest
  calc
    (a * (v : ℝ)⁻¹) • p.1 -
        (a ^ 2 * (v : ℝ)⁻¹) • (a • p.1 + Real.sqrt (v : ℝ) • p.2) =
        (a * (v : ℝ)⁻¹ - (a ^ 2 * (v : ℝ)⁻¹) * a) • p.1 -
          ((a ^ 2 * (v : ℝ)⁻¹) * Real.sqrt (v : ℝ)) • p.2 := by module
    _ = _ := by rw [hcoef, hnoise]

/-- Exact second moment of an independent linear residual. -/
lemma integral_norm_sq_product_residual (hH2 : Integrable (fun h : E ↦ ‖h‖ ^ 2) μ)
    (a b : ℝ) :
    (∫ p : E × E, ‖a • p.1 - b • p.2‖ ^ 2 ∂(μ.prod (stdGaussian E))) =
      a ^ 2 * (∫ h : E, ‖h‖ ^ 2 ∂μ) +
        b ^ 2 * (∫ g : E, ‖g‖ ^ 2 ∂stdGaussian E) := by
  have hHmem : MemLp (fun h : E ↦ h) 2 μ :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr hH2
  have hGmem : MemLp (fun g : E ↦ g) 2 (stdGaussian E) := by
    change MemLp id 2 (stdGaussian E)
    exact IsGaussian.memLp_two_id
  have hG2 : Integrable (fun g : E ↦ ‖g‖ ^ 2) (stdGaussian E) :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).mp hGmem
  have hH2P : Integrable (fun p : E × E ↦ ‖p.1‖ ^ 2) (μ.prod (stdGaussian E)) :=
    hH2.comp_fst _
  have hG2P : Integrable (fun p : E × E ↦ ‖p.2‖ ^ 2) (μ.prod (stdGaussian E)) :=
    hG2.comp_snd _
  have hcross : Integrable (fun p : E × E ↦ inner ℝ p.1 p.2)
      (μ.prod (stdGaussian E)) := by
    apply Integrable.mono' ((hH2P.add hG2P).const_mul (1 / 2 : ℝ)) (by fun_prop)
    filter_upwards with p
    rw [Real.norm_eq_abs]
    calc
      |inner ℝ p.1 p.2| ≤ ‖p.1‖ * ‖p.2‖ := abs_real_inner_le_norm _ _
      _ ≤ (1 / 2 : ℝ) * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := by
        nlinarith [sq_nonneg (‖p.1‖ - ‖p.2‖)]
  have hH2P_eval : (∫ p : E × E, ‖p.1‖ ^ 2 ∂(μ.prod (stdGaussian E))) =
      ∫ h : E, ‖h‖ ^ 2 ∂μ := by
    rw [integral_prod _ hH2P]
    simp
  have hG2P_eval : (∫ p : E × E, ‖p.2‖ ^ 2 ∂(μ.prod (stdGaussian E))) =
      ∫ g : E, ‖g‖ ^ 2 ∂stdGaussian E := by
    rw [integral_prod _ hG2P]
    simp
  have hcross0 : (∫ p : E × E, inner ℝ p.1 p.2 ∂(μ.prod (stdGaussian E))) = 0 := by
    rw [integral_prod _ hcross]
    have hi (h : E) : (∫ g : E, inner ℝ h g ∂stdGaussian E) = 0 := by
      change (∫ g : E, inner ℝ h (id g) ∂stdGaussian E) = 0
      rw [integral_inner IsGaussian.integrable_id]
      simp [integral_id_stdGaussian]
    simp_rw [hi]
    simp
  have hAa : Integrable (fun p : E × E ↦ a ^ 2 * ‖p.1‖ ^ 2)
      (μ.prod (stdGaussian E)) := hH2P.const_mul _
  have hBb : Integrable (fun p : E × E ↦ b ^ 2 * ‖p.2‖ ^ 2)
      (μ.prod (stdGaussian E)) := hG2P.const_mul _
  have hCab : Integrable (fun p : E × E ↦ 2 * (a * b) * inner ℝ p.1 p.2)
      (μ.prod (stdGaussian E)) := hcross.const_mul _
  have hpoint (p : E × E) : ‖a • p.1 - b • p.2‖ ^ 2 =
      a ^ 2 * ‖p.1‖ ^ 2 - 2 * (a * b) * inner ℝ p.1 p.2 +
        b ^ 2 * ‖p.2‖ ^ 2 := by
    rw [norm_sub_sq_real]
    simp only [norm_smul, Real.norm_eq_abs, real_inner_smul_left,
      real_inner_smul_right, mul_pow, sq_abs]
    ring
  rw [show (fun p : E × E ↦ ‖a • p.1 - b • p.2‖ ^ 2) = _ from funext hpoint]
  rw [integral_add (μ := μ.prod (stdGaussian E))
      (f := fun p : E × E ↦ a ^ 2 * ‖p.1‖ ^ 2 - 2 * (a * b) * inner ℝ p.1 p.2)
      (g := fun p : E × E ↦ b ^ 2 * ‖p.2‖ ^ 2) (hAa.sub hCab) hBb,
    integral_sub (μ := μ.prod (stdGaussian E)) hAa hCab,
    integral_const_mul, integral_const_mul, integral_const_mul, hcross0,
    hH2P_eval, hG2P_eval]
  ring

/-- The residual test has a genuine second moment under the output/input law. -/
lemma memLp_ouResidualTest {a : ℝ} {v : ℝ≥0}
    (hv : v ≠ 0) (hav : a ^ 2 + (v : ℝ) = 1)
    (hH2 : Integrable (fun h : E ↦ ‖h‖ ^ 2) μ) :
    MemLp (ouResidualTest a v) 2 (vectorInputOutputLaw μ a v) := by
  have hHmem : MemLp (fun h : E ↦ h) 2 μ :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr hH2
  have hGmem : MemLp (fun g : E ↦ g) 2 (stdGaussian E) := by
    change MemLp id 2 (stdGaussian E)
    exact IsGaussian.memLp_two_id
  have hRmem : MemLp (fun p : E × E ↦
      a • p.1 - (a ^ 2 / Real.sqrt (v : ℝ)) • p.2) 2 (μ.prod (stdGaussian E)) := by
    change MemLp ((a • fun p : E × E ↦ p.1) -
      ((a ^ 2 / Real.sqrt (v : ℝ)) • fun p : E × E ↦ p.2)) 2
        (μ.prod (stdGaussian E))
    exact ((hHmem.comp_fst (stdGaussian E)).const_smul a).sub
      ((hGmem.comp_snd μ).const_smul (a ^ 2 / Real.sqrt (v : ℝ)))
  rw [vectorInputOutputLaw]
  apply (memLp_map_measure_iff
    (by unfold ouResidualTest; fun_prop) (by fun_prop)).mpr
  simpa only [Function.comp_def, ouResidualTest_comp_outputInput hv hav] using hRmem

/-- Relative Fisher information of the smooth mixture, represented as the
second moment of its genuine relative score. -/
def vectorMixtureRelativeFisher (a : ℝ) (v : ℝ≥0) : ℝ :=
  ∫ y, ‖vectorMixtureRelativeScore μ a v y‖ ^ 2 ∂(vectorMixtureLaw μ a v)

/-- **Finite relative Fisher information after positive-noise smoothing.**
Only a finite input second moment is required.  The conclusion includes genuine
integrability, so the integral on the left is not a nonintegrable-zero value. -/
theorem vectorMixtureRelativeScore_sq_integrable_and_relativeFisher_le
    {a : ℝ} {v : ℝ≥0} (hv : v ≠ 0) (hav : a ^ 2 + (v : ℝ) = 1)
    (hH2 : Integrable (fun h : E ↦ ‖h‖ ^ 2) μ) :
    Integrable (fun y ↦ ‖vectorMixtureRelativeScore μ a v y‖ ^ 2)
      (vectorMixtureLaw μ a v) ∧
    vectorMixtureRelativeFisher μ a v ≤
      a ^ 2 * (∫ h : E, ‖h‖ ^ 2 ∂μ) +
        (a ^ 2) ^ 2 / (v : ℝ) * Module.finrank ℝ E := by
  letI : NeZero v := ⟨hv⟩
  have hHmem : MemLp (fun h : E ↦ h) 2 μ :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr hH2
  have hid : Integrable (fun h : E ↦ h) μ := hHmem.integrable (by norm_num)
  have hf := memLp_ouResidualTest μ hv hav hH2
  have hcondInt := integrable_sq_norm_integral_condKernel_of_memLp
    (vectorInputOutputLaw μ a v) (ouResidualTest a v) hf
  have hcondLe := integral_sq_norm_integral_condKernel_le_of_memLp
    (vectorInputOutputLaw μ a v) (ouResidualTest a v) hf
  have hae := vectorMixtureRelativeScore_ae_eq_integral_ouResidualTest μ hid hav
  have hae2 : (fun y ↦ ‖vectorMixtureRelativeScore μ a v y‖ ^ 2) =ᵐ[
      (vectorInputOutputLaw μ a v).fst]
      (fun y ↦ ‖∫ h, ouResidualTest a v (y, h)
        ∂(vectorInputOutputLaw μ a v).condKernel y‖ ^ 2) := by
    filter_upwards [hae] with y hy
    rw [hy]
  have hscoreInt : Integrable (fun y ↦ ‖vectorMixtureRelativeScore μ a v y‖ ^ 2)
      (vectorInputOutputLaw μ a v).fst := hcondInt.congr hae2.symm
  rw [vectorInputOutputLaw_fst] at hscoreInt
  refine ⟨hscoreInt, ?_⟩
  have hmapint :
      (∫ q, ‖ouResidualTest a v q‖ ^ 2 ∂(vectorInputOutputLaw μ a v)) =
        ∫ p : E × E, ‖a • p.1 - (a ^ 2 / Real.sqrt (v : ℝ)) • p.2‖ ^ 2
          ∂(μ.prod (stdGaussian E)) := by
    unfold vectorInputOutputLaw
    rw [integral_map (by fun_prop) (by unfold ouResidualTest; fun_prop)]
    simp only [ouResidualTest_comp_outputInput hv hav]
  have hvpos : (0 : ℝ) < v := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  have hb : (a ^ 2 / Real.sqrt (v : ℝ)) ^ 2 = (a ^ 2) ^ 2 / (v : ℝ) := by
    rw [div_pow, Real.sq_sqrt hvpos.le]
  unfold vectorMixtureRelativeFisher
  calc
    (∫ y, ‖vectorMixtureRelativeScore μ a v y‖ ^ 2 ∂(vectorMixtureLaw μ a v)) =
        ∫ y, ‖∫ h, ouResidualTest a v (y, h)
          ∂(vectorInputOutputLaw μ a v).condKernel y‖ ^ 2
          ∂(vectorInputOutputLaw μ a v).fst := by
      rw [← vectorInputOutputLaw_fst]
      exact integral_congr_ae hae2
    _ ≤ ∫ q, ‖ouResidualTest a v q‖ ^ 2 ∂(vectorInputOutputLaw μ a v) := hcondLe
    _ = ∫ p : E × E, ‖a • p.1 - (a ^ 2 / Real.sqrt (v : ℝ)) • p.2‖ ^ 2
        ∂(μ.prod (stdGaussian E)) := hmapint
    _ = a ^ 2 * (∫ h : E, ‖h‖ ^ 2 ∂μ) +
        (a ^ 2 / Real.sqrt (v : ℝ)) ^ 2 * (∫ g : E, ‖g‖ ^ 2 ∂stdGaussian E) :=
      integral_norm_sq_product_residual μ hH2 _ _
    _ = _ := by rw [integral_norm_sq_stdGaussian_vector, hb]

/-- Noise variance used for the OU parameter `z`. -/
def ouNoiseVariance (z : ℝ) : ℝ≥0 := (1 - z).toNNReal

lemma ouNoiseVariance_coe {z : ℝ} (hz : z ≤ 1) :
    (ouNoiseVariance z : ℝ) = 1 - z := by
  rw [ouNoiseVariance, Real.coe_toNNReal]
  exact sub_nonneg.mpr hz

lemma ouNoiseVariance_ne_zero {z : ℝ} (hz : z < 1) : ouNoiseVariance z ≠ 0 := by
  rw [← pos_iff_ne_zero, ouNoiseVariance]
  exact Real.toNNReal_pos.mpr (sub_pos.mpr hz)

/-- The general vector mixture at the OU parameters is exactly `ouLaw`. -/
lemma vectorMixtureLaw_sqrt_eq_ouLaw {z : ℝ} (hz : z ≤ 1) :
    vectorMixtureLaw μ (Real.sqrt z) (ouNoiseVariance z) = ouLaw μ z := by
  unfold vectorMixtureLaw ouLaw ouMap
  rw [ouNoiseVariance_coe hz]

/-- Relative Fisher information of the actual OU output law. -/
def vectorOURelativeFisher (z : ℝ) : ℝ :=
  ∫ y, ‖vectorMixtureRelativeScore μ (Real.sqrt z) (ouNoiseVariance z) y‖ ^ 2
    ∂(ouLaw μ z)

/-- **OU regularization bound.** For `0 ≤ z < 1`, the relative score is
square-integrable and its Fisher information has the exact source upper bound.
At `z = 0` the bound is zero.  The smooth positive-noise argument deliberately
excludes the unsmoothed endpoint `z = 1`; atomic source laws are allowed. -/
theorem vectorOURelativeScore_sq_integrable_and_relativeFisher_le
    (hH2 : Integrable (fun h : E ↦ ‖h‖ ^ 2) μ) {z : ℝ}
    (hz0 : 0 ≤ z) (hz1 : z < 1) :
    Integrable
      (fun y ↦ ‖vectorMixtureRelativeScore μ (Real.sqrt z) (ouNoiseVariance z) y‖ ^ 2)
      (ouLaw μ z) ∧
    vectorOURelativeFisher μ z ≤
      z * (∫ h : E, ‖h‖ ^ 2 ∂μ) +
        z ^ 2 / (1 - z) * Module.finrank ℝ E := by
  have hv := ouNoiseVariance_ne_zero hz1
  letI : NeZero (ouNoiseVariance z) := ⟨hv⟩
  have hav : (Real.sqrt z) ^ 2 + (ouNoiseVariance z : ℝ) = 1 := by
    rw [Real.sq_sqrt hz0, ouNoiseVariance_coe hz1.le]
    ring
  have h := vectorMixtureRelativeScore_sq_integrable_and_relativeFisher_le μ hv hav hH2
  have hlaw := vectorMixtureLaw_sqrt_eq_ouLaw μ hz1.le
  have hzpow : (Real.sqrt z) ^ 2 = z := Real.sq_sqrt hz0
  rw [hzpow, ouNoiseVariance_coe hz1.le] at h
  refine ⟨?_, ?_⟩
  · rw [← hlaw]
    exact h.1
  · unfold vectorOURelativeFisher
    rw [← hlaw]
    exact h.2

#print axioms GaussianZ.OUModel.integral_norm_sq_stdGaussian_vector
#print axioms GaussianZ.OUModel.integrable_sq_norm_integral_condKernel_of_memLp
#print axioms GaussianZ.OUModel.integral_sq_norm_integral_condKernel_le_of_memLp
#print axioms GaussianZ.OUModel.integral_ouResidualTest_posterior
#print axioms GaussianZ.OUModel.vectorMixtureRelativeScore_ae_eq_integral_ouResidualTest
#print axioms GaussianZ.OUModel.ouResidualTest_comp_outputInput
#print axioms GaussianZ.OUModel.integral_norm_sq_product_residual
#print axioms GaussianZ.OUModel.memLp_ouResidualTest
#print axioms GaussianZ.OUModel.vectorMixtureRelativeScore_sq_integrable_and_relativeFisher_le
#print axioms GaussianZ.OUModel.vectorMixtureLaw_sqrt_eq_ouLaw
#print axioms GaussianZ.OUModel.vectorOURelativeScore_sq_integrable_and_relativeFisher_le

end
end GaussianZ.OUModel
