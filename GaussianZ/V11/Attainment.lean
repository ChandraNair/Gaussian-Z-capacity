import GaussianZ.V11.ReproductionCost
import GaussianZ.V11.RotationMGF
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Attainment of the posterior-normalization minimization

Rather than assuming weak lower semicontinuity of relative entropy, we use
the equivalent logarithmic normalization minimization (5) in the manuscript.
Compactify the finite-dimensional reproduction space by one point, extend
the Gaussian-shaped kernel by zero there, minimize the extended objective
by compactness and Fatou, then map the added point to the origin. This
last operation can only increase the normalization, so cannot increase
the objective.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped ENNReal OnePoint NNReal RealInnerProductSpace

namespace GaussianZ.V11.Attainment

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [ProperSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

set_option linter.unusedSectionVars false

local instance : MeasurableSpace (OnePoint E) := borel _
local instance : BorelSpace (OnePoint E) := ⟨rfl⟩

private def sphereHomeo :
    OnePoint E ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E + 1))) 1 :=
  onePointEquivSphereOfFinrankEq (by simp)

local instance : SecondCountableTopology (OnePoint E) :=
  (sphereHomeo (E := E)).secondCountableTopology

local instance : MetrizableSpace (OnePoint E) :=
  (sphereHomeo (E := E)).isEmbedding.metrizableSpace

/-- The extended nonnegative logarithmic loss; at zero this is infinity
rather than the totalized real logarithm's value. -/
def negLogLoss (z : ℝ) : ℝ≥0∞ :=
  (-(ENNReal.log (ENNReal.ofReal z))).toENNReal

theorem negLogLoss_continuous : Continuous negLogLoss := by
  unfold negLogLoss
  exact EReal.continuous_toENNReal.comp
    (ENNReal.continuous_log.comp ENNReal.continuous_ofReal).neg

theorem negLogLoss_antitone : Antitone negLogLoss := by
  intro z₁ z₂ h
  exact EReal.toENNReal_le_toENNReal
    (EReal.neg_le_neg_iff.mpr (ENNReal.log_le_log (ENNReal.ofReal_le_ofReal h)))

theorem negLogLoss_eq_of_pos {z : ℝ} (hz : 0 < z) :
    negLogLoss z = ENNReal.ofReal (-Real.log z) := by
  unfold negLogLoss
  rw [ENNReal.log_ofReal_of_pos hz, ← EReal.coe_neg]
  simp

/-- Extend the Gaussian-shaped kernel continuously by zero at infinity. -/
def compactKernel (ℓ : ℝ) (x : E) (j : OnePoint E) : ℝ :=
  j.elim 0 (fun q => Real.exp (-‖x-q‖ ^ 2 / (2*ℓ)))

theorem compactKernel_continuous (ℓ : ℝ) (hℓ : 0 < ℓ) (x : E) :
    Continuous (compactKernel ℓ x) := by
  rw [OnePoint.continuous_iff]
  constructor
  · change Tendsto (fun j : E => Real.exp (-‖x-j‖ ^ 2 / (2*ℓ)))
      (coclosedCompact E) (𝓝 0)
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    have hdist : Tendsto (fun j : E => ‖x-j‖) (Bornology.cobounded E) atTop :=
      tendsto_norm_cobounded_atTop.comp (tendsto_const_sub_cobounded x)
    have hsq : Tendsto (fun j : E => ‖x-j‖ ^ 2) (Bornology.cobounded E) atTop :=
      (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp hdist
    have hcoeff : -(2*ℓ)⁻¹ < 0 := neg_lt_zero.mpr (inv_pos.mpr (by positivity))
    have h := Real.tendsto_exp_atBot.comp (hsq.const_mul_atTop_of_neg hcoeff)
    convert h using 1
    ext j
    simp only [Function.comp_apply, div_eq_mul_inv, neg_mul]
    ring_nf
  · change Continuous (fun j : E => Real.exp (-‖x-j‖ ^ 2 / (2*ℓ)))
    fun_prop

theorem compactKernel_continuous_source (ℓ : ℝ) (j : OnePoint E) :
    Continuous (fun x : E => compactKernel ℓ x j) := by
  cases j using OnePoint.rec with
  | infty => exact continuous_const
  | coe q =>
    change Continuous (fun x : E => Real.exp (-‖x-q‖ ^ 2 / (2*ℓ)))
    fun_prop

theorem compactKernel_nonneg (ℓ : ℝ) (x : E) (j : OnePoint E) :
    0 ≤ compactKernel ℓ x j := by
  cases j using OnePoint.rec with
  | infty => exact le_rfl
  | coe q => exact (Real.exp_pos _).le

theorem compactKernel_le_one (ℓ : ℝ) (hℓ : 0 < ℓ) (x : E) (j : OnePoint E) :
    compactKernel ℓ x j ≤ 1 := by
  cases j using OnePoint.rec with
  | infty => exact zero_le_one
  | coe q => exact Mixture.exp_integrand_le_one hℓ x q

theorem compactKernel_integrable (ℓ : ℝ) (hℓ : 0 < ℓ) (x : E)
    (ν : ProbabilityMeasure (OnePoint E)) :
    Integrable (compactKernel ℓ x) (ν : Measure (OnePoint E)) := by
  refine (integrable_const (1 : ℝ)).mono' ?_ ?_
  · exact (compactKernel_continuous ℓ hℓ x).aestronglyMeasurable
  · exact ae_of_all _ fun j => by
      rw [Real.norm_eq_abs, abs_of_nonneg (compactKernel_nonneg ℓ x j)]
      exact compactKernel_le_one ℓ hℓ x j

/-- Normalization after adjoining the zero-kernel point at infinity. -/
def compactNorm (ν : ProbabilityMeasure (OnePoint E)) (ℓ : ℝ) (x : E) : ℝ :=
  ∫ j, compactKernel ℓ x j ∂(ν : Measure (OnePoint E))

theorem compactNorm_continuous_measure (ℓ : ℝ) (hℓ : 0 < ℓ) (x : E) :
    Continuous (fun ν : ProbabilityMeasure (OnePoint E) => compactNorm ν ℓ x) := by
  let f : C(OnePoint E, ℝ) := ⟨compactKernel ℓ x, compactKernel_continuous ℓ hℓ x⟩
  exact ProbabilityMeasure.continuous_integral_continuousMap f

theorem compactNorm_continuous_source (ν : ProbabilityMeasure (OnePoint E))
    (ℓ : ℝ) (hℓ : 0 < ℓ) :
    Continuous (compactNorm ν ℓ) := by
  unfold compactNorm
  apply continuous_of_dominated (bound := fun _ => (1 : ℝ))
  · intro x
    exact (compactKernel_continuous ℓ hℓ x).aestronglyMeasurable
  · intro x
    exact ae_of_all _ fun j => by
      rw [Real.norm_eq_abs, abs_of_nonneg (compactKernel_nonneg ℓ x j)]
      exact compactKernel_le_one ℓ hℓ x j
  · exact integrable_const _
  · exact ae_of_all _ (compactKernel_continuous_source ℓ)

/-- Extended objective on the compactified space. -/
def compactObjective (μ : Measure E) (ℓ : ℝ) (ν : ProbabilityMeasure (OnePoint E)) :
    ℝ≥0∞ :=
  ∫⁻ x, negLogLoss (compactNorm ν ℓ x) ∂μ

theorem compactObjective_lsc (μ : Measure E) (ℓ : ℝ) (hℓ : 0 < ℓ) :
    LowerSemicontinuous (compactObjective μ ℓ) := by
  rw [lowerSemicontinuous_iff_le_liminf]
  intro ν
  unfold compactObjective
  calc
    _ = ∫⁻ x, liminf (fun ν' => negLogLoss (compactNorm ν' ℓ x)) (𝓝 ν) ∂μ := by
      apply lintegral_congr
      intro x
      have ht : Tendsto (fun ν' : ProbabilityMeasure (OnePoint E) =>
          negLogLoss (compactNorm ν' ℓ x)) (𝓝 ν) (𝓝 (negLogLoss (compactNorm ν ℓ x))) :=
        (negLogLoss_continuous.comp (compactNorm_continuous_measure ℓ hℓ x)).continuousAt
      exact ht.liminf_eq.symm
    _ ≤ _ := lintegral_liminf_le (fun ν' =>
      (negLogLoss_continuous.comp (compactNorm_continuous_source ν' ℓ hℓ)).measurable)

/-- Existence on the compactified reproduction space follows from its
weak compactness and the lower semicontinuity just proved. -/
theorem compactObjective_attains (μ : Measure E) (ℓ : ℝ) (hℓ : 0 < ℓ) :
    ∃ ν : ProbabilityMeasure (OnePoint E),
      ∀ ξ, compactObjective μ ℓ ν ≤ compactObjective μ ℓ ξ := by
  obtain ⟨ν, -, hν⟩ := LowerSemicontinuousOn.exists_isMinOn
    (univ_nonempty : (univ : Set (ProbabilityMeasure (OnePoint E))).Nonempty)
    isCompact_univ ((compactObjective_lsc μ ℓ hℓ).lowerSemicontinuousOn univ)
  exact ⟨ν, fun ξ => isMinOn_iff.mp hν ξ (mem_univ _)⟩

/-- Sending the added point to zero is measurable. -/
def retract (j : OnePoint E) : E := j.elim 0 id

theorem retract_measurable : Measurable (retract (E := E)) := by
  let f : E → OnePoint E := OnePoint.some
  have hf : MeasurableEmbedding f := OnePoint.isOpenEmbedding_coe.measurableEmbedding
  have heq : retract (E := E) = Function.extend f id (fun _ => (0 : E)) := by
    ext j
    cases j using OnePoint.rec with
    | infty =>
      rw [Function.extend_apply']
      · rfl
      · exact fun ⟨j,hj⟩ => OnePoint.coe_ne_infty j hj
    | coe j =>
      rw [hf.injective.extend_apply]
      rfl
  rw [heq]
  exact hf.measurable_extend measurable_id measurable_const

/-- Extended objective on the original reproduction space. -/
def objective (μ : Measure E) (ℓ : ℝ) (ν : ProbabilityMeasure E) : ℝ≥0∞ :=
  ∫⁻ x, negLogLoss (Mixture.kernel (ν : Measure E) ℓ x) ∂μ

theorem compactNorm_map (ν : ProbabilityMeasure E) (ℓ : ℝ) (hℓ : 0 < ℓ) (x : E) :
    compactNorm (ν.map OnePoint.some) ℓ x =
      Mixture.kernel (ν : Measure E) ℓ x := by
  unfold compactNorm Mixture.kernel
  rw [ProbabilityMeasure.toMeasure_map,
    integral_map OnePoint.continuous_coe.measurable.aemeasurable
      (compactKernel_continuous ℓ hℓ x).aestronglyMeasurable]
  rfl

theorem compactObjective_map (μ : Measure E) (ℓ : ℝ) (hℓ : 0 < ℓ) (ν : ProbabilityMeasure E) :
    compactObjective μ ℓ (ν.map OnePoint.some) =
      objective μ ℓ ν := by
  unfold compactObjective objective
  simp_rw [compactNorm_map ν ℓ hℓ]

/-- Retracting the compactification increases the kernel pointwise:
the added point had zero contribution and now has a positive one. -/
theorem compactNorm_le_retract (ν : ProbabilityMeasure (OnePoint E))
    (ℓ : ℝ) (hℓ : 0 < ℓ) (x : E) :
    compactNorm ν ℓ x ≤ Mixture.kernel
      ((ν.map retract : ProbabilityMeasure E) : Measure E) ℓ x := by
  unfold compactNorm Mixture.kernel
  rw [ProbabilityMeasure.toMeasure_map, integral_map retract_measurable.aemeasurable
    (by fun_prop : AEStronglyMeasurable (fun j : E => Real.exp (-‖x-j‖ ^ 2 / (2*ℓ))) _)]
  apply integral_mono (compactKernel_integrable ℓ hℓ x ν)
  · exact (Mixture.exp_integrand_integrable (ν := ((ν.map retract :
      ProbabilityMeasure E) : Measure E)) hℓ x).comp_aemeasurable retract_measurable.aemeasurable
  · intro j
    cases j using OnePoint.rec with
    | infty => exact (Real.exp_pos _).le
    | coe q => exact le_rfl

theorem objective_le_retract (μ : Measure E) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (ν : ProbabilityMeasure (OnePoint E)) :
    objective μ ℓ (ν.map retract) ≤ compactObjective μ ℓ ν :=
  lintegral_mono fun x => negLogLoss_antitone (compactNorm_le_retract ν ℓ hℓ x)

/-- The original extended normalization minimization has a minimizer.
No weak-lower-semicontinuity assertion about KL or mutual information
is needed for this direct route. -/
theorem objective_attains (μ : Measure E) (ℓ : ℝ) (hℓ : 0 < ℓ) :
    ∃ ν : ProbabilityMeasure E, ∀ ξ, objective μ ℓ ν ≤ objective μ ℓ ξ := by
  obtain ⟨ν, hν⟩ := compactObjective_attains μ ℓ hℓ
  refine ⟨ν.map retract, fun ξ => ?_⟩
  calc
    _ ≤ compactObjective μ ℓ ν := objective_le_retract μ ℓ hℓ ν
    _ ≤ compactObjective μ ℓ (ξ.map OnePoint.some) := hν _
    _ = _ := compactObjective_map μ ℓ hℓ ξ

/-- The extended and real formulations agree when the log penalty is
integrable. This prevents using the totalized Bochner integral for an
infinite objective. -/
theorem objective_eq_of_integrable (μ : Measure E) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (ν : ProbabilityMeasure E)
    (hi : Integrable (fun x => -Real.log (Mixture.kernel (ν : Measure E) ℓ x)) μ) :
    objective μ ℓ ν =
      ENNReal.ofReal (∫ x, -Real.log (Mixture.kernel (ν : Measure E) ℓ x) ∂μ) := by
  unfold objective
  simp_rw [negLogLoss_eq_of_pos (Mixture.kernel_pos hℓ _)]
  exact (ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ (Mixture.negLog_kernel_nonneg hℓ))).symm

/-- Attainment of the real normalization objective, with explicit
integrability conditions (a finite source second moment will imply
these through the bounded-ball-mass estimate). -/
theorem real_objective_attains (μ : Measure E) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (hi : ∀ ν : ProbabilityMeasure E,
      Integrable (fun x => -Real.log (Mixture.kernel (ν : Measure E) ℓ x)) μ) :
    ∃ ν : ProbabilityMeasure E, ∀ ξ : ProbabilityMeasure E,
      (∫ x, -Real.log (Mixture.kernel (ν : Measure E) ℓ x) ∂μ) ≤
        ∫ x, -Real.log (Mixture.kernel (ξ : Measure E) ℓ x) ∂μ := by
  obtain ⟨ν, hν⟩ := objective_attains μ ℓ hℓ
  refine ⟨ν, fun ξ => ?_⟩
  have hh := hν ξ
  rw [objective_eq_of_integrable μ ℓ hℓ ν (hi ν),
    objective_eq_of_integrable μ ℓ hℓ ξ (hi ξ)] at hh
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg
    (Mixture.negLog_kernel_nonneg hℓ))).1 hh

/-- Actual finite-real normalization minimization (5) for any finite-second-
moment probability source. No moment bound on the candidate reproduction
distributions is assumed. -/
theorem normalizationObjective_attains (μ : Measure E) [IsProbabilityMeasure μ]
    (ℓ : ℝ) (hℓ : 0 < ℓ) (hμ : Integrable (fun x : E => ‖x‖ ^ 2) μ) :
    ∃ ν : Measure E, IsProbabilityMeasure ν ∧
      ∀ ξ : Measure E, IsProbabilityMeasure ξ →
        Reproduction.normalizationObjective μ ν ℓ ≤ Reproduction.normalizationObjective μ ξ ℓ := by
  obtain ⟨ν, hν⟩ := real_objective_attains μ ℓ hℓ (fun ξ =>
    Reproduction.integrable_negLog_kernel (ν := (ξ : Measure E)) hℓ hμ)
  refine ⟨(ν : Measure E), inferInstance, ?_⟩
  intro ξ hξ
  let ξprob : ProbabilityMeasure E := ⟨ξ, hξ⟩
  exact hν ξprob

/-- An extended-integral directional MGF bound controls real exponential
moments, so the existing subgaussian theory applies without silently assuming
exponential integrability. -/
theorem directional_of_lintegral_bound (μ : Measure E) [IsProbabilityMeasure μ]
    (ℓ : ℝ) (hℓ : 0 ≤ ℓ) (q : E)
    (hmgf : ∀ t : E, (∫⁻ x, ENNReal.ofReal (Real.exp ⟪t,x-q⟫) ∂μ) ≤
      ENNReal.ofReal (Real.exp (ℓ * ‖t‖^2/2))) :
    Rotation.HasDirectionalSubgaussianMGF (fun x : E => x-q) (Real.toNNReal ℓ) μ := by
  have hi (t : E) : Integrable (fun x : E => Real.exp ⟪t,x-q⟫) μ := by
    refine ⟨(by fun_prop : Measurable (fun x : E => Real.exp ⟪t,x-q⟫)).aestronglyMeasurable, ?_⟩
    apply (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x : E => (Real.exp_pos ⟪t,x-q⟫).le)).2
    exact lt_of_le_of_lt (hmgf t) ENNReal.ofReal_lt_top
  apply Rotation.HasDirectionalSubgaussianMGF.of_exp_bound hi
  intro t
  have h := hmgf t
  rw [← ofReal_integral_eq_lintegral_ofReal (hi t) (ae_of_all _ fun x : E =>
    (Real.exp_pos ⟪t,x-q⟫).le)] at h
  rw [Real.coe_toNNReal _ hℓ]
  exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).1 h

/-- The posterior MGF bound implies its conditional barycenter is the
reproduction center q. It also establishes the finite conditional second
moment needed in the subsequent divergence analysis. -/
theorem posterior_mgf_mean_and_moment (μ : Measure E) [IsProbabilityMeasure μ]
    (ℓ : ℝ) (hℓ : 0 ≤ ℓ) (q : E)
    (hmgf : ∀ t : E, (∫⁻ x, ENNReal.ofReal (Real.exp ⟪t,x-q⟫) ∂μ) ≤
      ENNReal.ofReal (Real.exp (ℓ * ‖t‖^2/2))) :
    (∫ x, x ∂μ) = q ∧ Integrable (fun x : E => ‖x‖^2) μ := by
  have hsub := directional_of_lintegral_bound μ ℓ hℓ q hmgf
  have hzero := hsub.mean_zero
  have hmoment := hsub.integrable_norm_sq
  have hshiftLp : MemLp (fun x : E => x-q) 2 μ :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop : AEStronglyMeasurable (fun x : E => x-q) μ)).2 hmoment
  have hxLp : MemLp (fun x : E => x) 2 μ := by
    convert hshiftLp.add (memLp_const q : MemLp (fun _ : E => q) 2 μ) using 1
    funext x
    simp
  have hxInt : Integrable (fun x : E => x) μ := hxLp.integrable (by norm_num)
  rw [integral_sub hxInt (integrable_const q), integral_const, probReal_univ, one_smul] at hzero
  exact ⟨sub_eq_zero.mp hzero, (memLp_two_iff_integrable_sq_norm (by fun_prop)).1 hxLp⟩

/-- A reproduction distribution with conditional barycenter q inherits the
source's finite second moment. The proof uses Jensen and the actual marginal
identity, not a separate moment assumption on the minimizing reproduction. -/
theorem reproduction_marginal_finiteSecondMoment
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (κ : Kernel E E) [IsMarkovKernel κ]
    (hbind : ν.bind ⇑κ = μ)
    (hμ : Integrable (fun x : E => ‖x‖^2) μ)
    (hcenter : ∀ᵐ q ∂ν, (∫ x, x ∂κ q) = q ∧ Integrable (fun x : E => ‖x‖^2) (κ q)) :
    Integrable (fun q : E => ‖q‖^2) ν := by
  have hmono : ∀ᵐ q ∂ν, ENNReal.ofReal (‖q‖^2) ≤
      ∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂κ q := by
    filter_upwards [hcenter] with q hq
    have hxLp : MemLp (fun x : E => x) 2 (κ q) :=
      (memLp_two_iff_integrable_sq_norm (by fun_prop)).2 hq.2
    have hxInt := hxLp.integrable (by norm_num)
    have hn := norm_integral_le_integral_norm (μ := κ q) (fun x : E => x)
    rw [hq.1] at hn
    have hj := (convexOn_pow (𝕜 := ℝ) 2).map_integral_le
      (by fun_prop) isClosed_Ici
      (ae_of_all (κ q) fun x : E => norm_nonneg x) hxInt.norm hq.2
    have hs := (pow_le_pow_left₀ (norm_nonneg q) hn 2).trans hj
    exact (ENNReal.ofReal_le_ofReal hs).trans_eq
      (ofReal_integral_eq_lintegral_ofReal hq.2 (ae_of_all _ fun x : E => sq_nonneg ‖x‖))
  have hfin : (∫⁻ q, ENNReal.ofReal (‖q‖^2) ∂ν) < ⊤ := by
    calc
      _ ≤ ∫⁻ q, (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂κ q) ∂ν := lintegral_mono_ae hmono
      _ = ∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂μ := by
        rw [← Measure.lintegral_bind κ.aemeasurable (by fun_prop), hbind]
      _ < ⊤ := (hasFiniteIntegral_iff_ofReal
        (ae_of_all _ fun x : E => sq_nonneg ‖x‖)).1 hμ.hasFiniteIntegral
  exact ⟨(by fun_prop : Measurable (fun q : E => ‖q‖^2)).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun q : E => sq_nonneg ‖q‖)).2 hfin⟩

/-- The mean of the reproduction equals the mean of the original source
when the posterior conditional barycenter is q. -/
theorem reproduction_mean_eq_source
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (κ : Kernel E E) [IsMarkovKernel κ]
    (hbind : ν.bind ⇑κ = μ)
    (hμ : Integrable (fun x : E => ‖x‖^2) μ)
    (hcenter : ∀ᵐ q ∂ν, (∫ x, x ∂κ q) = q) :
    (∫ q, q ∂ν) = ∫ x, x ∂μ := by
  have hμLp : MemLp (fun x : E => x) 2 μ :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).2 hμ
  have hμInt := hμLp.integrable (by norm_num)
  have hsnd : (ν.compProd κ).snd = μ := (Measure.snd_compProd ν κ).trans hbind
  have hj : Integrable (fun p : E × E => p.2) (ν.compProd κ) := by
    have hh := hμInt
    rw [← hsnd, Measure.snd] at hh
    exact (integrable_map_measure (by fun_prop : AEStronglyMeasurable (fun x : E => x)
      ((ν.compProd κ).map Prod.snd)) measurable_snd.aemeasurable).1 hh
  calc
    _ = ∫ q, (∫ x, x ∂κ q) ∂ν := integral_congr_ae (hcenter.mono fun _ hq => hq.symm)
    _ = ∫ p : E × E, p.2 ∂(ν.compProd κ) := (Measure.integral_compProd hj).symm
    _ = ∫ x, x ∂μ := by
      rw [← hsnd, Measure.snd, integral_map measurable_snd.aemeasurable (by fun_prop)]

/-- Scaling a directional subgaussian random vector scales its parameter
by the square of the multiplier. -/
theorem directional_scale {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {H : Ω → E} {K : ℝ≥0}
    (hH : Rotation.HasDirectionalSubgaussianMGF H K μ) (c : ℝ) :
    Rotation.HasDirectionalSubgaussianMGF (fun x => c • H x)
      (Real.toNNReal (c^2) * K) μ := by
  apply Rotation.HasDirectionalSubgaussianMGF.of_exp_bound
  · intro t
    have h := (hH (c • t)).integrable_exp_mul 1
    simpa only [one_mul, real_inner_smul_left, real_inner_smul_right] using h
  · intro t
    have h := hH.exp_bound (c • t)
    simp_rw [real_inner_smul_left] at h
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h
    simp only [real_inner_smul_right, NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg _)]
    exact h.trans_eq (by congr 1; ring)

/-- The posterior in Part 2, centered at q and divided by sqrt(a), is
directionally 8-subgaussian because the chosen width is ℓ=8a. -/
theorem posterior_normalized_subgaussian (μ : Measure E) [IsProbabilityMeasure μ]
    (a : ℝ) (ha : 0 < a) (q : E)
    (hmgf : ∀ t : E, (∫⁻ x, ENNReal.ofReal (Real.exp ⟪t,x-q⟫) ∂μ) ≤
      ENNReal.ofReal (Real.exp ((8*a) * ‖t‖^2/2))) :
    Rotation.HasDirectionalSubgaussianMGF (fun x : E => (1 / Real.sqrt a) • (x-q)) 8 μ := by
  have h := directional_of_lintegral_bound μ (8*a) (by positivity) q hmgf
  have hs := directional_scale h (1 / Real.sqrt a)
  have hK : Real.toNNReal ((1 / Real.sqrt a)^2) * Real.toNNReal (8*a) = 8 := by
    apply NNReal.eq
    simp only [NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg _), Real.coe_toNNReal _ (show 0 ≤ 8*a by positivity)]
    rw [div_pow, Real.sq_sqrt ha.le]
    field_simp
    norm_num
  rw [hK] at hs
  exact hs

/-- The actual reproduction of (4)--(6) exists for every finite-second-
moment source in finite dimension. Its distribution and reverse conditional kernel
satisfy the Gibbs formula, the exact source marginal, the first variation,
the uniform directional MGF estimate, both mean identities, and the
required finite second moments. -/
theorem exists_subgaussian_reproduction [StandardBorelSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] (ℓ : ℝ) (hℓ : 0 < ℓ)
    (hμ : Integrable (fun x : E => ‖x‖^2) μ) :
    ∃ (ν : ProbabilityMeasure E) (κ : Kernel E E),
      IsMarkovKernel κ ∧
      (∀ ξ : ProbabilityMeasure E, Reproduction.normalizationObjective μ (ν : Measure E) ℓ ≤
        Reproduction.normalizationObjective μ (ξ : Measure E) ℓ) ∧
      (∀ q : E, (∫⁻ x, Reproduction.gibbsDensity (ν : Measure E) ℓ x q ∂μ) ≤ 1) ∧
      (ν : Measure E).compProd κ = (Reproduction.gibbsJoint μ (ν : Measure E) ℓ).map Prod.swap ∧
      (ν : Measure E).bind ⇑κ = μ ∧
      (∀ᵐ q ∂(ν : Measure E), κ q =
        μ.withDensity (fun x => Reproduction.gibbsDensity (ν : Measure E) ℓ x q)) ∧
      (∀ᵐ q ∂(ν : Measure E), ∀ t : E,
        (∫⁻ x, ENNReal.ofReal (Real.exp ⟪t,x-q⟫) ∂κ q) ≤
          ENNReal.ofReal (Real.exp (ℓ * ‖t‖^2/2))) ∧
      (∀ᵐ q ∂(ν : Measure E), (∫ x, x ∂κ q) = q ∧ Integrable (fun x : E => ‖x‖^2) (κ q)) ∧
      Integrable (fun q : E => ‖q‖^2) (ν : Measure E) ∧
      (∫ q, q ∂(ν : Measure E)) = ∫ x, x ∂μ := by
  obtain ⟨ν, hν, hmin⟩ := normalizationObjective_attains μ ℓ hℓ hμ
  let _ : IsProbabilityMeasure ν := hν
  have hpert (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) (q : E) :
      Reproduction.normalizationObjective μ ν ℓ ≤
        Reproduction.normalizationObjective μ (Reproduction.perturb ν ε q) ℓ :=
    hmin _ (Reproduction.perturb_prob hε.le hε'.le q)
  have hfirst := Reproduction.firstVariation_of_minimizer hℓ hμ hpert
  obtain ⟨κ, hκ, hjoint, hmgf⟩ := Reproduction.exists_subgaussian_reverseKernel hℓ hμ hpert
  let _ : IsMarkovKernel κ := hκ
  have hbind : ν.bind ⇑κ = μ := by
    rw [← Measure.snd_compProd, hjoint, Measure.snd_map_swap, Reproduction.gibbsJoint_fst hℓ]
  let _ := Reproduction.reverseRaw_finite hfirst
  have hRaw := Reproduction.reverseRaw_compProd hℓ hfirst
  have hAE := Kernel.ae_eq_of_compProd_eq (hjoint.trans hRaw.symm)
  have hBayes : ∀ᵐ q ∂ν, κ q = μ.withDensity
      (fun x => Reproduction.gibbsDensity ν ℓ x q) := by
    filter_upwards [hAE] with q hq
    rw [hq, Reproduction.reverseRaw_apply]
  have hcenter : ∀ᵐ q ∂ν, (∫ x, x ∂κ q) = q ∧ Integrable (fun x : E => ‖x‖^2) (κ q) := by
    filter_upwards [hmgf] with q hq
    exact posterior_mgf_mean_and_moment (κ q) ℓ hℓ.le q hq
  have hfiniteQ := reproduction_marginal_finiteSecondMoment μ ν κ hbind hμ hcenter
  have hmeanQ := reproduction_mean_eq_source μ ν κ hbind hμ (hcenter.mono fun _ h => h.1)
  let νprob : ProbabilityMeasure E := ⟨ν, hν⟩
  exact ⟨νprob, κ, hκ, fun ξ => hmin ξ inferInstance, hfirst, hjoint, hbind,
    hBayes, hmgf, hcenter, hfiniteQ, hmeanQ⟩

/-- The original rate–distortion minimization (3) has an actual finite-cost
minimizer, including against all probability competitors of infinite cost. -/
theorem rateDistortion_attains [StandardBorelSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] (ℓ : ℝ) (hℓ : 0 < ℓ)
    (hμ : Integrable (fun x : E => ‖x‖^2) μ) :
    ∃ P : Measure (E × E), IsProbabilityMeasure P ∧ P.fst = μ ∧
      Reproduction.rateDistortionCost ℓ P ≠ ⊤ ∧
      (∀ P' : Measure (E × E), IsProbabilityMeasure P' → P'.fst = μ →
        Reproduction.rateDistortionCost ℓ P ≤ Reproduction.rateDistortionCost ℓ P') := by
  obtain ⟨ν, κ, hκ, hmin, hfirst, hjoint, hbind, hBayes, hmgf, hcenter, hfiniteQ, hmeanQ⟩ :=
    exists_subgaussian_reproduction μ ℓ hℓ hμ
  have hsnd := Reproduction.gibbsJoint_snd_eq hℓ hfirst
  have hrealmin (ξ : Measure E) (hξ : IsProbabilityMeasure ξ) :=
    hmin (⟨ξ, hξ⟩ : ProbabilityMeasure E)
  refine ⟨Reproduction.gibbsJoint μ (ν : Measure E) ℓ, Reproduction.gibbsJoint_prob hℓ,
    Reproduction.gibbsJoint_fst hℓ, (Reproduction.rateDistortionCost_gibbsJoint hℓ hsnd hμ hfiniteQ).1,
    Reproduction.gibbsJoint_minimizes_rateDistortion hℓ hsnd hμ hfiniteQ hrealmin⟩

end GaussianZ.V11.Attainment
