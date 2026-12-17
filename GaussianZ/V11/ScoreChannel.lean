import GaussianZ.V11.Score
import GaussianZ.V11.Dissipation
import GaussianZ.V11.VectorEntropy
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# The actual OU channel, density, and relative score

The Gaussian partition/score formula of `Score` is linked here to the
measure-theoretic Gaussian channel model. The posterior kernel is identified
by an exact disintegration of the joint distribution.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Matrix
open scoped ENNReal RealInnerProductSpace
namespace GaussianZ.V11.Score

/-- Gaussian normalizing constant, strictly positive for all positive
variances. -/
def gaussianNormFactor (n : ℕ) (v : ℝ) : ℝ :=
  Real.exp (-(n : ℝ) * Real.log (2 * Real.pi * v) / 2)

lemma gaussianNormFactor_pos (n : ℕ) (v : ℝ) : 0 < gaussianNormFactor n v :=
  Real.exp_pos _

/-- The Gaussian channel transition density is the normalized likelihood
used in `Score.weight`. -/
theorem isotropicGaussian_eq_weight {n : ℕ} (x : Block n) (v s : ℝ) (hv : 0 < v) :
    isotropicGaussian (s • x) v = volume.withDensity
      (fun y => ENNReal.ofReal (gaussianNormFactor n v * weight v s y x)) := by
  rw [isotropicGaussian_eq_withDensity _ hv]
  congr 1
  funext y
  unfold gaussianNormFactor weight
  rw [← Real.exp_add]
  congr 2
  ring

/-- Joint distribution of the observation `s H + Z` and input `H`, with
independent centered Gaussian noise of variance `v`. -/
def gaussianJoint {n : ℕ} (P : Measure (Block n)) (v s : ℝ) :
    Measure (Block n × Block n) :=
  (P.prod (isotropicGaussian 0 v)).map
    (fun p => (s • p.1 + p.2, p.1))

/-- The joint distribution of the Gaussian channel has its actual
likelihood-weighted density over the product of Lebesgue and input measures. -/
theorem gaussianJoint_eq_weight {n : ℕ} (P : Measure (Block n))
    [IsProbabilityMeasure P] (v s : ℝ) (hv : 0 < v) :
    gaussianJoint P v s = ((volume : Measure (Block n)).prod P).withDensity
      (fun p => ENNReal.ofReal (gaussianNormFactor n v * weight v s p.1 p.2)) := by
  ext1 A hA
  have hF : Measurable (fun p : Block n × Block n => (s • p.1 + p.2, p.1)) := by fun_prop
  have hW : Measurable (fun p : Block n × Block n =>
      ENNReal.ofReal (gaussianNormFactor n v * weight v s p.1 p.2)) := by
    unfold weight
    fun_prop
  rw [gaussianJoint, Measure.map_apply hF hA,
    Measure.prod_apply (hF hA), withDensity_apply _ hA, ← lintegral_indicator hA]
  rw [lintegral_prod_symm _ (hW.indicator hA).aemeasurable]
  congr with x
  let B : Set (Block n) := (fun y : Block n => (y,x)) ⁻¹' A
  have hB : MeasurableSet B := measurable_prodMk_right hA
  have hMap := isotropicGaussian_map_add (s • x) (0 : Block n) v
  rw [add_zero] at hMap
  have hEq : (isotropicGaussian (0 : Block n) v)
      (Prod.mk x ⁻¹' (fun p : Block n × Block n => (s • p.1+p.2,p.1)) ⁻¹' A) =
        (isotropicGaussian (s • x) v) B := by
    rw [← hMap, Measure.map_apply (by fun_prop) hB]
    rfl
  rw [hEq, isotropicGaussian_eq_weight x v s hv, withDensity_apply _ hB,
    ← lintegral_indicator hB]
  apply lintegral_congr
  intro y
  by_cases hy : (y,x) ∈ A
  · have hy' : y ∈ B := hy
    rw [Set.indicator_of_mem hy', Set.indicator_of_mem hy]
  · have hy' : y ∉ B := hy
    rw [Set.indicator_of_notMem hy', Set.indicator_of_notMem hy]

/-- The actual Gaussian channel joint distribution disintegrates into the
observation density and the normalized posterior kernel. -/
theorem gaussianJoint_eq_posterior {n : ℕ} (P : Measure (Block n))
    [IsProbabilityMeasure P] (v s : ℝ) (hv : 0 < v)
    (hMoment : Integrable (id : Block n → Block n) P) :
    gaussianJoint P v s =
      (volume.withDensity
        (fun y => ENNReal.ofReal (gaussianNormFactor n v * partition P v s y))).compProd
        (posteriorKernel P v s) := by
  rw [gaussianJoint_eq_weight P v s hv]
  exact (posterior_factorization volume P v s (gaussianNormFactor n v)
    hv (gaussianNormFactor_pos n v).le hMoment).symm

/-- The observation marginal has the normalized, differentiable Gaussian
partition density. -/
theorem gaussianJoint_fst_eq_density {n : ℕ} (P : Measure (Block n))
    [IsProbabilityMeasure P] (v s : ℝ) (hv : 0 < v)
    (hMoment : Integrable (id : Block n → Block n) P) :
    (gaussianJoint P v s).fst = volume.withDensity
      (fun y => ENNReal.ofReal (gaussianNormFactor n v * partition P v s y)) := by
  have : IsMarkovKernel (posteriorKernel P v s) := isMarkovKernel_posterior P v s hv hMoment
  rw [gaussianJoint_eq_posterior P v s hv hMoment, Measure.fst_compProd]

/-- The scalar-multiple image of a standard Gaussian has isotropic
covariance `v I`. -/
theorem stdGaussian_sqrt_smul {n : ℕ} (v : ℝ) (hv : 0 ≤ v) :
    (stdGaussian (Block n)).map (fun x => Real.sqrt v • x) =
      isotropicGaussian (0 : Block n) v := by
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_map_smul, charFun_stdGaussian]
  unfold isotropicGaussian
  rw [charFun_multivariateGaussian (isotropic_posSemidef hv)]
  congr 1
  have hquad : t.ofLp ⬝ᵥ (v • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ t.ofLp =
      v * ‖t‖ ^ 2 := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      EuclideanSpace.real_norm_sq_eq, dotProduct]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hquad, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    ]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  norm_cast
  rw [mul_pow, Real.sq_sqrt hv]
  ring

/-- The OU smoothing distribution in the model is precisely the observation
marginal of the Gaussian channel. -/
theorem ouSmoothing_eq_gaussianJoint_fst {n : ℕ} (P : Measure (Block n)) [SFinite P] (z : ℝ)
    (hz : z ≤ 1) :
    ouSmoothing P z = (gaussianJoint P (1-z) (Real.sqrt z)).fst := by
  rw [gaussianJoint, ← stdGaussian_sqrt_smul (1-z) (sub_nonneg.mpr hz)]
  have hp := Measure.map_prod_map (f := id) (g := fun x => Real.sqrt (1-z) • x)
    P (stdGaussian (Block n)) measurable_id (by fun_prop)
  rw [Measure.map_id] at hp
  rw [hp, Measure.map_map (by fun_prop) (by fun_prop)]
  unfold ouSmoothing Measure.fst
  rw [Measure.map_map measurable_fst (by fun_prop)]
  congr 1

/-- Genuine Lebesgue density of `ouSmoothing P z` at positive smoothing time. -/
theorem ouSmoothing_eq_density {n : ℕ} (P : Measure (Block n))
    [IsProbabilityMeasure P] (z : ℝ) (hz : z < 1)
    (hMoment : Integrable (id : Block n → Block n) P) :
    ouSmoothing P z =
      volume.withDensity (fun y => ENNReal.ofReal
        (gaussianNormFactor n (1-z) * partition P (1-z) (Real.sqrt z) y)) := by
  rw [ouSmoothing_eq_gaussianJoint_fst P z hz.le,
    gaussianJoint_fst_eq_density P (1-z) (Real.sqrt z) (sub_pos.mpr hz) hMoment]


/-- The distinguished smooth representative of the OU-smoothed density. -/
def ouDensity {n : ℕ} (P : Measure (Block n)) (z : ℝ) (y : Block n) : ℝ :=
  gaussianNormFactor n (1-z) * partition P (1-z) (Real.sqrt z) y

lemma ouDensity_pos {n : ℕ} (P : Measure (Block n)) [IsProbabilityMeasure P]
    (z : ℝ) (hz : z < 1) (y : Block n) : 0 < ouDensity P z y :=
  mul_pos (gaussianNormFactor_pos n _) (partition_pos P _ _ (sub_pos.mpr hz) y)

/-- Actual Gaussian-smoothed log-density derivative. -/
theorem hasFDerivAt_log_ouDensity {n : ℕ} (P : Measure (Block n))
    [IsProbabilityMeasure P] (z : ℝ) (hz : z < 1)
    (hMoment : Integrable (id : Block n → Block n) P) (y : Block n) :
    HasFDerivAt (fun y' => Real.log (ouDensity P z y'))
      ((-1 / (1-z)) • innerSL ℝ
        (y - Real.sqrt z • posteriorMean P (1-z) (Real.sqrt z) y)) y := by
  have h := (hasFDerivAt_log_partition P (1-z) (Real.sqrt z)
    (sub_pos.mpr hz) hMoment y).const_add (Real.log (gaussianNormFactor n (1-z)))
  have heq : (fun y' => Real.log (gaussianNormFactor n (1-z)) +
      Real.log (partition P (1-z) (Real.sqrt z) y')) =
      (fun y' => Real.log (ouDensity P z y')) := by
    funext y'
    unfold ouDensity
    rw [Real.log_mul (gaussianNormFactor_pos n _).ne'
      (partition_pos P _ _ (sub_pos.mpr hz) y').ne']
  rw [heq] at h
  exact h

/-- The relative score of the OU-smoothed density, as the corresponding
vector (identified with the derivative via its inner product). -/
def ouRelativeScore {n : ℕ} (P : Measure (Block n)) (z : ℝ) (y : Block n) : Block n :=
  y - (1/(1-z)) • (y - Real.sqrt z • posteriorMean P (1-z) (Real.sqrt z) y)

theorem relativeScore_ouDensity {n : ℕ} (P : Measure (Block n))
    [IsProbabilityMeasure P] (z : ℝ) (hz : z < 1)
    (hMoment : Integrable (id : Block n → Block n) P)
    (c : ℝ) (e y : Block n) :
    GaussianZ.V11.Dissipation.relativeScore (ouDensity P z) c e y =
      ⟪ouRelativeScore P z y, e⟫ := by
  unfold GaussianZ.V11.Dissipation.relativeScore GaussianZ.V11.Dissipation.logRelative
  have hd := hasFDerivAt_log_ouDensity P z hz hMoment y
  have hsq := ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_mul (1 / 2 : ℝ))
  have htot := (hd.add hsq).add_const c
  change HasFDerivAt (fun x => Real.log (ouDensity P z x) + (1 / 2 : ℝ) * ‖x‖ ^ 2 + c) _ y at htot
  have heq : (fun x => Real.log (ouDensity P z x) + (1 / 2 : ℝ) * ‖x‖ ^ 2 + c) =
      (fun x => Real.log (ouDensity P z x) + ‖x‖ ^ 2 / 2 + c) := by
    funext x
    ring
  rw [heq] at htot
  rw [htot.fderiv]
  unfold ouRelativeScore
  simp [two_smul, inner_sub_left, real_inner_smul_left]
  ring

/-- At half attenuation, the relative score is the posterior mean of the
linear expression giving the other rotated output. This is the vector
identity underlying (16). -/
theorem ouRelativeScore_half {n : ℕ} (P : Measure (Block n)) (y : Block n) :
    ouRelativeScore P (1/2) y =
      Real.sqrt 2 • posteriorMean P (1/2) (Real.sqrt (1/2)) y - y := by
  have hs : (2 : ℝ) * Real.sqrt (1/2) = Real.sqrt 2 := by
    have h1 := Real.sq_sqrt (show (0 : ℝ) ≤ 1/2 by norm_num)
    have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    nlinarith
  unfold ouRelativeScore
  rw [show (1 - 1/2 : ℝ) = 1/2 by norm_num, show (1 / (1/2) : ℝ) = 2 by norm_num]
  rw [smul_sub, smul_smul, hs]
  module

end GaussianZ.V11.Score
