import Mathlib

/-!
# Actual finite-dimensional OU laws and their endpoint checks

For a law `ν` on a finite-dimensional real inner-product space, `ouLaw ν z`
is the image of `ν ⊗ stdGaussian E` under
`(h,g) ↦ √z • h + √(1-z) • g`.  This is a genuine measure-level model: no
assumption or abbreviation stands in for KL, the MGF, independence, or the
Gaussian law.  Only the two elementary endpoints of frozen `lem:rotation`
are proved here.  The interior strengthened contraction is not asserted.

The standard-Gaussian MGF evaluation is included as a concrete test of the
vector subgaussian predicate.
-/

namespace GaussianZ.OUModel

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The independent-product Ornstein--Uhlenbeck rotation. -/
def ouMap (z : ℝ) : E × E → E :=
  fun p ↦ Real.sqrt z • p.1 + Real.sqrt (1 - z) • p.2

theorem measurable_ouMap (z : ℝ) : Measurable (ouMap z : E × E → E) := by
  unfold ouMap
  fun_prop

/-- The law after rotating `ν` with an independent standard Gaussian. -/
def ouLaw (ν : Measure E) (z : ℝ) : Measure E :=
  (ν.prod (stdGaussian E)).map (ouMap z)

/-- Real-valued Gaussian-reference KL in the source's finite-KL setting.
Callers must separately retain `klDiv ... ≠ ∞`; this definition does not turn
an infinite KL into a theorem that it is finite or zero. -/
def ouDeficit (ν : Measure E) (z : ℝ) : ℝ :=
  (klDiv (ouLaw ν z) (stdGaussian E)).toReal

/-- The vector exponential-moment hypothesis in frozen `lem:rotation`.
Integrability is explicit because a nonintegrable Bochner integral evaluates
to zero in Lean; the upper bound alone would not be a finite-MGF hypothesis. -/
def HasSubgaussianMGF (ν : Measure E) (K : ℝ) : Prop :=
  ∀ t : E, Integrable (fun x ↦ Real.exp (inner ℝ t x)) ν ∧
    (∫ x, Real.exp (inner ℝ t x) ∂ν) ≤ Real.exp (K * ‖t‖ ^ 2 / 2)

/-- Enlarging the subgaussian constant preserves both exponential
integrability and the actual MGF bound. -/
theorem HasSubgaussianMGF.mono {ν : Measure E} {K K' : ℝ}
    (h : HasSubgaussianMGF ν K) (hK : K ≤ K') : HasSubgaussianMGF ν K' := by
  intro t
  rcases h t with ⟨hint, hbound⟩
  refine ⟨hint, hbound.trans (Real.exp_le_exp.mpr ?_)⟩
  have hsq : 0 ≤ ‖t‖ ^ 2 := sq_nonneg _
  nlinarith

/-- At `z = 0`, the product projection returns the independent Gaussian law. -/
theorem ouLaw_zero (ν : Measure E) [IsProbabilityMeasure ν] :
    ouLaw ν 0 = stdGaussian E := by
  have h := Measure.map_snd_prod (μ := ν) (ν := stdGaussian E)
  have hfun : ouMap (0 : ℝ) = (Prod.snd : E × E → E) := by
    funext p
    simp [ouMap]
  unfold ouLaw
  rw [hfun]
  simpa only [measure_univ, one_smul] using h

/-- At `z = 1`, the product projection returns the original law. -/
theorem ouLaw_one (ν : Measure E) : ouLaw ν 1 = ν := by
  have h := Measure.map_fst_prod (μ := ν) (ν := stdGaussian E)
  have hfun : ouMap (1 : ℝ) = (Prod.fst : E × E → E) := by
    funext p
    simp [ouMap]
  unfold ouLaw
  rw [hfun]
  simpa only [measure_univ, one_smul] using h

/-- The zero-endpoint Gaussian KL is genuinely zero, hence finite. -/
theorem kl_ouLaw_zero (ν : Measure E) [IsProbabilityMeasure ν] :
    klDiv (ouLaw ν 0) (stdGaussian E) = 0 := by
  rw [ouLaw_zero, klDiv_self]

theorem ouDeficit_zero (ν : Measure E) [IsProbabilityMeasure ν] :
    ouDeficit ν 0 = 0 := by
  simp [ouDeficit, kl_ouLaw_zero]

theorem ouDeficit_one (ν : Measure E) :
    ouDeficit ν 1 = (klDiv ν (stdGaussian E)).toReal := by
  simp [ouDeficit, ouLaw_one]

/-- Check the `z = 1` assertion with the same real-rpow coefficient as the
frozen strengthened OU statement. -/
theorem rotation_bound_at_one (ν : Measure E) (K : ℝ) :
    ouDeficit ν 1 ≤
      (1 : ℝ) ^ (1 + 1 / (K + 2)) * (klDiv ν (stdGaussian E)).toReal := by
  simp [ouDeficit_one]

/-- Check the `z = 0` assertion.  Positivity of the rpow exponent is retained;
no `0^0` convention is used. -/
theorem rotation_bound_at_zero (ν : Measure E) [IsProbabilityMeasure ν]
    {K : ℝ} (hK : 1 ≤ K) :
    ouDeficit ν 0 ≤
      (0 : ℝ) ^ (1 + 1 / (K + 2)) * (klDiv ν (stdGaussian E)).toReal := by
  have hK2 : 0 < K + 2 := by linarith
  have hp : 0 < 1 + 1 / (K + 2) := by positivity
  rw [ouDeficit_zero, Real.zero_rpow hp.ne', zero_mul]

/-- Exponential integrability along every continuous inner-product
functional. -/
theorem integrable_exp_inner_stdGaussian (t : E) :
    Integrable (fun x ↦ Real.exp (inner ℝ t x)) (stdGaussian E) := by
  let L : StrongDual ℝ E := innerSL ℝ t
  have hmap : (stdGaussian E).map L =
      gaussianReal 0 (‖t‖ ^ 2).toNNReal := by
    rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian]
    simp [L, innerSL_apply_norm]
  have hexp : Integrable (fun y : ℝ ↦ Real.exp y)
      (gaussianReal 0 (‖t‖ ^ 2).toNNReal) := by
    simpa using (integrable_exp_mul_gaussianReal
      (μ := 0) (v := (‖t‖ ^ 2).toNNReal) 1)
  rw [← hmap] at hexp
  have hcomp := hexp.comp_measurable L.continuous.measurable
  simpa only [Function.comp_def, L, innerSL_apply_apply] using hcomp

/-- Transport the one-dimensional Gaussian MGF through `x ↦ ⟪t,x⟫`, with
its exactly computed mean and variance on `stdGaussian E`. -/
theorem integral_exp_inner_stdGaussian (t : E) :
    (∫ x, Real.exp (inner ℝ t x) ∂(stdGaussian E)) =
      Real.exp (‖t‖ ^ 2 / 2) := by
  let L : StrongDual ℝ E := innerSL ℝ t
  have hmap : (stdGaussian E).map L =
      gaussianReal 0 (‖t‖ ^ 2).toNNReal := by
    rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian]
    simp [L, innerSL_apply_norm]
  calc
    (∫ x, Real.exp (inner ℝ t x) ∂(stdGaussian E)) =
        ∫ y, Real.exp y ∂((stdGaussian E).map L) := by
      have hInt := integral_map (μ := stdGaussian E) (f := fun y : ℝ ↦ Real.exp y)
        L.continuous.aemeasurable Real.continuous_exp.aestronglyMeasurable
      simpa only [L, innerSL_apply_apply] using hInt.symm
    _ = ∫ y, Real.exp y ∂(gaussianReal 0 (‖t‖ ^ 2).toNNReal) := by rw [hmap]
    _ = Real.exp (‖t‖ ^ 2 / 2) := by
      have hmgf := congrFun
        (mgf_id_gaussianReal (μ := 0) (v := (‖t‖ ^ 2).toNNReal)) 1
      simpa [mgf, Real.coe_toNNReal _ (sq_nonneg ‖t‖)] using hmgf

/-- The actual vector standard Gaussian satisfies the `K = 1` MGF predicate,
with equality for every test vector. -/
theorem hasSubgaussianMGF_stdGaussian :
    HasSubgaussianMGF (stdGaussian E) 1 := by
  intro t
  refine ⟨integrable_exp_inner_stdGaussian t, ?_⟩
  rw [integral_exp_inner_stdGaussian]
  simp only [one_mul]
  exact le_rfl

/-- Exact MGF factorization for the independent-product OU law. -/
theorem integral_exp_inner_ouLaw (ν : Measure E) [IsProbabilityMeasure ν]
    (z : ℝ) (t : E) :
    (∫ x, Real.exp (inner ℝ t x) ∂(ouLaw ν z)) =
      (∫ h, Real.exp (inner ℝ (Real.sqrt z • t) h) ∂ν) *
        (∫ g, Real.exp (inner ℝ (Real.sqrt (1 - z) • t) g) ∂(stdGaussian E)) := by
  unfold ouLaw
  rw [integral_map (μ := ν.prod (stdGaussian E)) (φ := ouMap z)
    (f := fun x : E ↦ Real.exp (inner ℝ t x))
    (measurable_ouMap z).aemeasurable (by fun_prop)]
  simp only [Function.comp_def, ouMap, inner_add_right, real_inner_smul_right,
    Real.exp_add, real_inner_smul_left]
  simpa only [real_inner_smul_left] using
    (integral_prod_mul (μ := ν) (ν := stdGaussian E)
      (fun h : E ↦ Real.exp (inner ℝ (Real.sqrt z • t) h))
      (fun g : E ↦ Real.exp (inner ℝ (Real.sqrt (1 - z) • t) g)))

/-- The independent-product OU law is exponentially integrable whenever the
original law has the directional MGF hypothesis. -/
theorem integrable_exp_inner_ouLaw {ν : Measure E} {K : ℝ}
    (h : HasSubgaussianMGF ν K) (z : ℝ) (t : E) :
    Integrable (fun x ↦ Real.exp (inner ℝ t x)) (ouLaw ν z) := by
  have hH := (h (Real.sqrt z • t)).1
  have hG := integrable_exp_inner_stdGaussian (Real.sqrt (1 - z) • t)
  unfold ouLaw
  apply (integrable_map_measure (μ := ν.prod (stdGaussian E)) (f := ouMap z)
    (g := fun x : E ↦ Real.exp (inner ℝ t x)) (by fun_prop)
    (measurable_ouMap z).aemeasurable).2
  simpa only [Function.comp_def, ouMap, inner_add_right, real_inner_smul_right,
    Real.exp_add, real_inner_smul_left] using hH.mul_prod hG

/-- The rotated MGF bound with exact amalgamated constant
`K*z + (1-z)`. -/
theorem hasSubgaussianMGF_ouLaw_of_unit {ν : Measure E} [IsProbabilityMeasure ν]
    {K z : ℝ} (h : HasSubgaussianMGF ν K) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    HasSubgaussianMGF (ouLaw ν z) (K * z + (1 - z)) := by
  intro t
  refine ⟨integrable_exp_inner_ouLaw h z t, ?_⟩
  rw [integral_exp_inner_ouLaw]
  have hH := (h (Real.sqrt z • t)).2
  have hG : (∫ g, Real.exp (inner ℝ (Real.sqrt (1 - z) • t) g) ∂(stdGaussian E)) ≤
      Real.exp (‖Real.sqrt (1 - z) • t‖ ^ 2 / 2) := by
    have h0 := (hasSubgaussianMGF_stdGaussian (E := E)
      (Real.sqrt (1 - z) • t)).2
    simpa only [one_mul] using h0
  calc
    (∫ h, Real.exp (inner ℝ (Real.sqrt z • t) h) ∂ν) *
        (∫ g, Real.exp (inner ℝ (Real.sqrt (1 - z) • t) g) ∂(stdGaussian E)) ≤
      Real.exp (K * ‖Real.sqrt z • t‖ ^ 2 / 2) *
        Real.exp (‖Real.sqrt (1 - z) • t‖ ^ 2 / 2) := by
      exact mul_le_mul hH hG
        (integral_nonneg (fun _ ↦ (Real.exp_pos _).le)) (Real.exp_pos _).le
    _ = Real.exp ((K * z + (1 - z)) * ‖t‖ ^ 2 / 2) := by
      have hz1' : 0 ≤ 1 - z := sub_nonneg.mpr hz1
      rw [← Real.exp_add]
      congr 1
      simp only [norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt hz0, Real.sq_sqrt hz1']
      ring

/-- The amalgamated regularization constant is at most the original `K` in
the source range `K ≥ 1`, `0 ≤ z ≤ 1`. -/
theorem regularized_constant_le {K z : ℝ}
    (hK : 1 ≤ K) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    K * z + (1 - z) ≤ K := by
  have hprod : 0 ≤ (K - 1) * (1 - z) :=
    mul_nonneg (sub_nonneg.mpr hK) (sub_nonneg.mpr hz1)
  nlinarith

/-- OU regularization with `K ≥ 1` preserves the original directional
`K`-subgaussian bound, including integrability. -/
theorem hasSubgaussianMGF_ouLaw {ν : Measure E} [IsProbabilityMeasure ν]
    {K z : ℝ} (h : HasSubgaussianMGF ν K) (hK : 1 ≤ K) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    HasSubgaussianMGF (ouLaw ν z) K :=
  (hasSubgaussianMGF_ouLaw_of_unit h hz0 hz1).mono
    (regularized_constant_le hK hz0 hz1)

#print axioms GaussianZ.OUModel.integral_exp_inner_ouLaw
#print axioms GaussianZ.OUModel.integrable_exp_inner_ouLaw
#print axioms GaussianZ.OUModel.hasSubgaussianMGF_ouLaw_of_unit
#print axioms GaussianZ.OUModel.regularized_constant_le
#print axioms GaussianZ.OUModel.hasSubgaussianMGF_ouLaw
#print axioms GaussianZ.OUModel.ouDeficit_zero
#print axioms GaussianZ.OUModel.ouDeficit_one
#print axioms GaussianZ.OUModel.measurable_ouMap
#print axioms GaussianZ.OUModel.HasSubgaussianMGF.mono
#print axioms GaussianZ.OUModel.ouLaw_zero
#print axioms GaussianZ.OUModel.ouLaw_one
#print axioms GaussianZ.OUModel.kl_ouLaw_zero
#print axioms GaussianZ.OUModel.rotation_bound_at_one
#print axioms GaussianZ.OUModel.rotation_bound_at_zero
#print axioms GaussianZ.OUModel.integrable_exp_inner_stdGaussian
#print axioms GaussianZ.OUModel.integral_exp_inner_stdGaussian
#print axioms GaussianZ.OUModel.hasSubgaussianMGF_stdGaussian

end
end GaussianZ.OUModel
