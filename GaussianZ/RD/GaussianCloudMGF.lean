import GaussianZ.RD.GaussianCloud

/-!
# Backward Gaussian-cloud MGF comparison

The variational all-action estimate is an explicit premise here.  The exact
Gaussian shift algebra and the actual backward cloud measure do the rest.
No RD attainment or optimality declaration is introduced.
-/

namespace GaussianZ.RD

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open InformationTheory
open scoped ENNReal NNReal InnerProductSpace

variable {ι : Type*} [Fintype ι]

lemma normalizedGaussianWeight_mul_exp_inner (ξ : Measure (EuclideanSpace ℝ ι))
    {ell : ℝ} (hell : 0 < ell) (y q t : EuclideanSpace ℝ ι) :
    normalizedCloudDensity ξ (gaussianWeight ell) y q *
        ENNReal.ofReal (Real.exp (⟪t, y - q⟫_ℝ)) =
      normalizedCloudDensity ξ (gaussianWeight ell) y (q + ell • t) *
        ENNReal.ofReal (Real.exp (ell * ‖t‖ ^ 2 / 2)) := by
  have hexp : Real.exp (⟪t, y - q⟫_ℝ) =
      Real.exp (⟪t, y - q⟫_ℝ - ell * ‖t‖ ^ 2 / 2) *
        Real.exp (ell * ‖t‖ ^ 2 / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    normalizedCloudDensity ξ (gaussianWeight ell) y q *
        ENNReal.ofReal (Real.exp (⟪t, y - q⟫_ℝ)) =
      normalizedCloudDensity ξ (gaussianWeight ell) y q *
        (ENNReal.ofReal (Real.exp (⟪t, y - q⟫_ℝ - ell * ‖t‖ ^ 2 / 2)) *
          ENNReal.ofReal (Real.exp (ell * ‖t‖ ^ 2 / 2))) := by
      rw [hexp, ENNReal.ofReal_mul (Real.exp_pos _).le]
    _ = (normalizedCloudDensity ξ (gaussianWeight ell) y q *
        ENNReal.ofReal (Real.exp (⟪t, y - q⟫_ℝ - ell * ‖t‖ ^ 2 / 2))) *
          ENNReal.ofReal (Real.exp (ell * ‖t‖ ^ 2 / 2)) := by rw [mul_assoc]
    _ = _ := by rw [normalizedGaussianWeight_shift ξ hell]

lemma measurable_normalizedGaussianWeight_left (ξ : Measure (EuclideanSpace ℝ ι))
    [SFinite ξ] (ell : ℝ) (j : EuclideanSpace ℝ ι) :
    Measurable (fun y ↦ normalizedCloudDensity ξ (gaussianWeight ell) y j) := by
  have hnorm : Measurable (Function.uncurry
      (normalizedCloudDensity ξ (gaussianWeight (ι := ι) ell))) :=
    measurable_normalizedCloudDensity ξ (measurable_gaussianWeight ell)
  exact hnorm.of_uncurry_right

lemma lintegral_backwardCloud_exp_inner
    (μ ξ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ] [SFinite ξ]
    {ell : ℝ} (hell : 0 < ell) (q t : EuclideanSpace ℝ ι) :
    (∫⁻ y, ENNReal.ofReal (Real.exp (⟪t, y - q⟫_ℝ))
      ∂(backwardCloudMeasure μ ξ (gaussianWeight ell) q)) =
      ∫⁻ y, normalizedCloudDensity ξ (gaussianWeight ell) y (q + ell • t) *
        ENNReal.ofReal (Real.exp (ell * ‖t‖ ^ 2 / 2)) ∂μ := by
  have hreal : Measurable (fun y : EuclideanSpace ℝ ι ↦ ⟪t, y - q⟫_ℝ) := by fun_prop
  have hmgf : Measurable (fun y : EuclideanSpace ℝ ι ↦
      ENNReal.ofReal (Real.exp (⟪t, y - q⟫_ℝ))) := hreal.exp.ennreal_ofReal
  rw [backwardCloudMeasure,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_normalizedGaussianWeight_left ξ ell q) hmgf]
  exact lintegral_congr fun y ↦ normalizedGaussianWeight_mul_exp_inner ξ hell y q t

/-- The source's all-action estimate implies its backward MGF estimate.  The
premise is kept local to this implication, rather than asserted globally. -/
theorem gaussian_backward_mgf_le_of_all_actions
    (μ ξ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ]
    {ell : ℝ} (hell : 0 < ell) (q t : EuclideanSpace ℝ ι)
    (h_all : ∀ j : EuclideanSpace ℝ ι,
      ∫⁻ y, normalizedCloudDensity ξ (gaussianWeight ell) y j ∂μ ≤ 1) :
    (∫⁻ y, ENNReal.ofReal (Real.exp (⟪t, y - q⟫_ℝ))
      ∂(backwardCloudMeasure μ ξ (gaussianWeight ell) q)) ≤
        ENNReal.ofReal (Real.exp (ell * ‖t‖ ^ 2 / 2)) := by
  rw [lintegral_backwardCloud_exp_inner μ ξ hell q t,
    lintegral_mul_const _ (measurable_normalizedGaussianWeight_left ξ ell (q + ell • t))]
  exact (mul_le_mul_of_nonneg_right (h_all (q + ell • t)) bot_le).trans_eq (one_mul _)

lemma integrable_exp_inner_backwardCloud_of_all_actions
    (μ ξ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ]
    {ell : ℝ} (hell : 0 < ell) (q t : EuclideanSpace ℝ ι)
    (h_all : ∀ j : EuclideanSpace ℝ ι,
      ∫⁻ y, normalizedCloudDensity ξ (gaussianWeight ell) y j ∂μ ≤ 1) :
    Integrable (fun y : EuclideanSpace ℝ ι ↦ Real.exp (⟪t, y - q⟫_ℝ))
      (backwardCloudMeasure μ ξ (gaussianWeight ell) q) := by
  rw [← lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (gaussian_backward_mgf_le_of_all_actions μ ξ hell q t h_all)

end
end GaussianZ.RD
