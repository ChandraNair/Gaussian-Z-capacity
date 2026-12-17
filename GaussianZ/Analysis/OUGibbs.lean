import GaussianZ.Analysis.OUModel

/-!
# Gibbs variational bounds for the strengthened OU argument

This file proves the exponential-tilt/variational step in the smooth
strengthened log-Sobolev argument.  All KL finiteness and integrability
assumptions are explicit; no `toReal ⊤ = 0` convention is used to hide an
infinite divergence.
-/

namespace GaussianZ.OUModel

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped ENNReal RealInnerProductSpace

variable {α : Type*} [MeasurableSpace α]

/-- **Gibbs' variational inequality**, using Mathlib's genuine exponentially
tilted probability measure.  The conclusion is in real values, so finite KL
is enforced by both absolute continuity and integrability of `llr`. -/
theorem integral_sub_log_integral_exp_le_toReal_klDiv
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : α → ℝ)
    (hνμ : ν ≪ μ)
    (hllr : Integrable (llr ν μ) ν)
    (hfexp : Integrable (fun x ↦ Real.exp (f x)) μ)
    (hfν : Integrable f ν) :
    (∫ x, f x ∂ν) - Real.log (∫ x, Real.exp (f x) ∂μ) ≤
      (klDiv ν μ).toReal := by
  let τ : Measure α := μ.tilted f
  let M : ℝ := ∫ x, Real.exp (f x) ∂μ
  have hM : 0 < M := integral_exp_pos hfexp
  haveI : IsProbabilityMeasure τ := isProbabilityMeasure_tilted hfexp
  have hμτ : μ ≪ τ := absolutelyContinuous_tilted hfexp
  have hντ : ν ≪ τ := hνμ.trans hμτ
  have hrn : (fun x ↦ (ν.rnDeriv τ x).toReal) =ᵐ[ν]
      fun x ↦ Real.exp (-f x) * M * (ν.rnDeriv μ x).toReal := by
    have h := toReal_rnDeriv_tilted_right ν μ hfexp
    exact hνμ.ae_le h
  have hlog : llr ν τ =ᵐ[ν]
      fun x ↦ -f x + Real.log M + llr ν μ x := by
    filter_upwards [hrn, Measure.rnDeriv_pos hνμ,
      hνμ.ae_le (Measure.rnDeriv_ne_top ν μ)] with x hx hrnpos hrntop
    have hr : (ν.rnDeriv μ x).toReal ≠ 0 :=
      ENNReal.toReal_ne_zero.mpr ⟨hrnpos.ne', hrntop⟩
    change Real.log ((ν.rnDeriv τ x).toReal) =
      -f x + Real.log M + Real.log ((ν.rnDeriv μ x).toReal)
    rw [hx, Real.log_mul (mul_ne_zero (Real.exp_ne_zero _) hM.ne') hr,
      Real.log_mul (Real.exp_ne_zero _) hM.ne', Real.log_exp]
  have hllrτ : Integrable (llr ν τ) ν := by
    rw [integrable_congr hlog]
    exact (hfν.neg.add (integrable_const _)).add hllr
  have hnonneg : 0 ≤ (klDiv ν τ).toReal := by
    have h := integral_llr_add_sub_measure_univ_nonneg hντ hllrτ
    have hreal := toReal_klDiv hντ hllrτ
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one] at h hreal
    linarith
  have hτformula : (klDiv ν τ).toReal =
      (∫ x, llr ν μ x ∂ν) - (∫ x, f x ∂ν) + Real.log M := by
    rw [toReal_klDiv hντ hllrτ]
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one]
    simp only [add_sub_cancel_right]
    calc
      (∫ a, llr ν τ a ∂ν) =
          ∫ a, (-f a + Real.log M + llr ν μ a) ∂ν := integral_congr_ae hlog
      _ = (∫ a, (-f a + Real.log M) ∂ν) + ∫ a, llr ν μ a ∂ν :=
        integral_add (hfν.neg.add (integrable_const _)) hllr
      _ = ((∫ a, -f a ∂ν) + ∫ _a, Real.log M ∂ν) + ∫ a, llr ν μ a ∂ν :=
        congrArg (fun r : ℝ ↦ r + ∫ a, llr ν μ a ∂ν)
          (integral_add hfν.neg (integrable_const _))
      _ = (∫ x, llr ν μ x ∂ν) - (∫ x, f x ∂ν) + Real.log M := by
        rw [integral_neg, integral_const]
        simp only [measureReal_def, measure_univ, ENNReal.toReal_one,
          smul_eq_mul, mul_one]
        ring
  have hμformula : (klDiv ν μ).toReal = ∫ x, llr ν μ x ∂ν := by
    rw [toReal_klDiv hνμ hllr]
    simp [measureReal_def]
  change (∫ x, f x ∂ν) - Real.log M ≤ (klDiv ν μ).toReal
  rw [hμformula]
  rw [hτformula] at hnonneg
  linarith

section Vector

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

/-- One directional test in the variational formula, with a logarithmic MGF
bound already supplied. -/
theorem inner_integral_sub_quadratic_le_toReal_klDiv
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hνμ : ν ≪ μ) (hllr : Integrable (llr ν μ) ν)
    (hνid : Integrable (fun x : E ↦ x) ν)
    (C : ℝ) (t : E)
    (htexp : Integrable (fun x ↦ Real.exp (inner ℝ t x)) μ)
    (htlog : Real.log (∫ x, Real.exp (inner ℝ t x) ∂μ) ≤ C * ‖t‖ ^ 2 / 2) :
    inner ℝ t (∫ x, x ∂ν) - C * ‖t‖ ^ 2 / 2 ≤ (klDiv ν μ).toReal := by
  have htν : Integrable (fun x ↦ inner ℝ t x) ν := by
    exact (innerSL ℝ t).integrable_comp hνid
  have h := integral_sub_log_integral_exp_le_toReal_klDiv
    (fun x ↦ inner ℝ t x) hνμ hllr htexp htν
  rw [integral_inner hνid] at h
  exact (sub_le_sub_left htlog _).trans h

/-- The same directional bound for the explicit subgaussian MGF predicate.
The logarithm is applied to the actual integral, whose positivity follows
from exponential integrability. -/
theorem inner_integral_sub_quadratic_le_toReal_klDiv_of_mgf
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hνμ : ν ≪ μ) (hllr : Integrable (llr ν μ) ν)
    (hνid : Integrable (fun x : E ↦ x) ν)
    {C : ℝ} (hmgf : HasSubgaussianMGF μ C) (t : E) :
    inner ℝ t (∫ x, x ∂ν) - C * ‖t‖ ^ 2 / 2 ≤ (klDiv ν μ).toReal := by
  rcases hmgf t with ⟨htexp, htbound⟩
  have htpos : 0 < ∫ x, Real.exp (inner ℝ t x) ∂μ := integral_exp_pos htexp
  have htlog : Real.log (∫ x, Real.exp (inner ℝ t x) ∂μ) ≤ C * ‖t‖ ^ 2 / 2 :=
    (Real.log_le_iff_le_exp htpos).mpr htbound
  exact inner_integral_sub_quadratic_le_toReal_klDiv
    hνμ hllr hνid C t htexp htlog

/-- Sharp optimization of the directional variational bound.  This is the
measure-theoretic step producing `mean²/(2C) ≤ KL`; it does not identify the
mean with an OU score, which is a separate smooth-analysis identity. -/
theorem norm_integral_sq_div_two_mul_le_toReal_klDiv_of_mgf
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hνμ : ν ≪ μ) (hllr : Integrable (llr ν μ) ν)
    (hνid : Integrable (fun x : E ↦ x) ν)
    {C : ℝ} (hC : 0 < C) (hmgf : HasSubgaussianMGF μ C) :
    ‖∫ x, x ∂ν‖ ^ 2 / (2 * C) ≤ (klDiv ν μ).toReal := by
  let m : E := ∫ x, x ∂ν
  let t : E := C⁻¹ • m
  have h := inner_integral_sub_quadratic_le_toReal_klDiv_of_mgf
    hνμ hllr hνid hmgf t
  have hC0 : C ≠ 0 := hC.ne'
  have heval : inner ℝ t m - C * ‖t‖ ^ 2 / 2 = ‖m‖ ^ 2 / (2 * C) := by
    dsimp [t]
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hC)]
    field_simp
    ring
  change inner ℝ t m - C * ‖t‖ ^ 2 / 2 ≤ (klDiv ν μ).toReal at h
  rw [heval] at h
  simpa only [m] using h

/-- The constant used by the half-rotation step: if the marginal is
`((K+1)/2)`-subgaussian in the `exp (C‖t‖²/2)` convention, its conditional
means satisfy the sharp `(K+1)` denominator bound. -/
theorem norm_integral_sq_div_add_one_le_toReal_klDiv_of_mgf
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hνμ : ν ≪ μ) (hllr : Integrable (llr ν μ) ν)
    (hνid : Integrable (fun x : E ↦ x) ν)
    {K : ℝ} (hK : 1 ≤ K) (hmgf : HasSubgaussianMGF μ ((K + 1) / 2)) :
    ‖∫ x, x ∂ν‖ ^ 2 / (K + 1) ≤ (klDiv ν μ).toReal := by
  have hC : 0 < (K + 1) / 2 := by linarith
  have h := norm_integral_sq_div_two_mul_le_toReal_klDiv_of_mgf
    hνμ hllr hνid hC hmgf
  convert h using 1 <;> ring

/-- The exact half-rotation MGF constant, with no rounding of parameters. -/
theorem hasSubgaussianMGF_ouLaw_half
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ξ : Measure E} [IsProbabilityMeasure ξ] {K : ℝ}
    (hξ : HasSubgaussianMGF ξ K) :
    HasSubgaussianMGF (ouLaw ξ (1 / 2)) ((K + 1) / 2) := by
  have h := hasSubgaussianMGF_ouLaw_of_unit hξ
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 : ℝ) / 2 ≤ 1 by norm_num)
  convert h using 1 <;> ring

/-- Pointwise form of the conditional bound needed by the half-rotation
step.  Here `ν` is an arbitrary regular conditional law: the theorem neither
constructs it nor identifies its mean with the OU score. -/
theorem norm_integral_sq_div_add_one_le_toReal_klDiv_ouLaw_half
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ξ ν : Measure E} [IsProbabilityMeasure ξ] [IsProbabilityMeasure ν]
    {K : ℝ} (hK : 1 ≤ K) (hξ : HasSubgaussianMGF ξ K)
    (hνμ : ν ≪ ouLaw ξ (1 / 2))
    (hllr : Integrable (llr ν (ouLaw ξ (1 / 2))) ν)
    (hνid : Integrable (fun x : E ↦ x) ν) :
    ‖∫ x, x ∂ν‖ ^ 2 / (K + 1) ≤ (klDiv ν (ouLaw ξ (1 / 2))).toReal := by
  haveI : IsProbabilityMeasure (ouLaw ξ (1 / 2)) := by
    unfold ouLaw
    infer_instance
  exact norm_integral_sq_div_add_one_le_toReal_klDiv_of_mgf
    hνμ hllr hνid hK (hasSubgaussianMGF_ouLaw_half hξ)

/-- In a zero-dimensional/subsingleton space the Bochner mean itself is zero.
Thus the optimized variational left side vanishes even under Lean's `0 / 0 =
0` convention; no nonzero-dimensional separation is hidden in the proof. -/
theorem integral_id_eq_zero_of_subsingleton
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [Subsingleton E] (ν : Measure E) :
    (∫ x : E, x ∂ν) = (0 : E) := by
  exact Subsingleton.elim _ _

end Vector

#print axioms GaussianZ.OUModel.integral_sub_log_integral_exp_le_toReal_klDiv
#print axioms GaussianZ.OUModel.inner_integral_sub_quadratic_le_toReal_klDiv
#print axioms GaussianZ.OUModel.inner_integral_sub_quadratic_le_toReal_klDiv_of_mgf
#print axioms GaussianZ.OUModel.norm_integral_sq_div_two_mul_le_toReal_klDiv_of_mgf
#print axioms GaussianZ.OUModel.norm_integral_sq_div_add_one_le_toReal_klDiv_of_mgf
#print axioms GaussianZ.OUModel.hasSubgaussianMGF_ouLaw_half
#print axioms GaussianZ.OUModel.norm_integral_sq_div_add_one_le_toReal_klDiv_ouLaw_half
#print axioms GaussianZ.OUModel.integral_id_eq_zero_of_subsingleton

end
end GaussianZ.OUModel
