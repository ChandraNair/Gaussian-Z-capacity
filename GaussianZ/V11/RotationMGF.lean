import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Directional subgaussianity in the rotation argument

These are genuine measure-theoretic moment-generating-function statements,
not just real algebra. The standard Gaussian is directionally 1-subgaussian;
independent rotations and Ornstein–Uhlenbeck mixtures have the indicated
directional parameters in every finite-dimensional real Euclidean space.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal RealInnerProductSpace

namespace GaussianZ.V11.Rotation

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

/-- Each directional real projection has a subgaussian mgf with parameter
`K * ‖t‖²`. This formulation also records the exponential integrability. -/
def HasDirectionalSubgaussianMGF (H : Ω → E) (K : ℝ≥0) (μ : Measure Ω) : Prop :=
  ∀ t : E, HasSubgaussianMGF (fun ω => ⟪t, H ω⟫) (K * ‖t‖₊ ^ 2) μ

/-- The exponential bound in the proof is the mgf inequality at 1 for the
given direction. -/
theorem HasDirectionalSubgaussianMGF.exp_bound
    {H : Ω → E} {K : ℝ≥0} {μ : Measure Ω}
    (hH : HasDirectionalSubgaussianMGF H K μ) (t : E) :
    (∫ ω, Real.exp ⟪t, H ω⟫ ∂μ) ≤ Real.exp ((K : ℝ) * ‖t‖ ^ 2 / 2) := by
  simpa [mgf] using (hH t).mgf_le 1

/-- Recover the directional MGF formulation from the exponential test at
every vector, with the corresponding exponential integrability. -/
theorem HasDirectionalSubgaussianMGF.of_exp_bound
    {H : Ω → E} {K : ℝ≥0} {μ : Measure Ω}
    (hint : ∀ t : E, Integrable (fun ω => Real.exp ⟪t, H ω⟫) μ)
    (hbound : ∀ t : E, (∫ ω, Real.exp ⟪t, H ω⟫ ∂μ) ≤
      Real.exp ((K : ℝ) * ‖t‖ ^ 2 / 2)) :
    HasDirectionalSubgaussianMGF H K μ := by
  intro t
  refine ⟨fun s => ?_, fun s => ?_⟩
  · simpa only [real_inner_smul_left] using hint (s • t)
  · have h := hbound (s • t)
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h
    have heq : (K : ℝ) * (s ^ 2 * ‖t‖ ^ 2) / 2 =
        (K : ℝ) * ‖t‖ ^ 2 * s ^ 2 / 2 := by ring
    rw [heq] at h
    simpa only [real_inner_smul_left, mgf, NNReal.coe_mul, NNReal.coe_pow, coe_nnnorm] using h

/-- Increasing the parameter preserves directional subgaussianity. -/
theorem HasDirectionalSubgaussianMGF.mono
    {H : Ω → E} {K L : ℝ≥0} {μ : Measure Ω}
    (hH : HasDirectionalSubgaussianMGF H K μ) (hKL : K ≤ L) :
    HasDirectionalSubgaussianMGF H L μ := by
  intro t
  refine ⟨(hH t).integrable_exp_mul, fun s => ?_⟩
  apply (hH t).mgf_le s |>.trans
  apply Real.exp_le_exp.mpr
  simp only [NNReal.coe_mul, NNReal.coe_pow, coe_nnnorm]
  gcongr

/-- In finite dimensions the directional MGF hypothesis already ensures
vector integrability. Expand in an orthonormal basis, and use the scalar
integrability provided by the subgaussian MGF in each direction. -/
theorem HasDirectionalSubgaussianMGF.integrable
    [FiniteDimensional ℝ E]
    {H : Ω → E} {K : ℝ≥0} {μ : Measure Ω}
    (hH : HasDirectionalSubgaussianMGF H K μ) : Integrable H μ := by
  let b := stdOrthonormalBasis ℝ E
  have heq : H = fun ω => ∑ i, ⟪b i, H ω⟫ • b i := by
    funext ω
    exact (b.sum_repr' (H ω)).symm
  rw [heq]
  exact integrable_finsetSum Finset.univ
    (fun i _ => (hH (b i)).integrable.smul_const (b i))

/-- Directional subgaussianity in finite dimensions also ensures finite
second moment, by the orthonormal-coordinate expression for squared norm. -/
theorem HasDirectionalSubgaussianMGF.integrable_norm_sq
    [FiniteDimensional ℝ E]
    {H : Ω → E} {K : ℝ≥0} {μ : Measure Ω}
    (hH : HasDirectionalSubgaussianMGF H K μ) :
    Integrable (fun ω => ‖H ω‖ ^ 2) μ := by
  let b := stdOrthonormalBasis ℝ E
  have heq : (fun ω => ‖H ω‖ ^ 2) = fun ω => ∑ i, ⟪b i, H ω⟫ ^ 2 := by
    funext ω
    exact (b.sum_sq_inner_right (H ω)).symm
  rw [heq]
  exact integrable_finsetSum Finset.univ
    (fun i _ => (hH (b i)).memLp 2 |>.integrable_sq)

/-- Jensen's inequality for the exponential function and the directional MGF
bound force the expectation to vanish in finite dimensions. This proves the
centering clause in (4), without differentiating the MGF. -/
theorem HasDirectionalSubgaussianMGF.mean_zero
    [FiniteDimensional ℝ E]
    {H : Ω → E} {K : ℝ≥0} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hH : HasDirectionalSubgaussianMGF H K μ) :
    (∫ ω, H ω ∂μ) = 0 := by
  let m := ∫ ω, H ω ∂μ
  have hbound (t : E) : ⟪t, m⟫ ≤ (K : ℝ) * ‖t‖ ^ 2 / 2 := by
    have hj := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn
      isClosed_univ (f := fun ω => ⟪t, H ω⟫)
      (by simp) (hH t).integrable (by simpa [Function.comp_def] using (hH t).integrable_exp_mul 1)
    have hint : (∫ ω, ⟪t, H ω⟫ ∂μ) = ⟪t, m⟫ :=
      (innerSL ℝ t).integral_comp_comm hH.integrable
    rw [hint] at hj
    exact Real.exp_le_exp.mp (hj.trans (hH.exp_bound t))
  change m = 0
  by_contra hm
  have hnorm : 0 < ‖m‖ := norm_pos_iff.mpr hm
  have hKpos : 0 < (K : ℝ) + 1 := by positivity
  have hα : 0 < 1 / ((K : ℝ) + 1) := by positivity
  have h := hbound ((1 / ((K : ℝ) + 1)) • m)
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
    abs_of_pos hα] at h
  have hleft : 1 / ((K : ℝ) + 1) * ‖m‖ ^ 2 * ((K : ℝ) + 1) ^ 2 =
      ((K : ℝ) + 1) * ‖m‖ ^ 2 := by
    field_simp
  have hright : (K : ℝ) * (1 / ((K : ℝ) + 1) * ‖m‖) ^ 2 / 2 *
      ((K : ℝ) + 1) ^ 2 = (K : ℝ) * ‖m‖ ^ 2 / 2 := by
    field_simp
  have hmul := mul_le_mul_of_nonneg_right h (sq_nonneg ((K : ℝ) + 1))
  rw [hleft, hright] at hmul
  have hprod : 0 ≤ (K : ℝ) * ‖m‖ ^ 2 := by positivity
  nlinarith

variable [MeasurableSpace E] [BorelSpace E]

/-- Directional subgaussian parameters add with squared coefficients
for independent vectors. In particular this applies to both rotations
and Gaussian channels in Part 3. -/
theorem HasDirectionalSubgaussianMGF.linear_combination
    {H G : Ω → E} {K L : ℝ≥0} {μ : Measure Ω}
    (hH : HasDirectionalSubgaussianMGF H K μ)
    (hG : HasDirectionalSubgaussianMGF G L μ)
    (hindep : H ⟂ᵢ[μ] G) (r s : ℝ) :
    HasDirectionalSubgaussianMGF (fun ω => r • H ω + s • G ω)
      ((Real.toNNReal (r ^ 2)) * K + (Real.toNNReal (s ^ 2)) * L) μ := by
  intro t
  have hindep' : (fun ω => ⟪r • t, H ω⟫) ⟂ᵢ[μ] (fun ω => ⟪s • t, G ω⟫) :=
    hindep.comp (φ := fun x : E => ⟪r • t, x⟫) (ψ := fun x : E => ⟪s • t, x⟫)
      (by fun_prop) (by fun_prop)
  have hsum := (hH (r • t)).add_of_indepFun (hG (s • t)) hindep'
  have heq : K * ‖r • t‖₊ ^ 2 + L * ‖s • t‖₊ ^ 2 =
      ((Real.toNNReal (r ^ 2)) * K + (Real.toNNReal (s ^ 2)) * L) * ‖t‖₊ ^ 2 := by
    apply NNReal.coe_injective
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_pow, coe_nnnorm, Real.coe_toNNReal _ (sq_nonneg _),
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [heq] at hsum
  simpa only [inner_add_right, real_inner_smul_left, real_inner_smul_right] using hsum

/-- The standard Gaussian has directional parameter 1. -/
theorem stdGaussian_directional_subgaussian
    [FiniteDimensional ℝ E] :
    HasDirectionalSubgaussianMGF (id : E → E) 1 (stdGaussian E) := by
  intro t
  simp only [one_mul, id_eq]
  let L := innerSL ℝ t
  have hm : (stdGaussian E).map L = gaussianReal 0 (‖t‖₊ ^ 2) := by
    rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian]
    congr 1
    apply NNReal.coe_injective
    simp [L]
  apply (HasSubgaussianMGF.id_map_iff (X := (L : E → ℝ)) (by fun_prop)).1
  rw [hm]
  refine ⟨integrable_exp_mul_gaussianReal, fun s => ?_⟩
  rw [mgf_id_gaussianReal]
  simp

/-- A standard Gaussian random vector on any probability space is
directionally 1-subgaussian. -/
theorem HasDirectionalSubgaussianMGF.of_stdGaussian
    [FiniteDimensional ℝ E] {G : Ω → E} {μ : Measure Ω}
    (hG : AEMeasurable G μ) (hmap : μ.map G = stdGaussian E) :
    HasDirectionalSubgaussianMGF G 1 μ := by
  intro t
  have h := stdGaussian_directional_subgaussian (E := E) t
  rw [← hmap] at h
  exact HasSubgaussianMGF.of_map hG h

/-- The other rotated marginal `H₋` (or the plus marginal) has directional
parameter `(K+1)/2`, since the two coefficients have squared value 1/2. -/
theorem HasDirectionalSubgaussianMGF.rotated
    {H G : Ω → E} {K : ℝ≥0} {μ : Measure Ω}
    (hH : HasDirectionalSubgaussianMGF H K μ)
    (hG : HasDirectionalSubgaussianMGF G 1 μ)
    (hindep : H ⟂ᵢ[μ] G) (r s : ℝ)
    (hr : r ^ 2 = 1 / 2) (hs : s ^ 2 = 1 / 2) :
    HasDirectionalSubgaussianMGF (fun ω => r • H ω + s • G ω) ((K + 1) / 2) μ := by
  have h := hH.linear_combination hG hindep r s
  have heq : ((Real.toNNReal (r ^ 2)) * K + (Real.toNNReal (s ^ 2)) * 1)
      = (K + 1) / 2 := by
    apply NNReal.coe_injective
    simp [hr, hs]
    ring
  rw [heq] at h
  exact h

/-- If `K ≥ 1`, then smoothing by an independent standard Gaussian with
attenuation coefficients whose squares sum to one preserves parameter `K`.
In the proof the coefficients are `√z` and `√(1-z)`. -/
theorem HasDirectionalSubgaussianMGF.smoothed
    {H G : Ω → E} {K : ℝ≥0} {μ : Measure Ω}
    (hH : HasDirectionalSubgaussianMGF H K μ)
    (hG : HasDirectionalSubgaussianMGF G 1 μ)
    (hindep : H ⟂ᵢ[μ] G) (r s : ℝ)
    (hr : r ^ 2 + s ^ 2 = 1) (hK : 1 ≤ K) :
    HasDirectionalSubgaussianMGF (fun ω => r • H ω + s • G ω) K μ := by
  apply (hH.linear_combination hG hindep r s).mono
  rw [← NNReal.coe_le_coe]
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_one, Real.coe_toNNReal _ (sq_nonneg _)]
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  calc
    r ^ 2 * (K : ℝ) + s ^ 2 * 1 ≤ r ^ 2 * (K : ℝ) + s ^ 2 * (K : ℝ) := by
      linarith [mul_le_mul_of_nonneg_left hK' (sq_nonneg s)]
    _ = (K : ℝ) := by rw [← add_mul, hr, one_mul]

/-- The concrete minus rotation used in (14) and (17). -/
theorem HasDirectionalSubgaussianMGF.minus_rotation
    {H G : Ω → E} {K : ℝ≥0} {μ : Measure Ω}
    (hH : HasDirectionalSubgaussianMGF H K μ)
    (hG : HasDirectionalSubgaussianMGF G 1 μ)
    (hindep : H ⟂ᵢ[μ] G) :
    HasDirectionalSubgaussianMGF
      (fun ω => (1 / Real.sqrt 2) • (H ω - G ω)) ((K + 1) / 2) μ := by
  have hsquare : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h := hH.rotated hG hindep (1 / Real.sqrt 2) (-(1 / Real.sqrt 2))
    hsquare (by rw [neg_sq, hsquare])
  simpa only [smul_sub, sub_eq_add_neg, smul_add, smul_neg, neg_smul] using h

/-- The concrete plus rotation. -/
theorem HasDirectionalSubgaussianMGF.plus_rotation
    {H G : Ω → E} {K : ℝ≥0} {μ : Measure Ω}
    (hH : HasDirectionalSubgaussianMGF H K μ)
    (hG : HasDirectionalSubgaussianMGF G 1 μ)
    (hindep : H ⟂ᵢ[μ] G) :
    HasDirectionalSubgaussianMGF
      (fun ω => (1 / Real.sqrt 2) • (H ω + G ω)) ((K + 1) / 2) μ := by
  have hsquare : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  simpa only [smul_add] using
    hH.rotated hG hindep (1 / Real.sqrt 2) (1 / Real.sqrt 2) hsquare hsquare

/-- Smoothing with attenuation `z ∈ [0,1]` preserves the directional
subgaussian parameter, including the two endpoints. -/
theorem HasDirectionalSubgaussianMGF.ou_smoothed
    {H G : Ω → E} {K : ℝ≥0} {μ : Measure Ω}
    (hH : HasDirectionalSubgaussianMGF H K μ)
    (hG : HasDirectionalSubgaussianMGF G 1 μ)
    (hindep : H ⟂ᵢ[μ] G) (hK : 1 ≤ K)
    (z : ℝ) (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1) :
    HasDirectionalSubgaussianMGF
      (fun ω => Real.sqrt z • H ω + Real.sqrt (1 - z) • G ω) K μ := by
  apply hH.smoothed hG hindep (Real.sqrt z) (Real.sqrt (1 - z)) _ hK
  rw [Real.sq_sqrt hz₀, Real.sq_sqrt (sub_nonneg.mpr hz₁)]
  ring

end GaussianZ.V11.Rotation
