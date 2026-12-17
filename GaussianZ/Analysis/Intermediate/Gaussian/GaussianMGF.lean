import GaussianZ.Analysis.Intermediate.Gaussian.SourceComparison

open Filter MeasureTheory ProbabilityTheory Real Set
open InformationTheory
open scoped ENNReal NNReal InnerProductSpace MeasureTheory

namespace GaussianZ.Analysis.Intermediate

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- Exact multiplicative shift of the centered Gaussian noise density. -/
lemma gaussianNoiseDensity_mul_exp_inner
    {ell : ℝ} (hell : 0 < ell) (z t : EuclideanSpace ℝ ι) :
    gaussianNoiseDensity ell z * ENNReal.ofReal (Real.exp (inner ℝ t z)) =
      RD.gaussianWeight ell (ell • t) z *
        ENNReal.ofReal (Real.exp (ell * ‖t‖ ^ 2 / 2)) := by
  unfold gaussianNoiseDensity RD.gaussianWeight
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  have hshift := RD.gaussianLogDensity_shift (ι := ι) hell z 0 t
  simp only [zero_add, sub_zero] at hshift
  have hnorm : ‖ell • t - z‖ = ‖z - (0 + ell • t)‖ := by
    rw [show z - (0 + ell • t) = -(ell • t - z) by abel, norm_neg]
  unfold RD.gaussianLogDensity at hshift ⊢
  simp only [zero_sub, norm_neg, zero_add] at hnorm ⊢
  rw [hnorm]
  linear_combination -hshift

/-- The exact vector MGF as a finite extended-nonnegative integral. -/
theorem lintegral_exp_inner_gaussianNoise
    {ell : ℝ} (hell : 0 < ell) (t : EuclideanSpace ℝ ι) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (inner ℝ t z)) ∂(gaussianNoise ell) =
      ENNReal.ofReal (Real.exp (ell * ‖t‖ ^ 2 / 2)) := by
  have hm : Measurable (fun z : EuclideanSpace ℝ ι ↦
      ENNReal.ofReal (Real.exp (inner ℝ t z))) := by fun_prop
  rw [gaussianNoise, lintegral_withDensity_eq_lintegral_mul _
    (measurable_gaussianNoiseDensity ell) hm]
  simp only [Pi.mul_apply]
  simp_rw [gaussianNoiseDensity_mul_exp_inner hell]
  rw [lintegral_mul_const _
    ((RD.measurable_gaussianWeight ell).of_uncurry_left (x := ell • t)),
    RD.lintegral_gaussianWeight_volume hell (ell • t), one_mul]

/-- Exact MGF and its integrability for the normalized finite-dimensional
Gaussian noise law. -/
theorem integrable_and_integral_exp_inner_gaussianNoise
    {ell : ℝ} (hell : 0 < ell) (t : EuclideanSpace ℝ ι) :
    Integrable (fun z : EuclideanSpace ℝ ι ↦ Real.exp (inner ℝ t z))
      (gaussianNoise ell) ∧
      (∫ z, Real.exp (inner ℝ t z) ∂(gaussianNoise ell)) =
        Real.exp (ell * ‖t‖ ^ 2 / 2) := by
  letI := isProbabilityMeasure_gaussianNoise (ι := ι) hell
  have hlint := lintegral_exp_inner_gaussianNoise (ι := ι) hell t
  have hi : Integrable (fun z : EuclideanSpace ℝ ι ↦ Real.exp (inner ℝ t z))
      (gaussianNoise ell) := by
    rw [← lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le), hlint]
    exact ENNReal.ofReal_ne_top
  refine ⟨hi, ?_⟩
  have hof := ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun _ : EuclideanSpace ℝ ι ↦ (Real.exp_pos _).le)
  have heq : ENNReal.ofReal (∫ z, Real.exp (inner ℝ t z) ∂(gaussianNoise ell)) =
      ENNReal.ofReal (Real.exp (ell * ‖t‖ ^ 2 / 2)) := hof.trans hlint
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun _ ↦ (Real.exp_pos _).le) (Real.exp_pos _).le).mp heq

/-- In particular, the constructed Gaussian noise satisfies the public
subgaussian MGF interface with its exact variance parameter. -/
theorem hasSubgaussianMGF_gaussianNoise
    {ell : ℝ} (hell : 0 < ell) : OUModel.HasSubgaussianMGF (gaussianNoise (ι := ι) ell) ell := by
  intro t
  have h := integrable_and_integral_exp_inner_gaussianNoise (ι := ι) hell t
  exact ⟨h.1, le_of_eq h.2⟩

/-- Any linear functional has a square moment under an exact centered
isotropic MGF, by Mathlib's subgaussian moment theorem. -/
lemma integrable_sq_inner_of_exact_mgf
    (η : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure η]
    {N : ℝ} (hN : 0 ≤ N)
    (hmgf : ∀ t : EuclideanSpace ℝ ι,
      Integrable (fun n : EuclideanSpace ℝ ι ↦ Real.exp (inner ℝ t n)) η ∧
        (∫ n, Real.exp (inner ℝ t n) ∂η) = Real.exp (N * ‖t‖ ^ 2 / 2))
    (t : EuclideanSpace ℝ ι) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ (inner ℝ t x) ^ 2) η := by
  let c : ℝ≥0 := ⟨N * ‖t‖ ^ 2, mul_nonneg hN (sq_nonneg _)⟩
  have hsub : ProbabilityTheory.HasSubgaussianMGF
      (fun x : EuclideanSpace ℝ ι ↦ inner ℝ t x) c η := by
    constructor
    · intro s
      simpa only [real_inner_smul_left] using (hmgf (s • t)).1
    · intro s
      change (∫ x : EuclideanSpace ℝ ι, Real.exp (s * inner ℝ t x) ∂η) ≤
        Real.exp ((c : ℝ) * s ^ 2 / 2)
      have h := (hmgf (s • t)).2.le
      simp only [real_inner_smul_left, norm_smul, Real.norm_eq_abs, c,
        mul_pow, sq_abs] at h
      convert h using 1
      dsimp only [c]
      congr 1
      change (N * ‖t‖ ^ 2) * s ^ 2 / 2 = N * (s ^ 2 * ‖t‖ ^ 2) / 2
      ring
  have hmem := hsub.memLp 2
  have hi := hmem.integrable_norm_pow (p := 2) (by norm_num)
  simpa only [Real.norm_eq_abs, sq_abs] using hi

/-- Second moments are automatic from the exact centered isotropic MGF. -/
theorem integrable_norm_sq_of_exact_mgf
    (η : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure η]
    {N : ℝ} (hN : 0 ≤ N)
    (hmgf : ∀ t : EuclideanSpace ℝ ι,
      Integrable (fun n : EuclideanSpace ℝ ι ↦ Real.exp (inner ℝ t n)) η ∧
        (∫ n, Real.exp (inner ℝ t n) ∂η) = Real.exp (N * ‖t‖ ^ 2 / 2)) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ ‖x‖ ^ 2) η := by
  have hs : ∀ i : ι, Integrable (fun x : EuclideanSpace ℝ ι ↦ (x i) ^ 2) η := by
    intro i
    simpa only [EuclideanSpace.basisFun_inner] using
      integrable_sq_inner_of_exact_mgf η hN hmgf (EuclideanSpace.basisFun ι ℝ i)
  have hsum : Integrable (fun x : EuclideanSpace ℝ ι ↦ ∑ i : ι, (x i) ^ 2) η := by
    apply integrable_finset_sum
    intro i _
    exact hs i
  apply hsum.congr
  filter_upwards [] with x
  exact (EuclideanSpace.real_norm_sq_eq x).symm

/-- The actual extra Gaussian noise, including the zero-noise Dirac law. -/
def isotropicGaussianNoise (N : ℝ) : Measure (EuclideanSpace ℝ ι) :=
  if N = 0 then Measure.dirac 0 else gaussianNoise N

lemma isProbabilityMeasure_isotropicGaussianNoise {N : ℝ} (hN : 0 ≤ N) :
    IsProbabilityMeasure (isotropicGaussianNoise (ι := ι) N) := by
  by_cases h0 : N = 0
  · subst N
    rw [isotropicGaussianNoise, if_pos rfl]
    infer_instance
  · have hp : 0 < N := lt_of_le_of_ne hN (Ne.symm h0)
    rw [isotropicGaussianNoise, if_neg h0]
    exact isProbabilityMeasure_gaussianNoise hp

/-- Exact MGF at every nonnegative noise level, including zero. -/
theorem integrable_and_integral_exp_inner_isotropicGaussianNoise
    {N : ℝ} (hN : 0 ≤ N) (t : EuclideanSpace ℝ ι) :
    Integrable (fun z : EuclideanSpace ℝ ι ↦ Real.exp (inner ℝ t z))
      (isotropicGaussianNoise N) ∧
      (∫ z, Real.exp (inner ℝ t z) ∂(isotropicGaussianNoise N)) =
        Real.exp (N * ‖t‖ ^ 2 / 2) := by
  by_cases h0 : N = 0
  · subst N
    rw [isotropicGaussianNoise, if_pos rfl]
    constructor
    · exact integrable_dirac (by simp)
    · simp
  · have hp : 0 < N := lt_of_le_of_ne hN (Ne.symm h0)
    rw [isotropicGaussianNoise, if_neg h0]
    exact integrable_and_integral_exp_inner_gaussianNoise hp t

/-- Second moment at every nonnegative noise level. -/
theorem integrable_norm_sq_isotropicGaussianNoise {N : ℝ} (hN : 0 ≤ N) :
    Integrable (fun z : EuclideanSpace ℝ ι ↦ ‖z‖ ^ 2)
      (isotropicGaussianNoise N) := by
  letI := isProbabilityMeasure_isotropicGaussianNoise (ι := ι) hN
  exact integrable_norm_sq_of_exact_mgf _ hN
    (integrable_and_integral_exp_inner_isotropicGaussianNoise hN)

end
end GaussianZ.Analysis.Intermediate

#print axioms GaussianZ.Analysis.Intermediate.lintegral_exp_inner_gaussianNoise
#print axioms GaussianZ.Analysis.Intermediate.integrable_and_integral_exp_inner_gaussianNoise
#print axioms GaussianZ.Analysis.Intermediate.hasSubgaussianMGF_gaussianNoise
#print axioms GaussianZ.Analysis.Intermediate.integrable_sq_inner_of_exact_mgf
#print axioms GaussianZ.Analysis.Intermediate.integrable_norm_sq_of_exact_mgf
#print axioms GaussianZ.Analysis.Intermediate.integrable_and_integral_exp_inner_isotropicGaussianNoise
#print axioms GaussianZ.Analysis.Intermediate.integrable_norm_sq_isotropicGaussianNoise
