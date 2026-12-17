import GaussianZ.Analysis.OUModel

/-!
# Polynomial moments from the frozen directional subgaussian MGF

The repository's `OUModel.HasSubgaussianMGF` is not Mathlib's scalar
structure. This file constructs the latter in every coordinate, then uses an
orthonormal basis to obtain vector `MemLp` and all finite norm moments. No
smoothness, centering, or finite-KL assumption is used.
-/

namespace GaussianZ.OUModel

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Every linear functional inherits Mathlib's scalar subgaussian structure
from the frozen vector MGF predicate. -/
lemma hasSubgaussianMGF_inner_of_vector {μ : Measure E} [IsProbabilityMeasure μ]
    {K : ℝ} (hK : 0 ≤ K) (h : HasSubgaussianMGF μ K) (t : E) :
    ProbabilityTheory.HasSubgaussianMGF (fun x : E ↦ inner ℝ t x)
      ⟨K * ‖t‖ ^ 2, mul_nonneg hK (sq_nonneg _)⟩ μ := by
  constructor
  · intro s
    simpa only [real_inner_smul_left] using (h (s • t)).1
  · intro s
    have hs := (h (s • t)).2
    unfold mgf
    convert hs using 1
    · congr 1
      funext x
      rw [real_inner_smul_left]
    · simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      congr 1
      change K * ‖t‖ ^ 2 * s ^ 2 / 2 = K * (s ^ 2 * ‖t‖ ^ 2) / 2
      ring

/-- The identity on a finite-dimensional inner-product space belongs to every
finite `Lᵖ`, solely from the frozen directional MGF premise. -/
lemma memLp_id_of_vector_hasSubgaussianMGF {μ : Measure E} [IsProbabilityMeasure μ]
    {K : ℝ} (hK : 0 ≤ K) (h : HasSubgaussianMGF μ K) (p : ℝ≥0) :
    MemLp (fun x : E ↦ x) p μ := by
  let b := stdOrthonormalBasis ℝ E
  have hb (i) : MemLp (fun x : E ↦ inner ℝ (b i) x) p μ :=
    (hasSubgaussianMGF_inner_of_vector hK h (b i)).memLp p
  have hrepr : MemLp (fun x : E ↦ b.repr x) p μ := by
    apply MemLp.of_eval_piLp
    intro i
    simpa only [OrthonormalBasis.repr_apply_apply] using hb i
  have hback := hrepr.continuousLinearMap_comp
    b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap
  simpa using hback

/-- All finite polynomial norm moments follow from the frozen MGF premise.
In particular, the third source moment used by the dissipation audit is not a
new axiom. -/
lemma integrable_norm_pow_of_vector_hasSubgaussianMGF
    {μ : Measure E} [IsProbabilityMeasure μ] {K : ℝ} (hK : 0 ≤ K)
    (h : HasSubgaussianMGF μ K) (n : ℕ) : Integrable (fun x : E ↦ ‖x‖ ^ n) μ := by
  have hp := (memLp_id_of_vector_hasSubgaussianMGF hK h (n : ℝ≥0)).integrable_norm_pow'
  simpa using hp

/-- The exact third-moment consequence needed by the Fubini construction. -/
lemma integrable_norm_cubed_of_vector_hasSubgaussianMGF
    {μ : Measure E} [IsProbabilityMeasure μ] {K : ℝ} (hK : 0 ≤ K)
    (h : HasSubgaussianMGF μ K) : Integrable (fun x : E ↦ ‖x‖ ^ 3) μ :=
  integrable_norm_pow_of_vector_hasSubgaussianMGF hK h 3

/-- Polynomial moments persist under OU evolution with the exact amalgamated
constant `K*z + (1-z)`. -/
lemma integrable_norm_pow_ouLaw_of_unit {μ : Measure E} [IsProbabilityMeasure μ]
    {K z : ℝ} (hK : 0 ≤ K) (h : HasSubgaussianMGF μ K)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (n : ℕ) :
    Integrable (fun x : E ↦ ‖x‖ ^ n) (ouLaw μ z) := by
  letI : IsProbabilityMeasure (ouLaw μ z) := by
    unfold ouLaw
    infer_instance
  apply integrable_norm_pow_of_vector_hasSubgaussianMGF
    (K := K * z + (1 - z)) ?_ (hasSubgaussianMGF_ouLaw_of_unit h hz0 hz1) n
  exact add_nonneg (mul_nonneg hK hz0) (sub_nonneg.mpr hz1)

/-- With the manuscript's `K ≥ 1`, every OU output has the same finite
polynomial-moment conclusion with the original frozen constant `K`. -/
lemma integrable_norm_pow_ouLaw {μ : Measure E} [IsProbabilityMeasure μ]
    {K z : ℝ} (hK : 1 ≤ K) (h : HasSubgaussianMGF μ K)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (n : ℕ) :
    Integrable (fun x : E ↦ ‖x‖ ^ n) (ouLaw μ z) := by
  letI : IsProbabilityMeasure (ouLaw μ z) := by
    unfold ouLaw
    infer_instance
  exact integrable_norm_pow_of_vector_hasSubgaussianMGF (zero_le_one.trans hK)
    (hasSubgaussianMGF_ouLaw h hK hz0 hz1) n

/-- The standard Gaussian itself has all finite moments, as a direct instance
of the same frozen MGF interface. -/
lemma integrable_norm_pow_stdGaussian (n : ℕ) :
    Integrable (fun x : E ↦ ‖x‖ ^ n) (stdGaussian E) :=
  integrable_norm_pow_of_vector_hasSubgaussianMGF zero_le_one
    hasSubgaussianMGF_stdGaussian n

end
end GaussianZ.OUModel

#print axioms GaussianZ.OUModel.hasSubgaussianMGF_inner_of_vector
#print axioms GaussianZ.OUModel.memLp_id_of_vector_hasSubgaussianMGF
#print axioms GaussianZ.OUModel.integrable_norm_pow_of_vector_hasSubgaussianMGF
#print axioms GaussianZ.OUModel.integrable_norm_cubed_of_vector_hasSubgaussianMGF
#print axioms GaussianZ.OUModel.integrable_norm_pow_ouLaw_of_unit
#print axioms GaussianZ.OUModel.integrable_norm_pow_ouLaw
#print axioms GaussianZ.OUModel.integrable_norm_pow_stdGaussian


/-!
# Explicit polynomial bounds from two exponential tests

These bounds complement the `MemLp` existence statements. They are directional
and fully explicit in the frozen constant `K`; in particular they are uniform
for every OU time because that law retains the same `K` when `K ≥ 1`.
-/

namespace GaussianZ.OUModel

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

/-- Natural-power specialization of Mathlib's exponential majorant. -/
lemma pow_abs_le_natPow_mul_max_exp (x : ℝ) (n : ℕ) :
    |x| ^ n ≤ (n : ℝ) ^ n * max (Real.exp x) (Real.exp (-x)) := by
  have h := rpow_abs_le_mul_max_exp x (p := (n : ℝ)) (t := (1 : ℝ))
    (Nat.cast_nonneg n) one_ne_zero
  simpa using h

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Every directional polynomial moment is finite and has an explicit bound
coming only from the two frozen MGF tests at `t` and `-t`. -/
theorem integrable_abs_inner_pow_and_integral_le
    {μ : Measure E} [IsProbabilityMeasure μ] {K : ℝ} (hK : 0 ≤ K)
    (h : HasSubgaussianMGF μ K) (t : E) (n : ℕ) :
    Integrable (fun x : E ↦ |inner ℝ t x| ^ n) μ ∧
      (∫ x : E, |inner ℝ t x| ^ n ∂μ) ≤
        2 * (n : ℝ) ^ n * Real.exp (K * ‖t‖ ^ 2 / 2) := by
  have hi : Integrable (fun x : E ↦ |inner ℝ t x| ^ n) μ := by
    have hm := ((hasSubgaussianMGF_inner_of_vector hK h t).memLp
      (n : ℝ≥0)).integrable_norm_pow'
    simpa only [Real.norm_eq_abs] using hm
  have hnegint : Integrable (fun x : E ↦ Real.exp (-inner ℝ t x)) μ := by
    simpa using (h (-t)).1
  have hmajor : Integrable (fun x : E ↦
      (n : ℝ) ^ n * (Real.exp (inner ℝ t x) + Real.exp (-inner ℝ t x))) μ :=
    ((h t).1.add hnegint).const_mul _
  have hpoint (x : E) : |inner ℝ t x| ^ n ≤
      (n : ℝ) ^ n * (Real.exp (inner ℝ t x) + Real.exp (-inner ℝ t x)) := by
    apply (pow_abs_le_natPow_mul_max_exp (inner ℝ t x) n).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact max_le (le_add_of_nonneg_right (Real.exp_pos _).le)
      (le_add_of_nonneg_left (Real.exp_pos _).le)
  have hnegbound : (∫ x : E, Real.exp (-inner ℝ t x) ∂μ) ≤
      Real.exp (K * ‖t‖ ^ 2 / 2) := by
    simpa using (h (-t)).2
  refine ⟨hi, ?_⟩
  calc
    (∫ x : E, |inner ℝ t x| ^ n ∂μ) ≤
        ∫ x : E, (n : ℝ) ^ n *
          (Real.exp (inner ℝ t x) + Real.exp (-inner ℝ t x)) ∂μ :=
      integral_mono hi hmajor hpoint
    _ = (n : ℝ) ^ n *
        ((∫ x : E, Real.exp (inner ℝ t x) ∂μ) +
          ∫ x : E, Real.exp (-inner ℝ t x) ∂μ) := by
      rw [integral_const_mul, integral_add (h t).1 hnegint]
    _ ≤ (n : ℝ) ^ n *
        (Real.exp (K * ‖t‖ ^ 2 / 2) + Real.exp (K * ‖t‖ ^ 2 / 2)) := by
      apply mul_le_mul_of_nonneg_left (add_le_add (h t).2 hnegbound) (by positivity)
    _ = 2 * (n : ℝ) ^ n * Real.exp (K * ‖t‖ ^ 2 / 2) := by ring

/-- Explicit third directional moment, with coefficient `54 = 2*3^3`. -/
theorem integrable_abs_inner_cubed_and_integral_le
    {μ : Measure E} [IsProbabilityMeasure μ] {K : ℝ} (hK : 0 ≤ K)
    (h : HasSubgaussianMGF μ K) (t : E) :
    Integrable (fun x : E ↦ |inner ℝ t x| ^ 3) μ ∧
      (∫ x : E, |inner ℝ t x| ^ 3 ∂μ) ≤
        54 * Real.exp (K * ‖t‖ ^ 2 / 2) := by
  convert integrable_abs_inner_pow_and_integral_le hK h t 3 using 1 <;> norm_num

/-- The explicit directional bound is uniform throughout the OU evolution:
`K ≥ 1` lets every output use the original constant. -/
theorem integrable_abs_inner_pow_ouLaw_and_integral_le
    {μ : Measure E} [IsProbabilityMeasure μ] {K z : ℝ} (hK : 1 ≤ K)
    (h : HasSubgaussianMGF μ K) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (t : E) (n : ℕ) :
    Integrable (fun x : E ↦ |inner ℝ t x| ^ n) (ouLaw μ z) ∧
      (∫ x : E, |inner ℝ t x| ^ n ∂(ouLaw μ z)) ≤
        2 * (n : ℝ) ^ n * Real.exp (K * ‖t‖ ^ 2 / 2) := by
  letI : IsProbabilityMeasure (ouLaw μ z) := by
    unfold ouLaw
    infer_instance
  exact integrable_abs_inner_pow_and_integral_le (zero_le_one.trans hK)
    (hasSubgaussianMGF_ouLaw h hK hz0 hz1) t n

/-- Uniform third directional output moment, again with coefficient `54`. -/
theorem integrable_abs_inner_cubed_ouLaw_and_integral_le
    {μ : Measure E} [IsProbabilityMeasure μ] {K z : ℝ} (hK : 1 ≤ K)
    (h : HasSubgaussianMGF μ K) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (t : E) :
    Integrable (fun x : E ↦ |inner ℝ t x| ^ 3) (ouLaw μ z) ∧
      (∫ x : E, |inner ℝ t x| ^ 3 ∂(ouLaw μ z)) ≤
        54 * Real.exp (K * ‖t‖ ^ 2 / 2) := by
  letI : IsProbabilityMeasure (ouLaw μ z) := by
    unfold ouLaw
    infer_instance
  exact integrable_abs_inner_cubed_and_integral_le (zero_le_one.trans hK)
    (hasSubgaussianMGF_ouLaw h hK hz0 hz1) t

end
end GaussianZ.OUModel

#print axioms GaussianZ.OUModel.pow_abs_le_natPow_mul_max_exp
#print axioms GaussianZ.OUModel.integrable_abs_inner_pow_and_integral_le
#print axioms GaussianZ.OUModel.integrable_abs_inner_cubed_and_integral_le
#print axioms GaussianZ.OUModel.integrable_abs_inner_pow_ouLaw_and_integral_le
#print axioms GaussianZ.OUModel.integrable_abs_inner_cubed_ouLaw_and_integral_le
