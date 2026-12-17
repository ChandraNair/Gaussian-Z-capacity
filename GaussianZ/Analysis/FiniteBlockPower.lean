import GaussianZ.Analysis.Contact

/-!
# Finite-block total and average power

`total μ X` is the actual Bochner integral `∫ ‖X‖² ∂μ`, not a scalar power
parameter.  Costa's rescaling is proved at that level.  Average per-letter
power is total power divided by the blocklength; equivalences with a total
budget require positive blocklength.  The zero-length and zero-dimensional
cases are checked separately.
-/

namespace GaussianZ.BlockPower

noncomputable section

open MeasureTheory
open scoped BigOperators

/-- Expected total squared norm of a block. -/
def total {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (μ : Measure Ω) (X : Ω → E) : ℝ :=
  ∫ ω, ‖X ω‖ ^ 2 ∂μ

/-- Expected per-letter power.  At `n = 0` this is Lean's division-by-zero
convention, not a meaningful power constraint. -/
def average {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (n : ℕ) (μ : Measure Ω) (X : Ω → E) : ℝ :=
  total μ X / (n : ℝ)

theorem total_nonneg {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (μ : Measure Ω) (X : Ω → E) : 0 ≤ total μ X :=
  integral_nonneg (fun _ ↦ sq_nonneg _)

/-- Pointwise squared-norm scaling in the form used by `X₂' = X₂/a`. -/
theorem norm_inv_smul_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (x : E) : ‖a⁻¹ • x‖ ^ 2 = (a ^ 2)⁻¹ * ‖x‖ ^ 2 := by
  simp [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow]

/-- Exact transformation of total block power under Costa rescaling. -/
theorem total_inv_smul {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (X : Ω → E) (a : ℝ) :
    total μ (fun ω ↦ a⁻¹ • X ω) =
      Contact.normalizedPower a (total μ X) := by
  simp_rw [total, norm_inv_smul_sq]
  rw [integral_const_mul]
  unfold Contact.normalizedPower
  ring

/-- Rescaling preserves finite second moment. -/
theorem integrable_norm_sq_inv_smul {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (X : Ω → E) (a : ℝ)
    (hX : Integrable (fun ω ↦ ‖X ω‖ ^ 2) μ) :
    Integrable (fun ω ↦ ‖a⁻¹ • X ω‖ ^ 2) μ := by
  simp_rw [norm_inv_smul_sq]
  exact hX.const_mul _

/-- Exact transformation of average power, valid also at `n = 0` as an
algebraic statement about the stated division convention. -/
theorem average_inv_smul {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (μ : Measure Ω) (X : Ω → E) (a : ℝ) :
    average n μ (fun ω ↦ a⁻¹ • X ω) =
      Contact.normalizedPower a (average n μ X) := by
  unfold average
  rw [total_inv_smul]
  unfold Contact.normalizedPower
  ring

/-- An original average-power budget gives the normalized equivalent-channel
budget.  No fiberwise power constraint is inferred. -/
theorem average_inv_smul_le {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (μ : Measure Ω) (X : Ω → E) (a P₂ : ℝ)
    (hpower : average n μ X ≤ P₂) :
    average n μ (fun ω ↦ a⁻¹ • X ω) ≤ Contact.normalizedPower a P₂ := by
  rw [average_inv_smul]
  unfold Contact.normalizedPower
  exact div_le_div_of_nonneg_right hpower (sq_nonneg a)

/-- At positive blocklength, per-letter and total average-power budgets are
exactly equivalent. -/
theorem average_le_iff_total_le {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {n : ℕ} (hn : 0 < n)
    (μ : Measure Ω) (X : Ω → E) (P : ℝ) :
    average n μ X ≤ P ↔ total μ X ≤ (n : ℝ) * P := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  unfold average
  rw [div_le_iff₀ hnR]
  constructor <;> intro h
  · nlinarith
  · nlinarith

/-- Reverse formulation of the same budget equivalence. -/
theorem total_le_iff_average_le {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {n : ℕ} (hn : 0 < n)
    (μ : Measure Ω) (X : Ω → E) (P : ℝ) :
    total μ X ≤ (n : ℝ) * P ↔ average n μ X ≤ P :=
  (average_le_iff_total_le hn μ X P).symm

/-- Total power is the integral of the coordinate squares for a real
Euclidean block, with no product-law or coordinate-independence hypothesis. -/
theorem total_euclidean {Ω n : Type*} [MeasurableSpace Ω] [Fintype n]
    (μ : Measure Ω) (X : Ω → EuclideanSpace ℝ n) :
    total μ X = ∫ ω, ∑ i, (X ω i) ^ 2 ∂μ := by
  simp_rw [total, EuclideanSpace.real_norm_sq_eq]

/-- A zero-dimensional block has zero total power for every measure and every
measurable-space structure on the sample space. -/
theorem total_euclidean_empty {Ω n : Type*} [MeasurableSpace Ω]
    [Fintype n] [IsEmpty n] (μ : Measure Ω) (X : Ω → EuclideanSpace ℝ n) :
    total μ X = 0 := by
  rw [total_euclidean]
  simp

/-- In particular the `Fin 0` block has genuinely zero total power. -/
theorem total_fin_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin 0)) :
    total μ X = 0 :=
  total_euclidean_empty μ X

/-- A one-coordinate Euclidean block reduces to the integral of its scalar
square, without any Gaussian or independence assumption. -/
theorem total_fin_one {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin 1)) :
    total μ X = ∫ ω, (X ω 0) ^ 2 ∂μ := by
  rw [total_euclidean]
  simp

/-- The algebraic average at blocklength zero is always zero, even though the
corresponding total power need not be zero. -/
theorem average_zero {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (μ : Measure Ω) (X : Ω → E) : average 0 μ X = 0 := by
  simp [average]

/-- Edge-case guard: `average 0 = 0` cannot be used to infer zero total
power.  This concrete Dirac example has total power `1`. -/
theorem average_zero_not_total_zero :
    average 0 (Measure.dirac ()) (fun _ : Unit ↦ (1 : ℝ)) = 0 ∧
      total (Measure.dirac ()) (fun _ : Unit ↦ (1 : ℝ)) = 1 := by
  constructor
  · exact average_zero _ _
  · simp [total]

/-- The zero input has zero total power independently of the sample measure. -/
theorem total_zero_input {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (μ : Measure Ω) : total μ (fun _ : Ω ↦ (0 : E)) = 0 := by
  simp [total]

#print axioms GaussianZ.BlockPower.norm_inv_smul_sq
#print axioms GaussianZ.BlockPower.total_le_iff_average_le
#print axioms GaussianZ.BlockPower.total_fin_zero
#print axioms GaussianZ.BlockPower.average_zero
#print axioms GaussianZ.BlockPower.total_zero_input
#print axioms GaussianZ.BlockPower.total_nonneg
#print axioms GaussianZ.BlockPower.total_inv_smul
#print axioms GaussianZ.BlockPower.integrable_norm_sq_inv_smul
#print axioms GaussianZ.BlockPower.average_inv_smul
#print axioms GaussianZ.BlockPower.average_inv_smul_le
#print axioms GaussianZ.BlockPower.average_le_iff_total_le
#print axioms GaussianZ.BlockPower.total_euclidean
#print axioms GaussianZ.BlockPower.total_euclidean_empty
#print axioms GaussianZ.BlockPower.total_fin_one
#print axioms GaussianZ.BlockPower.average_zero_not_total_zero

end
end GaussianZ.BlockPower
