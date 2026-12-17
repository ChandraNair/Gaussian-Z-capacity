import GaussianZ.FiniteCodeFano

/-!
# Explicit Gaussian nearest-codeword estimates

This file proves the finite-codebook geometric and Gaussian-tail part of an
AWGN random-coding analysis.  It does not assert that a positive-rate sequence
of codebooks exists.  The ensemble/concentration step needed to choose such a
sequence is deliberately left as a separate mathematical obligation.
-/

namespace GaussianZ.PositiveRateBase

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal InnerProductSpace

/-- A centred real Gaussian, including its degenerate zero-variance case, has
subgaussian parameter equal to its variance. -/
lemma hasSubgaussianMGF_id_gaussianReal_zero (v : ℝ≥0) :
    HasSubgaussianMGF id v (gaussianReal 0 v) where
  integrable_exp_mul t := by
    simpa using (integrable_exp_mul_gaussianReal (μ := 0) (v := v) t)
  mgf_le t := by
    rw [mgf_id_gaussianReal]
    simp

/-- One-sided Chernoff bound for a centred real Gaussian. -/
lemma gaussianReal_zero_tail_le (v : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    (gaussianReal 0 v).real {x | t ≤ x} ≤ Real.exp (-t ^ 2 / (2 * v)) :=
  (hasSubgaussianMGF_id_gaussianReal_zero v).measure_ge_le ht

/-- A fixed inner product with a finite-dimensional standard Gaussian has the
same one-sided tail bound.  No nonzero-vector hypothesis is needed: at `v = 0`
the bound is the trivial upper bound one. -/
lemma stdGaussian_inner_tail_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (v : E) {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussian E).real {z | t ≤ ⟪v, z⟫_ℝ} ≤
      Real.exp (-t ^ 2 / (2 * ‖v‖ ^ 2)) := by
  let L : StrongDual ℝ E := innerSL ℝ v
  have hmap : (stdGaussian E).map L =
      gaussianReal 0 (‖v‖ ^ 2).toNNReal := by
    rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian]
    simp [L, innerSL_apply_norm]
  have hsub : HasSubgaussianMGF id (‖v‖ ^ 2).toNNReal
      ((stdGaussian E).map L) := by
    rw [hmap]
    exact hasSubgaussianMGF_id_gaussianReal_zero _
  have hcomp := hsub.of_map L.continuous.aemeasurable
  simpa [L, innerSL_apply_apply, Function.comp_def,
    Real.coe_toNNReal _ (sq_nonneg ‖v‖)] using hcomp.measure_ge_le ht

/-- The pairwise nearest-codeword failure event, with ties counted as failures. -/
def pairFailure {E : Type*} [NormedAddCommGroup E]
    (c : Fin M → E) (w j : Fin M) : Set E :=
  {z | ‖c w + z - c j‖ ≤ ‖c w + z - c w‖}

/-- If another codeword is no farther from the noisy output than the sent
codeword, its difference satisfies the explicit halfspace inequality. -/
lemma pairFailure_subset_halfspace
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : Fin M → E) (w j : Fin M) :
    pairFailure c w j ⊆ {z | ‖c j - c w‖ ^ 2 ≤ 2 * ⟪c j - c w, z⟫_ℝ} := by
  intro z hz
  change ‖c w + z - c j‖ ≤ ‖c w + z - c w‖ at hz
  change ‖c j - c w‖ ^ 2 ≤ 2 * ⟪c j - c w, z⟫_ℝ
  have hdist : ‖z - (c j - c w)‖ ≤ ‖z‖ := by
    convert hz using 1 <;> congr 1 <;> abel
  have hsq : ‖z - (c j - c w)‖ ^ 2 ≤ ‖z‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hdist
  rw [norm_sub_sq_real, real_inner_comm (c j - c w) z] at hsq
  linarith

/-- Exact Gaussian pairwise estimate for nearest-codeword decoding. -/
lemma pairFailure_measureReal_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (c : Fin M → E) (w j : Fin M) :
    (stdGaussian E).real (pairFailure c w j) ≤
      Real.exp (-‖c j - c w‖ ^ 2 / 8) := by
  let v := c j - c w
  have hsub : pairFailure c w j ⊆ {z | ‖v‖ ^ 2 / 2 ≤ ⟪v, z⟫_ℝ} := by
    intro z hz
    have h := pairFailure_subset_halfspace c w j hz
    change ‖c j - c w‖ ^ 2 ≤ 2 * ⟪c j - c w, z⟫_ℝ at h
    change ‖v‖ ^ 2 / 2 ≤ ⟪v, z⟫_ℝ
    dsimp only [v]
    linarith
  calc
    (stdGaussian E).real (pairFailure c w j)
        ≤ (stdGaussian E).real {z | ‖v‖ ^ 2 / 2 ≤ ⟪v, z⟫_ℝ} :=
      measureReal_mono hsub
    _ ≤ Real.exp (-(‖v‖ ^ 2 / 2) ^ 2 / (2 * ‖v‖ ^ 2)) :=
      stdGaussian_inner_tail_le v (by positivity)
    _ = Real.exp (-‖v‖ ^ 2 / 8) := by
      congr 1
      by_cases hv : ‖v‖ = 0
      · simp [hv]
      · have hv' : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 hv
        field_simp
        <;> ring

/-- A deterministic decoder which is correct whenever the transmitted
codeword is the unique strict nearest neighbour.  Ties are unconstrained, so
the error analysis conservatively assigns every tie to the error event. -/
def IsNearestDecoder {E : Type*} [NormedAddCommGroup E]
    (c : Fin M → E) (d : E → Fin M) : Prop :=
  ∀ y w, (∀ j, j ≠ w → ‖y - c w‖ < ‖y - c j‖) → d y = w

lemma fixedMessage_error_subset_union
    {E : Type*} [NormedAddCommGroup E]
    (c : Fin M → E) (d : E → Fin M) (hd : IsNearestDecoder c d) (w : Fin M) :
    {z | d (c w + z) ≠ w} ⊆ ⋃ j ∈ Finset.univ.erase w, pairFailure c w j := by
  classical
  intro z hz
  change d (c w + z) ≠ w at hz
  have hnot : ¬ ∀ j, j ≠ w → ‖c w + z - c w‖ < ‖c w + z - c j‖ := by
    intro h
    exact hz (hd (c w + z) w h)
  push_neg at hnot
  obtain ⟨j, hjw, hj⟩ := hnot
  apply Set.mem_iUnion.2
  refine ⟨j, Set.mem_iUnion.2 ⟨Finset.mem_erase.2 ⟨hjw, Finset.mem_univ j⟩, ?_⟩⟩
  exact hj

/-- Conditional on any fixed message, finite nearest-neighbour decoding has the
completely explicit AWGN union bound. -/
lemma fixedMessage_nearestDecoder_error_le
    {M : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (c : Fin M → E) (d : E → Fin M) (hd : IsNearestDecoder c d) (w : Fin M) :
    (stdGaussian E).real {z | d (c w + z) ≠ w} ≤
      ∑ j ∈ Finset.univ.erase w, Real.exp (-‖c j - c w‖ ^ 2 / 8) := by
  calc
    (stdGaussian E).real {z | d (c w + z) ≠ w}
        ≤ (stdGaussian E).real (⋃ j ∈ Finset.univ.erase w, pairFailure c w j) :=
      measureReal_mono (fixedMessage_error_subset_union c d hd w) (measure_ne_top _ _)
    _ ≤ ∑ j ∈ Finset.univ.erase w, (stdGaussian E).real (pairFailure c w j) :=
      measureReal_biUnion_finset_le _ _
    _ ≤ ∑ j ∈ Finset.univ.erase w, Real.exp (-‖c j - c w‖ ^ 2 / 8) := by
      exact Finset.sum_le_sum fun j _ ↦ pairFailure_measureReal_le c w j

/-- Average message/noise error of a finite codebook on the explicit product
experiment used by the operational model. -/
noncomputable def averageError {M : ℕ} [NeZero M]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (c : Fin M → E) (d : E → Fin M) : ℝ :=
  ((GaussianZ.FiniteCode.uniformMessageLaw M).prod (stdGaussian E)).real
    {p | d (c p.1 + p.2) ≠ p.1}

lemma measurableSet_averageError {M : ℕ} [NeZero M]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (c : Fin M → E) (d : E → Fin M) (hd : Measurable d) :
    MeasurableSet {p : Fin M × E | d (c p.1 + p.2) ≠ p.1} := by
  have hc : Measurable c := measurable_of_finite c
  have hxy : Measurable (fun p : Fin M × E ↦ c p.1 + p.2) :=
    (hc.comp measurable_fst).add measurable_snd
  have heq : MeasurableSet {p : Fin M × E | d (c p.1 + p.2) = p.1} :=
    measurableSet_eq_fun (hd.comp hxy) measurable_fst
  convert heq.compl using 1 <;> ext p <;> simp

lemma averageError_eq_sum {M : ℕ} [NeZero M]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (c : Fin M → E) (d : E → Fin M) (hd : Measurable d) :
    averageError c d = ∑ w : Fin M, (M : ℝ)⁻¹ *
      (stdGaussian E).real {z | d (c w + z) ≠ w} := by
  let S : Set (Fin M × E) := {p | d (c p.1 + p.2) ≠ p.1}
  have hS : MeasurableSet S := measurableSet_averageError c d hd
  have hsec (w : Fin M) : Prod.mk w ⁻¹' S = {z | d (c w + z) ≠ w} := rfl
  rw [averageError, measureReal_def, Measure.prod_apply hS]
  simp_rw [hsec]
  rw [lintegral_fintype]
  have hterm (w : Fin M) :
      (stdGaussian E) {z | d (c w + z) ≠ w} *
          GaussianZ.FiniteCode.uniformMessageLaw M {w} =
        (M : ℝ≥0∞)⁻¹ * (stdGaussian E) {z | d (c w + z) ≠ w} := by
    simp [GaussianZ.FiniteCode.uniformMessageLaw, mul_comm]
  simp_rw [hterm]
  rw [ENNReal.toReal_sum (fun a _ ↦
    ENNReal.mul_ne_top (by simp [NeZero.ne M]) (measure_ne_top _ _))]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    measureReal_def, ← Finset.mul_sum]

/-- Average-error form of the finite-codebook estimate, under the actual
uniform message and standard-Gaussian product measure. -/
lemma averageError_le {M : ℕ} [NeZero M]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (c : Fin M → E) (d : E → Fin M) (hd : IsNearestDecoder c d)
    (hdm : Measurable d) :
    averageError c d ≤ (M : ℝ)⁻¹ * ∑ w : Fin M,
      ∑ j ∈ Finset.univ.erase w, Real.exp (-‖c j - c w‖ ^ 2 / 8) := by
  rw [averageError_eq_sum c d hdm]
  calc
    (∑ w : Fin M, (M : ℝ)⁻¹ * (stdGaussian E).real {z | d (c w + z) ≠ w})
        ≤ ∑ w : Fin M, (M : ℝ)⁻¹ *
          ∑ j ∈ Finset.univ.erase w, Real.exp (-‖c j - c w‖ ^ 2 / 8) :=
      Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left
        (fixedMessage_nearestDecoder_error_le c d hd w)
        (inv_nonneg.2 (Nat.cast_nonneg M))
    _ = (M : ℝ)⁻¹ * ∑ w : Fin M,
          ∑ j ∈ Finset.univ.erase w, Real.exp (-‖c j - c w‖ ^ 2 / 8) := by
      rw [Finset.mul_sum]

end
end GaussianZ.PositiveRateBase
