import GaussianZ.Coding.OperationalPacking

/-!
# Operational error probabilities for the constructed finite code

The receiver-1 error is identified exactly with the finite-codebook average
error.  Receiver 2's own-message error is bounded by its full joint-decoding
error, and hence by the explicit Gaussian pairwise sum.
-/

namespace GaussianZ.PositiveRateBase

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal InnerProductSpace
open GaussianZ.FiniteCode
open GaussianZ.FiniteCode.FiniteTwoUserBlockCode

lemma map_messageNoise₁ (M₁ M₂ n : ℕ) [NeZero M₁] [NeZero M₂] :
    (codingLaw M₁ M₂ n).map (fun ω : CodingExperiment M₁ M₂ n ↦
      (message₁ ω, noise₁ ω)) =
      (uniformMessageLaw M₁).prod (stdGaussian (GaussianZ.FiniteCode.Block n)) := by
  unfold message₁ noise₁ codingLaw
  change Measure.map (Prod.map (fun u : Fin M₁ × Fin M₂ ↦ u.1)
    (fun z : GaussianZ.FiniteCode.Block n × GaussianZ.FiniteCode.Block n ↦ z.1))
    (((uniformMessageLaw M₁).prod (uniformMessageLaw M₂)).prod
      ((stdGaussian (GaussianZ.FiniteCode.Block n)).prod
        (stdGaussian (GaussianZ.FiniteCode.Block n)))) = _
  rw [← Measure.map_prod_map _ _ measurable_fst measurable_fst]
  simp

lemma map_encodedMessageNoise₂ (M₁ M₂ n : ℕ) [NeZero M₁] [NeZero M₂] :
    (codingLaw M₁ M₂ n).map (fun ω : CodingExperiment M₁ M₂ n ↦
      (finProdFinEquiv (message₁ ω, message₂ ω), noise₂ ω)) =
      (uniformMessageLaw (M₁ * M₂)).prod
        (stdGaussian (GaussianZ.FiniteCode.Block n)) := by
  unfold message₁ message₂ noise₂ codingLaw
  change Measure.map (Prod.map
    (fun u : Fin M₁ × Fin M₂ ↦ finProdFinEquiv (u.1, u.2))
    (fun z : GaussianZ.FiniteCode.Block n × GaussianZ.FiniteCode.Block n ↦ z.2))
    (((uniformMessageLaw M₁).prod (uniformMessageLaw M₂)).prod
      ((stdGaussian (GaussianZ.FiniteCode.Block n)).prod
        (stdGaussian (GaussianZ.FiniteCode.Block n)))) = _
  rw [← Measure.map_prod_map _ _ (measurable_of_finite _) measurable_snd]
  rw [GaussianZ.FiniteCode.TimeSharing.map_finProdFinEquiv_uniformMessageLaw]
  simp

/-- Receiver 1's operational error is exactly the average finite-codebook
error under the uniform message and Gaussian noise experiment. -/
lemma superpositionCode_error₁ {M₁ M₂ n : ℕ} [NeZero M₁] [NeZero M₂]
    (a : ℝ) (c₁ : Fin M₁ → GaussianZ.FiniteCode.Block n)
    (c₂ : Fin M₂ → GaussianZ.FiniteCode.Block n) :
    (superpositionCode a c₁ c₂).error₁ = averageError c₁ (nearestDecoder c₁) := by
  let Q : CodingExperiment M₁ M₂ n → Fin M₁ × GaussianZ.FiniteCode.Block n :=
    fun ω ↦ (message₁ ω, noise₁ ω)
  let S : Set (Fin M₁ × GaussianZ.FiniteCode.Block n) :=
    {p | nearestDecoder c₁ (c₁ p.1 + p.2) ≠ p.1}
  have hQ : Measurable Q :=
    (measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)
  have hS : MeasurableSet S := measurableSet_averageError c₁ (nearestDecoder c₁)
    (measurable_nearestDecoder c₁)
  have hset : {ω : CodingExperiment M₁ M₂ n |
      nearestDecoder c₁ (receiverOutput₁ c₁ ω) ≠ message₁ ω} = Q ⁻¹' S := rfl
  change (codingLaw M₁ M₂ n).real {ω |
    nearestDecoder c₁ (receiverOutput₁ c₁ ω) ≠ message₁ ω} =
      ((uniformMessageLaw M₁).prod (stdGaussian (GaussianZ.FiniteCode.Block n))).real S
  rw [hset, measureReal_def, measureReal_def, ← Measure.map_apply hQ hS,
    map_messageNoise₁]

/-- Receiver 2's own-message operational error has the explicit joint-cloud
pairwise bound.  No stronger within-sender source independence is used. -/
lemma superpositionCode_error₂_le {M₁ M₂ n : ℕ} [NeZero M₁] [NeZero M₂]
    (a : ℝ) (c₁ : Fin M₁ → GaussianZ.FiniteCode.Block n)
    (c₂ : Fin M₂ → GaussianZ.FiniteCode.Block n) :
    (superpositionCode a c₁ c₂).error₂ ≤ (M₁ * M₂ : ℝ)⁻¹ * ∑ w : Fin (M₁ * M₂),
      ∑ j ∈ Finset.univ.erase w,
        Real.exp (-‖superposedCodeword a c₁ c₂ j - superposedCodeword a c₁ c₂ w‖ ^ 2 / 8) := by
  let c := superposedCodeword a c₁ c₂
  let Q : CodingExperiment M₁ M₂ n → Fin (M₁ * M₂) × GaussianZ.FiniteCode.Block n :=
    fun ω ↦ (finProdFinEquiv (message₁ ω, message₂ ω), noise₂ ω)
  let S : Set (Fin (M₁ * M₂) × GaussianZ.FiniteCode.Block n) :=
    {p | nearestDecoder c (c p.1 + p.2) ≠ p.1}
  have hQ : Measurable Q :=
    ((measurable_of_finite _).comp
      ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_fst))).prodMk
      (measurable_snd.comp measurable_snd)
  have hS : MeasurableSet S := measurableSet_averageError c (nearestDecoder c)
    (measurable_nearestDecoder c)
  have hsub : {ω : CodingExperiment M₁ M₂ n |
      jointSecondDecoder a c₁ c₂ (receiverOutput₂ a c₁ c₂ ω) ≠ message₂ ω} ⊆ Q ⁻¹' S := by
    intro ω hω
    have hOut : c (finProdFinEquiv (message₁ ω, message₂ ω)) + noise₂ ω =
        receiverOutput₂ a c₁ c₂ ω := by
      simp [c, superposedCodeword, receiverOutput₂]
    change nearestDecoder c (c (finProdFinEquiv (message₁ ω, message₂ ω)) + noise₂ ω) ≠
      finProdFinEquiv (message₁ ω, message₂ ω)
    intro heq
    apply hω
    change (finProdFinEquiv.symm
      (nearestDecoder c (receiverOutput₂ a c₁ c₂ ω))).2 = message₂ ω
    rw [← hOut, heq]
    simp
  calc
    (superpositionCode a c₁ c₂).error₂ =
        (codingLaw M₁ M₂ n).real {ω |
          jointSecondDecoder a c₁ c₂ (receiverOutput₂ a c₁ c₂ ω) ≠ message₂ ω} := rfl
    _ ≤ (codingLaw M₁ M₂ n).real (Q ⁻¹' S) :=
      measureReal_mono hsub (measure_ne_top _ _)
    _ = averageError c (nearestDecoder c) := by
      change (codingLaw M₁ M₂ n).real (Q ⁻¹' S) =
        ((uniformMessageLaw (M₁ * M₂)).prod
          (stdGaussian (GaussianZ.FiniteCode.Block n))).real S
      rw [measureReal_def, measureReal_def, ← Measure.map_apply hQ hS,
        map_encodedMessageNoise₂]
    _ ≤ (M₁ * M₂ : ℝ)⁻¹ * ∑ w : Fin (M₁ * M₂),
      ∑ j ∈ Finset.univ.erase w, Real.exp (-‖c j - c w‖ ^ 2 / 8) :=
      by simpa only [Nat.cast_mul] using averageError_nearestDecoder_le c

/-- Receiver 1's operational pairwise error bound. -/
lemma superpositionCode_error₁_le {M₁ M₂ n : ℕ} [NeZero M₁] [NeZero M₂]
    (a : ℝ) (c₁ : Fin M₁ → GaussianZ.FiniteCode.Block n)
    (c₂ : Fin M₂ → GaussianZ.FiniteCode.Block n) :
    (superpositionCode a c₁ c₂).error₁ ≤ (M₁ : ℝ)⁻¹ * ∑ w : Fin M₁,
      ∑ j ∈ Finset.univ.erase w, Real.exp (-‖c₁ j - c₁ w‖ ^ 2 / 8) := by
  rw [superpositionCode_error₁ a c₁ c₂]
  exact averageError_nearestDecoder_le c₁

/-- A zero-dimensional block exposes the conservative tie convention: all
codewords coincide, so every competing pair is a pair-failure event. -/
lemma pairFailure_zero_block {M : ℕ} (c : Fin M → GaussianZ.FiniteCode.Block 0)
    (w j : Fin M) : pairFailure c w j = Set.univ := by
  ext z
  simp only [pairFailure, Set.mem_univ, iff_true]
  have h : c w = c j := Subsingleton.elim _ _
  rw [h]
  simp

/-- The concrete two-user construction also has zero expected power at block
length zero, without needing a positive-power convention. -/
lemma superpositionCode_power₁_zero_block {M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂]
    (a : ℝ) (c₁ : Fin M₁ → GaussianZ.FiniteCode.Block 0)
    (c₂ : Fin M₂ → GaussianZ.FiniteCode.Block 0) :
    (superpositionCode a c₁ c₂).power₁ = 0 := by
  change (∫ ω : CodingExperiment M₁ M₂ 0, ‖input₁ c₁ ω‖ ^ 2 ∂codingLaw M₁ M₂ 0) = 0
  have hzero : (fun ω : CodingExperiment M₁ M₂ 0 ↦ ‖input₁ c₁ ω‖ ^ 2) = 0 := by
    funext ω
    have h : input₁ c₁ ω = 0 := Subsingleton.elim _ _
    simp [h]
  rw [hzero]
  exact integral_zero _ _

/-- Receiver 2 has zero expected power in the zero-dimensional block as well. -/
lemma superpositionCode_power₂_zero_block {M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂]
    (a : ℝ) (c₁ : Fin M₁ → GaussianZ.FiniteCode.Block 0)
    (c₂ : Fin M₂ → GaussianZ.FiniteCode.Block 0) :
    (superpositionCode a c₁ c₂).power₂ = 0 := by
  change (∫ ω : CodingExperiment M₁ M₂ 0, ‖input₂ c₂ ω‖ ^ 2 ∂codingLaw M₁ M₂ 0) = 0
  have hzero : (fun ω : CodingExperiment M₁ M₂ 0 ↦ ‖input₂ c₂ ω‖ ^ 2) = 0 := by
    funext ω
    have h : input₂ c₂ ω = 0 := Subsingleton.elim _ _
    simp [h]
  rw [hzero]
  exact integral_zero _ _

/-- At zero blocklength each actual finite-block rate is zero, including for
nontrivial finite message alphabets. -/
lemma superpositionCode_rate₁_zero_block {M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂]
    (a : ℝ) (c₁ : Fin M₁ → GaussianZ.FiniteCode.Block 0)
    (c₂ : Fin M₂ → GaussianZ.FiniteCode.Block 0) :
    (superpositionCode a c₁ c₂).rate₁ = 0 := by
  simp [FiniteTwoUserBlockCode.rate₁, superpositionCode]

/-- The second zero-block rate is likewise zero. -/
lemma superpositionCode_rate₂_zero_block {M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂]
    (a : ℝ) (c₁ : Fin M₁ → GaussianZ.FiniteCode.Block 0)
    (c₂ : Fin M₂ → GaussianZ.FiniteCode.Block 0) :
    (superpositionCode a c₁ c₂).rate₂ = 0 := by
  simp [FiniteTwoUserBlockCode.rate₂, superpositionCode]

end
end GaussianZ.PositiveRateBase
