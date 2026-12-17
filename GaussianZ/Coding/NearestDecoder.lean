import GaussianZ.Coding.GaussianPacking

/-!
# An explicit measurable nearest-codeword decoder

The decoder minimizes `(distance, message index)` in lexicographic order.
Thus ties are resolved by the message index, without invoking a choice function
whose measurability would be unclear.
-/

namespace GaussianZ.PositiveRateBase

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal InnerProductSpace

/-- Score used for deterministic nearest-neighbour decoding. -/
def decoderScore {M : ℕ} {E : Type*} [NormedAddCommGroup E]
    (c : Fin M → E) (y : E) (w : Fin M) : ℝ ×ₗ Fin M :=
  toLex (‖y - c w‖, w)

/-- The lexicographically least score in the finite codebook. -/
noncomputable def nearestScore {M : ℕ} [NeZero M]
    {E : Type*} [NormedAddCommGroup E] (c : Fin M → E) (y : E) : ℝ ×ₗ Fin M :=
  (Finset.univ.image (decoderScore c y)).min'
    (Finset.univ_nonempty.image _)

lemma exists_eq_nearestScore {M : ℕ} [NeZero M]
    {E : Type*} [NormedAddCommGroup E] (c : Fin M → E) (y : E) :
    ∃ w, nearestScore c y = decoderScore c y w := by
  have h := Finset.min'_mem (Finset.univ.image (decoderScore c y))
    (Finset.univ_nonempty.image _)
  rw [Finset.mem_image] at h
  obtain ⟨w, _, hw⟩ := h
  exact ⟨w, hw.symm⟩

/-- Explicit nearest-codeword decoder; ties go to the least message index. -/
noncomputable def nearestDecoder {M : ℕ} [NeZero M]
    {E : Type*} [NormedAddCommGroup E] (c : Fin M → E) (y : E) : Fin M :=
  (ofLex (nearestScore c y)).2

lemma nearestScore_le {M : ℕ} [NeZero M]
    {E : Type*} [NormedAddCommGroup E] (c : Fin M → E) (y : E) (w : Fin M) :
    nearestScore c y ≤ decoderScore c y w := by
  exact Finset.min'_le _ _ (Finset.mem_image.2 ⟨w, Finset.mem_univ w, rfl⟩)

lemma nearestScore_eq_score_decoder {M : ℕ} [NeZero M]
    {E : Type*} [NormedAddCommGroup E] (c : Fin M → E) (y : E) :
    nearestScore c y = decoderScore c y (nearestDecoder c y) := by
  obtain ⟨w, hw⟩ := exists_eq_nearestScore c y
  change nearestScore c y = decoderScore c y (ofLex (nearestScore c y)).2
  rw [hw]
  rfl

/-- The decoder output has a completely elementary comparison
characterization, also used to prove its measurability. -/
lemma nearestDecoder_eq_iff {M : ℕ} [NeZero M]
    {E : Type*} [NormedAddCommGroup E] (c : Fin M → E) (y : E) (w : Fin M) :
    nearestDecoder c y = w ↔ ∀ j, decoderScore c y w ≤ decoderScore c y j := by
  constructor
  · intro h j
    have hle := nearestScore_le c y j
    rw [nearestScore_eq_score_decoder, h] at hle
    exact hle
  · intro h
    have hback : decoderScore c y w ≤ nearestScore c y := by
      rw [nearestScore_eq_score_decoder]
      exact h (nearestDecoder c y)
    have heq : nearestScore c y = decoderScore c y w :=
      le_antisymm (nearestScore_le c y w) hback
    change (ofLex (nearestScore c y)).2 = w
    rw [heq]
    rfl

lemma nearestDecoder_isNearestDecoder {M : ℕ} [NeZero M]
    {E : Type*} [NormedAddCommGroup E] (c : Fin M → E) :
    IsNearestDecoder c (nearestDecoder c) := by
  intro y w hstrict
  apply (nearestDecoder_eq_iff c y w).2
  intro j
  rw [decoderScore, decoderScore, Prod.Lex.toLex_le_toLex]
  by_cases hj : j = w
  · subst j
    exact Or.inr ⟨rfl, le_rfl⟩
  · exact Or.inl (hstrict j hj)

lemma measurableSet_decoderScore_le {M : ℕ} [NeZero M]
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (c : Fin M → E) (w j : Fin M) :
    MeasurableSet {y | decoderScore c y w ≤ decoderScore c y j} := by
  have hw : Measurable (fun y : E ↦ ‖y - c w‖) := by fun_prop
  have hj : Measurable (fun y : E ↦ ‖y - c j‖) := by fun_prop
  have hconst : MeasurableSet {y : E | w ≤ j} := by
    by_cases h : w ≤ j <;> simp [h]
  have hset : {y | decoderScore c y w ≤ decoderScore c y j} =
      {y | ‖y - c w‖ < ‖y - c j‖} ∪
        ({y | ‖y - c w‖ = ‖y - c j‖} ∩ {y | w ≤ j}) := by
    ext y
    simp only [decoderScore, Prod.Lex.toLex_le_toLex, mem_setOf_eq, mem_union,
      mem_inter_iff]
  rw [hset]
  exact (measurableSet_lt hw hj).union ((measurableSet_eq_fun hw hj).inter hconst)

/-- The explicit own-output decoder is measurable, including all tie regions. -/
lemma measurable_nearestDecoder {M : ℕ} [NeZero M]
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (c : Fin M → E) : Measurable (nearestDecoder c) := by
  apply measurable_to_countable'
  intro w
  have hset : nearestDecoder c ⁻¹' {w} =
      ⋂ j, {y | decoderScore c y w ≤ decoderScore c y j} := by
    ext y
    simp only [mem_preimage, mem_singleton_iff, mem_iInter, mem_ofPred_eq,
      nearestDecoder_eq_iff]
  rw [hset]
  exact MeasurableSet.iInter fun j ↦ measurableSet_decoderScore_le c w j

/-- The explicit decoder realizes the averaged Gaussian packing bound with no
`IsNearestDecoder` or measurability hypothesis left over. -/
lemma averageError_nearestDecoder_le {M : ℕ} [NeZero M]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (c : Fin M → E) :
    averageError c (nearestDecoder c) ≤ (M : ℝ)⁻¹ * ∑ w : Fin M,
      ∑ j ∈ Finset.univ.erase w, Real.exp (-‖c j - c w‖ ^ 2 / 8) :=
  averageError_le c (nearestDecoder c) (nearestDecoder_isNearestDecoder c)
    (measurable_nearestDecoder c)

end
end GaussianZ.PositiveRateBase
