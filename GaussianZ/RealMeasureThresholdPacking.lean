import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Average

/-!
# Finite likelihood-threshold coding on measurable alphabets

Finite deterministic codebooks are selected from product laws on arbitrary
measurable input/output alphabets.  The output channel is an actual Markov
kernel; no finiteness or discreteness of either alphabet is assumed.
-/

namespace GaussianZ.RealMeasureCoding

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory

universe u v

variable {A : Type u} {B : Type v} [MeasurableSpace A] [MeasurableSpace B]
variable {M : ℕ} [NeZero M]

/-- Whether codeword `m` clears the likelihood threshold at output `y`. -/
def High (ℓ : A × B → ℝ≥0∞) (r : ℝ≥0) (c : Fin M → A) (y : B) (m : Fin M) : Prop :=
  (r : ℝ≥0∞) ≤ ℓ (c m, y)

/-- Threshold propositions use ordinary classical decidability, also on a
continuous output alphabet. -/
noncomputable instance highDecidable (ℓ : A × B → ℝ≥0∞) (r : ℝ≥0)
    (c : Fin M → A) (y : B) (m : Fin M) : Decidable (High ℓ r c y m) :=
  Classical.propDecidable _

/-- Zero is preferred precisely for a high codeword; the message index breaks
any remaining tie. -/
noncomputable def thresholdScore (ℓ : A × B → ℝ≥0∞) (r : ℝ≥0) (c : Fin M → A) (y : B)
    (m : Fin M) : ℕ ×ₗ Fin M := by
  classical
  exact toLex (if High ℓ r c y m then 0 else 1, m)

noncomputable def nearestThresholdScore (ℓ : A × B → ℝ≥0∞) (r : ℝ≥0)
    (c : Fin M → A) (y : B) : ℕ ×ₗ Fin M :=
  (Finset.univ.image (thresholdScore ℓ r c y)).min'
    (Finset.univ_nonempty.image _)

lemma exists_eq_nearestThresholdScore (ℓ : A × B → ℝ≥0∞) (r : ℝ≥0)
    (c : Fin M → A) (y : B) :
    ∃ m, nearestThresholdScore ℓ r c y = thresholdScore ℓ r c y m := by
  have h := Finset.min'_mem (Finset.univ.image (thresholdScore ℓ r c y))
    (Finset.univ_nonempty.image _)
  rw [Finset.mem_image] at h
  obtain ⟨m, _, hm⟩ := h
  exact ⟨m, hm.symm⟩

/-- First high codeword in message order, or message zero if none is high. -/
noncomputable def thresholdDecoder (ℓ : A × B → ℝ≥0∞) (r : ℝ≥0)
    (c : Fin M → A) (y : B) : Fin M :=
  (ofLex (nearestThresholdScore ℓ r c y)).2

lemma nearestThresholdScore_le (ℓ : A × B → ℝ≥0∞) (r : ℝ≥0)
    (c : Fin M → A) (y : B) (m : Fin M) :
    nearestThresholdScore ℓ r c y ≤ thresholdScore ℓ r c y m := by
  exact Finset.min'_le _ _ (Finset.mem_image.2 ⟨m, Finset.mem_univ m, rfl⟩)

lemma nearestThresholdScore_eq_score_decoder (ℓ : A × B → ℝ≥0∞) (r : ℝ≥0)
    (c : Fin M → A) (y : B) :
    nearestThresholdScore ℓ r c y =
      thresholdScore ℓ r c y (thresholdDecoder ℓ r c y) := by
  obtain ⟨m, hm⟩ := exists_eq_nearestThresholdScore ℓ r c y
  change nearestThresholdScore ℓ r c y =
    thresholdScore ℓ r c y (ofLex (nearestThresholdScore ℓ r c y)).2
  rw [hm]
  rfl

lemma thresholdDecoder_eq_iff (ℓ : A × B → ℝ≥0∞) (r : ℝ≥0)
    (c : Fin M → A) (y : B) (m : Fin M) :
    thresholdDecoder ℓ r c y = m ↔
      ∀ j, thresholdScore ℓ r c y m ≤ thresholdScore ℓ r c y j := by
  constructor
  · intro h j
    have hle := nearestThresholdScore_le ℓ r c y j
    rw [nearestThresholdScore_eq_score_decoder, h] at hle
    exact hle
  · intro h
    have hback : thresholdScore ℓ r c y m ≤ nearestThresholdScore ℓ r c y := by
      rw [nearestThresholdScore_eq_score_decoder]
      exact h (thresholdDecoder ℓ r c y)
    have heq : nearestThresholdScore ℓ r c y = thresholdScore ℓ r c y m :=
      le_antisymm (nearestThresholdScore_le ℓ r c y m) hback
    change (ofLex (nearestThresholdScore ℓ r c y)).2 = m
    rw [heq]
    rfl

lemma high_thresholdDecoder_of_exists (ℓ : A × B → ℝ≥0∞) (r : ℝ≥0)
    (c : Fin M → A) (y : B) (h : ∃ m, High ℓ r c y m) :
    High ℓ r c y (thresholdDecoder ℓ r c y) := by
  obtain ⟨m, hm⟩ := h
  by_contra hd
  have hle := nearestThresholdScore_le ℓ r c y m
  rw [nearestThresholdScore_eq_score_decoder] at hle
  change toLex (if High ℓ r c y (thresholdDecoder ℓ r c y) then 0 else 1,
      thresholdDecoder ℓ r c y) ≤ toLex (if High ℓ r c y m then 0 else 1, m) at hle
  rw [if_neg hd, if_pos hm] at hle
  simp [Prod.Lex.toLex_le_toLex] at hle

lemma thresholdDecoder_eq_of_true_high_of_wrong_low (ℓ : A × B → ℝ≥0∞)
    (r : ℝ≥0) (c : Fin M → A) (y : B) (m : Fin M)
    (hm : High ℓ r c y m) (hwrong : ∀ j, j ≠ m → ¬ High ℓ r c y j) :
    thresholdDecoder ℓ r c y = m := by
  have hk := high_thresholdDecoder_of_exists ℓ r c y ⟨m, hm⟩
  by_contra hkm
  exact hwrong _ hkm hk

lemma thresholdDecoder_failure_decomposition (ℓ : A × B → ℝ≥0∞) (r : ℝ≥0)
    (c : Fin M → A) (y : B) (m : Fin M)
    (hfail : thresholdDecoder ℓ r c y ≠ m) :
    ¬ High ℓ r c y m ∨ ∃ j, j ≠ m ∧ High ℓ r c y j := by
  by_cases hm : High ℓ r c y m
  · right
    by_contra h
    push_neg at h
    exact hfail (thresholdDecoder_eq_of_true_high_of_wrong_low ℓ r c y m hm
      (fun j hj ↦ h j hj))
  · exact Or.inl hm

/-- Exhaustive deterministic error-indicator majorant at a fixed real output. -/
lemma threshold_failure_indicator_le (ℓ : A × B → ℝ≥0∞) (r : ℝ≥0)
    (c : Fin M → A) (y : B) (m : Fin M) :
    ((if thresholdDecoder ℓ r c y ≠ m then 1 else 0) : ℝ≥0∞) ≤
      (if ¬ High ℓ r c y m then 1 else 0) +
        ∑ j ∈ Finset.univ.erase m, if High ℓ r c y j then 1 else 0 := by
  classical
  by_cases hf : thresholdDecoder ℓ r c y ≠ m
  · rw [if_pos hf]
    rcases thresholdDecoder_failure_decomposition ℓ r c y m hf with ht | ⟨j, hjm, hj⟩
    · rw [if_pos ht]
      exact le_add_right le_rfl
    · apply le_add_left
      have hmem : j ∈ Finset.univ.erase m :=
        Finset.mem_erase.mpr ⟨hjm, Finset.mem_univ j⟩
      have hone : (if High ℓ r c y j then (1 : ℝ≥0∞) else 0) = 1 := if_pos hj
      exact hone.symm.trans_le (Finset.single_le_sum
        (f := fun k ↦ if High ℓ r c y k then (1 : ℝ≥0∞) else 0)
        (a := j) (s := Finset.univ.erase m) (fun _ _ ↦ bot_le) hmem)
  · rw [if_neg hf]
    exact bot_le

lemma measurableSet_high {ℓ : A × B → ℝ≥0∞} (hℓ : Measurable ℓ) (r : ℝ≥0)
    (c : Fin M → A) (m : Fin M) : MeasurableSet {y | High ℓ r c y m} := by
  exact measurableSet_le measurable_const
    (hℓ.comp (measurable_const.prodMk measurable_id))

lemma measurableSet_thresholdScore_le {ℓ : A × B → ℝ≥0∞} (hℓ : Measurable ℓ)
    (r : ℝ≥0) (c : Fin M → A) (m j : Fin M) :
    MeasurableSet {y | thresholdScore ℓ r c y m ≤ thresholdScore ℓ r c y j} := by
  let H : Fin M → Set B := fun k ↦ {y | High ℓ r c y k}
  have hH (k : Fin M) : MeasurableSet (H k) := measurableSet_high hℓ r c k
  by_cases hmj : m ≤ j
  · have heq : {y | thresholdScore ℓ r c y m ≤ thresholdScore ℓ r c y j} =
        H m ∪ ((H m)ᶜ ∩ (H j)ᶜ) := by
      ext y
      by_cases hm : High ℓ r c y m <;> by_cases hj : High ℓ r c y j <;>
        simp [H, hm, hj, thresholdScore, hmj, Prod.Lex.toLex_le_toLex] at *
    rw [heq]
    exact (hH m).union ((hH m).compl.inter (hH j).compl)
  · have heq : {y | thresholdScore ℓ r c y m ≤ thresholdScore ℓ r c y j} =
        H m ∩ (H j)ᶜ := by
      ext y
      by_cases hm : High ℓ r c y m <;> by_cases hj : High ℓ r c y j <;>
        simp [H, hm, hj, thresholdScore, hmj, Prod.Lex.toLex_le_toLex] at *
    rw [heq]
    exact (hH m).inter (hH j).compl

/-- The selected finite-book threshold decoder is measurable even though the
output alphabet is continuous. -/
lemma measurable_thresholdDecoder {ℓ : A × B → ℝ≥0∞} (hℓ : Measurable ℓ)
    (r : ℝ≥0) (c : Fin M → A) : Measurable (thresholdDecoder ℓ r c) := by
  apply measurable_to_countable'
  intro m
  have hset : thresholdDecoder ℓ r c ⁻¹' {m} =
      ⋂ j, {y | thresholdScore ℓ r c y m ≤ thresholdScore ℓ r c y j} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter,
      Set.mem_ofPred_eq, thresholdDecoder_eq_iff]
  rw [hset]
  exact MeasurableSet.iInter fun j ↦ measurableSet_thresholdScore_le hℓ r c m j



lemma measurableSet_high_joint {ℓ : A × B → ℝ≥0∞} (hℓ : Measurable ℓ)
    (r : ℝ≥0) (m : Fin M) :
    MeasurableSet {q : (Fin M → A) × B | High ℓ r q.1 q.2 m} := by
  exact measurableSet_le measurable_const (hℓ.comp
    (((measurable_pi_apply m).comp measurable_fst).prodMk measurable_snd))

lemma measurableSet_thresholdScore_le_joint {ℓ : A × B → ℝ≥0∞} (hℓ : Measurable ℓ)
    (r : ℝ≥0) (m j : Fin M) :
    MeasurableSet {q : (Fin M → A) × B |
      thresholdScore ℓ r q.1 q.2 m ≤ thresholdScore ℓ r q.1 q.2 j} := by
  let H : Fin M → Set ((Fin M → A) × B) := fun k ↦ {q | High ℓ r q.1 q.2 k}
  have hH (k : Fin M) : MeasurableSet (H k) := measurableSet_high_joint hℓ r k
  by_cases hmj : m ≤ j
  · have heq : {q : (Fin M → A) × B |
        thresholdScore ℓ r q.1 q.2 m ≤ thresholdScore ℓ r q.1 q.2 j} =
        H m ∪ ((H m)ᶜ ∩ (H j)ᶜ) := by
      ext q
      by_cases hm : High ℓ r q.1 q.2 m <;> by_cases hj : High ℓ r q.1 q.2 j <;>
        simp [H, hm, hj, thresholdScore, hmj, Prod.Lex.toLex_le_toLex] at *
    rw [heq]
    exact (hH m).union ((hH m).compl.inter (hH j).compl)
  · have heq : {q : (Fin M → A) × B |
        thresholdScore ℓ r q.1 q.2 m ≤ thresholdScore ℓ r q.1 q.2 j} =
        H m ∩ (H j)ᶜ := by
      ext q
      by_cases hm : High ℓ r q.1 q.2 m <;> by_cases hj : High ℓ r q.1 q.2 j <;>
        simp [H, hm, hj, thresholdScore, hmj, Prod.Lex.toLex_le_toLex] at *
    rw [heq]
    exact (hH m).inter (hH j).compl

lemma measurable_thresholdDecoder_joint {ℓ : A × B → ℝ≥0∞} (hℓ : Measurable ℓ)
    (r : ℝ≥0) : Measurable (fun q : (Fin M → A) × B ↦ thresholdDecoder ℓ r q.1 q.2) := by
  apply measurable_to_countable'
  intro m
  have hset : (fun q : (Fin M → A) × B ↦ thresholdDecoder ℓ r q.1 q.2) ⁻¹' {m} =
      ⋂ j, {q | thresholdScore ℓ r q.1 q.2 m ≤ thresholdScore ℓ r q.1 q.2 j} := by
    ext q
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter,
      Set.mem_ofPred_eq, thresholdDecoder_eq_iff]
  rw [hset]
  exact MeasurableSet.iInter fun j ↦ measurableSet_thresholdScore_le_joint hℓ r m j


/-- Independent input/output reference law for an actual channel kernel. -/
noncomputable def reference (P : Measure A) (K : Kernel A B) : Measure (A × B) :=
  P.prod (P ⊗ₘ K).snd

/-- Joint-to-independent channel likelihood density. -/
noncomputable def likelihood (P : Measure A) (K : Kernel A B) : A × B → ℝ≥0∞ :=
  (P ⊗ₘ K).rnDeriv (reference P K)

/-- The ensemble law of a wrong codeword independently paired with an output
having the true output marginal is exactly `reference P K`. -/
noncomputable def wrongThresholdMass (P : Measure A) (K : Kernel A B) (r : ℝ≥0) : ℝ≥0∞ :=
  reference P K {p | (r : ℝ≥0∞) ≤ likelihood P K p}

/-- True joint-channel probability that the sent likelihood is below threshold. -/
noncomputable def trueThresholdMass (P : Measure A) (K : Kernel A B) (r : ℝ≥0) : ℝ≥0∞ :=
  (P ⊗ₘ K) {p | likelihood P K p < (r : ℝ≥0∞)}

lemma wrongThresholdMass_le (P : Measure A) (K : Kernel A B)
    [IsProbabilityMeasure P] [IsMarkovKernel K]
    (hAC : (P ⊗ₘ K) ≪ reference P K) {r : ℝ≥0} (hr : 0 < r) :
    wrongThresholdMass P K r ≤ (r : ℝ≥0∞)⁻¹ := by
  let J : Measure (A × B) := P ⊗ₘ K
  let R : Measure (A × B) := reference P K
  let ℓ : A × B → ℝ≥0∞ := likelihood P K
  letI : IsProbabilityMeasure (reference P K) := by
    unfold reference
    infer_instance
  have hℓ : Measurable ℓ := Measure.measurable_rnDeriv _ _
  have hr0 : (r : ℝ≥0∞) ≠ 0 := by exact_mod_cast (ne_of_gt hr)
  have hrt : (r : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  have hset : MeasurableSet {p | (r : ℝ≥0∞) ≤ ℓ p} :=
    measurableSet_le measurable_const (Measure.measurable_rnDeriv _ _)
  have hpoint (p : A × B) :
      {p | (r : ℝ≥0∞) ≤ ℓ p}.indicator (fun _ ↦ (1 : ℝ≥0∞)) p ≤
        (r : ℝ≥0∞)⁻¹ * ℓ p := by
    by_cases hp : (r : ℝ≥0∞) ≤ ℓ p
    · rw [Set.indicator_apply, if_pos (show p ∈ {p | (r : ℝ≥0∞) ≤ ℓ p} from hp)]
      calc
        (1 : ℝ≥0∞) = (r : ℝ≥0∞)⁻¹ * (r : ℝ≥0∞) :=
          (ENNReal.inv_mul_cancel hr0 hrt).symm
        _ ≤ (r : ℝ≥0∞)⁻¹ * ℓ p := mul_le_mul_right hp _
    · rw [Set.indicator_apply, if_neg (show p ∉ {p | (r : ℝ≥0∞) ≤ ℓ p} from hp)]
      exact bot_le
  change R {p | (r : ℝ≥0∞) ≤ ℓ p} ≤ (r : ℝ≥0∞)⁻¹
  calc
    R {p | (r : ℝ≥0∞) ≤ ℓ p} =
        ∫⁻ p, {p | (r : ℝ≥0∞) ≤ ℓ p}.indicator (fun _ ↦ (1 : ℝ≥0∞)) p ∂R := by
      rw [lintegral_indicator hset]
      simp
    _ ≤ ∫⁻ p, (r : ℝ≥0∞)⁻¹ * ℓ p ∂R := lintegral_mono hpoint
    _ = (r : ℝ≥0∞)⁻¹ * ∫⁻ p, ℓ p ∂R := by rw [lintegral_const_mul _ hℓ]
    _ = (r : ℝ≥0∞)⁻¹ * J Set.univ := by
      have hRN : (∫⁻ p, ℓ p ∂R) = J Set.univ := by
        exact Measure.lintegral_rnDeriv hAC
      rw [hRN]
    _ = (r : ℝ≥0∞)⁻¹ := by simp [J]



/-- Independent finite codebook law. -/
noncomputable def codebookLaw (P : Measure A) (M : ℕ) : Measure (Fin M → A) :=
  Measure.pi (fun _ : Fin M ↦ P)

instance codebookLaw_isProbability (P : Measure A) (M : ℕ) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (codebookLaw P M) := by
  unfold codebookLaw
  infer_instance

/-- Select one codeword, then use the actual channel. -/
noncomputable def selectedKernel (K : Kernel A B) (m : Fin M) : Kernel (Fin M → A) B :=
  K.comap (fun c ↦ c m) (measurable_pi_apply m)

instance selectedKernel_isMarkov (K : Kernel A B) [IsMarkovKernel K] (m : Fin M) :
    IsMarkovKernel (selectedKernel K m) := by
  unfold selectedKernel
  infer_instance

instance selectedKernel_isFinite (K : Kernel A B) [IsMarkovKernel K] (m : Fin M) :
    IsFiniteKernel (selectedKernel K m) := by
  unfold selectedKernel
  infer_instance

/-- Message error event on the joint finite-codebook/channel experiment. -/
def messageErrorSet (P : Measure A) (K : Kernel A B) (r : ℝ≥0) (m : Fin M) :
    Set ((Fin M → A) × B) :=
  {q | thresholdDecoder (likelihood P K) r q.1 q.2 ≠ m}

lemma measurableSet_messageErrorSet (P : Measure A) (K : Kernel A B) (r : ℝ≥0)
    (m : Fin M) : MeasurableSet (messageErrorSet P K r m) := by
  exact (measurableSet_eq_fun (measurable_thresholdDecoder_joint
    (Measure.measurable_rnDeriv _ _) r) measurable_const).compl

/-- Conditional error probability for one message of one deterministic finite book. -/
noncomputable def messageThresholdError (P : Measure A) (K : Kernel A B) (r : ℝ≥0)
    (c : Fin M → A) (m : Fin M) : ℝ :=
  (K (c m)).real {y | thresholdDecoder (likelihood P K) r c y ≠ m}

/-- Its exact codebook-ensemble average. -/
noncomputable def ensembleMessageError (P : Measure A) (K : Kernel A B) (r : ℝ≥0)
    (m : Fin M) : ℝ :=
  (codebookLaw P M ⊗ₘ selectedKernel K m).real (messageErrorSet P K r m)

/-- Uniform-message real error of a deterministic finite book. -/
noncomputable def averageThresholdError (P : Measure A) (K : Kernel A B) (r : ℝ≥0)
    (c : Fin M → A) : ℝ :=
  (M : ℝ)⁻¹ * ∑ m, messageThresholdError P K r c m

lemma compProd_real_apply {Ω C : Type*} [MeasurableSpace Ω] [MeasurableSpace C]
    (μ : Measure Ω) [SFinite μ] (κ : Kernel Ω C) [IsFiniteKernel κ]
    (S : Set (Ω × C)) (hS : MeasurableSet S) :
    (μ ⊗ₘ κ).real S = ∫ a, (κ a).real (Prod.mk a ⁻¹' S) ∂μ := by
  rw [Measure.real, Measure.compProd_apply hS]
  symm
  exact integral_toReal (Kernel.measurable_kernel_prodMk_left hS).aemeasurable
    (Filter.Eventually.of_forall fun a ↦ measure_lt_top _ _)

lemma ensembleMessageError_eq_integral (P : Measure A) (K : Kernel A B)
    [IsProbabilityMeasure P] [IsMarkovKernel K] (r : ℝ≥0) (m : Fin M) :
    ensembleMessageError P K r m =
      ∫ c, messageThresholdError P K r c m ∂codebookLaw P M := by
  rw [ensembleMessageError, compProd_real_apply _ _ _ (measurableSet_messageErrorSet P K r m)]
  rfl

lemma measurable_messageThresholdError (P : Measure A) (K : Kernel A B)
    [IsMarkovKernel K] (r : ℝ≥0) (m : Fin M) : Measurable (fun c ↦ messageThresholdError P K r c m) := by
  have h := (Kernel.measurable_kernel_prodMk_left (κ := selectedKernel K m)
    (measurableSet_messageErrorSet P K r m)).ennreal_toReal
  change Measurable (fun c ↦ ((selectedKernel K m c)
    (Prod.mk c ⁻¹' messageErrorSet P K r m)).toReal)
  exact h

lemma integrable_messageThresholdError (P : Measure A) (K : Kernel A B)
    [IsProbabilityMeasure P] [IsMarkovKernel K] (r : ℝ≥0) (m : Fin M) :
    Integrable (fun c ↦ messageThresholdError P K r c m) (codebookLaw P M) := by
  apply Integrable.of_bound (measurable_messageThresholdError P K r m).aestronglyMeasurable 1
  filter_upwards with c
  rw [Real.norm_eq_abs]
  change |(K (c m)).real {y | thresholdDecoder (likelihood P K) r c y ≠ m}| ≤ 1
  rw [abs_of_nonneg measureReal_nonneg]
  exact measureReal_le_one



/-- Forgetting every unused codeword and retaining the selected input/output
pair gives exactly the true joint channel law. -/
lemma map_selected_experiment_eval (P : Measure A) (K : Kernel A B)
    [IsProbabilityMeasure P] [IsMarkovKernel K] (m : Fin M) :
    (codebookLaw P M ⊗ₘ selectedKernel K m).map (fun q ↦ (q.1 m, q.2)) = P ⊗ₘ K := by
  let T : (Fin M → A) × B → A × B := fun q ↦ (q.1 m, q.2)
  have hT : Measurable T :=
    ((measurable_pi_apply m).comp measurable_fst).prodMk measurable_snd
  ext S hS
  rw [Measure.map_apply hT hS, Measure.compProd_apply (hT hS),
    Measure.compProd_apply hS]
  simp only [selectedKernel, Kernel.comap_apply]
  exact (measurePreserving_eval (fun _ : Fin M ↦ P) m).lintegral_comp
    (Kernel.measurable_kernel_prodMk_left hS)

/-- The true/wrong codeword coordinates have the actual product law. -/
lemma measurePreserving_codebook_pair (P : Measure A) [IsProbabilityMeasure P]
    {m j : Fin M} (hmj : m ≠ j) :
    MeasurePreserving (fun c : Fin M → A ↦ (c m, c j)) (codebookLaw P M) (P.prod P) := by
  have hm : Measurable (fun c : Fin M → A ↦ (c m, c j)) :=
    (measurable_pi_apply m).prodMk (measurable_pi_apply j)
  refine ⟨hm, ?_⟩
  have hi : iIndepFun (fun k (c : Fin M → A) ↦ c k) (codebookLaw P M) := by
    unfold codebookLaw
    exact iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
  have hp := (hi.indepFun hmj).map_prod_eq_prod_map_map
    (measurable_pi_apply m).aemeasurable (measurable_pi_apply j).aemeasurable
  have hmp : (codebookLaw P M).map (fun c ↦ c m) = P := by
    exact (measurePreserving_eval (fun _ : Fin M ↦ P) m).map_eq
  have hjp : (codebookLaw P M).map (fun c ↦ c j) = P := by
    exact (measurePreserving_eval (fun _ : Fin M ↦ P) j).map_eq
  rw [hmp, hjp] at hp
  exact hp

/-- Joint law of the true/wrong inputs and an output generated from the true
input. -/
lemma map_selected_experiment_pair (P : Measure A) (K : Kernel A B)
    [IsProbabilityMeasure P] [IsMarkovKernel K] {m j : Fin M} (hmj : m ≠ j) :
    (codebookLaw P M ⊗ₘ selectedKernel K m).map
        (fun q ↦ ((q.1 m, q.1 j), q.2)) =
      (P.prod P) ⊗ₘ K.comap Prod.fst measurable_fst := by
  let T : (Fin M → A) × B → (A × A) × B := fun q ↦ ((q.1 m, q.1 j), q.2)
  have hT : Measurable T :=
    (((measurable_pi_apply m).prodMk (measurable_pi_apply j)).comp
      measurable_fst).prodMk measurable_snd
  ext S hS
  rw [Measure.map_apply hT hS, Measure.compProd_apply (hT hS),
    Measure.compProd_apply hS]
  simp only [selectedKernel, Kernel.comap_apply]
  exact (measurePreserving_codebook_pair P hmj).lintegral_comp
    (Kernel.measurable_kernel_prodMk_left (κ := K.comap Prod.fst measurable_fst) hS)



lemma snd_compProd_apply (P : Measure A) [SFinite P] (K : Kernel A B) [IsSFiniteKernel K]
    {U : Set B} (hU : MeasurableSet U) :
    (P ⊗ₘ K).snd U = ∫⁻ x, K x U ∂P := by
  rw [Measure.snd_compProd, Measure.bind_apply hU K.aemeasurable]

/-- Averaging out the true input turns a true/wrong/input-output experiment
into precisely the independent wrong-input/output reference law. -/
lemma map_pair_experiment_drop (P : Measure A) (K : Kernel A B)
    [IsProbabilityMeasure P] [IsMarkovKernel K] :
    (((P.prod P) ⊗ₘ K.comap Prod.fst measurable_fst).map
      (fun q ↦ (q.1.2, q.2))) = reference P K := by
  let T : (A × A) × B → A × B := fun q ↦ (q.1.2, q.2)
  have hT : Measurable T := (measurable_snd.comp measurable_fst).prodMk measurable_snd
  ext S hS
  rw [Measure.map_apply hT hS, Measure.compProd_apply (hT hS), reference,
    Measure.prod_apply hS]
  -- The displayed form is equivalent to Tonelli on the two independent inputs.
  change (∫⁻ q : A × A, K q.1 {y | (q.2, y) ∈ S} ∂(P.prod P)) = _
  have hm' : AEMeasurable (fun q : A × A ↦ K q.1 {y | (q.2, y) ∈ S}) (P.prod P) := by
    have hker := Kernel.measurable_kernel_prodMk_left
      (κ := K.comap Prod.fst measurable_fst) (hT hS)
    apply AEMeasurable.congr hker.aemeasurable
    filter_upwards with q
    congr 1
  rw [lintegral_prod _ hm', lintegral_lintegral_swap hm']
  apply lintegral_congr
  intro z
  rw [snd_compProd_apply P K (measurable_prodMk_left hS)]
  apply lintegral_congr
  intro x
  rfl


/-- True sent-codeword low-information event on the codebook experiment. -/
def trueLowSet (P : Measure A) (K : Kernel A B) (r : ℝ≥0) (m : Fin M) :
    Set ((Fin M → A) × B) :=
  {q | likelihood P K (q.1 m, q.2) < (r : ℝ≥0∞)}

/-- Wrong-codeword high-information event on the same experiment. -/
def wrongHighSet (P : Measure A) (K : Kernel A B) (r : ℝ≥0) (j : Fin M) :
    Set ((Fin M → A) × B) :=
  {q | (r : ℝ≥0∞) ≤ likelihood P K (q.1 j, q.2)}

lemma measurableSet_trueLow (P : Measure A) (K : Kernel A B) (r : ℝ≥0) (m : Fin M) :
    MeasurableSet {p : A × B | likelihood P K p < (r : ℝ≥0∞)} :=
  measurableSet_lt (Measure.measurable_rnDeriv _ _) measurable_const

lemma measurableSet_wrongHigh (P : Measure A) (K : Kernel A B) (r : ℝ≥0) :
    MeasurableSet {p : A × B | (r : ℝ≥0∞) ≤ likelihood P K p} :=
  measurableSet_le measurable_const (Measure.measurable_rnDeriv _ _)

lemma ensemble_trueLowSet (P : Measure A) (K : Kernel A B)
    [IsProbabilityMeasure P] [IsMarkovKernel K] (r : ℝ≥0) (m : Fin M) :
    (codebookLaw P M ⊗ₘ selectedKernel K m).real (trueLowSet P K r m) =
      (trueThresholdMass P K r).toReal := by
  let T : (Fin M → A) × B → A × B := fun q ↦ (q.1 m, q.2)
  have hT : Measurable T :=
    ((measurable_pi_apply m).comp measurable_fst).prodMk measurable_snd
  change (codebookLaw P M ⊗ₘ selectedKernel K m).real
    (T ⁻¹' {p | likelihood P K p < (r : ℝ≥0∞)}) = _
  rw [← map_measureReal_apply hT (measurableSet_trueLow P K r m),
    map_selected_experiment_eval P K m]
  rfl

/-- The wrong-codeword/output map has exactly the independent reference law. -/
lemma map_selected_experiment_wrong (P : Measure A) (K : Kernel A B)
    [IsProbabilityMeasure P] [IsMarkovKernel K] {m j : Fin M} (hmj : m ≠ j) :
    (codebookLaw P M ⊗ₘ selectedKernel K m).map (fun q ↦ (q.1 j, q.2)) =
      reference P K := by
  let U : (Fin M → A) × B → (A × A) × B := fun q ↦ ((q.1 m, q.1 j), q.2)
  let T : (A × A) × B → A × B := fun q ↦ (q.1.2, q.2)
  have hU : Measurable U :=
    (((measurable_pi_apply m).prodMk (measurable_pi_apply j)).comp
      measurable_fst).prodMk measurable_snd
  have hT : Measurable T := (measurable_snd.comp measurable_fst).prodMk measurable_snd
  calc
    _ = ((codebookLaw P M ⊗ₘ selectedKernel K m).map U).map T := by
      rw [Measure.map_map hT hU]
      rfl
    _ = _ := by rw [map_selected_experiment_pair P K hmj, map_pair_experiment_drop]

lemma ensemble_wrongHighSet (P : Measure A) (K : Kernel A B)
    [IsProbabilityMeasure P] [IsMarkovKernel K] {m j : Fin M} (hmj : m ≠ j)
    (r : ℝ≥0) :
    (codebookLaw P M ⊗ₘ selectedKernel K m).real (wrongHighSet P K r j) =
      (wrongThresholdMass P K r).toReal := by
  let T : (Fin M → A) × B → A × B := fun q ↦ (q.1 j, q.2)
  have hT : Measurable T :=
    ((measurable_pi_apply j).comp measurable_fst).prodMk measurable_snd
  change (codebookLaw P M ⊗ₘ selectedKernel K m).real
    (T ⁻¹' {p | (r : ℝ≥0∞) ≤ likelihood P K p}) = _
  rw [← map_measureReal_apply hT (measurableSet_wrongHigh P K r),
    map_selected_experiment_wrong P K hmj]
  rfl

lemma messageErrorSet_subset (P : Measure A) (K : Kernel A B) (r : ℝ≥0)
    (m : Fin M) :
    messageErrorSet P K r m ⊆ trueLowSet P K r m ∪
      ⋃ j ∈ Finset.univ.erase m, wrongHighSet P K r j := by
  intro q hq
  rcases thresholdDecoder_failure_decomposition (likelihood P K) r q.1 q.2 m hq with
    ht | ⟨j, hjm, hj⟩
  · left
    exact lt_of_not_ge ht
  · right
    apply Set.mem_iUnion.2 ⟨j, Set.mem_iUnion.2 ⟨Finset.mem_erase.2 ⟨hjm, Finset.mem_univ j⟩, hj⟩⟩

/-- Exact finite-average estimate for one ensemble message error. -/
lemma ensembleMessageError_le (P : Measure A) (K : Kernel A B)
    [IsProbabilityMeasure P] [IsMarkovKernel K] (r : ℝ≥0) (m : Fin M) :
    ensembleMessageError P K r m ≤ (trueThresholdMass P K r).toReal +
      ∑ _j ∈ Finset.univ.erase m, (wrongThresholdMass P K r).toReal := by
  let μ := codebookLaw P M ⊗ₘ selectedKernel K m
  calc
    ensembleMessageError P K r m = μ.real (messageErrorSet P K r m) := rfl
    _ ≤ μ.real (trueLowSet P K r m ∪
        ⋃ j ∈ Finset.univ.erase m, wrongHighSet P K r j) :=
      measureReal_mono (messageErrorSet_subset P K r m) (measure_ne_top _ _)
    _ ≤ μ.real (trueLowSet P K r m) +
        μ.real (⋃ j ∈ Finset.univ.erase m, wrongHighSet P K r j) :=
      measureReal_union_le _ _
    _ ≤ μ.real (trueLowSet P K r m) +
        ∑ j ∈ Finset.univ.erase m, μ.real (wrongHighSet P K r j) := by
      exact add_le_add le_rfl (measureReal_biUnion_finset_le _ _)
    _ = (trueThresholdMass P K r).toReal +
        ∑ _j ∈ Finset.univ.erase m, (wrongThresholdMass P K r).toReal := by
      rw [ensemble_trueLowSet P K r m]
      apply congrArg ((trueThresholdMass P K r).toReal + ·)
      apply Finset.sum_congr rfl
      intro j hj
      exact ensemble_wrongHighSet P K (Ne.symm (Finset.mem_erase.mp hj).1) r



lemma integrable_averageThresholdError (P : Measure A) (K : Kernel A B)
    [IsProbabilityMeasure P] [IsMarkovKernel K] (r : ℝ≥0) :
    Integrable (fun b : Fin M → A ↦ averageThresholdError (M := M) P K r b)
      (codebookLaw P M) := by
  unfold averageThresholdError
  apply Integrable.const_mul
  apply integrable_finsetSum
  intro m _
  exact integrable_messageThresholdError P K r m

lemma integral_averageThresholdError (P : Measure A) (K : Kernel A B)
    [IsProbabilityMeasure P] [IsMarkovKernel K] (r : ℝ≥0) :
    (∫ c, averageThresholdError P K r c ∂codebookLaw P M) =
      (M : ℝ)⁻¹ * ∑ m : Fin M, ensembleMessageError (M := M) P K r m := by
  unfold averageThresholdError
  rw [integral_const_mul, integral_finsetSum _ (fun m _ ↦
    integrable_messageThresholdError P K r m)]
  apply congrArg ((M : ℝ)⁻¹ * ·)
  apply Finset.sum_congr rfl
  intro m _
  exact (ensembleMessageError_eq_integral P K r m).symm

lemma ensembleMessageError_le_simple (P : Measure A) (K : Kernel A B)
    [IsProbabilityMeasure P] [IsMarkovKernel K] (r : ℝ≥0) (m : Fin M) :
    ensembleMessageError P K r m ≤ (trueThresholdMass P K r).toReal +
      ((M - 1 : ℕ) : ℝ) * (wrongThresholdMass P K r).toReal := by
  refine (ensembleMessageError_le P K r m).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ m),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- One deterministic finite real codebook attains the complete averaged
true-low/wrong-high bound; no continuum trial is used as the selected code. -/
lemma exists_codebook_averageThresholdError_le (P : Measure A) (K : Kernel A B)
    [IsProbabilityMeasure P] [IsMarkovKernel K] (r : ℝ≥0) :
    ∃ c : Fin M → A, averageThresholdError P K r c ≤
      (trueThresholdMass P K r).toReal +
        ((M - 1 : ℕ) : ℝ) * (wrongThresholdMass P K r).toReal := by
  have hM : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have havg : (∫ c, averageThresholdError P K r c ∂codebookLaw P M) ≤
      (trueThresholdMass P K r).toReal +
        ((M - 1 : ℕ) : ℝ) * (wrongThresholdMass P K r).toReal := by
    rw [integral_averageThresholdError P K r]
    calc
      (M : ℝ)⁻¹ * ∑ m : Fin M, ensembleMessageError (M := M) P K r m ≤
          (M : ℝ)⁻¹ * ∑ _m : Fin M, ((trueThresholdMass P K r).toReal +
            ((M - 1 : ℕ) : ℝ) * (wrongThresholdMass P K r).toReal) := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 (Nat.cast_nonneg M))
        exact Finset.sum_le_sum fun m _ ↦ ensembleMessageError_le_simple P K r m
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, inv_mul_cancel₀ hM, one_mul]
  obtain ⟨c, hc⟩ := exists_le_integral (integrable_averageThresholdError (M := M) P K r)
  exact ⟨c, hc.trans havg⟩

lemma wrongThresholdMass_toReal_le (P : Measure A) (K : Kernel A B)
    [IsProbabilityMeasure P] [IsMarkovKernel K]
    (hAC : (P ⊗ₘ K) ≪ reference P K) {r : ℝ≥0} (hr : 0 < r) :
    (wrongThresholdMass P K r).toReal ≤ (r : ℝ)⁻¹ := by
  have h := wrongThresholdMass_le P K hAC hr
  have hr_top : ((r : ℝ≥0∞)⁻¹) ≠ ∞ := by finiteness
  have hreal := ENNReal.toReal_mono hr_top h
  simpa using hreal

/-- Positive-threshold finite blocklength packing bound on a genuine
measurable channel. -/
lemma exists_codebook_averageThresholdError_le_inv (P : Measure A) (K : Kernel A B)
    [IsProbabilityMeasure P] [IsMarkovKernel K]
    (hAC : (P ⊗ₘ K) ≪ reference P K) {r : ℝ≥0} (hr : 0 < r) :
    ∃ c : Fin M → A, averageThresholdError P K r c ≤
      (trueThresholdMass P K r).toReal + ((M - 1 : ℕ) : ℝ) * (r : ℝ)⁻¹ := by
  obtain ⟨c, hc⟩ := exists_codebook_averageThresholdError_le (M := M) P K r
  refine ⟨c, hc.trans ?_⟩
  have hn : 0 ≤ ((M - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (wrongThresholdMass_toReal_le P K hAC hr) hn)


end GaussianZ.RealMeasureCoding

#print axioms GaussianZ.RealMeasureCoding.high_thresholdDecoder_of_exists
#print axioms GaussianZ.RealMeasureCoding.threshold_failure_indicator_le
#print axioms GaussianZ.RealMeasureCoding.measurable_thresholdDecoder
#print axioms GaussianZ.RealMeasureCoding.wrongThresholdMass_le
#print axioms GaussianZ.RealMeasureCoding.ensembleMessageError_eq_integral
#print axioms GaussianZ.RealMeasureCoding.integrable_messageThresholdError
#print axioms GaussianZ.RealMeasureCoding.measurable_thresholdDecoder_joint
#print axioms GaussianZ.RealMeasureCoding.map_selected_experiment_eval
#print axioms GaussianZ.RealMeasureCoding.map_selected_experiment_pair
#print axioms GaussianZ.RealMeasureCoding.map_pair_experiment_drop
#print axioms GaussianZ.RealMeasureCoding.ensemble_trueLowSet
#print axioms GaussianZ.RealMeasureCoding.ensemble_wrongHighSet
#print axioms GaussianZ.RealMeasureCoding.ensembleMessageError_le
#print axioms GaussianZ.RealMeasureCoding.exists_codebook_averageThresholdError_le
#print axioms GaussianZ.RealMeasureCoding.exists_codebook_averageThresholdError_le_inv
