import GaussianZ.ReceiverTwoResidual
import GaussianZ.SelectedPower

/-!
# Counterexamples and exact covariance for finite-code assembly interfaces

This is an interface audit, not a proof or disproof of Gaussian-superposition
achievability. It establishes three things:

* separate zero-error selections need not have a common witness;
* empirical centering need not preserve an unchanged decoder—the displayed
  two-word example has exact error change `0 → 1/2`;
* translating all four residual decoders by the physical signal shifts gives
  exact invariance of all four residual probabilities. The centered-book
  specialization therefore transports error limits through `SelectedPower`
  centering without assuming that a selected book is Gaussian or approximating
  its finite mixed interference.

The remaining achievability obligations are construction of common books at
the strict rate limits, their four ensemble error bounds, and expected-power
selection. None is discharged here.
-/

namespace GaussianZ.SemanticInterfaceAudit

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal InnerProductSpace
open GaussianZ.FiniteCode
open GaussianZ.LayeredAchievability.ReceiverTwoResidual
open GaussianZ.GaussianEnsemble.PowerSelection

/-- Two statistics can each have a zero witness without having a common zero
witness. Separate existentially selected books therefore cannot be identified
without a simultaneous selection argument. -/
theorem separate_zero_witnesses_need_not_be_common :
    let f : Bool → ℝ := fun ω ↦ if ω then 1 else 0
    let g : Bool → ℝ := fun ω ↦ if ω then 0 else 1
    (∃ ω, f ω = 0) ∧ (∃ ω, g ω = 0) ∧
      ¬ ∃ ω, f ω = 0 ∧ g ω = 0 := by
  dsimp only
  refine ⟨⟨false, by simp⟩, ⟨true, by simp⟩, ?_⟩
  rintro ⟨ω, hf, hg⟩
  cases ω <;> simp at hf hg

/-- The nonzero unit vector in a one-dimensional real operational block. -/
noncomputable def unitBlock : Block 1 :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))

lemma unitBlock_ne_zero : unitBlock ≠ 0 := by
  intro h
  have hcoord := congrArg (fun x : Block 1 ↦ x (0 : Fin 1)) h
  simp [unitBlock] at hcoord

/-- A two-word book with a nonzero empirical mean. -/
noncomputable def translationBook : Fin 2 → Block 1 := ![0, unitBlock]

/-- A measurable decoder tailored to the original, uncentered book. -/
noncomputable def fixedDecoder : Block 1 → Fin 2 :=
  fun x ↦ if x = 0 then 0 else 1

lemma fixedDecoder_measurable : Measurable fixedDecoder := by
  exact Measurable.ite measurableSet_eq measurable_const measurable_const

@[simp] lemma fixedDecoder_zero : fixedDecoder 0 = 0 := by
  simp [fixedDecoder]

@[simp] lemma fixedDecoder_unitBlock : fixedDecoder unitBlock = 1 := by
  simp [fixedDecoder, unitBlock_ne_zero]

lemma bookMean_translationBook : bookMean translationBook = (2 : ℝ)⁻¹ • unitBlock := by
  simp [bookMean, translationBook, Fin.sum_univ_two]

lemma centered_translationBook_zero :
    centeredBook translationBook 0 = -((2 : ℝ)⁻¹ • unitBlock) := by
  rw [centeredBook_apply, bookMean_translationBook]
  simp [translationBook]

lemma centered_translationBook_one :
    centeredBook translationBook 1 = (2 : ℝ)⁻¹ • unitBlock := by
  rw [centeredBook_apply, bookMean_translationBook]
  simp [translationBook]
  module

lemma centered_translationBook_zero_ne_zero : centeredBook translationBook 0 ≠ 0 := by
  rw [centered_translationBook_zero]
  exact neg_ne_zero.mpr (smul_ne_zero (by norm_num) unitBlock_ne_zero)

lemma centered_translationBook_one_ne_zero : centeredBook translationBook 1 ≠ 0 := by
  rw [centered_translationBook_one]
  exact smul_ne_zero (by norm_num) unitBlock_ne_zero

@[simp] lemma fixedDecoder_centered_zero : fixedDecoder (centeredBook translationBook 0) = 1 := by
  change (if centeredBook translationBook 0 = 0 then 0 else 1) = 1
  rw [ite_eq_right centered_translationBook_zero_ne_zero]

@[simp] lemma fixedDecoder_centered_one : fixedDecoder (centeredBook translationBook 1) = 1 := by
  change (if centeredBook translationBook 1 = 0 then 0 else 1) = 1
  rw [ite_eq_right centered_translationBook_one_ne_zero]

/-- With noise concentrated at zero, the fixed decoder has exactly zero error
on the original finite book. -/
lemma noisyAverageError_translationBook :
    noisyAverageError (Measure.dirac (0 : Block 1)) translationBook fixedDecoder = 0 := by
  rw [noisyAverageError_eq_sum _ _ _ fixedDecoder_measurable]
  simp [translationBook, Fin.sum_univ_two]

/-- The same fixed decoder has exactly half error after empirical centering.
Hence pairwise-distance preservation does not export an error-preservation
theorem for an arbitrary residual-law decoder. -/
lemma noisyAverageError_centeredTranslationBook :
    noisyAverageError (Measure.dirac (0 : Block 1))
      (centeredBook translationBook) fixedDecoder = (2 : ℝ)⁻¹ := by
  rw [noisyAverageError_eq_sum _ _ _ fixedDecoder_measurable]
  simp [-centeredBook_apply, Fin.sum_univ_two]

lemma fixedDecoder_error_changes_under_centering :
    noisyAverageError (Measure.dirac (0 : Block 1))
      (centeredBook translationBook) fixedDecoder ≠
    noisyAverageError (Measure.dirac (0 : Block 1)) translationBook fixedDecoder := by
  rw [noisyAverageError_centeredTranslationBook, noisyAverageError_translationBook]
  norm_num

/-- The decoder translation associated with subtracting a constant vector from
 every codeword. -/
noncomputable def translateDecoder {M n : ℕ} (t : Block n) (d : Block n → Fin M) :
    Block n → Fin M := fun x ↦ d (x + t)

lemma measurable_translateDecoder {M n : ℕ} (t : Block n) {d : Block n → Fin M}
    (hd : Measurable d) : Measurable (translateDecoder t d) := by
  exact hd.comp (measurable_id.add_const t)

/-- Exact repair of the preceding counterexample.  When a book is translated,
translating its decoder by the opposite amount preserves average error for every
noise law, with no Gaussian or independence assumption. -/
lemma noisyAverageError_sub_translateDecoder {M n : ℕ} [NeZero M]
    (ν : Measure (Block n)) (c : Fin M → Block n) (t : Block n)
    (d : Block n → Fin M) :
    noisyAverageError ν (fun w ↦ c w - t) (translateDecoder t d) =
      noisyAverageError ν c d := by
  unfold noisyAverageError translateDecoder
  congr 1
  ext p
  change d (c p.1 - t + p.2 + t) ≠ p.1 ↔ d (c p.1 + p.2) ≠ p.1
  rw [show c p.1 - t + p.2 + t = c p.1 + p.2 by abel]

/-- In particular, empirical centering preserves the exact arbitrary-noise
 average error if the residual decoder is rebuilt with this translation. -/
lemma noisyAverageError_centeredBook_translateDecoder {M n : ℕ} [NeZero M]
    (ν : Measure (Block n)) (c : Fin M → Block n) (d : Block n → Fin M) :
    noisyAverageError ν (centeredBook c) (translateDecoder (bookMean c) d) =
      noisyAverageError ν c d := by
  exact noisyAverageError_sub_translateDecoder ν c (bookMean c) d

open GaussianZ.LayeredAchievability GaussianZ.PositiveRateBase

/-- Decoders covariant with translations of the cloud and private books by
`s` and `t`. The sender-two book and the physical messages/noises are unchanged. -/
noncomputable def translatedLayeredDecoders {Mc Mp M₂ n : ℕ}
    (a : ℝ) (s t : Block n) (D : LayeredDecoders Mc Mp M₂ n) :
    LayeredDecoders Mc Mp M₂ n where
  cloud₁ := translateDecoder (s + t) D.cloud₁
  private₁ := translateDecoder t D.private₁
  cloud₂ := translateDecoder (a • (s + t)) D.cloud₂
  message₂ := translateDecoder (a • t) D.message₂
  cloud₁_measurable := measurable_translateDecoder _ D.cloud₁_measurable
  private₁_measurable := measurable_translateDecoder _ D.private₁_measurable
  cloud₂_measurable := measurable_translateDecoder _ D.cloud₂_measurable
  message₂_measurable := measurable_translateDecoder _ D.message₂_measurable

/-- Receiver one's cloud residual error is exactly invariant under simultaneous
book and decoder translation. No Gaussian-mixture approximation is involved. -/
lemma receiverOneCloudError_translated {Mc Mp M₂ n : ℕ}
    [NeZero Mc] [NeZero Mp] [NeZero M₂]
    (a : ℝ) (D : LayeredDecoders Mc Mp M₂ n)
    (u : Fin Mc → Block n) (v : Fin Mp → Block n) (s t : Block n) :
    (codingLaw (Mc * Mp) M₂ n).real
      (receiverOneCloudError (translatedLayeredDecoders a s t D)
        (fun w ↦ u w - s) (fun w ↦ v w - t)) =
    (codingLaw (Mc * Mp) M₂ n).real (receiverOneCloudError D u v) := by
  apply congrArg (codingLaw (Mc * Mp) M₂ n).real
  ext ω
  change D.cloud₁ (u (cloudMessage ω) - s + (v (privateMessage ω) - t) +
      noise₁ ω + (s + t)) ≠ cloudMessage ω ↔
    D.cloud₁ (u (cloudMessage ω) + v (privateMessage ω) + noise₁ ω) ≠ cloudMessage ω
  rw [show u (cloudMessage ω) - s + (v (privateMessage ω) - t) + noise₁ ω +
    (s + t) = u (cloudMessage ω) + v (privateMessage ω) + noise₁ ω by abel]

/-- The known-cloud private residual error is exactly translation invariant. -/
lemma receiverOnePrivateResidualError_translated {Mc Mp M₂ n : ℕ}
    [NeZero Mc] [NeZero Mp] [NeZero M₂]
    (a : ℝ) (D : LayeredDecoders Mc Mp M₂ n)
    (v : Fin Mp → Block n) (s t : Block n) :
    (codingLaw (Mc * Mp) M₂ n).real
      (receiverOnePrivateResidualError (translatedLayeredDecoders a s t D)
        (fun w ↦ v w - t)) =
    (codingLaw (Mc * Mp) M₂ n).real (receiverOnePrivateResidualError D v) := by
  apply congrArg (codingLaw (Mc * Mp) M₂ n).real
  ext ω
  change D.private₁ (v (privateMessage ω) - t + noise₁ ω + t) ≠ privateMessage ω ↔
    D.private₁ (v (privateMessage ω) + noise₁ ω) ≠ privateMessage ω
  rw [show v (privateMessage ω) - t + noise₁ ω + t =
    v (privateMessage ω) + noise₁ ω by abel]

/-- Receiver two's actual mixed-interference cloud residual error is exactly
translation invariant with the scaled total shift. -/
lemma receiverTwoCloudError_translated {Mc Mp M₂ n : ℕ}
    [NeZero Mc] [NeZero Mp] [NeZero M₂]
    (a : ℝ) (D : LayeredDecoders Mc Mp M₂ n)
    (u : Fin Mc → Block n) (v : Fin Mp → Block n)
    (c₂ : Fin M₂ → Block n) (s t : Block n) :
    (codingLaw (Mc * Mp) M₂ n).real
      (receiverTwoCloudError a (translatedLayeredDecoders a s t D)
        (fun w ↦ u w - s) (fun w ↦ v w - t) c₂) =
    (codingLaw (Mc * Mp) M₂ n).real (receiverTwoCloudError a D u v c₂) := by
  apply congrArg (codingLaw (Mc * Mp) M₂ n).real
  ext ω
  change D.cloud₂ (a • (u (cloudMessage ω) - s + (v (privateMessage ω) - t)) +
      c₂ (message₂ ω) + noise₂ ω + a • (s + t)) ≠ cloudMessage ω ↔
    D.cloud₂ (a • (u (cloudMessage ω) + v (privateMessage ω)) +
      c₂ (message₂ ω) + noise₂ ω) ≠ cloudMessage ω
  rw [show a • (u (cloudMessage ω) - s + (v (privateMessage ω) - t)) +
    c₂ (message₂ ω) + noise₂ ω + a • (s + t) =
    a • (u (cloudMessage ω) + v (privateMessage ω)) +
      c₂ (message₂ ω) + noise₂ ω by
    simp only [smul_add, smul_sub]
    abel]

/-- Sender two's residual error, including the arbitrary finite private
interference, is exactly invariant under translating that private book. -/
lemma receiverTwoMessageResidualError_translated {Mc Mp M₂ n : ℕ}
    [NeZero Mc] [NeZero Mp] [NeZero M₂]
    (a : ℝ) (D : LayeredDecoders Mc Mp M₂ n)
    (v : Fin Mp → Block n) (c₂ : Fin M₂ → Block n) (s t : Block n) :
    (codingLaw (Mc * Mp) M₂ n).real
      (receiverTwoMessageResidualError a (translatedLayeredDecoders a s t D)
        (fun w ↦ v w - t) c₂) =
    (codingLaw (Mc * Mp) M₂ n).real (receiverTwoMessageResidualError a D v c₂) := by
  apply congrArg (codingLaw (Mc * Mp) M₂ n).real
  ext ω
  change D.message₂ (a • (v (privateMessage ω) - t) + c₂ (message₂ ω) +
      noise₂ ω + a • t) ≠ message₂ ω ↔
    D.message₂ (a • v (privateMessage ω) + c₂ (message₂ ω) + noise₂ ω) ≠ message₂ ω
  rw [show a • (v (privateMessage ω) - t) + c₂ (message₂ ω) + noise₂ ω + a • t =
    a • v (privateMessage ω) + c₂ (message₂ ω) + noise₂ ω by
    rw [smul_sub]
    abel]

/-- The decoders rebuilt after empirical centering of both sender-one layers. -/
noncomputable def centeredLayeredDecoders {Mc Mp M₂ n : ℕ}
    (a : ℝ) (u : Fin Mc → Block n) (v : Fin Mp → Block n)
    (D : LayeredDecoders Mc Mp M₂ n) : LayeredDecoders Mc Mp M₂ n :=
  translatedLayeredDecoders a (bookMean u) (bookMean v) D

/-- All four centered residual errors in one exact statement. This is the
correct centered-book interface: the new decoders are explicit and the original
finite messages, sender-two book, Gaussian Z channel, and mixed laws are retained. -/
lemma centered_residual_errors_eq {Mc Mp M₂ n : ℕ}
    [NeZero Mc] [NeZero Mp] [NeZero M₂]
    (a : ℝ) (D : LayeredDecoders Mc Mp M₂ n)
    (u : Fin Mc → Block n) (v : Fin Mp → Block n) (c₂ : Fin M₂ → Block n) :
    (codingLaw (Mc * Mp) M₂ n).real
        (receiverOneCloudError (centeredLayeredDecoders a u v D)
          (centeredBook u) (centeredBook v)) =
      (codingLaw (Mc * Mp) M₂ n).real (receiverOneCloudError D u v) ∧
    (codingLaw (Mc * Mp) M₂ n).real
        (receiverOnePrivateResidualError (centeredLayeredDecoders a u v D)
          (centeredBook v)) =
      (codingLaw (Mc * Mp) M₂ n).real (receiverOnePrivateResidualError D v) ∧
    (codingLaw (Mc * Mp) M₂ n).real
        (receiverTwoCloudError a (centeredLayeredDecoders a u v D)
          (centeredBook u) (centeredBook v) c₂) =
      (codingLaw (Mc * Mp) M₂ n).real (receiverTwoCloudError a D u v c₂) ∧
    (codingLaw (Mc * Mp) M₂ n).real
        (receiverTwoMessageResidualError a (centeredLayeredDecoders a u v D)
          (centeredBook v) c₂) =
      (codingLaw (Mc * Mp) M₂ n).real (receiverTwoMessageResidualError a D v c₂) := by
  exact ⟨receiverOneCloudError_translated a D u v _ _,
    receiverOnePrivateResidualError_translated a D v _ _,
    receiverTwoCloudError_translated a D u v c₂ _ _,
    receiverTwoMessageResidualError_translated a D v c₂ _ _⟩

end GaussianZ.SemanticInterfaceAudit

#print axioms GaussianZ.SemanticInterfaceAudit.separate_zero_witnesses_need_not_be_common
#print axioms GaussianZ.SemanticInterfaceAudit.noisyAverageError_translationBook
#print axioms GaussianZ.SemanticInterfaceAudit.noisyAverageError_centeredTranslationBook
#print axioms GaussianZ.SemanticInterfaceAudit.fixedDecoder_error_changes_under_centering
#print axioms GaussianZ.SemanticInterfaceAudit.measurable_translateDecoder
#print axioms GaussianZ.SemanticInterfaceAudit.noisyAverageError_sub_translateDecoder
#print axioms GaussianZ.SemanticInterfaceAudit.noisyAverageError_centeredBook_translateDecoder
#print axioms GaussianZ.SemanticInterfaceAudit.receiverOneCloudError_translated
#print axioms GaussianZ.SemanticInterfaceAudit.receiverOnePrivateResidualError_translated
#print axioms GaussianZ.SemanticInterfaceAudit.receiverTwoCloudError_translated
#print axioms GaussianZ.SemanticInterfaceAudit.receiverTwoMessageResidualError_translated
#print axioms GaussianZ.SemanticInterfaceAudit.centered_residual_errors_eq
