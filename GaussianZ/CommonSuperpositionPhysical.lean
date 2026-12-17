import GaussianZ.CommonSuperpositionInformation
import GaussianZ.ReceiverTwoConditionalPacking

/-!
# Exact physical transport for two-layer mixed finite codes

The finite decoder uses the ensemble-mixed channel, while the physical noise
law contains the actually selected context book. These are not identified as
channels. Only the decoding error probabilities are identified, exactly, by a
finite conditional-sum calculation.
-/

namespace GaussianZ.FiniteDMC

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

set_option maxHeartbeats 1000000

universe u s v w

/-- Additive channel from a target and context input to a finite quantized
physical output. -/
noncomputable def mixedAdditiveChannel
    {A : Type u} {S : Type s} {E : Type v} {B : Type w}
    [NormedAddCommGroup E] [MeasurableSpace E]
    [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (s : A → E) (t : S → E) (q : E → B) : A → S → PMF B :=
  fun a b ↦ (ν.map (fun z ↦ q (s a + (t b + z)))).toPMF

@[simp] lemma mixedAdditiveChannel_toMeasure
    {A : Type u} {S : Type s} {E : Type v} {B : Type w}
    [NormedAddCommGroup E] [MeasurableSpace E]
    [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (s : A → E) (t : S → E) (q : E → B) (a : A) (b : S) :
    (mixedAdditiveChannel ν s t q a b).toMeasure =
      ν.map (fun z ↦ q (s a + (t b + z))) := by
  rw [mixedAdditiveChannel, Measure.toPMF_toMeasure]

/-- Conditional on both selected messages, mixed finite threshold decoding is
exactly the physical noise event for the lifted decoder. -/
lemma mixedMessageThresholdError_mixedAdditiveChannel
    {A : Type u} {S : Type s} {E : Type v} {B : Type w}
    {M N : ℕ} [NeZero M] [NeZero N]
    [Fintype A] [Fintype S] [NormedAddCommGroup E] [MeasurableSpace E]
    [MeasurableAdd₂ E] [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    (ν : Measure E) [IsProbabilityMeasure ν] (s : A → E) (t : S → E)
    (q : E → B) (hq : Measurable q) (P : PMF A) (Q : PMF S) (r : ℝ≥0)
    (c : Fin M → A) (d : Fin N → S) (m : Fin M) (k : Fin N) :
    mixedMessageThresholdError P Q (mixedAdditiveChannel ν s t q) r c d m k =
      ν {z | thresholdDecoder c (mixtureChannel Q (mixedAdditiveChannel ν s t q))
        (outputPMF P (mixtureChannel Q (mixedAdditiveChannel ν s t q))) r
          (q (s (c m) + (t (d k) + z))) ≠ m} := by
  let K := mixedAdditiveChannel ν s t q
  let Kbar := mixtureChannel Q K
  let dec := thresholdDecoder c Kbar (outputPMF P Kbar) r
  have hqa : Measurable (fun z : E ↦ q (s (c m) + (t (d k) + z))) :=
    hq.comp (measurable_const.add (measurable_const.add measurable_id))
  have hS : MeasurableSet {b : B | dec b ≠ m} := (Set.toFinite _).measurableSet
  unfold mixedMessageThresholdError
  change (∑ b, K (c m) (d k) b * if dec b ≠ m then 1 else 0) = _
  rw [GaussianZ.LayeredAchievability.ReceiverTwoResidual.pmf_failure_sum_eq_toMeasure,
    show (K (c m) (d k)).toMeasure =
      ν.map (fun z ↦ q (s (c m) + (t (d k) + z))) by
        exact mixedAdditiveChannel_toMeasure ν s t q (c m) (d k),
    Measure.map_apply hqa hS]
  rfl

/-- Exact average-error transport: the selected context book appears in the
physical finite-mixture noise law, not in the ensemble channel used by the
threshold comparisons. -/
lemma mixedAverageThresholdError_toReal_mixedAdditiveChannel
    {A : Type u} {S : Type s} {E : Type v} {B : Type w}
    {M N : ℕ} [NeZero M] [NeZero N]
    [Fintype A] [Fintype S] [NormedAddCommGroup E] [MeasurableSpace E]
    [MeasurableAdd₂ E] [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    (ν : Measure E) [IsProbabilityMeasure ν] (s : A → E) (t : S → E)
    (q : E → B) (hq : Measurable q) (P : PMF A) (Q : PMF S) (r : ℝ≥0)
    (c : Fin M → A) (d : Fin N → S) :
    (mixedAverageThresholdError P Q (mixedAdditiveChannel ν s t q) r c d).toReal =
      GaussianZ.LayeredAchievability.ReceiverTwoResidual.noisyAverageError
        (((GaussianZ.FiniteCode.uniformMessageLaw N).prod ν).map
          (fun z : Fin N × E ↦ t (d z.1) + z.2))
        (fun m ↦ s (c m))
        (fun y ↦ thresholdDecoder c (mixtureChannel Q (mixedAdditiveChannel ν s t q))
          (outputPMF P (mixtureChannel Q (mixedAdditiveChannel ν s t q))) r (q y)) := by
  letI : MeasurableSpace S := ⊤
  let K := mixedAdditiveChannel ν s t q
  let Kbar := mixtureChannel Q K
  let dec : E → Fin M := fun y ↦ thresholdDecoder c Kbar (outputPMF P Kbar) r (q y)
  have hd : Measurable dec :=
    GaussianZ.LayeredAchievability.ReceiverTwoResidual.measurable_quantizedThresholdDecoder
      P Kbar r c q hq
  have htd : Measurable (fun z : Fin N × E ↦ t (d z.1)) :=
    (measurable_of_finite t).comp ((measurable_of_finite d).comp measurable_fst)
  have hh : Measurable (fun z : Fin N × E ↦ t (d z.1) + z.2) :=
    htd.add measurable_snd
  rw [GaussianZ.LayeredAchievability.ReceiverTwoResidual.noisyAverageError_map_uniform_prod_eq_sum
    ν (fun z : Fin N × E ↦ t (d z.1) + z.2) hh (fun m ↦ s (c m)) dec hd]
  unfold mixedAverageThresholdError
  simp_rw [mixedMessageThresholdError_mixedAdditiveChannel ν s t q hq P Q r c]
  rw [ENNReal.toReal_mul, ENNReal.toReal_sum]
  · simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, measureReal_def]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [ENNReal.toReal_mul, ENNReal.toReal_sum]
    · simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, measureReal_def]
      rw [Finset.mul_sum]
    · intro k _
      exact measure_ne_top _ _
  · intro m _
    exact ENNReal.mul_ne_top (by simp [NeZero.ne N])
      (ENNReal.sum_ne_top.mpr (fun k _ ↦ measure_ne_top _ _))

/-- Real operational-block embedding of a finite-symbol codeword. -/
noncomputable def realBlockEmbedding {A : Type u} {n : ℕ} (s : A → ℝ)
    (c : Fin n → A) : GaussianZ.FiniteCode.Block n :=
  WithLp.toLp 2 (fun i ↦ s (c i))

/-- Coordinate quantizer on the real operational block. -/
def realBlockQuantizer {B : Type w} {n : ℕ} (q : ℝ → B)
    (y : GaussianZ.FiniteCode.Block n) : Fin n → B :=
  fun i ↦ q (y i)

lemma measurable_realBlockQuantizer {B : Type w} {n : ℕ}
    [MeasurableSpace B] (q : ℝ → B) (hq : Measurable q) :
    Measurable (realBlockQuantizer (n := n) q) := by
  apply Measurable.of_eval
  intro i
  exact hq.comp (by fun_prop)

/-- The scalar quantized AWGN channel extends exactly to the public real
Gaussian block channel. -/
lemma pairChannelPMF_realAdditiveChannel
    {A : Type u} {S : Type s} {B : Type w}
    [Fintype A] [Fintype S] [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    (n : ℕ) (s : A → ℝ) (t : S → ℝ) (q : ℝ → B) (hq : Measurable q)
    (x : Fin n → A) (u : Fin n → S) :
    pairChannelPMF n (Function.uncurry (mixedAdditiveChannel (gaussianReal 0 1) s t q)) x u =
      mixedAdditiveChannel (stdGaussian (GaussianZ.FiniteCode.Block n))
        (realBlockEmbedding s) (realBlockEmbedding t) (realBlockQuantizer q) x u := by
  classical
  apply PMF.toMeasure_injective
  let f : Fin n → ℝ → B := fun i z ↦ q (s (x i) + (t (u i) + z))
  have hf (i : Fin n) : Measurable (f i) :=
    hq.comp (measurable_const.add (measurable_const.add measurable_id))
  change (piPMF (fun i ↦ mixedAdditiveChannel (gaussianReal 0 1) s t q (x i) (u i))).toMeasure = _
  rw [piPMF_toMeasure]
  simp_rw [mixedAdditiveChannel_toMeasure]
  rw [← map_pi_eq_stdGaussian]
  have hout : Measurable (fun z : GaussianZ.FiniteCode.Block n ↦
      realBlockQuantizer q (realBlockEmbedding s x + (realBlockEmbedding t u + z))) := by
    exact (measurable_realBlockQuantizer q hq).comp
      (measurable_const.add (measurable_const.add measurable_id))
  rw [Measure.map_map hout (WithLp.measurable_toLp 2 (Fin n → ℝ))]
  have hcomp : (fun z : GaussianZ.FiniteCode.Block n ↦
      realBlockQuantizer q (realBlockEmbedding s x + (realBlockEmbedding t u + z))) ∘
      (WithLp.toLp 2 : (Fin n → ℝ) → GaussianZ.FiniteCode.Block n) =
      (fun z i ↦ f i (z i)) := by
    funext z i
    rfl
  rw [hcomp]
  exact (Measure.pi_map_pi (f := f) (fun i ↦ (hf i).aemeasurable)).symm

/-- Function-level scalar-to-block channel identity. -/
lemma pairChannelPMF_realAdditiveChannel_eq
    {A : Type u} {S : Type s} {B : Type w}
    [Fintype A] [Fintype S] [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    (n : ℕ) (s : A → ℝ) (t : S → ℝ) (q : ℝ → B) (hq : Measurable q) :
    pairChannelPMF n (Function.uncurry (mixedAdditiveChannel (gaussianReal 0 1) s t q)) =
      mixedAdditiveChannel (stdGaussian (GaussianZ.FiniteCode.Block n))
        (realBlockEmbedding s) (realBlockEmbedding t) (realBlockQuantizer q) := by
  funext x u
  exact pairChannelPMF_realAdditiveChannel n s t q hq x u

/-- Componentwise real-block transport of the two-book additive error. -/
lemma mixedAverageThresholdError_toReal_realBlock
    {A : Type u} {S : Type s} {B : Type w}
    {M N : ℕ} [NeZero M] [NeZero N]
    [Fintype A] [Fintype S] [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    (n : ℕ) (s : A → ℝ) (t : S → ℝ) (q : ℝ → B) (hq : Measurable q)
    (P : PMF (Fin n → A)) (Q : PMF (Fin n → S)) (r : ℝ≥0)
    (c : Fin M → Fin n → A) (d : Fin N → Fin n → S) :
    (mixedAverageThresholdError P Q
      (pairChannelPMF n (Function.uncurry (mixedAdditiveChannel (gaussianReal 0 1) s t q))) r c d).toReal =
      GaussianZ.LayeredAchievability.ReceiverTwoResidual.noisyAverageError
        (((GaussianZ.FiniteCode.uniformMessageLaw N).prod
          (stdGaussian (GaussianZ.FiniteCode.Block n))).map
            (fun z : Fin N × GaussianZ.FiniteCode.Block n ↦
              realBlockEmbedding t (d z.1) + z.2))
        (fun m ↦ realBlockEmbedding s (c m))
        (fun y ↦ thresholdDecoder c
          (mixtureChannel Q (pairChannelPMF n
            (Function.uncurry (mixedAdditiveChannel (gaussianReal 0 1) s t q))))
          (outputPMF P (mixtureChannel Q (pairChannelPMF n
            (Function.uncurry (mixedAdditiveChannel (gaussianReal 0 1) s t q))))) r
          (realBlockQuantizer q y)) := by
  simp_rw [pairChannelPMF_realAdditiveChannel_eq n s t q hq]
  exact mixedAverageThresholdError_toReal_mixedAdditiveChannel
    (stdGaussian (GaussianZ.FiniteCode.Block n)) (realBlockEmbedding s)
    (realBlockEmbedding t) (realBlockQuantizer q)
    (measurable_realBlockQuantizer q hq) P Q r c d

/-- Receiver-one ordered-SIC form. The same finite selected cloud/private
books determine both actual physical errors. The cloud threshold uses the
ensemble average of the private drawing law; the private threshold uses the
effective residual channel. -/
lemma commonMixedRealError_receiverOne_noisyAverageError
    {A : Type u} {S : Type s} {B₁ B₂ : Type w}
    {M N : ℕ} [NeZero M] [NeZero N]
    [Fintype A] [Fintype S] [Fintype B₁] [Fintype B₂]
    [MeasurableSpace B₁] [MeasurableSpace B₂]
    [MeasurableSingletonClass B₁] [MeasurableSingletonClass B₂]
    (n : ℕ) (s : A → ℝ) (t : S → ℝ) (q₁ : ℝ → B₁) (hq₁ : Measurable q₁)
    (tp : S → ℝ) (q₂ : ℝ → B₂) (hq₂ : Measurable q₂)
    (p : PMF A) (q : PMF S) (r₁ r₂ : ℝ≥0)
    (c : Fin M → Fin n → A) (d : Fin N → Fin n → S) :
    commonMixedRealError (M := M) (N := N)
      (codewordPMF n p) (codewordPMF n q)
      (pairChannelPMF n (Function.uncurry (mixedAdditiveChannel (gaussianReal 0 1) s t q₁))) r₁
      (pairChannelPMF n (Function.uncurry
        (mixedAdditiveChannel (gaussianReal 0 1) tp (fun _ : A ↦ 0) q₂))) r₂ c d =
      GaussianZ.LayeredAchievability.ReceiverTwoResidual.noisyAverageError
        (((GaussianZ.FiniteCode.uniformMessageLaw N).prod
          (stdGaussian (GaussianZ.FiniteCode.Block n))).map
            (fun z : Fin N × GaussianZ.FiniteCode.Block n ↦
              realBlockEmbedding t (d z.1) + z.2))
        (fun m ↦ realBlockEmbedding s (c m))
        (fun y ↦ thresholdDecoder c
          (mixtureChannel (codewordPMF n q) (pairChannelPMF n
            (Function.uncurry (mixedAdditiveChannel (gaussianReal 0 1) s t q₁))))
          (outputPMF (codewordPMF n p)
            (mixtureChannel (codewordPMF n q) (pairChannelPMF n
              (Function.uncurry (mixedAdditiveChannel (gaussianReal 0 1) s t q₁))))) r₁
          (realBlockQuantizer q₁ y)) +
      GaussianZ.LayeredAchievability.ReceiverTwoResidual.noisyAverageError
        (stdGaussian (GaussianZ.FiniteCode.Block n))
        (fun k ↦ realBlockEmbedding tp (d k))
        (fun y ↦ thresholdDecoder d
          (mixtureChannel (codewordPMF n p) (pairChannelPMF n (Function.uncurry
            (mixedAdditiveChannel (gaussianReal 0 1) tp (fun _ : A ↦ 0) q₂))))
          (outputPMF (codewordPMF n q)
            (mixtureChannel (codewordPMF n p) (pairChannelPMF n (Function.uncurry
              (mixedAdditiveChannel (gaussianReal 0 1) tp (fun _ : A ↦ 0) q₂))))) r₂
          (realBlockQuantizer q₂ y)) := by
  classical
  unfold commonMixedRealError
  rw [mixedAverageThresholdError_toReal_realBlock n s t q₁ hq₁,
    mixedAverageThresholdError_toReal_realBlock n tp (fun _ : A ↦ 0) q₂ hq₂]
  have hzero (x : Fin n → A) : realBlockEmbedding (fun _ : A ↦ (0 : ℝ)) x = 0 := by
    ext i
    rfl
  simp only [hzero, zero_add]
  simp

/-- Measurable layered decoders for the selected receiver-one books. The two
receiver-two fields are intentionally constant placeholders; no receiver-two
error claim is made for them. -/
noncomputable def receiverOneCommonDecoders
    {A : Type u} {S : Type s} {B₁ B₂ : Type w}
    [Fintype A] [Fintype S] [Fintype B₁] [Fintype B₂]
    [Nonempty A] [Nonempty S]
    [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace B₁] [MeasurableSpace B₂]
    [MeasurableSingletonClass A] [MeasurableSingletonClass S]
    [MeasurableSingletonClass B₁] [MeasurableSingletonClass B₂]
    (p : PMF A) (q : PMF S) (s : A → ℝ) (t : S → ℝ)
    (q₁ : ℝ → B₁) (hq₁ : Measurable q₁) (q₂ : ℝ → B₂) (hq₂ : Measurable q₂)
    (R₁ R₂ δ₁ δ₂ : ℝ) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (M₂ : ℕ) [NeZero M₂] (n : ℕ) :
    GaussianZ.LayeredAchievability.LayeredDecoders
      (dmcMessageCount R₁ n) (dmcMessageCount R₂ n) M₂ n where
  cloud₁ := fun y ↦ thresholdDecoder
    (commonInformationCloudCode p q
      (Function.uncurry (mixedAdditiveChannel (gaussianReal 0 1) s t q₁))
      (Function.uncurry (mixedAdditiveChannel (gaussianReal 0 1) t (fun _ : A ↦ 0) q₂))
      R₁ R₂ δ₁ δ₂ hδ₁ hδ₂ n)
    (mixtureChannel (codewordPMF n q) (pairChannelPMF n
      (Function.uncurry (mixedAdditiveChannel (gaussianReal 0 1) s t q₁))))
    (outputPMF (codewordPMF n p) (mixtureChannel (codewordPMF n q)
      (pairChannelPMF n (Function.uncurry (mixedAdditiveChannel (gaussianReal 0 1) s t q₁)))))
    (expThreshold (dmcMutualInformation p (fun a ↦ q.bind (fun u ↦
      mixedAdditiveChannel (gaussianReal 0 1) s t q₁ a u)) - δ₁) ^ n)
    (realBlockQuantizer q₁ y)
  private₁ := fun y ↦ thresholdDecoder
    (commonInformationPrivateCode p q
      (Function.uncurry (mixedAdditiveChannel (gaussianReal 0 1) s t q₁))
      (Function.uncurry (mixedAdditiveChannel (gaussianReal 0 1) t (fun _ : A ↦ 0) q₂))
      R₁ R₂ δ₁ δ₂ hδ₁ hδ₂ n)
    (mixtureChannel (codewordPMF n p) (pairChannelPMF n
      (Function.uncurry (mixedAdditiveChannel (gaussianReal 0 1) t (fun _ : A ↦ 0) q₂))))
    (outputPMF (codewordPMF n q) (mixtureChannel (codewordPMF n p)
      (pairChannelPMF n (Function.uncurry
        (mixedAdditiveChannel (gaussianReal 0 1) t (fun _ : A ↦ 0) q₂)))))
    (expThreshold (dmcMutualInformation q (fun u ↦ p.bind (fun a ↦
      mixedAdditiveChannel (gaussianReal 0 1) t (fun _ : A ↦ 0) q₂ u a)) - δ₂) ^ n)
    (realBlockQuantizer q₂ y)
  cloud₂ := fun _ ↦ 0
  message₂ := fun _ ↦ 0
  cloud₁_measurable :=
    GaussianZ.LayeredAchievability.ReceiverTwoResidual.measurable_quantizedThresholdDecoder
      (codewordPMF n p) _ _ _ _ (measurable_realBlockQuantizer q₁ hq₁)
  private₁_measurable :=
    GaussianZ.LayeredAchievability.ReceiverTwoResidual.measurable_quantizedThresholdDecoder
      (codewordPMF n q) _ _ _ _ (measurable_realBlockQuantizer q₂ hq₂)
  cloud₂_measurable := measurable_const
  message₂_measurable := measurable_const

/-- Selected real cloud book for receiver one. -/
noncomputable def receiverOneCommonCloudBook
    {A : Type u} {S : Type s} {B₁ B₂ : Type w}
    [Fintype A] [Fintype S] [Fintype B₁] [Fintype B₂]
    [Nonempty A] [Nonempty S]
    [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace B₁] [MeasurableSpace B₂]
    [MeasurableSingletonClass A] [MeasurableSingletonClass S]
    [MeasurableSingletonClass B₁] [MeasurableSingletonClass B₂]
    (p : PMF A) (q : PMF S) (s : A → ℝ) (t : S → ℝ)
    (q₁ : ℝ → B₁) (q₂ : ℝ → B₂)
    (R₁ R₂ δ₁ δ₂ : ℝ) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (n : ℕ) :
    Fin (dmcMessageCount R₁ n) → GaussianZ.FiniteCode.Block n :=
  fun m ↦ realBlockEmbedding s (commonInformationCloudCode p q
    (Function.uncurry (mixedAdditiveChannel (gaussianReal 0 1) s t q₁))
    (Function.uncurry (mixedAdditiveChannel (gaussianReal 0 1) t (fun _ : A ↦ 0) q₂))
    R₁ R₂ δ₁ δ₂ hδ₁ hδ₂ n m)

/-- Selected real private book used by both receiver-one stages. -/
noncomputable def receiverOneCommonPrivateBook
    {A : Type u} {S : Type s} {B₁ B₂ : Type w}
    [Fintype A] [Fintype S] [Fintype B₁] [Fintype B₂]
    [Nonempty A] [Nonempty S]
    [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace B₁] [MeasurableSpace B₂]
    [MeasurableSingletonClass A] [MeasurableSingletonClass S]
    [MeasurableSingletonClass B₁] [MeasurableSingletonClass B₂]
    (p : PMF A) (q : PMF S) (s : A → ℝ) (t : S → ℝ)
    (q₁ : ℝ → B₁) (q₂ : ℝ → B₂)
    (R₁ R₂ δ₁ δ₂ : ℝ) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (n : ℕ) :
    Fin (dmcMessageCount R₂ n) → GaussianZ.FiniteCode.Block n :=
  fun k ↦ realBlockEmbedding t (commonInformationPrivateCode p q
    (Function.uncurry (mixedAdditiveChannel (gaussianReal 0 1) s t q₁))
    (Function.uncurry (mixedAdditiveChannel (gaussianReal 0 1) t (fun _ : A ↦ 0) q₂))
    R₁ R₂ δ₁ δ₂ hδ₁ hδ₂ n k)

/-- The exact two physical receiver-one stage errors of the selected books. -/
noncomputable def receiverOneCommonPhysicalError
    {A : Type u} {S : Type s} {B₁ B₂ : Type w}
    {M₂ : ℕ} [NeZero M₂]
    [Fintype A] [Fintype S] [Fintype B₁] [Fintype B₂]
    [Nonempty A] [Nonempty S]
    [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace B₁] [MeasurableSpace B₂]
    [MeasurableSingletonClass A] [MeasurableSingletonClass S]
    [MeasurableSingletonClass B₁] [MeasurableSingletonClass B₂]
    (p : PMF A) (q : PMF S) (s : A → ℝ) (t : S → ℝ)
    (q₁ : ℝ → B₁) (hq₁ : Measurable q₁) (q₂ : ℝ → B₂) (hq₂ : Measurable q₂)
    (R₁ R₂ δ₁ δ₂ : ℝ) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (n : ℕ) : ℝ :=
  GaussianZ.LayeredAchievability.ReceiverTwoResidual.noisyAverageError
    (((GaussianZ.FiniteCode.uniformMessageLaw (dmcMessageCount R₂ n)).prod
      (stdGaussian (GaussianZ.FiniteCode.Block n))).map
        (fun z : Fin (dmcMessageCount R₂ n) × GaussianZ.FiniteCode.Block n ↦
          receiverOneCommonPrivateBook p q s t q₁ q₂ R₁ R₂ δ₁ δ₂ hδ₁ hδ₂ n z.1 + z.2))
    (receiverOneCommonCloudBook p q s t q₁ q₂ R₁ R₂ δ₁ δ₂ hδ₁ hδ₂ n)
    (receiverOneCommonDecoders p q s t q₁ hq₁ q₂ hq₂ R₁ R₂ δ₁ δ₂ hδ₁ hδ₂ M₂ n).cloud₁ +
  GaussianZ.LayeredAchievability.ReceiverTwoResidual.noisyAverageError
    (stdGaussian (GaussianZ.FiniteCode.Block n))
    (receiverOneCommonPrivateBook p q s t q₁ q₂ R₁ R₂ δ₁ δ₂ hδ₁ hδ₂ n)
    (receiverOneCommonDecoders p q s t q₁ hq₁ q₂ hq₂ R₁ R₂ δ₁ δ₂ hδ₁ hδ₂ M₂ n).private₁

/-- The DMC error and the two physical stage errors are the same real number. -/
lemma commonInformationCodeError_eq_receiverOneCommonPhysicalError
    {A : Type u} {S : Type s} {B₁ B₂ : Type w}
    {M₂ : ℕ} [NeZero M₂]
    [Fintype A] [Fintype S] [Fintype B₁] [Fintype B₂]
    [Nonempty A] [Nonempty S]
    [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace B₁] [MeasurableSpace B₂]
    [MeasurableSingletonClass A] [MeasurableSingletonClass S]
    [MeasurableSingletonClass B₁] [MeasurableSingletonClass B₂]
    (p : PMF A) (q : PMF S) (s : A → ℝ) (t : S → ℝ)
    (q₁ : ℝ → B₁) (hq₁ : Measurable q₁) (q₂ : ℝ → B₂) (hq₂ : Measurable q₂)
    (R₁ R₂ δ₁ δ₂ : ℝ) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (n : ℕ) :
    commonInformationCodeError p q
      (Function.uncurry (mixedAdditiveChannel (gaussianReal 0 1) s t q₁))
      (Function.uncurry (mixedAdditiveChannel (gaussianReal 0 1) t (fun _ : A ↦ 0) q₂))
      R₁ R₂ δ₁ δ₂ hδ₁ hδ₂ n =
      receiverOneCommonPhysicalError (M₂ := M₂) p q s t q₁ hq₁ q₂ hq₂
        R₁ R₂ δ₁ δ₂ hδ₁ hδ₂ n := by
  apply commonMixedRealError_receiverOne_noisyAverageError
    (M := dmcMessageCount R₁ n) (N := dmcMessageCount R₂ n)
    n s t q₁ hq₁ t q₂ hq₂ p q

/-- **Receiver-one strict-rate real-block component.** One common pair of
finite selected real books and its measurable ordered-SIC decoders attains any
nonnegative rates strictly below the two effective finite-input AWGN mutual
informations. Receiver two, fine-quantizer limits and power are not included. -/
lemma commonInformationCode_achieves_receiverOne_realBlock
    {A : Type u} {S : Type s} {B₁ B₂ : Type w}
    {M₂ : ℕ} [NeZero M₂]
    [Fintype A] [Fintype S] [Fintype B₁] [Fintype B₂]
    [Nonempty A] [Nonempty S]
    [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace B₁] [MeasurableSpace B₂]
    [MeasurableSingletonClass A] [MeasurableSingletonClass S]
    [MeasurableSingletonClass B₁] [MeasurableSingletonClass B₂]
    (p : PMF A) (q : PMF S) (s : A → ℝ) (t : S → ℝ)
    (q₁ : ℝ → B₁) (hq₁ : Measurable q₁) (q₂ : ℝ → B₂) (hq₂ : Measurable q₂)
    {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (hRI₁ : R₁ < dmcMutualInformation p (fun a ↦ q.bind (fun u ↦
      mixedAdditiveChannel (gaussianReal 0 1) s t q₁ a u)))
    (hRI₂ : R₂ < dmcMutualInformation q (fun u ↦ p.bind (fun a ↦
      mixedAdditiveChannel (gaussianReal 0 1) t (fun _ : A ↦ 0) q₂ u a))) :
    Tendsto (fun n ↦ Real.log (dmcMessageCount R₁ n) / (n : ℝ)) atTop (nhds R₁) ∧
    Tendsto (fun n ↦ Real.log (dmcMessageCount R₂ n) / (n : ℝ)) atTop (nhds R₂) ∧
    Tendsto (fun n ↦ receiverOneCommonPhysicalError (M₂ := M₂) p q s t q₁ hq₁ q₂ hq₂
      R₁ R₂
      ((dmcMutualInformation p (fun a ↦ q.bind (fun u ↦
        mixedAdditiveChannel (gaussianReal 0 1) s t q₁ a u)) - R₁) / 2)
      ((dmcMutualInformation q (fun u ↦ p.bind (fun a ↦
        mixedAdditiveChannel (gaussianReal 0 1) t (fun _ : A ↦ 0) q₂ u a)) - R₂) / 2)
      (by linarith) (by linarith) n) atTop (nhds 0) := by
  have h := commonInformationCode_achieves_below_mutualInformation p q
    (Function.uncurry (mixedAdditiveChannel (gaussianReal 0 1) s t q₁))
    (Function.uncurry (mixedAdditiveChannel (gaussianReal 0 1) t (fun _ : A ↦ 0) q₂))
    hR₁ hR₂ hRI₁ hRI₂
  refine ⟨h.1, h.2.1, ?_⟩
  apply h.2.2.congr'
  exact Eventually.of_forall fun n ↦
    commonInformationCodeError_eq_receiverOneCommonPhysicalError (M₂ := M₂)
      p q s t q₁ hq₁ q₂ hq₂ R₁ R₂ _ _ _ _ n

end
end GaussianZ.FiniteDMC

#print axioms GaussianZ.FiniteDMC.commonInformationCodeError_eq_receiverOneCommonPhysicalError
#print axioms GaussianZ.FiniteDMC.commonInformationCode_achieves_receiverOne_realBlock
#print axioms GaussianZ.FiniteDMC.mixedAverageThresholdError_toReal_mixedAdditiveChannel
#print axioms GaussianZ.FiniteDMC.pairChannelPMF_realAdditiveChannel
#print axioms GaussianZ.FiniteDMC.pairChannelPMF_realAdditiveChannel_eq
#print axioms GaussianZ.FiniteDMC.mixedAverageThresholdError_toReal_realBlock
#print axioms GaussianZ.FiniteDMC.commonMixedRealError_receiverOne_noisyAverageError
