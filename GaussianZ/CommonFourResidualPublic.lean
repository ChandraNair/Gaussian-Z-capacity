import GaussianZ.CommonPhysicalAssembly
import GaussianZ.CommonFourResidualPhysical

/-!
# Exact public physical errors for the common four-residual selection

The selected books in this file are arbitrary finite physical books. The
threshold comparisons use their drawing laws, while every public error is the
probability under the independent-message Gaussian `codingLaw`.
-/

namespace GaussianZ.LayeredAchievability.CommonFourResidualPublic

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal InnerProductSpace
open GaussianZ GaussianZ.FiniteCode GaussianZ.FiniteCode.FiniteTwoUserBlockCode
open GaussianZ.PositiveRateBase GaussianZ.LayeredAchievability
open GaussianZ.LayeredAchievability.ReceiverOneAWGN
open GaussianZ.LayeredAchievability.ReceiverTwoResidual
open GaussianZ.LayeredAchievability.ExpectedResidualAssembly
open GaussianZ.FiniteDMC GaussianZ.GaussianEnsemble.PowerSelection

universe u s t w

/-- The four measurable threshold decoders attached to one selected triple.
The private-stage cloud embedding is zero, and receiver two uses the required
scalar multiples of the same sender-one books. -/
noncomputable def selectedThresholdDecoders
    {A : Type u} {S : Type s} {U : Type t}
    {B₁ B₂ B₃ B₄ : Type w} {Mc Mp M₂ n : ℕ}
    [NeZero Mc] [NeZero Mp] [NeZero M₂]
    [Fintype A] [Fintype S] [Fintype U]
    [Fintype B₁] [MeasurableSpace B₁] [MeasurableSingletonClass B₁]
    [Fintype B₂] [MeasurableSpace B₂] [MeasurableSingletonClass B₂]
    [Fintype B₃] [MeasurableSpace B₃] [MeasurableSingletonClass B₃]
    [Fintype B₄] [MeasurableSpace B₄] [MeasurableSingletonClass B₄]
    (a : ℝ) (cloud : A → Block n) (priv : S → Block n) (two : U → Block n)
    (q₁ : Block n → B₁) (q₂ : Block n → B₂)
    (q₃ : Block n → B₃) (q₄ : Block n → B₄)
    (hq₁ : Measurable q₁) (hq₂ : Measurable q₂)
    (hq₃ : Measurable q₃) (hq₄ : Measurable q₄)
    (P : PMF A) (Q : PMF S) (T : PMF U)
    (r₁ r₂ r₃ r₄ : ℝ≥0)
    (c : Fin Mc → A) (d : Fin Mp → S) (e : Fin M₂ → U) :
    LayeredDecoders Mc Mp M₂ n where
  cloud₁ := fun y ↦ thresholdDecoder c
    (mixtureChannel Q (mixedAdditiveChannel (stdGaussian (Block n)) cloud priv q₁))
    (outputPMF P (mixtureChannel Q
      (mixedAdditiveChannel (stdGaussian (Block n)) cloud priv q₁))) r₁ (q₁ y)
  private₁ := fun y ↦ thresholdDecoder d
    (mixtureChannel P (mixedAdditiveChannel (stdGaussian (Block n)) priv
      (fun _ : A ↦ 0) q₂))
    (outputPMF Q (mixtureChannel P (mixedAdditiveChannel (stdGaussian (Block n)) priv
      (fun _ : A ↦ 0) q₂))) r₂ (q₂ y)
  cloud₂ := fun y ↦ thresholdDecoder c
    (mixtureChannel (pairPMF Q T) (pairContextChannel
      (tripleAdditiveChannel (stdGaussian (Block n)) (fun x ↦ a • cloud x)
        (fun x ↦ a • priv x) two q₃)))
    (outputPMF P (mixtureChannel (pairPMF Q T) (pairContextChannel
      (tripleAdditiveChannel (stdGaussian (Block n)) (fun x ↦ a • cloud x)
        (fun x ↦ a • priv x) two q₃)))) r₃ (q₃ y)
  message₂ := fun y ↦ thresholdDecoder e
    (mixtureChannel Q (mixedAdditiveChannel (stdGaussian (Block n)) two
      (fun x ↦ a • priv x) q₄))
    (outputPMF T (mixtureChannel Q (mixedAdditiveChannel (stdGaussian (Block n)) two
      (fun x ↦ a • priv x) q₄))) r₄ (q₄ y)
  cloud₁_measurable := measurable_quantizedThresholdDecoder P _ _ _ q₁
    hq₁
  private₁_measurable := measurable_quantizedThresholdDecoder Q _ _ _ q₂
    hq₂
  cloud₂_measurable := measurable_quantizedThresholdDecoder P _ _ _ q₃
    hq₃
  message₂_measurable := measurable_quantizedThresholdDecoder T _ _ _ q₄
    hq₄


/-- The first selected mixed physical error is definitionally the public
receiver-one cloud residual probability. -/
lemma mixedPhysicalError_eq_receiverOneCloudError
    {A : Type u} {S : Type s} {U : Type t}
    {B₁ B₂ B₃ B₄ : Type w} {Mc Mp M₂ n : ℕ}
    [NeZero Mc] [NeZero Mp] [NeZero M₂]
    [Fintype A] [Fintype S] [Fintype U]
    [Fintype B₁] [MeasurableSpace B₁] [MeasurableSingletonClass B₁]
    [Fintype B₂] [MeasurableSpace B₂] [MeasurableSingletonClass B₂]
    [Fintype B₃] [MeasurableSpace B₃] [MeasurableSingletonClass B₃]
    [Fintype B₄] [MeasurableSpace B₄] [MeasurableSingletonClass B₄]
    (a : ℝ) (cloud : A → Block n) (priv : S → Block n) (two : U → Block n)
    (q₁ : Block n → B₁) (q₂ : Block n → B₂)
    (q₃ : Block n → B₃) (q₄ : Block n → B₄)
    (hq₁ : Measurable q₁) (hq₂ : Measurable q₂)
    (hq₃ : Measurable q₃) (hq₄ : Measurable q₄)
    (P : PMF A) (Q : PMF S) (T : PMF U)
    (r₁ r₂ r₃ r₄ : ℝ≥0)
    (c : Fin Mc → A) (d : Fin Mp → S) (e : Fin M₂ → U) :
    mixedAdditivePhysicalError (stdGaussian (Block n)) cloud priv q₁ P Q r₁ c d =
      (codingLaw (Mc * Mp) M₂ n).real
        (receiverOneCloudError
          (selectedThresholdDecoders a cloud priv two q₁ q₂ q₃ q₄ hq₁ hq₂ hq₃ hq₄
            P Q T r₁ r₂ r₃ r₄ c d e)
          (fun m ↦ cloud (c m)) (fun k ↦ priv (d k))) := by
  rw [receiverOneCloudError_eq_noisyAverageError]
  rfl


/-- The zero-cloud instance in the common selection is exactly the public
known-cloud private residual probability, not an extra cloud estimate. -/
lemma mixedPhysicalError_eq_receiverOnePrivateResidualError
    {A : Type u} {S : Type s} {U : Type t}
    {B₁ B₂ B₃ B₄ : Type w} {Mc Mp M₂ n : ℕ}
    [NeZero Mc] [NeZero Mp] [NeZero M₂]
    [Fintype A] [Fintype S] [Fintype U]
    [Fintype B₁] [MeasurableSpace B₁] [MeasurableSingletonClass B₁]
    [Fintype B₂] [MeasurableSpace B₂] [MeasurableSingletonClass B₂]
    [Fintype B₃] [MeasurableSpace B₃] [MeasurableSingletonClass B₃]
    [Fintype B₄] [MeasurableSpace B₄] [MeasurableSingletonClass B₄]
    (a : ℝ) (cloud : A → Block n) (priv : S → Block n) (two : U → Block n)
    (q₁ : Block n → B₁) (q₂ : Block n → B₂)
    (q₃ : Block n → B₃) (q₄ : Block n → B₄)
    (hq₁ : Measurable q₁) (hq₂ : Measurable q₂)
    (hq₃ : Measurable q₃) (hq₄ : Measurable q₄)
    (P : PMF A) (Q : PMF S) (T : PMF U)
    (r₁ r₂ r₃ r₄ : ℝ≥0)
    (c : Fin Mc → A) (d : Fin Mp → S) (e : Fin M₂ → U) :
    mixedAdditivePhysicalError (stdGaussian (Block n)) priv (fun _ : A ↦ 0) q₂
      Q P r₂ d c =
      (codingLaw (Mc * Mp) M₂ n).real
        (receiverOnePrivateResidualError
          (selectedThresholdDecoders a cloud priv two q₁ q₂ q₃ q₄ hq₁ hq₂ hq₃ hq₄
            P Q T r₁ r₂ r₃ r₄ c d e) (fun k ↦ priv (d k))) := by
  rw [receiverOnePrivateResidualError_eq_noisyAverageError]
  unfold mixedAdditivePhysicalError
  have hmap : (((uniformMessageLaw Mc).prod (stdGaussian (Block n))).map
      (fun z : Fin Mc × Block n ↦ (0 : Block n) + z.2)) = stdGaussian (Block n) := by
    simp only [zero_add]
    simpa only [measure_univ, one_smul] using
      (Measure.map_snd_prod (μ := uniformMessageLaw Mc) (ν := stdGaussian (Block n)))
  rw [hmap]
  rfl


/-- Receiver two's exact selected-private/selected-sender-two/Gaussian mixture
is the pair-context physical error used by the common selection. -/
lemma pairMixedPhysicalError_eq_receiverTwoCloudError
    {A : Type u} {S : Type s} {U : Type t}
    {B₁ B₂ B₃ B₄ : Type w} {Mc Mp M₂ n : ℕ}
    [NeZero Mc] [NeZero Mp] [NeZero M₂]
    [Fintype A] [Fintype S] [Fintype U]
    [Fintype B₁] [MeasurableSpace B₁] [MeasurableSingletonClass B₁]
    [Fintype B₂] [MeasurableSpace B₂] [MeasurableSingletonClass B₂]
    [Fintype B₃] [MeasurableSpace B₃] [MeasurableSingletonClass B₃]
    [Fintype B₄] [MeasurableSpace B₄] [MeasurableSingletonClass B₄]
    (a : ℝ) (cloud : A → Block n) (priv : S → Block n) (two : U → Block n)
    (q₁ : Block n → B₁) (q₂ : Block n → B₂)
    (q₃ : Block n → B₃) (q₄ : Block n → B₄)
    (hq₁ : Measurable q₁) (hq₂ : Measurable q₂)
    (hq₃ : Measurable q₃) (hq₄ : Measurable q₄)
    (P : PMF A) (Q : PMF S) (T : PMF U)
    (r₁ r₂ r₃ r₄ : ℝ≥0)
    (c : Fin Mc → A) (d : Fin Mp → S) (e : Fin M₂ → U) :
    pairMixedAdditivePhysicalError (stdGaussian (Block n))
      (fun x ↦ a • cloud x) (fun x ↦ a • priv x) two q₃ P Q T r₃ c d e =
      (codingLaw (Mc * Mp) M₂ n).real
        (receiverTwoCloudError a
          (selectedThresholdDecoders a cloud priv two q₁ q₂ q₃ q₄ hq₁ hq₂ hq₃ hq₄
            P Q T r₁ r₂ r₃ r₄ c d e)
          (fun m ↦ cloud (c m)) (fun k ↦ priv (d k)) (fun j ↦ two (e j))) := by
  rw [receiverTwoCloudError_eq_noisyAverageError]
  unfold pairMixedAdditivePhysicalError cloudInterferenceLaw
  have hmap : (((uniformMessageLaw Mp).prod
      ((uniformMessageLaw M₂).prod (stdGaussian (Block n)))).map
      (fun z : Fin Mp × (Fin M₂ × Block n) ↦
        a • priv (d z.1) + (two (e z.2.1) + z.2.2))) =
      (((uniformMessageLaw Mp).prod
      ((uniformMessageLaw M₂).prod (stdGaussian (Block n)))).map
      (fun z : Fin Mp × (Fin M₂ × Block n) ↦
        a • priv (d z.1) + two (e z.2.1) + z.2.2)) := by
    congr 1
    funext z
    simp only [add_assoc]
  rw [hmap]
  rfl


/-- Sender two's selected mixed physical error is its public residual
probability under the true private interference. -/
lemma mixedPhysicalError_eq_receiverTwoMessageResidualError
    {A : Type u} {S : Type s} {U : Type t}
    {B₁ B₂ B₃ B₄ : Type w} {Mc Mp M₂ n : ℕ}
    [NeZero Mc] [NeZero Mp] [NeZero M₂]
    [Fintype A] [Fintype S] [Fintype U]
    [Fintype B₁] [MeasurableSpace B₁] [MeasurableSingletonClass B₁]
    [Fintype B₂] [MeasurableSpace B₂] [MeasurableSingletonClass B₂]
    [Fintype B₃] [MeasurableSpace B₃] [MeasurableSingletonClass B₃]
    [Fintype B₄] [MeasurableSpace B₄] [MeasurableSingletonClass B₄]
    (a : ℝ) (cloud : A → Block n) (priv : S → Block n) (two : U → Block n)
    (q₁ : Block n → B₁) (q₂ : Block n → B₂)
    (q₃ : Block n → B₃) (q₄ : Block n → B₄)
    (hq₁ : Measurable q₁) (hq₂ : Measurable q₂)
    (hq₃ : Measurable q₃) (hq₄ : Measurable q₄)
    (P : PMF A) (Q : PMF S) (T : PMF U)
    (r₁ r₂ r₃ r₄ : ℝ≥0)
    (c : Fin Mc → A) (d : Fin Mp → S) (e : Fin M₂ → U) :
    mixedAdditivePhysicalError (stdGaussian (Block n)) two (fun x ↦ a • priv x) q₄
      T Q r₄ e d =
      (codingLaw (Mc * Mp) M₂ n).real
        (receiverTwoMessageResidualError a
          (selectedThresholdDecoders a cloud priv two q₁ q₂ q₃ q₄ hq₁ hq₂ hq₃ hq₄
            P Q T r₁ r₂ r₃ r₄ c d e)
          (fun k ↦ priv (d k)) (fun j ↦ two (e j))) := by
  rw [receiverTwoMessageResidualError_eq_noisyAverageError]
  rfl


/-- **Common selection directly in the public coding semantics.** One triple
of finite physical books and one layered decoder package bounds all four true
`codingLaw` residual probabilities by the four drawing-law threshold bounds. -/
lemma exists_common_triple_four_publicError_le
    {A : Type u} {S : Type s} {U : Type t}
    {B₁ B₂ B₃ B₄ : Type w} {Mc Mp M₂ n : ℕ}
    [NeZero Mc] [NeZero Mp] [NeZero M₂]
    [Fintype A] [Fintype S] [Fintype U] [Nonempty A] [Nonempty S] [Nonempty U]
    [Fintype B₁] [MeasurableSpace B₁] [MeasurableSingletonClass B₁]
    [Fintype B₂] [MeasurableSpace B₂] [MeasurableSingletonClass B₂]
    [Fintype B₃] [MeasurableSpace B₃] [MeasurableSingletonClass B₃]
    [Fintype B₄] [MeasurableSpace B₄] [MeasurableSingletonClass B₄]
    (a : ℝ) (cloud : A → Block n) (priv : S → Block n) (two : U → Block n)
    (q₁ : Block n → B₁) (q₂ : Block n → B₂)
    (q₃ : Block n → B₃) (q₄ : Block n → B₄)
    (hq₁ : Measurable q₁) (hq₂ : Measurable q₂)
    (hq₃ : Measurable q₃) (hq₄ : Measurable q₄)
    (P : PMF A) (Q : PMF S) (T : PMF U)
    {r₁ r₂ r₃ r₄ : ℝ≥0} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hr₃ : 0 < r₃) (hr₄ : 0 < r₄) :
    ∃ (c : Fin Mc → A) (d : Fin Mp → S) (e : Fin M₂ → U),
      (codingLaw (Mc * Mp) M₂ n).real
          (receiverOneCloudError
            (selectedThresholdDecoders a cloud priv two q₁ q₂ q₃ q₄ hq₁ hq₂ hq₃ hq₄
              P Q T r₁ r₂ r₃ r₄ c d e)
            (fun m ↦ cloud (c m)) (fun k ↦ priv (d k))) +
        (codingLaw (Mc * Mp) M₂ n).real
          (receiverOnePrivateResidualError
            (selectedThresholdDecoders a cloud priv two q₁ q₂ q₃ q₄ hq₁ hq₂ hq₃ hq₄
              P Q T r₁ r₂ r₃ r₄ c d e) (fun k ↦ priv (d k))) +
        (codingLaw (Mc * Mp) M₂ n).real
          (receiverTwoCloudError a
            (selectedThresholdDecoders a cloud priv two q₁ q₂ q₃ q₄ hq₁ hq₂ hq₃ hq₄
              P Q T r₁ r₂ r₃ r₄ c d e)
            (fun m ↦ cloud (c m)) (fun k ↦ priv (d k)) (fun j ↦ two (e j))) +
        (codingLaw (Mc * Mp) M₂ n).real
          (receiverTwoMessageResidualError a
            (selectedThresholdDecoders a cloud priv two q₁ q₂ q₃ q₄ hq₁ hq₂ hq₃ hq₄
              P Q T r₁ r₂ r₃ r₄ c d e)
            (fun k ↦ priv (d k)) (fun j ↦ two (e j))) ≤
      ((trueThresholdMass P (mixtureChannel Q
        (mixedAdditiveChannel (stdGaussian (Block n)) cloud priv q₁)) r₁).toReal +
        ((Mc - 1 : ℕ) : ℝ) * (r₁ : ℝ)⁻¹) +
      ((trueThresholdMass Q (mixtureChannel P
        (mixedAdditiveChannel (stdGaussian (Block n)) priv (fun _ : A ↦ 0) q₂)) r₂).toReal +
        ((Mp - 1 : ℕ) : ℝ) * (r₂ : ℝ)⁻¹) +
      ((trueThresholdMass P (mixtureChannel (pairPMF Q T) (pairContextChannel
        (tripleAdditiveChannel (stdGaussian (Block n)) (fun x ↦ a • cloud x)
          (fun x ↦ a • priv x) two q₃))) r₃).toReal +
        ((Mc - 1 : ℕ) : ℝ) * (r₃ : ℝ)⁻¹) +
      ((trueThresholdMass T (mixtureChannel Q
        (mixedAdditiveChannel (stdGaussian (Block n)) two (fun x ↦ a • priv x) q₄)) r₄).toReal +
        ((M₂ - 1 : ℕ) : ℝ) * (r₄ : ℝ)⁻¹) := by
  obtain ⟨c, d, e, h⟩ := exists_common_triple_four_mixedAdditivePhysicalError_le
    (Mc := Mc) (Mp := Mp) (M₂ := M₂)
    (stdGaussian (Block n)) (stdGaussian (Block n))
    (stdGaussian (Block n)) (stdGaussian (Block n))
    cloud priv q₁ hq₁ priv (fun _ : A ↦ 0) q₂ hq₂
    (fun x ↦ a • cloud x) (fun x ↦ a • priv x) two q₃ hq₃
    two (fun x ↦ a • priv x) q₄ hq₄ P Q T hr₁ hr₂ hr₃ hr₄
  refine ⟨c, d, e, ?_⟩
  rw [mixedPhysicalError_eq_receiverOneCloudError a cloud priv two q₁ q₂ q₃ q₄
      hq₁ hq₂ hq₃ hq₄ P Q T r₁ r₂ r₃ r₄ c d e,
    mixedPhysicalError_eq_receiverOnePrivateResidualError a cloud priv two q₁ q₂ q₃ q₄
      hq₁ hq₂ hq₃ hq₄ P Q T r₁ r₂ r₃ r₄ c d e,
    pairMixedPhysicalError_eq_receiverTwoCloudError a cloud priv two q₁ q₂ q₃ q₄
      hq₁ hq₂ hq₃ hq₄ P Q T r₁ r₂ r₃ r₄ c d e,
    mixedPhysicalError_eq_receiverTwoMessageResidualError a cloud priv two q₁ q₂ q₃ q₄
      hq₁ hq₂ hq₃ hq₄ P Q T r₁ r₂ r₃ r₄ c d e] at h
  exact h


/-- Memoryless scalar two-context AWGN is exactly the real-block additive
channel used by the public receiver-two physical experiment. -/
lemma tripleChannelPMF_realAdditiveChannel
    {A : Type u} {S : Type s} {U : Type t} {B : Type w}
    [Fintype A] [Fintype S] [Fintype U] [Fintype B]
    [MeasurableSpace B] [MeasurableSingletonClass B]
    (n : ℕ) (cloud : A → ℝ) (priv : S → ℝ) (two : U → ℝ)
    (q : ℝ → B) (hq : Measurable q)
    (x : Fin n → A) (d : Fin n → S) (e : Fin n → U) :
    tripleChannelPMF n (fun z ↦ tripleAdditiveChannel (gaussianReal 0 1)
      cloud priv two q z.1 z.2.1 z.2.2) x d e =
      tripleAdditiveChannel (stdGaussian (Block n))
        (realBlockEmbedding cloud) (realBlockEmbedding priv) (realBlockEmbedding two)
        (realBlockQuantizer q) x d e := by
  classical
  apply PMF.toMeasure_injective
  let f : Fin n → ℝ → B := fun i z ↦
    q (cloud (x i) + (priv (d i) + (two (e i) + z)))
  have hf (i : Fin n) : Measurable (f i) :=
    hq.comp (measurable_const.add (measurable_const.add
      (measurable_const.add measurable_id)))
  change (piPMF (fun i ↦ tripleAdditiveChannel (gaussianReal 0 1)
    cloud priv two q (x i) (d i) (e i))).toMeasure = _
  rw [piPMF_toMeasure]
  simp_rw [tripleAdditiveChannel_toMeasure]
  rw [← map_pi_eq_stdGaussian]
  have hout : Measurable (fun z : Block n ↦
      realBlockQuantizer q (realBlockEmbedding cloud x +
        (realBlockEmbedding priv d + (realBlockEmbedding two e + z)))) := by
    exact (measurable_realBlockQuantizer q hq).comp
      (measurable_const.add (measurable_const.add
        (measurable_const.add measurable_id)))
  rw [Measure.map_map hout (WithLp.measurable_toLp 2 (Fin n → ℝ))]
  have hcomp : (fun z : Block n ↦
      realBlockQuantizer q (realBlockEmbedding cloud x +
        (realBlockEmbedding priv d + (realBlockEmbedding two e + z)))) ∘
      (WithLp.toLp 2 : (Fin n → ℝ) → Block n) =
      (fun z i ↦ f i (z i)) := by
    funext z i
    rfl
  rw [hcomp]
  exact (Measure.pi_map_pi (f := f) (fun i ↦ (hf i).aemeasurable)).symm

/-- Function-level form of the real-block/memoryless two-context identity. -/
lemma tripleChannelPMF_realAdditiveChannel_eq
    {A : Type u} {S : Type s} {U : Type t} {B : Type w}
    [Fintype A] [Fintype S] [Fintype U] [Fintype B]
    [MeasurableSpace B] [MeasurableSingletonClass B]
    (n : ℕ) (cloud : A → ℝ) (priv : S → ℝ) (two : U → ℝ)
    (q : ℝ → B) (hq : Measurable q) :
    tripleChannelPMF n (fun z ↦ tripleAdditiveChannel (gaussianReal 0 1)
      cloud priv two q z.1 z.2.1 z.2.2) =
      tripleAdditiveChannel (stdGaussian (Block n))
        (realBlockEmbedding cloud) (realBlockEmbedding priv) (realBlockEmbedding two)
        (realBlockQuantizer q) := by
  funext x d e
  exact tripleChannelPMF_realAdditiveChannel n cloud priv two q hq x d e


@[simp] lemma realBlockEmbedding_zero {A : Type u} {n : ℕ} (x : Fin n → A) :
    realBlockEmbedding (fun _ : A ↦ (0 : ℝ)) x = 0 := by
  ext i
  rfl

lemma realBlockEmbedding_smul {A : Type u} {n : ℕ} (a : ℝ) (cloud : A → ℝ)
    (x : Fin n → A) :
    realBlockEmbedding (fun z ↦ a * cloud z) x = a • realBlockEmbedding cloud x := by
  ext i
  rfl


/-- Scalar-input/block-codeword specialization of the selected decoder. -/
noncomputable def scalarSelectedThresholdDecoders
    {X : Type u} {S : Type s} {U : Type t}
    {Y₁ Y₂ Y₃ Y₄ : Type w} {Mc Mp M₂ n : ℕ}
    [NeZero Mc] [NeZero Mp] [NeZero M₂]
    [Fintype X] [Fintype S] [Fintype U]
    [Fintype Y₁] [MeasurableSpace Y₁] [MeasurableSingletonClass Y₁]
    [Fintype Y₂] [MeasurableSpace Y₂] [MeasurableSingletonClass Y₂]
    [Fintype Y₃] [MeasurableSpace Y₃] [MeasurableSingletonClass Y₃]
    [Fintype Y₄] [MeasurableSpace Y₄] [MeasurableSingletonClass Y₄]
    (a : ℝ) (cloud : X → ℝ) (priv : S → ℝ) (two : U → ℝ)
    (q₁ : ℝ → Y₁) (q₂ : ℝ → Y₂) (q₃ : ℝ → Y₃) (q₄ : ℝ → Y₄)
    (hq₁ : Measurable q₁) (hq₂ : Measurable q₂)
    (hq₃ : Measurable q₃) (hq₄ : Measurable q₄)
    (P : PMF X) (Q : PMF S) (T : PMF U) (r₁ r₂ r₃ r₄ : ℝ≥0)
    (c : Fin Mc → Fin n → X) (d : Fin Mp → Fin n → S)
    (e : Fin M₂ → Fin n → U) : LayeredDecoders Mc Mp M₂ n :=
  selectedThresholdDecoders a (realBlockEmbedding cloud) (realBlockEmbedding priv)
    (realBlockEmbedding two) (realBlockQuantizer q₁) (realBlockQuantizer q₂)
    (realBlockQuantizer q₃) (realBlockQuantizer q₄)
    (measurable_realBlockQuantizer q₁ hq₁) (measurable_realBlockQuantizer q₂ hq₂)
    (measurable_realBlockQuantizer q₃ hq₃) (measurable_realBlockQuantizer q₄ hq₄)
    (codewordPMF n P) (codewordPMF n Q) (codewordPMF n T) r₁ r₂ r₃ r₄ c d e



@[simp] lemma realBlockEmbedding_zero_fun {A : Type u} {n : ℕ} :
    (realBlockEmbedding (n := n) (fun _ : A ↦ (0 : ℝ))) = (fun _ ↦ 0) := by
  funext x
  exact realBlockEmbedding_zero x

lemma realBlockEmbedding_smul_fun {A : Type u} {n : ℕ} (a : ℝ) (cloud : A → ℝ) :
    realBlockEmbedding (n := n) (fun z ↦ a * cloud z) =
      (fun x ↦ a • realBlockEmbedding cloud x) := by
  funext x
  exact realBlockEmbedding_smul a cloud x


/-- Coordinate second moment of a scalar-embedded finite codeword. -/
lemma norm_sq_realBlockEmbedding {A : Type u} {n : ℕ} (cloud : A → ℝ)
    (x : Fin n → A) :
    ‖realBlockEmbedding cloud x‖ ^ 2 = ∑ i, (cloud (x i)) ^ 2 := by
  unfold realBlockEmbedding
  simpa only [WithLp.ofLp_toLp] using
    (EuclideanSpace.real_norm_sq_eq
      (WithLp.toLp 2 (fun i ↦ cloud (x i)) : Block n))

/-- Exact empirical book energy used by the public expected-power assembly. -/
lemma bookEnergy_realBlockEmbedding {A : Type u} {M n : ℕ} [NeZero M]
    (cloud : A → ℝ) (c : Fin M → Fin n → A) :
    bookEnergy (fun m ↦ realBlockEmbedding cloud (c m)) =
      (M : ℝ)⁻¹ * ∑ m, ∑ i, (cloud (c m i)) ^ 2 := by
  unfold bookEnergy
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  exact norm_sq_realBlockEmbedding cloud (c m)

/-- **Scalar memoryless form of the common public physical selection.** The
majorants are exactly those of the finite-block information-variance theorem;
the left side consists only of the four public physical residual errors. -/
lemma exists_common_triple_pairChannel_publicError_le
    {X : Type u} {S : Type s} {U : Type t}
    {Y₁ Y₂ Y₃ Y₄ : Type w} {Mc Mp M₂ n : ℕ}
    [NeZero Mc] [NeZero Mp] [NeZero M₂]
    [Fintype X] [Fintype S] [Fintype U] [Nonempty X] [Nonempty S] [Nonempty U]
    [Fintype Y₁] [MeasurableSpace Y₁] [MeasurableSingletonClass Y₁]
    [Fintype Y₂] [MeasurableSpace Y₂] [MeasurableSingletonClass Y₂]
    [Fintype Y₃] [MeasurableSpace Y₃] [MeasurableSingletonClass Y₃]
    [Fintype Y₄] [MeasurableSpace Y₄] [MeasurableSingletonClass Y₄]
    (a : ℝ) (cloud : X → ℝ) (priv : S → ℝ) (two : U → ℝ)
    (q₁ : ℝ → Y₁) (q₂ : ℝ → Y₂) (q₃ : ℝ → Y₃) (q₄ : ℝ → Y₄)
    (hq₁ : Measurable q₁) (hq₂ : Measurable q₂)
    (hq₃ : Measurable q₃) (hq₄ : Measurable q₄)
    (P : PMF X) (Q : PMF S) (T : PMF U)
    {r₁ r₂ r₃ r₄ : ℝ≥0} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hr₃ : 0 < r₃) (hr₄ : 0 < r₄) :
    ∃ (c : Fin Mc → Fin n → X) (d : Fin Mp → Fin n → S)
      (e : Fin M₂ → Fin n → U),
      (codingLaw (Mc * Mp) M₂ n).real
          (receiverOneCloudError
            (scalarSelectedThresholdDecoders a cloud priv two q₁ q₂ q₃ q₄
              hq₁ hq₂ hq₃ hq₄ P Q T r₁ r₂ r₃ r₄ c d e)
            (fun m ↦ realBlockEmbedding cloud (c m))
            (fun k ↦ realBlockEmbedding priv (d k))) +
        (codingLaw (Mc * Mp) M₂ n).real
          (receiverOnePrivateResidualError
            (scalarSelectedThresholdDecoders a cloud priv two q₁ q₂ q₃ q₄
              hq₁ hq₂ hq₃ hq₄ P Q T r₁ r₂ r₃ r₄ c d e)
            (fun k ↦ realBlockEmbedding priv (d k))) +
        (codingLaw (Mc * Mp) M₂ n).real
          (receiverTwoCloudError a
            (scalarSelectedThresholdDecoders a cloud priv two q₁ q₂ q₃ q₄
              hq₁ hq₂ hq₃ hq₄ P Q T r₁ r₂ r₃ r₄ c d e)
            (fun m ↦ realBlockEmbedding cloud (c m))
            (fun k ↦ realBlockEmbedding priv (d k))
            (fun j ↦ realBlockEmbedding two (e j))) +
        (codingLaw (Mc * Mp) M₂ n).real
          (receiverTwoMessageResidualError a
            (scalarSelectedThresholdDecoders a cloud priv two q₁ q₂ q₃ q₄
              hq₁ hq₂ hq₃ hq₄ P Q T r₁ r₂ r₃ r₄ c d e)
            (fun k ↦ realBlockEmbedding priv (d k))
            (fun j ↦ realBlockEmbedding two (e j))) ≤
      ((trueThresholdMass (codewordPMF n P) (mixtureChannel (codewordPMF n Q)
        (pairChannelPMF n (Function.uncurry
          (mixedAdditiveChannel (gaussianReal 0 1) cloud priv q₁)))) r₁).toReal +
        ((Mc - 1 : ℕ) : ℝ) * (r₁ : ℝ)⁻¹) +
      ((trueThresholdMass (codewordPMF n Q) (mixtureChannel (codewordPMF n P)
        (pairChannelPMF n (Function.uncurry
          (mixedAdditiveChannel (gaussianReal 0 1) priv (fun _ : X ↦ 0) q₂)))) r₂).toReal +
        ((Mp - 1 : ℕ) : ℝ) * (r₂ : ℝ)⁻¹) +
      ((trueThresholdMass (codewordPMF n P)
        (mixtureChannel (pairPMF (codewordPMF n Q) (codewordPMF n T))
          (pairContextChannel (tripleChannelPMF n (fun z ↦
            tripleAdditiveChannel (gaussianReal 0 1) (fun x ↦ a * cloud x)
              (fun x ↦ a * priv x) two q₃ z.1 z.2.1 z.2.2)))) r₃).toReal +
        ((Mc - 1 : ℕ) : ℝ) * (r₃ : ℝ)⁻¹) +
      ((trueThresholdMass (codewordPMF n T) (mixtureChannel (codewordPMF n Q)
        (pairChannelPMF n (Function.uncurry
          (mixedAdditiveChannel (gaussianReal 0 1) two (fun x ↦ a * priv x) q₄)))) r₄).toReal +
        ((M₂ - 1 : ℕ) : ℝ) * (r₄ : ℝ)⁻¹) := by
  obtain ⟨c, d, e, h⟩ := exists_common_triple_four_publicError_le
    (Mc := Mc) (Mp := Mp) (M₂ := M₂) a
    (realBlockEmbedding cloud) (realBlockEmbedding priv) (realBlockEmbedding two)
    (realBlockQuantizer q₁) (realBlockQuantizer q₂)
    (realBlockQuantizer q₃) (realBlockQuantizer q₄)
    (measurable_realBlockQuantizer q₁ hq₁) (measurable_realBlockQuantizer q₂ hq₂)
    (measurable_realBlockQuantizer q₃ hq₃) (measurable_realBlockQuantizer q₄ hq₄)
    (codewordPMF n P) (codewordPMF n Q) (codewordPMF n T) hr₁ hr₂ hr₃ hr₄
  have hzero : (fun _ : Fin n → X ↦ (0 : Block n)) =
      realBlockEmbedding (fun _ : X ↦ (0 : ℝ)) := by
    funext x
    exact (realBlockEmbedding_zero x).symm
  have hK₁ : mixedAdditiveChannel (stdGaussian (Block n))
      (realBlockEmbedding cloud) (realBlockEmbedding priv) (realBlockQuantizer q₁) =
      pairChannelPMF n (Function.uncurry
        (mixedAdditiveChannel (gaussianReal 0 1) cloud priv q₁)) :=
    (pairChannelPMF_realAdditiveChannel_eq n cloud priv q₁ hq₁).symm
  have hK₂ : mixedAdditiveChannel (stdGaussian (Block n))
      (realBlockEmbedding priv) (fun _ : Fin n → X ↦ 0) (realBlockQuantizer q₂) =
      pairChannelPMF n (Function.uncurry
        (mixedAdditiveChannel (gaussianReal 0 1) priv (fun _ : X ↦ 0) q₂)) := by
    rw [hzero]
    exact (pairChannelPMF_realAdditiveChannel_eq n priv (fun _ : X ↦ 0) q₂ hq₂).symm
  have hK₃ : tripleAdditiveChannel (stdGaussian (Block n))
      (fun x ↦ a • realBlockEmbedding cloud x)
      (fun x ↦ a • realBlockEmbedding priv x) (realBlockEmbedding two)
      (realBlockQuantizer q₃) =
      tripleChannelPMF n (fun z ↦ tripleAdditiveChannel (gaussianReal 0 1)
        (fun x ↦ a * cloud x) (fun x ↦ a * priv x) two q₃ z.1 z.2.1 z.2.2) := by
    simp_rw [← realBlockEmbedding_smul]
    exact (tripleChannelPMF_realAdditiveChannel_eq n (fun x ↦ a * cloud x)
      (fun x ↦ a * priv x) two q₃ hq₃).symm
  have hK₄ : mixedAdditiveChannel (stdGaussian (Block n)) (realBlockEmbedding two)
      (fun x ↦ a • realBlockEmbedding priv x) (realBlockQuantizer q₄) =
      pairChannelPMF n (Function.uncurry
        (mixedAdditiveChannel (gaussianReal 0 1) two (fun x ↦ a * priv x) q₄)) := by
    simp_rw [← realBlockEmbedding_smul]
    exact (pairChannelPMF_realAdditiveChannel_eq n two (fun x ↦ a * priv x) q₄ hq₄).symm
  rw [hK₁, hK₂, hK₃, hK₄] at h
  exact ⟨c, d, e, h⟩


/-- Four nonnegative sequences controlled by one vanishing upper bound all
vanish.  This is the precise sum-to-components step for the common selection. -/
lemma tendsto_four_components_of_sum_le
    (f₁ f₂ f₃ f₄ b : ℕ → ℝ)
    (hf₁ : ∀ n, 0 ≤ f₁ n) (hf₂ : ∀ n, 0 ≤ f₂ n)
    (hf₃ : ∀ n, 0 ≤ f₃ n) (hf₄ : ∀ n, 0 ≤ f₄ n)
    (hbound : ∀ n, f₁ n + f₂ n + f₃ n + f₄ n ≤ b n)
    (hb : Tendsto b atTop (nhds 0)) :
    Tendsto f₁ atTop (nhds 0) ∧ Tendsto f₂ atTop (nhds 0) ∧
      Tendsto f₃ atTop (nhds 0) ∧ Tendsto f₄ atTop (nhds 0) := by
  have h₁ : ∀ n, f₁ n ≤ b n := fun n ↦ by
    have h := hbound n
    have h₂ := hf₂ n
    have h₃ := hf₃ n
    have h₄ := hf₄ n
    linarith
  have h₂ : ∀ n, f₂ n ≤ b n := fun n ↦ by
    have h := hbound n
    have h₁ := hf₁ n
    have h₃ := hf₃ n
    have h₄ := hf₄ n
    linarith
  have h₃ : ∀ n, f₃ n ≤ b n := fun n ↦ by
    have h := hbound n
    have h₁ := hf₁ n
    have h₂ := hf₂ n
    have h₄ := hf₄ n
    linarith
  have h₄ : ∀ n, f₄ n ≤ b n := fun n ↦ by
    have h := hbound n
    have h₁ := hf₁ n
    have h₂ := hf₂ n
    have h₃ := hf₃ n
    linarith
  exact ⟨squeeze_zero hf₁ h₁ hb, squeeze_zero hf₂ h₂ hb,
    squeeze_zero hf₃ h₃ hb, squeeze_zero hf₄ h₄ hb⟩

/-- A vanishing common majorant for the sum of the actual public residual
probabilities gives all four error limits required by `CommonPhysicalAssembly`. -/
lemma tendsto_four_publicErrors_of_sum_le
    {Mc Mp M₂ : ℕ → ℕ} [∀ n, NeZero (Mc n)] [∀ n, NeZero (Mp n)]
    [∀ n, NeZero (M₂ n)] (a : ℝ)
    (u : ∀ n, Fin (Mc n) → Block n) (v : ∀ n, Fin (Mp n) → Block n)
    (c₂ : ∀ n, Fin (M₂ n) → Block n)
    (D : ∀ n, LayeredDecoders (Mc n) (Mp n) (M₂ n) n) (b : ℕ → ℝ)
    (hbound : ∀ n,
      (codingLaw (Mc n * Mp n) (M₂ n) n).real
          (receiverOneCloudError (D n) (u n) (v n)) +
        (codingLaw (Mc n * Mp n) (M₂ n) n).real
          (receiverOnePrivateResidualError (D n) (v n)) +
        (codingLaw (Mc n * Mp n) (M₂ n) n).real
          (receiverTwoCloudError a (D n) (u n) (v n) (c₂ n)) +
        (codingLaw (Mc n * Mp n) (M₂ n) n).real
          (receiverTwoMessageResidualError a (D n) (v n) (c₂ n)) ≤ b n)
    (hb : Tendsto b atTop (nhds 0)) :
    Tendsto (fun n ↦ (codingLaw (Mc n * Mp n) (M₂ n) n).real
        (receiverOneCloudError (D n) (u n) (v n))) atTop (nhds 0) ∧
      Tendsto (fun n ↦ (codingLaw (Mc n * Mp n) (M₂ n) n).real
        (receiverOnePrivateResidualError (D n) (v n))) atTop (nhds 0) ∧
      Tendsto (fun n ↦ (codingLaw (Mc n * Mp n) (M₂ n) n).real
        (receiverTwoCloudError a (D n) (u n) (v n) (c₂ n))) atTop (nhds 0) ∧
      Tendsto (fun n ↦ (codingLaw (Mc n * Mp n) (M₂ n) n).real
        (receiverTwoMessageResidualError a (D n) (v n) (c₂ n))) atTop (nhds 0) := by
  exact tendsto_four_components_of_sum_le _ _ _ _ b
    (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_nonneg)
    (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_nonneg) hbound hb


/-- Real-block physical transport of the finite two-context threshold error. -/
lemma pairMixedAverageThresholdError_toReal_realBlock
    {A : Type u} {S : Type s} {U : Type t} {B : Type w}
    {M N L : ℕ} [NeZero M] [NeZero N] [NeZero L]
    [Fintype A] [Fintype S] [Fintype U] [Fintype B]
    [MeasurableSpace B] [MeasurableSingletonClass B]
    (n : ℕ) (cloud : A → ℝ) (priv : S → ℝ) (two : U → ℝ)
    (q : ℝ → B) (hq : Measurable q)
    (P : PMF (Fin n → A)) (Q : PMF (Fin n → S)) (T : PMF (Fin n → U))
    (r : ℝ≥0) (c : Fin M → Fin n → A) (d : Fin N → Fin n → S)
    (e : Fin L → Fin n → U) :
    (pairMixedAverageThresholdError P Q T
      (tripleChannelPMF n (fun z ↦ tripleAdditiveChannel (gaussianReal 0 1)
        cloud priv two q z.1 z.2.1 z.2.2)) r c d e).toReal =
      pairMixedAdditivePhysicalError (stdGaussian (Block n))
        (realBlockEmbedding cloud) (realBlockEmbedding priv) (realBlockEmbedding two)
        (realBlockQuantizer q) P Q T r c d e := by
  simp_rw [tripleChannelPMF_realAdditiveChannel_eq n cloud priv two q hq]
  exact pairMixedAverageThresholdError_toReal_eq_pairMixedAdditivePhysicalError
    (stdGaussian (Block n)) (realBlockEmbedding cloud) (realBlockEmbedding priv)
    (realBlockEmbedding two) (realBlockQuantizer q)
    (measurable_realBlockQuantizer q hq) P Q T r c d e

end
end GaussianZ.LayeredAchievability.CommonFourResidualPublic

#print axioms GaussianZ.LayeredAchievability.CommonFourResidualPublic.mixedPhysicalError_eq_receiverOneCloudError
#print axioms GaussianZ.LayeredAchievability.CommonFourResidualPublic.mixedPhysicalError_eq_receiverOnePrivateResidualError
#print axioms GaussianZ.LayeredAchievability.CommonFourResidualPublic.pairMixedPhysicalError_eq_receiverTwoCloudError
#print axioms GaussianZ.LayeredAchievability.CommonFourResidualPublic.mixedPhysicalError_eq_receiverTwoMessageResidualError
#print axioms GaussianZ.LayeredAchievability.CommonFourResidualPublic.exists_common_triple_four_publicError_le
#print axioms GaussianZ.LayeredAchievability.CommonFourResidualPublic.tripleChannelPMF_realAdditiveChannel
#print axioms GaussianZ.LayeredAchievability.CommonFourResidualPublic.exists_common_triple_pairChannel_publicError_le
