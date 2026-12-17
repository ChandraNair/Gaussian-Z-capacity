import GaussianZ.CommonFourResidualPublic
import GaussianZ.CommonFourResidualInformation

/-! Transport the common finite information code to public physical errors. -/

namespace GaussianZ.LayeredAchievability.CommonFourResidualPublic

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal InnerProductSpace
open GaussianZ GaussianZ.FiniteCode GaussianZ.FiniteCode.FiniteTwoUserBlockCode
open GaussianZ.PositiveRateBase GaussianZ.LayeredAchievability
open GaussianZ.LayeredAchievability.ReceiverOneAWGN
open GaussianZ.LayeredAchievability.ReceiverTwoResidual
open GaussianZ.FiniteDMC

universe u s t w

/-- The information-theoretic finite-code error sum is exactly the sum of the
four public residual probabilities for the scalar AWGN channels. -/
lemma commonFourMixedRealError_eq_publicErrors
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
    (e : Fin M₂ → Fin n → U) :
    commonFourMixedRealError (codewordPMF n P) (codewordPMF n Q) (codewordPMF n T)
      (pairChannelPMF n (Function.uncurry
        (mixedAdditiveChannel (gaussianReal 0 1) cloud priv q₁))) r₁
      (pairChannelPMF n (Function.uncurry
        (mixedAdditiveChannel (gaussianReal 0 1) priv (fun _ : X ↦ 0) q₂))) r₂
      (tripleChannelPMF n (fun z ↦ tripleAdditiveChannel (gaussianReal 0 1)
        (fun x ↦ a * cloud x) (fun x ↦ a * priv x) two q₃ z.1 z.2.1 z.2.2)) r₃
      (pairChannelPMF n (Function.uncurry
        (mixedAdditiveChannel (gaussianReal 0 1) two (fun x ↦ a * priv x) q₄))) r₄
      c d e =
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
          (fun j ↦ realBlockEmbedding two (e j))) := by
  unfold commonFourMixedRealError
  rw [mixedAverageThresholdError_toReal_realBlock n cloud priv q₁ hq₁,
    mixedAverageThresholdError_toReal_realBlock n priv (fun _ : X ↦ 0) q₂ hq₂,
    pairMixedAverageThresholdError_toReal_realBlock n (fun x ↦ a * cloud x)
      (fun x ↦ a * priv x) two q₃ hq₃,
    mixedAverageThresholdError_toReal_realBlock n two (fun x ↦ a * priv x) q₄ hq₄]
  rw [pairChannelPMF_realAdditiveChannel_eq n cloud priv q₁ hq₁,
    pairChannelPMF_realAdditiveChannel_eq n priv (fun _ : X ↦ 0) q₂ hq₂,
    pairChannelPMF_realAdditiveChannel_eq n two (fun x ↦ a * priv x) q₄ hq₄]
  simp_rw [realBlockEmbedding_zero_fun, realBlockEmbedding_smul_fun]
  change mixedAdditivePhysicalError (stdGaussian (Block n))
      (realBlockEmbedding cloud) (realBlockEmbedding priv) (realBlockQuantizer q₁)
      (codewordPMF n P) (codewordPMF n Q) r₁ c d +
    mixedAdditivePhysicalError (stdGaussian (Block n)) (realBlockEmbedding priv)
      (fun _ : Fin n → X ↦ 0) (realBlockQuantizer q₂)
      (codewordPMF n Q) (codewordPMF n P) r₂ d c +
    pairMixedAdditivePhysicalError (stdGaussian (Block n))
      (fun x ↦ a • realBlockEmbedding cloud x) (fun x ↦ a • realBlockEmbedding priv x)
      (realBlockEmbedding two) (realBlockQuantizer q₃)
      (codewordPMF n P) (codewordPMF n Q) (codewordPMF n T) r₃ c d e +
    mixedAdditivePhysicalError (stdGaussian (Block n)) (realBlockEmbedding two)
      (fun x ↦ a • realBlockEmbedding priv x) (realBlockQuantizer q₄)
      (codewordPMF n T) (codewordPMF n Q) r₄ e d = _
  rw [mixedPhysicalError_eq_receiverOneCloudError a
      (realBlockEmbedding cloud) (realBlockEmbedding priv) (realBlockEmbedding two)
      (realBlockQuantizer q₁) (realBlockQuantizer q₂) (realBlockQuantizer q₃)
      (realBlockQuantizer q₄) (measurable_realBlockQuantizer q₁ hq₁)
      (measurable_realBlockQuantizer q₂ hq₂) (measurable_realBlockQuantizer q₃ hq₃)
      (measurable_realBlockQuantizer q₄ hq₄) (codewordPMF n P) (codewordPMF n Q)
      (codewordPMF n T) r₁ r₂ r₃ r₄ c d e,
    mixedPhysicalError_eq_receiverOnePrivateResidualError a
      (realBlockEmbedding cloud) (realBlockEmbedding priv) (realBlockEmbedding two)
      (realBlockQuantizer q₁) (realBlockQuantizer q₂) (realBlockQuantizer q₃)
      (realBlockQuantizer q₄) (measurable_realBlockQuantizer q₁ hq₁)
      (measurable_realBlockQuantizer q₂ hq₂) (measurable_realBlockQuantizer q₃ hq₃)
      (measurable_realBlockQuantizer q₄ hq₄) (codewordPMF n P) (codewordPMF n Q)
      (codewordPMF n T) r₁ r₂ r₃ r₄ c d e,
    pairMixedPhysicalError_eq_receiverTwoCloudError a
      (realBlockEmbedding cloud) (realBlockEmbedding priv) (realBlockEmbedding two)
      (realBlockQuantizer q₁) (realBlockQuantizer q₂) (realBlockQuantizer q₃)
      (realBlockQuantizer q₄) (measurable_realBlockQuantizer q₁ hq₁)
      (measurable_realBlockQuantizer q₂ hq₂) (measurable_realBlockQuantizer q₃ hq₃)
      (measurable_realBlockQuantizer q₄ hq₄) (codewordPMF n P) (codewordPMF n Q)
      (codewordPMF n T) r₁ r₂ r₃ r₄ c d e,
    mixedPhysicalError_eq_receiverTwoMessageResidualError a
      (realBlockEmbedding cloud) (realBlockEmbedding priv) (realBlockEmbedding two)
      (realBlockQuantizer q₁) (realBlockQuantizer q₂) (realBlockQuantizer q₃)
      (realBlockQuantizer q₄) (measurable_realBlockQuantizer q₁ hq₁)
      (measurable_realBlockQuantizer q₂ hq₂) (measurable_realBlockQuantizer q₃ hq₃)
      (measurable_realBlockQuantizer q₄ hq₄) (codewordPMF n P) (codewordPMF n Q)
      (codewordPMF n T) r₁ r₂ r₃ r₄ c d e]
  rfl



/-- Finite real conversion for any common-four `ENNReal` ensemble bound. -/
lemma commonFourMixedRealError_le_toReal_of_le
    {A : Type u} {S : Type s} {U : Type t}
    {Y₁ Y₂ Y₃ Y₄ : Type w} {Mc Mp M₂ : ℕ}
    [NeZero Mc] [NeZero Mp] [NeZero M₂]
    [Fintype A] [Fintype S] [Fintype U]
    [Fintype Y₁] [Fintype Y₂] [Fintype Y₃] [Fintype Y₄]
    (P : PMF A) (Q : PMF S) (T : PMF U)
    (K₁ : A → S → PMF Y₁) (r₁ : ℝ≥0)
    (K₂ : S → A → PMF Y₂) (r₂ : ℝ≥0)
    (K₃ : A → S → U → PMF Y₃) (r₃ : ℝ≥0)
    (K₄ : U → S → PMF Y₄) (r₄ : ℝ≥0)
    (c : Fin Mc → A) (d : Fin Mp → S) (e : Fin M₂ → U) (B : ℝ≥0∞)
    (hB : B ≠ ∞)
    (h : mixedAverageThresholdError P Q K₁ r₁ c d +
      mixedAverageThresholdError Q P K₂ r₂ d c +
      pairMixedAverageThresholdError P Q T K₃ r₃ c d e +
      mixedAverageThresholdError T Q K₄ r₄ e d ≤ B) :
    commonFourMixedRealError P Q T K₁ r₁ K₂ r₂ K₃ r₃ K₄ r₄ c d e ≤ B.toReal := by
  let E₁ := mixedAverageThresholdError P Q K₁ r₁ c d
  let E₂ := mixedAverageThresholdError Q P K₂ r₂ d c
  let E₃ := pairMixedAverageThresholdError P Q T K₃ r₃ c d e
  let E₄ := mixedAverageThresholdError T Q K₄ r₄ e d
  have hE₁ : E₁ ≠ ∞ := ne_top_of_le_ne_top hB (h.trans' (by
    calc
      E₁ ≤ E₁ + E₂ := le_add_right le_rfl
      _ ≤ E₁ + E₂ + E₃ := le_add_right le_rfl
      _ ≤ E₁ + E₂ + E₃ + E₄ := le_add_right le_rfl))
  have hE₂ : E₂ ≠ ∞ := ne_top_of_le_ne_top hB (h.trans' (by
    calc
      E₂ ≤ E₁ + E₂ := le_add_left le_rfl
      _ ≤ E₁ + E₂ + E₃ := le_add_right le_rfl
      _ ≤ E₁ + E₂ + E₃ + E₄ := le_add_right le_rfl))
  have hE₃ : E₃ ≠ ∞ := ne_top_of_le_ne_top hB (h.trans' (by
    calc
      E₃ ≤ E₁ + E₂ + E₃ := le_add_left le_rfl
      _ ≤ E₁ + E₂ + E₃ + E₄ := le_add_right le_rfl))
  have hE₄ : E₄ ≠ ∞ := ne_top_of_le_ne_top hB (h.trans' (le_add_left le_rfl))
  have hreal := ENNReal.toReal_mono hB h
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr
      ⟨ENNReal.add_ne_top.mpr ⟨hE₁, hE₂⟩, hE₃⟩) hE₄,
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hE₁, hE₂⟩) hE₃,
    ENNReal.toReal_add hE₁ hE₂] at hreal
  exact hreal

/-- Effective mutual information of the receiver-one cloud stage. -/
noncomputable def scalarCloudMI
    {X : Type u} {S : Type s} {Y₁ : Type w} [Fintype X] [Fintype S] [Fintype Y₁]
    [MeasurableSpace Y₁] [MeasurableSingletonClass Y₁]
    (P : PMF X) (Q : PMF S) (cloud : X → ℝ) (priv : S → ℝ) (q₁ : ℝ → Y₁) : ℝ :=
  dmcMutualInformation P (contextDMC Q (Function.uncurry
    (mixedAdditiveChannel (gaussianReal 0 1) cloud priv q₁)))

/-- Effective mutual information of the known-cloud private stage. -/
noncomputable def scalarPrivateMI
    {X : Type u} {S : Type s} {Y₂ : Type w} [Fintype X] [Fintype S] [Fintype Y₂]
    [MeasurableSpace Y₂] [MeasurableSingletonClass Y₂]
    (P : PMF X) (Q : PMF S) (priv : S → ℝ) (q₂ : ℝ → Y₂) : ℝ :=
  dmcMutualInformation Q (fun z ↦ P.bind (fun x ↦
    mixedAdditiveChannel (gaussianReal 0 1) priv (fun _ : X ↦ 0) q₂ z x))

/-- Effective mutual information of receiver two's exact product-context cloud
stage. -/
noncomputable def scalarReceiverTwoCloudMI
    {X : Type u} {S : Type s} {U : Type t} {Y₃ : Type w}
    [Fintype X] [Fintype S] [Fintype U] [Fintype Y₃]
    [MeasurableSpace Y₃] [MeasurableSingletonClass Y₃]
    (P : PMF X) (Q : PMF S) (T : PMF U) (a : ℝ)
    (cloud : X → ℝ) (priv : S → ℝ) (two : U → ℝ) (q₃ : ℝ → Y₃) : ℝ :=
  dmcMutualInformation P (pairContextDMC Q T (fun z ↦
    tripleAdditiveChannel (gaussianReal 0 1) (fun x ↦ a * cloud x)
      (fun x ↦ a * priv x) two q₃ z.1 z.2.1 z.2.2))

/-- Effective mutual information of sender two's residual stage. -/
noncomputable def scalarSenderTwoMI
    {S : Type s} {U : Type t} {Y₄ : Type w} [Fintype S] [Fintype U] [Fintype Y₄]
    [MeasurableSpace Y₄] [MeasurableSingletonClass Y₄]
    (Q : PMF S) (T : PMF U) (a : ℝ) (priv : S → ℝ) (two : U → ℝ)
    (q₄ : ℝ → Y₄) : ℝ :=
  dmcMutualInformation T (fun u ↦ Q.bind (fun z ↦
    mixedAdditiveChannel (gaussianReal 0 1) two (fun x ↦ a * priv x) q₄ u z))

/-- The common half-gap threshold base used by the finite SLLN selection. -/
noncomputable def residualBackoffBase (I R : ℝ) : ℝ≥0 :=
  expThreshold (I - (I - R) / 2)

/-- The common half-gap threshold at blocklength `n`. -/
noncomputable def residualBackoffThreshold (I R : ℝ) (n : ℕ) : ℝ≥0 :=
  residualBackoffBase I R ^ n

@[simp] lemma residualBackoffBase_pos (I R : ℝ) : 0 < residualBackoffBase I R := by
  exact expThreshold_pos _

/-- **Actual common finite physical codes below the four effective mutual
informations.** The three books are shared by all four public errors.  This
theorem includes the exact log-cardinality rate limits and the vanishing sum of
all four physical residual probabilities; it makes no power claim. -/
lemma exists_commonFour_informationCode_achieves_publicPhysical
    {X : Type u} {S : Type s} {U : Type t}
    {Y₁ Y₂ Y₃ Y₄ : Type w}
    [Fintype X] [Fintype S] [Fintype U] [Nonempty X] [Nonempty S] [Nonempty U]
    [MeasurableSpace X] [MeasurableSpace S] [MeasurableSpace U]
    [Fintype Y₁] [MeasurableSpace Y₁] [MeasurableSingletonClass Y₁]
    [Fintype Y₂] [MeasurableSpace Y₂] [MeasurableSingletonClass Y₂]
    [Fintype Y₃] [MeasurableSpace Y₃] [MeasurableSingletonClass Y₃]
    [Fintype Y₄] [MeasurableSpace Y₄] [MeasurableSingletonClass Y₄]
    [MeasurableSingletonClass X] [MeasurableSingletonClass S] [MeasurableSingletonClass U]
    (a : ℝ) (cloud : X → ℝ) (priv : S → ℝ) (two : U → ℝ)
    (q₁ : ℝ → Y₁) (q₂ : ℝ → Y₂) (q₃ : ℝ → Y₃) (q₄ : ℝ → Y₄)
    (hq₁ : Measurable q₁) (hq₂ : Measurable q₂)
    (hq₃ : Measurable q₃) (hq₄ : Measurable q₄)
    (P : PMF X) (Q : PMF S) (T : PMF U)
    {Rc Rp R₂ : ℝ} (hRc : 0 ≤ Rc) (hRp : 0 ≤ Rp) (hR₂ : 0 ≤ R₂)
    (hRI₁ : Rc < scalarCloudMI P Q cloud priv q₁)
    (hRI₂ : Rp < scalarPrivateMI P Q priv q₂)
    (hRI₃ : Rc < scalarReceiverTwoCloudMI P Q T a cloud priv two q₃)
    (hRI₄ : R₂ < scalarSenderTwoMI Q T a priv two q₄) :
    ∃ (c : ∀ n : ℕ, Fin (dmcMessageCount Rc n) → Fin n → X)
      (d : ∀ n : ℕ, Fin (dmcMessageCount Rp n) → Fin n → S)
      (e : ∀ n : ℕ, Fin (dmcMessageCount R₂ n) → Fin n → U),
      Tendsto (fun n ↦ Real.log (dmcMessageCount Rc n) / (n : ℝ)) atTop (nhds Rc) ∧
      Tendsto (fun n ↦ Real.log (dmcMessageCount Rp n) / (n : ℝ)) atTop (nhds Rp) ∧
      Tendsto (fun n ↦ Real.log (dmcMessageCount R₂ n) / (n : ℝ)) atTop (nhds R₂) ∧
      Tendsto (fun n ↦
        (codingLaw (dmcMessageCount Rc n * dmcMessageCount Rp n)
            (dmcMessageCount R₂ n) n).real
          (receiverOneCloudError
            (scalarSelectedThresholdDecoders a cloud priv two q₁ q₂ q₃ q₄
              hq₁ hq₂ hq₃ hq₄ P Q T
              (residualBackoffThreshold (scalarCloudMI P Q cloud priv q₁) Rc n)
              (residualBackoffThreshold (scalarPrivateMI P Q priv q₂) Rp n)
              (residualBackoffThreshold
                (scalarReceiverTwoCloudMI P Q T a cloud priv two q₃) Rc n)
              (residualBackoffThreshold (scalarSenderTwoMI Q T a priv two q₄) R₂ n)
              (c n) (d n) (e n))
            (fun m ↦ realBlockEmbedding cloud (c n m))
            (fun k ↦ realBlockEmbedding priv (d n k))) +
        (codingLaw (dmcMessageCount Rc n * dmcMessageCount Rp n)
            (dmcMessageCount R₂ n) n).real
          (receiverOnePrivateResidualError
            (scalarSelectedThresholdDecoders a cloud priv two q₁ q₂ q₃ q₄
              hq₁ hq₂ hq₃ hq₄ P Q T
              (residualBackoffThreshold (scalarCloudMI P Q cloud priv q₁) Rc n)
              (residualBackoffThreshold (scalarPrivateMI P Q priv q₂) Rp n)
              (residualBackoffThreshold
                (scalarReceiverTwoCloudMI P Q T a cloud priv two q₃) Rc n)
              (residualBackoffThreshold (scalarSenderTwoMI Q T a priv two q₄) R₂ n)
              (c n) (d n) (e n))
            (fun k ↦ realBlockEmbedding priv (d n k))) +
        (codingLaw (dmcMessageCount Rc n * dmcMessageCount Rp n)
            (dmcMessageCount R₂ n) n).real
          (receiverTwoCloudError a
            (scalarSelectedThresholdDecoders a cloud priv two q₁ q₂ q₃ q₄
              hq₁ hq₂ hq₃ hq₄ P Q T
              (residualBackoffThreshold (scalarCloudMI P Q cloud priv q₁) Rc n)
              (residualBackoffThreshold (scalarPrivateMI P Q priv q₂) Rp n)
              (residualBackoffThreshold
                (scalarReceiverTwoCloudMI P Q T a cloud priv two q₃) Rc n)
              (residualBackoffThreshold (scalarSenderTwoMI Q T a priv two q₄) R₂ n)
              (c n) (d n) (e n))
            (fun m ↦ realBlockEmbedding cloud (c n m))
            (fun k ↦ realBlockEmbedding priv (d n k))
            (fun j ↦ realBlockEmbedding two (e n j))) +
        (codingLaw (dmcMessageCount Rc n * dmcMessageCount Rp n)
            (dmcMessageCount R₂ n) n).real
          (receiverTwoMessageResidualError a
            (scalarSelectedThresholdDecoders a cloud priv two q₁ q₂ q₃ q₄
              hq₁ hq₂ hq₃ hq₄ P Q T
              (residualBackoffThreshold (scalarCloudMI P Q cloud priv q₁) Rc n)
              (residualBackoffThreshold (scalarPrivateMI P Q priv q₂) Rp n)
              (residualBackoffThreshold
                (scalarReceiverTwoCloudMI P Q T a cloud priv two q₃) Rc n)
              (residualBackoffThreshold (scalarSenderTwoMI Q T a priv two q₄) R₂ n)
              (c n) (d n) (e n))
            (fun k ↦ realBlockEmbedding priv (d n k))
            (fun j ↦ realBlockEmbedding two (e n j)))) atTop (nhds 0) := by
  obtain ⟨c, d, e, hrc, hrp, hr₂, herr⟩ :=
    exists_commonFour_informationCode_achieves_below_mutualInformation P Q T
      (Function.uncurry (mixedAdditiveChannel (gaussianReal 0 1) cloud priv q₁))
      (Function.uncurry (mixedAdditiveChannel (gaussianReal 0 1) priv (fun _ : X ↦ 0) q₂))
      (fun z ↦ tripleAdditiveChannel (gaussianReal 0 1) (fun x ↦ a * cloud x)
        (fun x ↦ a * priv x) two q₃ z.1 z.2.1 z.2.2)
      (Function.uncurry (mixedAdditiveChannel (gaussianReal 0 1) two
        (fun x ↦ a * priv x) q₄)) hRc hRp hR₂
      (by simpa only [scalarCloudMI, Function.uncurry] using hRI₁)
      (by simpa only [scalarPrivateMI, Function.uncurry] using hRI₂)
      (by simpa only [scalarReceiverTwoCloudMI, Function.uncurry] using hRI₃)
      (by simpa only [scalarSenderTwoMI, Function.uncurry] using hRI₄)
  refine ⟨c, d, e, hrc, hrp, hr₂, ?_⟩
  apply herr.congr'
  exact Eventually.of_forall fun n ↦ by
    simpa only [residualBackoffThreshold, residualBackoffBase, scalarCloudMI, scalarPrivateMI,
      scalarReceiverTwoCloudMI, scalarSenderTwoMI, Function.uncurry] using
      (commonFourMixedRealError_eq_publicErrors a cloud priv two q₁ q₂ q₃ q₄
        hq₁ hq₂ hq₃ hq₄ P Q T
        (residualBackoffThreshold (scalarCloudMI P Q cloud priv q₁) Rc n)
        (residualBackoffThreshold (scalarPrivateMI P Q priv q₂) Rp n)
        (residualBackoffThreshold
          (scalarReceiverTwoCloudMI P Q T a cloud priv two q₃) Rc n)
        (residualBackoffThreshold (scalarSenderTwoMI Q T a priv two q₄) R₂ n)
        (c n) (d n) (e n))

end
end GaussianZ.LayeredAchievability.CommonFourResidualPublic

#print axioms GaussianZ.LayeredAchievability.CommonFourResidualPublic.commonFourMixedRealError_eq_publicErrors
#print axioms GaussianZ.LayeredAchievability.CommonFourResidualPublic.exists_commonFour_informationCode_achieves_publicPhysical
