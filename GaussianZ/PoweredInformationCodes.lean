import GaussianZ.PublicPowerTransport

/-!
# Finite physical information codes with expected-book power

This module combines the strict-information majorants with the good-energy
common selection.  It uses no Gaussian law for any selected finite book.
-/

namespace GaussianZ.LayeredAchievability.CommonFourResidualPublic

noncomputable section

set_option maxHeartbeats 3000000

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal InnerProductSpace
open GaussianZ GaussianZ.FiniteCode GaussianZ.FiniteCode.FiniteTwoUserBlockCode
open GaussianZ.PositiveRateBase GaussianZ.LayeredAchievability
open GaussianZ.LayeredAchievability.ReceiverOneAWGN
open GaussianZ.LayeredAchievability.ReceiverTwoResidual
open GaussianZ.FiniteDMC GaussianZ.GaussianEnsemble.PowerSelection

universe u s t w

/-- Sum of the four actual public residual probabilities for scalar additive
channels and base thresholds `rᵢ`; the block powers are exactly `rᵢ^n`. -/
noncomputable def fourPublicResidualErrors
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
    (P : PMF X) (Q : PMF S) (T : PMF U)
    (r₁ r₂ r₃ r₄ : ℝ≥0)
    (c : Fin Mc → Fin n → X) (d : Fin Mp → Fin n → S)
    (e : Fin M₂ → Fin n → U) : ℝ :=
  let D := scalarSelectedThresholdDecoders a cloud priv two q₁ q₂ q₃ q₄
    hq₁ hq₂ hq₃ hq₄ P Q T (r₁ ^ n) (r₂ ^ n) (r₃ ^ n) (r₄ ^ n) c d e
  (codingLaw (Mc * Mp) M₂ n).real
    (receiverOneCloudError D (fun m ↦ realBlockEmbedding cloud (c m))
      (fun k ↦ realBlockEmbedding priv (d k))) +
  (codingLaw (Mc * Mp) M₂ n).real
    (receiverOnePrivateResidualError D (fun k ↦ realBlockEmbedding priv (d k))) +
  (codingLaw (Mc * Mp) M₂ n).real
    (receiverTwoCloudError a D (fun m ↦ realBlockEmbedding cloud (c m))
      (fun k ↦ realBlockEmbedding priv (d k))
      (fun j ↦ realBlockEmbedding two (e j))) +
  (codingLaw (Mc * Mp) M₂ n).real
    (receiverTwoMessageResidualError a D (fun k ↦ realBlockEmbedding priv (d k))
      (fun j ↦ realBlockEmbedding two (e j)))

lemma fourPublicResidualErrors_nonneg
    {X : Type u} {S : Type s} {U : Type t}
    {Y₁ Y₂ Y₃ Y₄ : Type w} {Mc Mp M₂ n : ℕ}
    [NeZero Mc] [NeZero Mp] [NeZero M₂]
    [Fintype X] [Fintype S] [Fintype U]
    [Fintype Y₁] [MeasurableSpace Y₁] [MeasurableSingletonClass Y₁]
    [Fintype Y₂] [MeasurableSpace Y₂] [MeasurableSingletonClass Y₂]
    [Fintype Y₃] [MeasurableSpace Y₃] [MeasurableSingletonClass Y₃]
    [MeasurableSpace X] [MeasurableSpace S] [MeasurableSpace U]
    [MeasurableSingletonClass X] [MeasurableSingletonClass S]
    [MeasurableSingletonClass U]
    [Fintype Y₄] [MeasurableSpace Y₄] [MeasurableSingletonClass Y₄]
    (a : ℝ) (cloud : X → ℝ) (priv : S → ℝ) (two : U → ℝ)
    (q₁ : ℝ → Y₁) (q₂ : ℝ → Y₂) (q₃ : ℝ → Y₃) (q₄ : ℝ → Y₄)
    (hq₁ : Measurable q₁) (hq₂ : Measurable q₂)
    (hq₃ : Measurable q₃) (hq₄ : Measurable q₄)
    (P : PMF X) (Q : PMF S) (T : PMF U)
    (r₁ r₂ r₃ r₄ : ℝ≥0)
    (c : Fin Mc → Fin n → X) (d : Fin Mp → Fin n → S)
    (e : Fin M₂ → Fin n → U) :
    0 ≤ fourPublicResidualErrors a cloud priv two q₁ q₂ q₃ q₄
      hq₁ hq₂ hq₃ hq₄ P Q T r₁ r₂ r₃ r₄ c d e := by
  unfold fourPublicResidualErrors
  positivity

lemma fourPublicResidualErrors_eq_commonMixed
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
    (P : PMF X) (Q : PMF S) (T : PMF U)
    (r₁ r₂ r₃ r₄ : ℝ≥0)
    (c : Fin Mc → Fin n → X) (d : Fin Mp → Fin n → S)
    (e : Fin M₂ → Fin n → U) :
    fourPublicResidualErrors a cloud priv two q₁ q₂ q₃ q₄
      hq₁ hq₂ hq₃ hq₄ P Q T r₁ r₂ r₃ r₄ c d e =
    commonFourMixedRealError (codewordPMF n P) (codewordPMF n Q) (codewordPMF n T)
      (pairChannelPMF n (Function.uncurry
        (mixedAdditiveChannel (gaussianReal 0 1) cloud priv q₁))) (r₁ ^ n)
      (pairChannelPMF n (Function.uncurry
        (mixedAdditiveChannel (gaussianReal 0 1) priv (fun _ : X ↦ 0) q₂))) (r₂ ^ n)
      (tripleChannelPMF n (fun z ↦ tripleAdditiveChannel (gaussianReal 0 1)
        (fun x ↦ a * cloud x) (fun x ↦ a * priv x) two q₃ z.1 z.2.1 z.2.2)) (r₃ ^ n)
      (pairChannelPMF n (Function.uncurry
        (mixedAdditiveChannel (gaussianReal 0 1) two (fun x ↦ a * priv x) q₄))) (r₄ ^ n)
      c d e := by
  symm
  exact commonFourMixedRealError_eq_publicErrors a cloud priv two q₁ q₂ q₃ q₄
    hq₁ hq₂ hq₃ hq₄ P Q T (r₁ ^ n) (r₂ ^ n) (r₃ ^ n) (r₄ ^ n) c d e


/-- **Common finite physical codes below mutual information with power.**
The same deterministic triple controls all four residual errors and all three
public empirical book energies.  The three positive rates are exact
natural-log message-count limits; power is required eventually. -/
lemma exists_commonFour_poweredInformationCode_achieves_publicPhysical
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
    {Rc Rp R₂ : ℝ} (hRc : 0 < Rc) (hRp : 0 < Rp) (hR₂ : 0 < R₂)
    (hRI₁ : Rc < scalarCloudMI P Q cloud priv q₁)
    (hRI₂ : Rp < scalarPrivateMI P Q priv q₂)
    (hRI₃ : Rc < scalarReceiverTwoCloudMI P Q T a cloud priv two q₃)
    (hRI₄ : R₂ < scalarSenderTwoMI Q T a priv two q₄)
    {BC BP B₂ Qc Qp Q₂ : ℝ}
    (hBC : ∀ x, (cloud x) ^ 2 ≤ BC) (hBP : ∀ x, (priv x) ^ 2 ≤ BP)
    (hB₂ : ∀ x, (two x) ^ 2 ≤ B₂)
    (hgapC : 0 < Qc - ∫ x, (cloud x) ^ 2 ∂P.toMeasure)
    (hgapP : 0 < Qp - ∫ x, (priv x) ^ 2 ∂Q.toMeasure)
    (hgap₂ : 0 < Q₂ - ∫ x, (two x) ^ 2 ∂T.toMeasure) :
    ∃ (c : ∀ n : ℕ, Fin (dmcMessageCount Rc n) → Fin n → X)
      (d : ∀ n : ℕ, Fin (dmcMessageCount Rp n) → Fin n → S)
      (e : ∀ n : ℕ, Fin (dmcMessageCount R₂ n) → Fin n → U),
      Tendsto (fun n ↦ Real.log (dmcMessageCount Rc n) / (n : ℝ)) atTop (nhds Rc) ∧
      Tendsto (fun n ↦ Real.log (dmcMessageCount Rp n) / (n : ℝ)) atTop (nhds Rp) ∧
      Tendsto (fun n ↦ Real.log (dmcMessageCount R₂ n) / (n : ℝ)) atTop (nhds R₂) ∧
      (∀ᶠ n in atTop,
        bookEnergy (fun m ↦ realBlockEmbedding cloud (c n m)) ≤ (n : ℝ) * Qc ∧
        bookEnergy (fun k ↦ realBlockEmbedding priv (d n k)) ≤ (n : ℝ) * Qp ∧
        bookEnergy (fun j ↦ realBlockEmbedding two (e n j)) ≤ (n : ℝ) * Q₂) ∧
      Tendsto (fun n ↦ fourPublicResidualErrors a cloud priv two q₁ q₂ q₃ q₄
        hq₁ hq₂ hq₃ hq₄ P Q T
        (expThreshold (scalarCloudMI P Q cloud priv q₁ -
          (scalarCloudMI P Q cloud priv q₁ - Rc) / 2))
        (expThreshold (scalarPrivateMI P Q priv q₂ -
          (scalarPrivateMI P Q priv q₂ - Rp) / 2))
        (expThreshold (scalarReceiverTwoCloudMI P Q T a cloud priv two q₃ -
          (scalarReceiverTwoCloudMI P Q T a cloud priv two q₃ - Rc) / 2))
        (expThreshold (scalarSenderTwoMI Q T a priv two q₄ -
          (scalarSenderTwoMI Q T a priv two q₄ - R₂) / 2))
        (c n) (d n) (e n)) atTop (nhds 0) := by
  classical
  let K₁ : X → PMF Y₁ := fun x ↦ Q.bind (fun z ↦
    mixedAdditiveChannel (gaussianReal 0 1) cloud priv q₁ x z)
  let K₂ : S → PMF Y₂ := fun s ↦ P.bind (fun x ↦
    mixedAdditiveChannel (gaussianReal 0 1) priv (fun _ : X ↦ 0) q₂ s x)
  let K₃ : X → PMF Y₃ := fun x ↦ (pairPMF Q T).bind (fun z ↦
    tripleAdditiveChannel (gaussianReal 0 1) (fun y ↦ a * cloud y)
      (fun y ↦ a * priv y) two q₃ x z.1 z.2)
  let K₄ : U → PMF Y₄ := fun u ↦ Q.bind (fun z ↦
    mixedAdditiveChannel (gaussianReal 0 1) two (fun y ↦ a * priv y) q₄ u z)
  let I₁ := scalarCloudMI P Q cloud priv q₁
  let I₂ := scalarPrivateMI P Q priv q₂
  let I₃ := scalarReceiverTwoCloudMI P Q T a cloud priv two q₃
  let I₄ := scalarSenderTwoMI Q T a priv two q₄
  let δ₁ := (I₁ - Rc) / 2
  let δ₂ := (I₂ - Rp) / 2
  let δ₃ := (I₃ - Rc) / 2
  let δ₄ := (I₄ - R₂) / 2
  let r₁ := expThreshold (I₁ - δ₁)
  let r₂ := expThreshold (I₂ - δ₂)
  let r₃ := expThreshold (I₃ - δ₃)
  let r₄ := expThreshold (I₄ - δ₄)
  let M₁ := fun n ↦ dmcInformationMajorant (dmcInformationVariance P K₁) I₁ Rc δ₁ n
  let M₂ := fun n ↦ dmcInformationMajorant (dmcInformationVariance Q K₂) I₂ Rp δ₂ n
  let M₃ := fun n ↦ dmcInformationMajorant (dmcInformationVariance P K₃) I₃ Rc δ₃ n
  let M₄ := fun n ↦ dmcInformationMajorant (dmcInformationVariance T K₄) I₄ R₂ δ₄ n
  have hI₁ : Rc < dmcMutualInformation P K₁ := by
    change Rc < I₁
    exact hRI₁
  have hI₂ : Rp < dmcMutualInformation Q K₂ := by
    change Rp < I₂
    exact hRI₂
  have hI₃ : Rc < dmcMutualInformation P K₃ := by
    change Rc < I₃
    exact hRI₃
  have hI₄ : R₂ < dmcMutualInformation T K₄ := by
    change R₂ < I₄
    exact hRI₄
  have hMI₁ : dmcMutualInformation P K₁ = I₁ := rfl
  have hMI₂ : dmcMutualInformation Q K₂ = I₂ := rfl
  have hMI₃ : dmcMutualInformation P K₃ = I₃ := rfl
  have hMI₄ : dmcMutualInformation T K₄ = I₄ := rfl
  have hδ₁ : 0 < δ₁ := by dsimp [δ₁]; linarith
  have hδ₂ : 0 < δ₂ := by dsimp [δ₂]; linarith
  have hδ₃ : 0 < δ₃ := by dsimp [δ₃]; linarith
  have hδ₄ : 0 < δ₄ := by dsimp [δ₄]; linarith
  have hgapI₁ : Rc < I₁ - δ₁ := by dsimp [δ₁]; linarith
  have hgapI₂ : Rp < I₂ - δ₂ := by dsimp [δ₂]; linarith
  have hgapI₃ : Rc < I₃ - δ₃ := by dsimp [δ₃]; linarith
  have hgapI₄ : R₂ < I₄ - δ₄ := by dsimp [δ₄]; linarith
  let massOk : ℕ → Prop := fun n ↦ ENNReal.ofReal (BC ^ 2 /
      ((dmcMessageCount Rc n : ℝ) * (Qc - ∫ x, (cloud x) ^ 2 ∂P.toMeasure) ^ 2)) +
    ENNReal.ofReal (BP ^ 2 /
      ((dmcMessageCount Rp n : ℝ) * (Qp - ∫ x, (priv x) ^ 2 ∂Q.toMeasure) ^ 2)) +
    ENNReal.ofReal (B₂ ^ 2 /
      ((dmcMessageCount R₂ n : ℝ) * (Q₂ - ∫ x, (two x) ^ 2 ∂T.toMeasure) ^ 2)) ≤ 1 / 2
  have hmass : ∀ᶠ n in atTop, massOk n := by
    exact eventually_three_bookCostTails_le_half hgapC hgapP hgap₂ hRc hRp hR₂
  have H : ∀ n : ℕ, ∃ (c : Fin (dmcMessageCount Rc n) → Fin n → X)
      (d : Fin (dmcMessageCount Rp n) → Fin n → S)
      (e : Fin (dmcMessageCount R₂ n) → Fin n → U),
      0 < n → massOk n →
      (bookEnergy (fun m ↦ realBlockEmbedding cloud (c m)) ≤ (n : ℝ) * Qc ∧
        bookEnergy (fun k ↦ realBlockEmbedding priv (d k)) ≤ (n : ℝ) * Qp ∧
        bookEnergy (fun j ↦ realBlockEmbedding two (e j)) ≤ (n : ℝ) * Q₂) ∧
      fourPublicResidualErrors a cloud priv two q₁ q₂ q₃ q₄
        hq₁ hq₂ hq₃ hq₄ P Q T r₁ r₂ r₃ r₄ c d e ≤
        2 * (M₁ n + M₂ n + M₃ n + M₄ n) := by
    intro n
    by_cases hgood : 0 < n ∧ massOk n
    · obtain ⟨c, d, e, henergy, herr⟩ :=
        exists_common_triple_three_bookEnergies_four_publicError_le
          a cloud priv two q₁ q₂ q₃ q₄ hq₁ hq₂ hq₃ hq₄ P Q T
          (expThreshold_pos _) (expThreshold_pos _) (expThreshold_pos _) (expThreshold_pos _)
          (fun x ↦ sq_nonneg (cloud x)) hBC (fun x ↦ sq_nonneg (priv x)) hBP
          (fun x ↦ sq_nonneg (two x)) hB₂ hgood.1 hgapC hgapP hgap₂ hgood.2
      have hp₁ := realThresholdPacking_le_informationMajorant P K₁ Rc δ₁ n hgood.1 hδ₁
      have hp₂ := realThresholdPacking_le_informationMajorant Q K₂ Rp δ₂ n hgood.1 hδ₂
      have hp₃ := realThresholdPacking_le_informationMajorant P K₃ Rc δ₃ n hgood.1 hδ₃
      have hp₄ := realThresholdPacking_le_informationMajorant T K₄ R₂ δ₄ n hgood.1 hδ₄
      have hb : fourPublicResidualErrors a cloud priv two q₁ q₂ q₃ q₄
          hq₁ hq₂ hq₃ hq₄ P Q T r₁ r₂ r₃ r₄ c d e ≤
          2 * (M₁ n + M₂ n + M₃ n + M₄ n) := by
        apply herr.trans
        apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
        exact add_le_add (add_le_add (add_le_add hp₁ hp₂) hp₃) hp₄
      exact ⟨c, d, e, fun _ _ ↦ ⟨henergy, hb⟩⟩
    · let c : Fin (dmcMessageCount Rc n) → Fin n → X :=
        fun _ _ ↦ Classical.choice (show Nonempty X from inferInstance)
      let d : Fin (dmcMessageCount Rp n) → Fin n → S :=
        fun _ _ ↦ Classical.choice (show Nonempty S from inferInstance)
      let e : Fin (dmcMessageCount R₂ n) → Fin n → U :=
        fun _ _ ↦ Classical.choice (show Nonempty U from inferInstance)
      exact ⟨c, d, e, fun hn hm ↦ (hgood ⟨hn, hm⟩).elim⟩
  choose c d e hbound using H
  refine ⟨c, d, e, dmcMessageCount_rate_tendsto hRc.le,
    dmcMessageCount_rate_tendsto hRp.le, dmcMessageCount_rate_tendsto hR₂.le, ?_, ?_⟩
  · filter_upwards [hmass, eventually_gt_atTop (0 : ℕ)] with n hm hn
    exact (hbound n hn hm).1
  have h₁ := tendsto_informationCode_majorant P K₁ Rc δ₁ hgapI₁
  have h₂ := tendsto_informationCode_majorant Q K₂ Rp δ₂ hgapI₂
  have h₃ := tendsto_informationCode_majorant P K₃ Rc δ₃ hgapI₃
  have h₄ := tendsto_informationCode_majorant T K₄ R₂ δ₄ hgapI₄
  rw [hMI₁] at h₁
  rw [hMI₂] at h₂
  rw [hMI₃] at h₃
  rw [hMI₄] at h₄
  have hlim : Tendsto (fun n ↦ 2 * (M₁ n + M₂ n + M₃ n + M₄ n)) atTop (nhds 0) := by
    have h := (h₁.add h₂).add h₃ |>.add h₄
    have h2 := h.const_mul (2 : ℝ)
    simpa only [M₁, M₂, M₃, M₄, dmcInformationMajorant, add_zero, mul_zero] using h2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact Eventually.of_forall fun n ↦ fourPublicResidualErrors_nonneg a cloud priv two
      q₁ q₂ q₃ q₄ hq₁ hq₂ hq₃ hq₄ P Q T r₁ r₂ r₃ r₄ (c n) (d n) (e n)
  · filter_upwards [hmass, eventually_gt_atTop (0 : ℕ)] with n hm hn
    exact (hbound n hn hm).2

end
end GaussianZ.LayeredAchievability.CommonFourResidualPublic

#print axioms GaussianZ.LayeredAchievability.CommonFourResidualPublic.exists_commonFour_poweredInformationCode_achieves_publicPhysical
