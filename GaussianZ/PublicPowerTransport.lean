import GaussianZ.PublicInformationTransport
import GaussianZ.CommonFourResidualPower

/-! Power-controlled common selection transported to public physical codes. -/

namespace GaussianZ.LayeredAchievability.CommonFourResidualPublic

noncomputable section

set_option maxHeartbeats 1000000

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal InnerProductSpace
open GaussianZ GaussianZ.FiniteCode GaussianZ.FiniteCode.FiniteTwoUserBlockCode
open GaussianZ.PositiveRateBase GaussianZ.LayeredAchievability
open GaussianZ.LayeredAchievability.ReceiverOneAWGN
open GaussianZ.LayeredAchievability.ReceiverTwoResidual
open GaussianZ.FiniteDMC GaussianZ.GaussianEnsemble.PowerSelection

universe u s t w


/-- Constants divided by the exact message count vanish at positive rate. -/
lemma tendsto_const_div_dmcMessageCount (C R : ℝ) (hC : 0 ≤ C) (hR : 0 < R) :
    Tendsto (fun n : ℕ ↦ C / (dmcMessageCount R n : ℝ)) atTop (nhds 0) := by
  have hlin : Tendsto (fun n : ℕ ↦ (n : ℝ) * (-R)) atTop atBot :=
    tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg (neg_neg_of_pos hR)
  have hexp : Tendsto (fun n : ℕ ↦ Real.exp ((n : ℝ) * (-R))) atTop (nhds 0) :=
    Real.tendsto_exp_comp_nhds_zero.mpr hlin
  apply squeeze_zero (fun n ↦ div_nonneg hC (Nat.cast_nonneg _)) (g :=
    fun n : ℕ ↦ C * Real.exp ((n : ℝ) * (-R))) _ (by simpa using hexp.const_mul C)
  intro n
  have hM : Real.exp ((n : ℝ) * R) ≤ (dmcMessageCount R n : ℝ) :=
    (exp_lt_dmcMessageCount R n).le
  have hi : (dmcMessageCount R n : ℝ)⁻¹ ≤ (Real.exp ((n : ℝ) * R))⁻¹ :=
    inv_anti₀ (Real.exp_pos _) hM
  calc
    C / (dmcMessageCount R n : ℝ) = C * (dmcMessageCount R n : ℝ)⁻¹ :=
      div_eq_mul_inv _ _
    _ ≤ C * (Real.exp ((n : ℝ) * R))⁻¹ := mul_le_mul_of_nonneg_left hi hC
    _ = C * Real.exp ((n : ℝ) * (-R)) := by
      rw [← Real.exp_neg]
      congr 2
      ring

/-- The explicit finite-book cost-tail majorant vanishes at positive rate. -/
lemma tendsto_bookCostTail (B gap R : ℝ) (hgap : 0 < gap) (hR : 0 < R) :
    Tendsto (fun n : ℕ ↦ B ^ 2 /
      ((dmcMessageCount R n : ℝ) * gap ^ 2)) atTop (nhds 0) := by
  have heq : (fun n : ℕ ↦ B ^ 2 / ((dmcMessageCount R n : ℝ) * gap ^ 2)) =
      (fun n : ℕ ↦ (B ^ 2 / gap ^ 2) / (dmcMessageCount R n : ℝ)) := by
    funext n
    have hM : (dmcMessageCount R n : ℝ) ≠ 0 := by
      exact_mod_cast (NeZero.ne (dmcMessageCount R n))
    have hg : gap ≠ 0 := hgap.ne'
    field_simp
  rw [heq]
  exact tendsto_const_div_dmcMessageCount _ _ (div_nonneg (sq_nonneg B) (sq_nonneg gap)) hR

/-- All three power-tail masses are eventually small enough for the common
good-energy selection. -/
lemma eventually_three_bookCostTails_le_half
    {BC BP B₂ gc gp g₂ Rc Rp R₂ : ℝ}
    (hgc : 0 < gc) (hgp : 0 < gp) (hg₂ : 0 < g₂)
    (hRc : 0 < Rc) (hRp : 0 < Rp) (hR₂ : 0 < R₂) :
    ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (BC ^ 2 /
      ((dmcMessageCount Rc n : ℝ) * gc ^ 2)) +
      ENNReal.ofReal (BP ^ 2 / ((dmcMessageCount Rp n : ℝ) * gp ^ 2)) +
      ENNReal.ofReal (B₂ ^ 2 / ((dmcMessageCount R₂ n : ℝ) * g₂ ^ 2)) ≤ 1 / 2 := by
  have h₁ := ENNReal.tendsto_ofReal (tendsto_bookCostTail BC gc Rc hgc hRc)
  have h₂ := ENNReal.tendsto_ofReal (tendsto_bookCostTail BP gp Rp hgp hRp)
  have h₃ := ENNReal.tendsto_ofReal (tendsto_bookCostTail B₂ g₂ R₂ hg₂ hR₂)
  have hsum : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (BC ^ 2 /
      ((dmcMessageCount Rc n : ℝ) * gc ^ 2)) +
      ENNReal.ofReal (BP ^ 2 / ((dmcMessageCount Rp n : ℝ) * gp ^ 2)) +
      ENNReal.ofReal (B₂ ^ 2 / ((dmcMessageCount R₂ n : ℝ) * g₂ ^ 2)))
      atTop (nhds 0) := by
    simpa only [ENNReal.ofReal_zero, add_zero] using (h₁.add h₂).add h₃
  exact ((tendsto_order.1 hsum).2 _ (by norm_num : (0 : ℝ≥0∞) < 1 / 2)).mono
    (fun _ h ↦ h.le)



/-- One real threshold-packing term is bounded by its SLLN/exponential
information majorant at the exact integer message count. -/
lemma realThresholdPacking_le_informationMajorant
    {X : Type u} {Y : Type w} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (P : PMF X) (W : X → PMF Y) (R δ : ℝ) (n : ℕ)
    (hn : 0 < n) (hδ : 0 < δ) :
    (trueThresholdMass (codewordPMF n P) (channelPMF n W)
      (expThreshold (dmcMutualInformation P W - δ) ^ n)).toReal +
      ((dmcMessageCount R n - 1 : ℕ) : ℝ) *
        (((expThreshold (dmcMutualInformation P W - δ) ^ n : ℝ≥0) : ℝ))⁻¹ ≤
      dmcInformationMajorant (dmcInformationVariance P W)
        (dmcMutualInformation P W) R δ n := by
  classical
  have ht := trueThresholdMass_le_information_variance P W hn hδ
  have hre := ENNReal.toReal_mono ENNReal.ofReal_ne_top ht
  have hnonneg : 0 ≤ variance (fun z : X × Y ↦ informationDensity P W z.1 z.2)
      (jointPMF P W).toMeasure / ((n : ℝ) * δ ^ 2) := by
    change 0 ≤ dmcInformationVariance P W / ((n : ℝ) * δ ^ 2)
    exact div_nonneg (dmcInformationVariance_nonneg _ _) (by positivity)
  rw [ENNReal.toReal_ofReal hnonneg] at hre
  change (trueThresholdMass (codewordPMF n P) (channelPMF n W)
    (expThreshold (dmcMutualInformation P W - δ) ^ n)).toReal ≤
      dmcInformationVariance P W / ((n : ℝ) * δ ^ 2) at hre
  have hpack := dmcPackingTerm_le_informationMajorant
    (dmcInformationVariance P W) (dmcMutualInformation P W) R δ n hn hδ
  apply (add_le_add hre (le_refl _)).trans
  simpa only [NNReal.coe_pow, coe_expThreshold] using hpack

/-- Real form of the factor-two four-channel threshold-packing majorant. -/
lemma two_mul_four_packingBound_toReal
    {A : Type u} {S : Type s} {U : Type t} {Y₁ Y₂ Y₃ Y₄ : Type w}
    {Mc Mp M₂ : ℕ} [Fintype A] [Fintype S] [Fintype U]
    [Fintype Y₁] [Fintype Y₂] [Fintype Y₃] [Fintype Y₄]
    (P : PMF A) (Q : PMF S) (T : PMF U)
    (K₁ : A → PMF Y₁) (K₂ : S → PMF Y₂) (K₃ : A → PMF Y₃) (K₄ : U → PMF Y₄)
    {ρ₁ ρ₂ ρ₃ ρ₄ : ℝ≥0} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (hρ₃ : 0 < ρ₃) (hρ₄ : 0 < ρ₄) :
    (2 * ((trueThresholdMass P K₁ ρ₁ +
        ((Mc - 1 : ℕ) : ℝ≥0∞) * (ρ₁ : ℝ≥0∞)⁻¹) +
      (trueThresholdMass Q K₂ ρ₂ + ((Mp - 1 : ℕ) : ℝ≥0∞) * (ρ₂ : ℝ≥0∞)⁻¹) +
      (trueThresholdMass P K₃ ρ₃ + ((Mc - 1 : ℕ) : ℝ≥0∞) * (ρ₃ : ℝ≥0∞)⁻¹) +
      (trueThresholdMass T K₄ ρ₄ + ((M₂ - 1 : ℕ) : ℝ≥0∞) * (ρ₄ : ℝ≥0∞)⁻¹))).toReal =
    2 * (((trueThresholdMass P K₁ ρ₁).toReal +
        ((Mc - 1 : ℕ) : ℝ) * (ρ₁ : ℝ)⁻¹) +
      ((trueThresholdMass Q K₂ ρ₂).toReal + ((Mp - 1 : ℕ) : ℝ) * (ρ₂ : ℝ)⁻¹) +
      ((trueThresholdMass P K₃ ρ₃).toReal + ((Mc - 1 : ℕ) : ℝ) * (ρ₃ : ℝ)⁻¹) +
      ((trueThresholdMass T K₄ ρ₄).toReal + ((M₂ - 1 : ℕ) : ℝ) * (ρ₄ : ℝ)⁻¹)) := by
  have h₁ := thresholdPackingBound_ne_top (M := Mc) P K₁ hρ₁
  have h₂ := thresholdPackingBound_ne_top (M := Mp) Q K₂ hρ₂
  have h₃ := thresholdPackingBound_ne_top (M := Mc) P K₃ hρ₃
  have h₄ := thresholdPackingBound_ne_top (M := M₂) T K₄ hρ₄
  have h₁₂ := ENNReal.add_ne_top.mpr ⟨h₁, h₂⟩
  have h₁₂₃ := ENNReal.add_ne_top.mpr ⟨h₁₂, h₃⟩
  rw [ENNReal.toReal_mul, ENNReal.toReal_add h₁₂₃ h₄, ENNReal.toReal_add h₁₂ h₃,
    ENNReal.toReal_add h₁ h₂, thresholdPackingBound_toReal P K₁ hρ₁,
    thresholdPackingBound_toReal Q K₂ hρ₂, thresholdPackingBound_toReal P K₃ hρ₃,
    thresholdPackingBound_toReal T K₄ hρ₄]
  norm_num

/-- One common selected triple satisfies three exact public book-energy budgets
and the factor-two good-event bound on the four public residual probabilities. -/
lemma exists_common_triple_three_bookEnergies_four_publicError_le
    {A : Type u} {S : Type s} {U : Type t}
    {Y₁ Y₂ Y₃ Y₄ : Type w} {Mc Mp M₂ n : ℕ}
    [NeZero Mc] [NeZero Mp] [NeZero M₂]
    [Fintype A] [Fintype S] [Fintype U] [Nonempty A] [Nonempty S] [Nonempty U]
    [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace U]
    [MeasurableSingletonClass A] [MeasurableSingletonClass S] [MeasurableSingletonClass U]
    [Fintype Y₁] [MeasurableSpace Y₁] [MeasurableSingletonClass Y₁]
    [Fintype Y₂] [MeasurableSpace Y₂] [MeasurableSingletonClass Y₂]
    [Fintype Y₃] [MeasurableSpace Y₃] [MeasurableSingletonClass Y₃]
    [Fintype Y₄] [MeasurableSpace Y₄] [MeasurableSingletonClass Y₄]
    (a : ℝ) (cloud : A → ℝ) (priv : S → ℝ) (two : U → ℝ)
    (q₁ : ℝ → Y₁) (q₂ : ℝ → Y₂) (q₃ : ℝ → Y₃) (q₄ : ℝ → Y₄)
    (hq₁ : Measurable q₁) (hq₂ : Measurable q₂)
    (hq₃ : Measurable q₃) (hq₄ : Measurable q₄)
    (P : PMF A) (Q : PMF S) (T : PMF U)
    {r₁ r₂ r₃ r₄ : ℝ≥0} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hr₃ : 0 < r₃) (hr₄ : 0 < r₄)
    {BC BP B₂ Qc Qp Q₂ : ℝ}
    (hcostC : ∀ x, 0 ≤ (cloud x) ^ 2) (hBC : ∀ x, (cloud x) ^ 2 ≤ BC)
    (hcostP : ∀ x, 0 ≤ (priv x) ^ 2) (hBP : ∀ x, (priv x) ^ 2 ≤ BP)
    (hcost₂ : ∀ x, 0 ≤ (two x) ^ 2) (hB₂ : ∀ x, (two x) ^ 2 ≤ B₂)
    (hn : 0 < n)
    (hgapC : 0 < Qc - ∫ x, (cloud x) ^ 2 ∂P.toMeasure)
    (hgapP : 0 < Qp - ∫ x, (priv x) ^ 2 ∂Q.toMeasure)
    (hgap₂ : 0 < Q₂ - ∫ x, (two x) ^ 2 ∂T.toMeasure)
    (hmass : ENNReal.ofReal (BC ^ 2 /
        ((Mc : ℝ) * (Qc - ∫ x, (cloud x) ^ 2 ∂P.toMeasure) ^ 2)) +
      ENNReal.ofReal (BP ^ 2 /
        ((Mp : ℝ) * (Qp - ∫ x, (priv x) ^ 2 ∂Q.toMeasure) ^ 2)) +
      ENNReal.ofReal (B₂ ^ 2 /
        ((M₂ : ℝ) * (Q₂ - ∫ x, (two x) ^ 2 ∂T.toMeasure) ^ 2)) ≤ 1 / 2) :
    ∃ (c : Fin Mc → Fin n → A) (d : Fin Mp → Fin n → S)
      (e : Fin M₂ → Fin n → U),
      (bookEnergy (fun m ↦ realBlockEmbedding cloud (c m)) ≤ (n : ℝ) * Qc ∧
        bookEnergy (fun k ↦ realBlockEmbedding priv (d k)) ≤ (n : ℝ) * Qp ∧
        bookEnergy (fun j ↦ realBlockEmbedding two (e j)) ≤ (n : ℝ) * Q₂) ∧
      let D := scalarSelectedThresholdDecoders a cloud priv two q₁ q₂ q₃ q₄
        hq₁ hq₂ hq₃ hq₄ P Q T (r₁ ^ n) (r₂ ^ n) (r₃ ^ n) (r₄ ^ n) c d e
      let B := 2 * ((trueThresholdMass (codewordPMF n P)
        (channelPMF n (fun x ↦ Q.bind (fun z ↦
          mixedAdditiveChannel (gaussianReal 0 1) cloud priv q₁ x z))) (r₁ ^ n) +
        ((Mc - 1 : ℕ) : ℝ≥0∞) * ((r₁ : ℝ≥0∞) ^ n)⁻¹) +
      (trueThresholdMass (codewordPMF n Q)
        (channelPMF n (fun z ↦ P.bind (fun x ↦
          mixedAdditiveChannel (gaussianReal 0 1) priv (fun _ : A ↦ 0) q₂ z x))) (r₂ ^ n) +
        ((Mp - 1 : ℕ) : ℝ≥0∞) * ((r₂ : ℝ≥0∞) ^ n)⁻¹) +
      (trueThresholdMass (codewordPMF n P)
        (channelPMF n (fun x ↦ (pairPMF Q T).bind (fun z ↦
          tripleAdditiveChannel (gaussianReal 0 1) (fun y ↦ a * cloud y)
            (fun y ↦ a * priv y) two q₃ x z.1 z.2))) (r₃ ^ n) +
        ((Mc - 1 : ℕ) : ℝ≥0∞) * ((r₃ : ℝ≥0∞) ^ n)⁻¹) +
      (trueThresholdMass (codewordPMF n T)
        (channelPMF n (fun u ↦ Q.bind (fun z ↦
          mixedAdditiveChannel (gaussianReal 0 1) two (fun y ↦ a * priv y) q₄ u z))) (r₄ ^ n) +
        ((M₂ - 1 : ℕ) : ℝ≥0∞) * ((r₄ : ℝ≥0∞) ^ n)⁻¹))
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
            (fun j ↦ realBlockEmbedding two (e j))) ≤
      2 * (((trueThresholdMass (codewordPMF n P)
        (channelPMF n (fun x ↦ Q.bind (fun z ↦
          mixedAdditiveChannel (gaussianReal 0 1) cloud priv q₁ x z))) (r₁ ^ n)).toReal +
        ((Mc - 1 : ℕ) : ℝ) * ((r₁ ^ n : ℝ≥0) : ℝ)⁻¹) +
      ((trueThresholdMass (codewordPMF n Q)
        (channelPMF n (fun z ↦ P.bind (fun x ↦
          mixedAdditiveChannel (gaussianReal 0 1) priv (fun _ : A ↦ 0) q₂ z x))) (r₂ ^ n)).toReal +
        ((Mp - 1 : ℕ) : ℝ) * ((r₂ ^ n : ℝ≥0) : ℝ)⁻¹) +
      ((trueThresholdMass (codewordPMF n P)
        (channelPMF n (fun x ↦ (pairPMF Q T).bind (fun z ↦
          tripleAdditiveChannel (gaussianReal 0 1) (fun y ↦ a * cloud y)
            (fun y ↦ a * priv y) two q₃ x z.1 z.2))) (r₃ ^ n)).toReal +
        ((Mc - 1 : ℕ) : ℝ) * ((r₃ ^ n : ℝ≥0) : ℝ)⁻¹) +
      ((trueThresholdMass (codewordPMF n T)
        (channelPMF n (fun u ↦ Q.bind (fun z ↦
          mixedAdditiveChannel (gaussianReal 0 1) two (fun y ↦ a * priv y) q₄ u z))) (r₄ ^ n)).toReal +
        ((M₂ - 1 : ℕ) : ℝ) * ((r₄ ^ n : ℝ≥0) : ℝ)⁻¹)) := by
  obtain ⟨c, d, e, henergy, herr⟩ :=
    exists_common_triple_three_energyBudgets_four_pairChannelThresholdError_le_inv P Q T
      (Function.uncurry (mixedAdditiveChannel (gaussianReal 0 1) cloud priv q₁))
      hr₁
      (Function.uncurry (mixedAdditiveChannel (gaussianReal 0 1) priv (fun _ : A ↦ 0) q₂))
      hr₂
      (fun z ↦ tripleAdditiveChannel (gaussianReal 0 1) (fun y ↦ a * cloud y)
        (fun y ↦ a * priv y) two q₃ z.1 z.2.1 z.2.2) hr₃
      (Function.uncurry (mixedAdditiveChannel (gaussianReal 0 1) two
        (fun y ↦ a * priv y) q₄)) hr₄
      (fun x ↦ (cloud x) ^ 2) (fun x ↦ (priv x) ^ 2) (fun x ↦ (two x) ^ 2)
      hcostC hBC hcostP hBP hcost₂ hB₂ hn hgapC hgapP hgap₂ hmass
  let B := 2 * ((trueThresholdMass (codewordPMF n P)
      (channelPMF n (fun x ↦ Q.bind (fun z ↦
        mixedAdditiveChannel (gaussianReal 0 1) cloud priv q₁ x z))) (r₁ ^ n) +
      ((Mc - 1 : ℕ) : ℝ≥0∞) * ((r₁ : ℝ≥0∞) ^ n)⁻¹) +
    (trueThresholdMass (codewordPMF n Q)
      (channelPMF n (fun z ↦ P.bind (fun x ↦
        mixedAdditiveChannel (gaussianReal 0 1) priv (fun _ : A ↦ 0) q₂ z x))) (r₂ ^ n) +
      ((Mp - 1 : ℕ) : ℝ≥0∞) * ((r₂ : ℝ≥0∞) ^ n)⁻¹) +
    (trueThresholdMass (codewordPMF n P)
      (channelPMF n (fun x ↦ (pairPMF Q T).bind (fun z ↦
        tripleAdditiveChannel (gaussianReal 0 1) (fun y ↦ a * cloud y)
          (fun y ↦ a * priv y) two q₃ x z.1 z.2))) (r₃ ^ n) +
      ((Mc - 1 : ℕ) : ℝ≥0∞) * ((r₃ : ℝ≥0∞) ^ n)⁻¹) +
    (trueThresholdMass (codewordPMF n T)
      (channelPMF n (fun u ↦ Q.bind (fun z ↦
        mixedAdditiveChannel (gaussianReal 0 1) two (fun y ↦ a * priv y) q₄ u z))) (r₄ ^ n) +
      ((M₂ - 1 : ℕ) : ℝ≥0∞) * ((r₄ : ℝ≥0∞) ^ n)⁻¹))
  have hB₁ := thresholdPackingBound_ne_top (M := Mc) (codewordPMF n P)
    (channelPMF n (fun x ↦ Q.bind (fun z ↦
      mixedAdditiveChannel (gaussianReal 0 1) cloud priv q₁ x z))) (r := r₁ ^ n)
    (pow_pos hr₁ n)
  have hB₂ := thresholdPackingBound_ne_top (M := Mp) (codewordPMF n Q)
    (channelPMF n (fun z ↦ P.bind (fun x ↦
      mixedAdditiveChannel (gaussianReal 0 1) priv (fun _ : A ↦ 0) q₂ z x))) (r := r₂ ^ n)
    (pow_pos hr₂ n)
  have hB₃ := thresholdPackingBound_ne_top (M := Mc) (codewordPMF n P)
    (channelPMF n (fun x ↦ (pairPMF Q T).bind (fun z ↦
      tripleAdditiveChannel (gaussianReal 0 1) (fun y ↦ a * cloud y)
        (fun y ↦ a * priv y) two q₃ x z.1 z.2))) (r := r₃ ^ n)
    (pow_pos hr₃ n)
  have hB₄ := thresholdPackingBound_ne_top (M := M₂) (codewordPMF n T)
    (channelPMF n (fun u ↦ Q.bind (fun z ↦
      mixedAdditiveChannel (gaussianReal 0 1) two (fun y ↦ a * priv y) q₄ u z)))
    (r := r₄ ^ n) (pow_pos hr₄ n)
  simp only [ENNReal.coe_pow] at hB₁ hB₂ hB₃ hB₄
  have hB : B ≠ ∞ := by
    dsimp only [B]
    exact ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr
      ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hB₁, hB₂⟩, hB₃⟩, hB₄⟩)
  have hreal : commonFourMixedRealError (codewordPMF n P) (codewordPMF n Q)
      (codewordPMF n T)
      (pairChannelPMF n (Function.uncurry
        (mixedAdditiveChannel (gaussianReal 0 1) cloud priv q₁))) (r₁ ^ n)
      (pairChannelPMF n (Function.uncurry
        (mixedAdditiveChannel (gaussianReal 0 1) priv (fun _ : A ↦ 0) q₂))) (r₂ ^ n)
      (tripleChannelPMF n (fun z ↦ tripleAdditiveChannel (gaussianReal 0 1)
        (fun y ↦ a * cloud y) (fun y ↦ a * priv y) two q₃ z.1 z.2.1 z.2.2)) (r₃ ^ n)
      (pairChannelPMF n (Function.uncurry
        (mixedAdditiveChannel (gaussianReal 0 1) two (fun y ↦ a * priv y) q₄))) (r₄ ^ n)
      c d e ≤ B.toReal :=
    commonFourMixedRealError_le_toReal_of_le (codewordPMF n P) (codewordPMF n Q)
      (codewordPMF n T)
      (pairChannelPMF n (Function.uncurry
        (mixedAdditiveChannel (gaussianReal 0 1) cloud priv q₁))) (r₁ ^ n)
      (pairChannelPMF n (Function.uncurry
        (mixedAdditiveChannel (gaussianReal 0 1) priv (fun _ : A ↦ 0) q₂))) (r₂ ^ n)
      (tripleChannelPMF n (fun z ↦ tripleAdditiveChannel (gaussianReal 0 1)
        (fun y ↦ a * cloud y) (fun y ↦ a * priv y) two q₃ z.1 z.2.1 z.2.2)) (r₃ ^ n)
      (pairChannelPMF n (Function.uncurry
        (mixedAdditiveChannel (gaussianReal 0 1) two (fun y ↦ a * priv y) q₄))) (r₄ ^ n)
      c d e B hB (by simpa only [B, Function.uncurry] using herr)
  refine ⟨c, d, e, ?_, ?_⟩
  · simpa only [finiteBookCost, codewordCost, bookEnergy_realBlockEmbedding] using henergy
  · dsimp only
    rw [← commonFourMixedRealError_eq_publicErrors a cloud priv two q₁ q₂ q₃ q₄
      hq₁ hq₂ hq₃ hq₄ P Q T (r₁ ^ n) (r₂ ^ n) (r₃ ^ n) (r₄ ^ n) c d e]
    have hreal' := hreal
    dsimp only [B] at hreal'
    have hconv := two_mul_four_packingBound_toReal (Mc := Mc) (Mp := Mp) (M₂ := M₂)
      (codewordPMF n P) (codewordPMF n Q)
      (codewordPMF n T)
      (channelPMF n (fun x ↦ Q.bind (fun z ↦
        mixedAdditiveChannel (gaussianReal 0 1) cloud priv q₁ x z)))
      (channelPMF n (fun z ↦ P.bind (fun x ↦
        mixedAdditiveChannel (gaussianReal 0 1) priv (fun _ : A ↦ 0) q₂ z x)))
      (channelPMF n (fun x ↦ (pairPMF Q T).bind (fun z ↦
        tripleAdditiveChannel (gaussianReal 0 1) (fun y ↦ a * cloud y)
          (fun y ↦ a * priv y) two q₃ x z.1 z.2)))
      (channelPMF n (fun u ↦ Q.bind (fun z ↦
        mixedAdditiveChannel (gaussianReal 0 1) two (fun y ↦ a * priv y) q₄ u z)))
      (pow_pos hr₁ n) (pow_pos hr₂ n) (pow_pos hr₃ n) (pow_pos hr₄ n)
    simp only [ENNReal.coe_pow] at hconv
    rw [hconv] at hreal'
    exact hreal'

end
end GaussianZ.LayeredAchievability.CommonFourResidualPublic

#print axioms GaussianZ.LayeredAchievability.CommonFourResidualPublic.exists_common_triple_three_bookEnergies_four_publicError_le
