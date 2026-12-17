import GaussianZ.CommonSuperposition
import GaussianZ.FiniteDMCInformation

/-!
# Strict-rate common-book superposition coding on finite DMCs

This file composes the finite two-book packing theorem with the checked
information-variance tail and exact integer message counts. It concerns finite
DMCs only; physical real quantization, power selection and receiver-two stages
are deliberately left as separate obligations.
-/

namespace GaussianZ.FiniteDMC

open scoped BigOperators ENNReal NNReal
open MeasureTheory Filter Topology

noncomputable section

set_option maxHeartbeats 1000000

universe u s w

/-- One stage's vanishing information-variance/rate-gap majorant. -/
noncomputable def dmcInformationMajorant (V I R δ : ℝ) (n : ℕ) : ℝ :=
  (V / δ ^ 2) / (n : ℝ) + Real.exp ((n : ℝ) * (R - (I - δ)))

/-- Sum of the two actual mixed-book errors, transported to real numbers.
The cloud stage targets `c`; the residual stage targets the same `d` with the
same `c` as its context. -/
noncomputable def commonMixedRealError
    {A : Type u} {S : Type s} {B₁ B₂ : Type w}
    {M N : ℕ} [NeZero M] [NeZero N]
    [Fintype A] [Fintype S] [Fintype B₁] [Fintype B₂]
    (P : PMF A) (Q : PMF S) (K₁ : A → S → PMF B₁) (r₁ : ℝ≥0)
    (K₂ : S → A → PMF B₂) (r₂ : ℝ≥0) (c : Fin M → A) (d : Fin N → S) : ℝ :=
  (mixedAverageThresholdError P Q K₁ r₁ c d).toReal +
    (mixedAverageThresholdError Q P K₂ r₂ d c).toReal

/-- One deterministic pair of books attains the sum of the explicit
information-variance and rate-gap bounds for both memoryless mixed channels. -/
lemma exists_common_pairChannel_information_bound_real
    {X : Type u} {S : Type s} {Y₁ Y₂ : Type w}
    [Fintype X] [Fintype S] [Fintype Y₁] [Fintype Y₂]
    [Nonempty X] [Nonempty S]
    [MeasurableSpace X] [MeasurableSpace S] [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    [MeasurableSingletonClass X] [MeasurableSingletonClass S]
    [MeasurableSingletonClass Y₁] [MeasurableSingletonClass Y₂]
    (p : PMF X) (q : PMF S) (W₁ : X × S → PMF Y₁) (W₂ : S × X → PMF Y₂)
    {M N : ℕ} [NeZero M] [NeZero N] {n : ℕ} (hn : 0 < n)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) :
    ∃ (c : Fin M → Fin n → X) (d : Fin N → Fin n → S),
      commonMixedRealError (M := M) (N := N)
        (codewordPMF n p) (codewordPMF n q) (pairChannelPMF n W₁)
        (expThreshold (dmcMutualInformation p (fun a ↦ q.bind (fun t ↦ W₁ (a, t))) - δ₁) ^ n)
        (pairChannelPMF n W₂)
        (expThreshold (dmcMutualInformation q (fun t ↦ p.bind (fun a ↦ W₂ (t, a))) - δ₂) ^ n)
        c d ≤
      (dmcInformationVariance p (fun a ↦ q.bind (fun t ↦ W₁ (a, t))) /
          ((n : ℝ) * δ₁ ^ 2) +
        ((M - 1 : ℕ) : ℝ) *
          ((Real.exp (dmcMutualInformation p (fun a ↦ q.bind (fun t ↦ W₁ (a, t))) - δ₁)) ^ n)⁻¹) +
      (dmcInformationVariance q (fun t ↦ p.bind (fun a ↦ W₂ (t, a))) /
          ((n : ℝ) * δ₂ ^ 2) +
        ((N - 1 : ℕ) : ℝ) *
          ((Real.exp (dmcMutualInformation q (fun t ↦ p.bind (fun a ↦ W₂ (t, a))) - δ₂)) ^ n)⁻¹) := by
  classical
  obtain ⟨c, d, hcd⟩ := exists_common_codebooks_mixedAverageThresholdError_add_le
    (M := M) (N := N) (codewordPMF n p) (codewordPMF n q)
    (pairChannelPMF n W₁) (pow_pos (expThreshold_pos _) n)
    (pairChannelPMF n W₂) (pow_pos (expThreshold_pos _) n)
  simp only [mixtureChannel_pairChannelPMF_eq] at hcd
  have ht₁ := trueThresholdMass_le_information_variance p
    (fun a ↦ q.bind (fun t ↦ W₁ (a, t))) hn hδ₁
  have ht₂ := trueThresholdMass_le_information_variance q
    (fun t ↦ p.bind (fun a ↦ W₂ (t, a))) hn hδ₂
  have hcd' := hcd.trans (add_le_add (add_le_add ht₁ le_rfl) (add_le_add ht₂ le_rfl))
  have hr₀ (t : ℝ) :
      (((expThreshold t ^ n : ℝ≥0) : ℝ≥0∞)) ≠ 0 := by
    exact_mod_cast (ne_of_gt (pow_pos (expThreshold_pos t) n))
  have hw₁ : ((M - 1 : ℕ) : ℝ≥0∞) *
      (((expThreshold (dmcMutualInformation p (fun a ↦ q.bind (fun t ↦ W₁ (a, t))) - δ₁) ^ n : ℝ≥0) : ℝ≥0∞)⁻¹) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.inv_ne_top.mpr (hr₀ _))
  have hw₂ : ((N - 1 : ℕ) : ℝ≥0∞) *
      (((expThreshold (dmcMutualInformation q (fun t ↦ p.bind (fun a ↦ W₂ (t, a))) - δ₂) ^ n : ℝ≥0) : ℝ≥0∞)⁻¹) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.inv_ne_top.mpr (hr₀ _))
  have hnδ₁ : 0 ≤ dmcInformationVariance p (fun a ↦ q.bind (fun t ↦ W₁ (a, t))) /
      ((n : ℝ) * δ₁ ^ 2) :=
    div_nonneg (dmcInformationVariance_nonneg _ _) (by positivity)
  have hnδ₂ : 0 ≤ dmcInformationVariance q (fun t ↦ p.bind (fun a ↦ W₂ (t, a))) /
      ((n : ℝ) * δ₂ ^ 2) :=
    div_nonneg (dmcInformationVariance_nonneg _ _) (by positivity)
  have hF₁ : ENNReal.ofReal (dmcInformationVariance p
        (fun a ↦ q.bind (fun t ↦ W₁ (a, t))) / ((n : ℝ) * δ₁ ^ 2)) +
      ((M - 1 : ℕ) : ℝ≥0∞) *
        (((expThreshold (dmcMutualInformation p (fun a ↦ q.bind (fun t ↦ W₁ (a, t))) - δ₁) ^ n : ℝ≥0) : ℝ≥0∞)⁻¹) ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hw₁⟩
  have hF₂ : ENNReal.ofReal (dmcInformationVariance q
        (fun t ↦ p.bind (fun a ↦ W₂ (t, a))) / ((n : ℝ) * δ₂ ^ 2)) +
      ((N - 1 : ℕ) : ℝ≥0∞) *
        (((expThreshold (dmcMutualInformation q (fun t ↦ p.bind (fun a ↦ W₂ (t, a))) - δ₂) ^ n : ℝ≥0) : ℝ≥0∞)⁻¹) ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hw₂⟩
  have hF : _ ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hF₁, hF₂⟩
  have hsumtop : mixedAverageThresholdError (codewordPMF n p) (codewordPMF n q)
        (pairChannelPMF n W₁)
        (expThreshold (dmcMutualInformation p (fun a ↦ q.bind (fun t ↦ W₁ (a, t))) - δ₁) ^ n) c d +
      mixedAverageThresholdError (codewordPMF n q) (codewordPMF n p)
        (pairChannelPMF n W₂)
        (expThreshold (dmcMutualInformation q (fun t ↦ p.bind (fun a ↦ W₂ (t, a))) - δ₂) ^ n) d c ≠ ∞ :=
    ne_top_of_le_ne_top hF hcd'
  have hE := ENNReal.add_ne_top.mp hsumtop
  have hreal := ENNReal.toReal_mono hF hcd'
  rw [ENNReal.toReal_add hE.1 hE.2, ENNReal.toReal_add hF₁ hF₂,
    ENNReal.toReal_add ENNReal.ofReal_ne_top hw₁,
    ENNReal.toReal_add ENNReal.ofReal_ne_top hw₂,
    ENNReal.toReal_ofReal hnδ₁, ENNReal.toReal_ofReal hnδ₂,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast] at hreal
  refine ⟨c, d, ?_⟩
  simpa only [commonMixedRealError, ENNReal.coe_pow, ENNReal.toReal_pow,
    ENNReal.coe_toReal, coe_expThreshold] using hreal

/-- The common cloud book chosen at each blocklength. At blocklength zero the
choice is immaterial; the positive-block branch is the finite bound above. -/
noncomputable def commonInformationCloudCode
    {X : Type u} {S : Type s} {Y₁ Y₂ : Type w}
    [Fintype X] [Fintype S] [Fintype Y₁] [Fintype Y₂]
    [Nonempty X] [Nonempty S]
    [MeasurableSpace X] [MeasurableSpace S] [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    [MeasurableSingletonClass X] [MeasurableSingletonClass S]
    [MeasurableSingletonClass Y₁] [MeasurableSingletonClass Y₂]
    (p : PMF X) (q : PMF S) (W₁ : X × S → PMF Y₁) (W₂ : S × X → PMF Y₂)
    (R₁ R₂ δ₁ δ₂ : ℝ) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (n : ℕ) :
    Fin (dmcMessageCount R₁ n) → Fin n → X :=
  if hn : 0 < n then
    Classical.choose (exists_common_pairChannel_information_bound_real
      (M := dmcMessageCount R₁ n) (N := dmcMessageCount R₂ n)
      p q W₁ W₂ hn hδ₁ hδ₂)
  else fun _ _ ↦ Classical.choice (show Nonempty X from inferInstance)

/-- The private book returned by the same common-selection witness. -/
noncomputable def commonInformationPrivateCode
    {X : Type u} {S : Type s} {Y₁ Y₂ : Type w}
    [Fintype X] [Fintype S] [Fintype Y₁] [Fintype Y₂]
    [Nonempty X] [Nonempty S]
    [MeasurableSpace X] [MeasurableSpace S] [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    [MeasurableSingletonClass X] [MeasurableSingletonClass S]
    [MeasurableSingletonClass Y₁] [MeasurableSingletonClass Y₂]
    (p : PMF X) (q : PMF S) (W₁ : X × S → PMF Y₁) (W₂ : S × X → PMF Y₂)
    (R₁ R₂ δ₁ δ₂ : ℝ) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (n : ℕ) :
    Fin (dmcMessageCount R₂ n) → Fin n → S :=
  if hn : 0 < n then
    Classical.choose (Classical.choose_spec
      (exists_common_pairChannel_information_bound_real
        (M := dmcMessageCount R₁ n) (N := dmcMessageCount R₂ n)
        p q W₁ W₂ hn hδ₁ hδ₂))
  else fun _ _ ↦ Classical.choice (show Nonempty S from inferInstance)

/-- Exact finite-bound specification for the selected common pair. -/
lemma commonInformationCode_bound
    {X : Type u} {S : Type s} {Y₁ Y₂ : Type w}
    [Fintype X] [Fintype S] [Fintype Y₁] [Fintype Y₂]
    [Nonempty X] [Nonempty S]
    [MeasurableSpace X] [MeasurableSpace S] [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    [MeasurableSingletonClass X] [MeasurableSingletonClass S]
    [MeasurableSingletonClass Y₁] [MeasurableSingletonClass Y₂]
    (p : PMF X) (q : PMF S) (W₁ : X × S → PMF Y₁) (W₂ : S × X → PMF Y₂)
    (R₁ R₂ δ₁ δ₂ : ℝ) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) {n : ℕ} (hn : 0 < n) :
    commonMixedRealError (M := dmcMessageCount R₁ n) (N := dmcMessageCount R₂ n)
      (codewordPMF n p) (codewordPMF n q) (pairChannelPMF n W₁)
      (expThreshold (dmcMutualInformation p (fun a ↦ q.bind (fun t ↦ W₁ (a, t))) - δ₁) ^ n)
      (pairChannelPMF n W₂)
      (expThreshold (dmcMutualInformation q (fun t ↦ p.bind (fun a ↦ W₂ (t, a))) - δ₂) ^ n)
      (commonInformationCloudCode p q W₁ W₂ R₁ R₂ δ₁ δ₂ hδ₁ hδ₂ n)
      (commonInformationPrivateCode p q W₁ W₂ R₁ R₂ δ₁ δ₂ hδ₁ hδ₂ n) ≤
    (dmcInformationVariance p (fun a ↦ q.bind (fun t ↦ W₁ (a, t))) /
        ((n : ℝ) * δ₁ ^ 2) +
      ((dmcMessageCount R₁ n - 1 : ℕ) : ℝ) *
        ((Real.exp (dmcMutualInformation p (fun a ↦ q.bind (fun t ↦ W₁ (a, t))) - δ₁)) ^ n)⁻¹) +
    (dmcInformationVariance q (fun t ↦ p.bind (fun a ↦ W₂ (t, a))) /
        ((n : ℝ) * δ₂ ^ 2) +
      ((dmcMessageCount R₂ n - 1 : ℕ) : ℝ) *
        ((Real.exp (dmcMutualInformation q (fun t ↦ p.bind (fun a ↦ W₂ (t, a))) - δ₂)) ^ n)⁻¹) := by
  classical
  rw [commonInformationCloudCode, commonInformationPrivateCode, dif_pos hn, dif_pos hn]
  exact Classical.choose_spec (Classical.choose_spec
    (exists_common_pairChannel_information_bound_real
      (M := dmcMessageCount R₁ n) (N := dmcMessageCount R₂ n)
      p q W₁ W₂ hn hδ₁ hδ₂))

/-- Real error of the two selected stages, with their common books and their
actual finite mixed channels. -/
noncomputable def commonInformationCodeError
    {X : Type u} {S : Type s} {Y₁ Y₂ : Type w}
    [Fintype X] [Fintype S] [Fintype Y₁] [Fintype Y₂]
    [Nonempty X] [Nonempty S]
    [MeasurableSpace X] [MeasurableSpace S] [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    [MeasurableSingletonClass X] [MeasurableSingletonClass S]
    [MeasurableSingletonClass Y₁] [MeasurableSingletonClass Y₂]
    (p : PMF X) (q : PMF S) (W₁ : X × S → PMF Y₁) (W₂ : S × X → PMF Y₂)
    (R₁ R₂ δ₁ δ₂ : ℝ) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (n : ℕ) : ℝ :=
  commonMixedRealError (M := dmcMessageCount R₁ n) (N := dmcMessageCount R₂ n)
    (codewordPMF n p) (codewordPMF n q) (pairChannelPMF n W₁)
    (expThreshold (dmcMutualInformation p (fun a ↦ q.bind (fun t ↦ W₁ (a, t))) - δ₁) ^ n)
    (pairChannelPMF n W₂)
    (expThreshold (dmcMutualInformation q (fun t ↦ p.bind (fun a ↦ W₂ (t, a))) - δ₂) ^ n)
    (commonInformationCloudCode p q W₁ W₂ R₁ R₂ δ₁ δ₂ hδ₁ hδ₂ n)
    (commonInformationPrivateCode p q W₁ W₂ R₁ R₂ δ₁ δ₂ hδ₁ hδ₂ n)

/-- The selected common pair has the explicit vanishing majorant at every
positive blocklength. -/
lemma commonInformationCode_error_le
    {X : Type u} {S : Type s} {Y₁ Y₂ : Type w}
    [Fintype X] [Fintype S] [Fintype Y₁] [Fintype Y₂]
    [Nonempty X] [Nonempty S]
    [MeasurableSpace X] [MeasurableSpace S] [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    [MeasurableSingletonClass X] [MeasurableSingletonClass S]
    [MeasurableSingletonClass Y₁] [MeasurableSingletonClass Y₂]
    (p : PMF X) (q : PMF S) (W₁ : X × S → PMF Y₁) (W₂ : S × X → PMF Y₂)
    (R₁ R₂ δ₁ δ₂ : ℝ) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) {n : ℕ} (hn : 0 < n) :
    commonMixedRealError (M := dmcMessageCount R₁ n) (N := dmcMessageCount R₂ n)
      (codewordPMF n p) (codewordPMF n q) (pairChannelPMF n W₁)
      (expThreshold (dmcMutualInformation p (fun a ↦ q.bind (fun t ↦ W₁ (a, t))) - δ₁) ^ n)
      (pairChannelPMF n W₂)
      (expThreshold (dmcMutualInformation q (fun t ↦ p.bind (fun a ↦ W₂ (t, a))) - δ₂) ^ n)
      (commonInformationCloudCode p q W₁ W₂ R₁ R₂ δ₁ δ₂ hδ₁ hδ₂ n)
      (commonInformationPrivateCode p q W₁ W₂ R₁ R₂ δ₁ δ₂ hδ₁ hδ₂ n) ≤
    dmcInformationMajorant
      (dmcInformationVariance p (fun a ↦ q.bind (fun t ↦ W₁ (a, t))))
      (dmcMutualInformation p (fun a ↦ q.bind (fun t ↦ W₁ (a, t)))) R₁ δ₁ n +
    dmcInformationMajorant
      (dmcInformationVariance q (fun t ↦ p.bind (fun a ↦ W₂ (t, a))))
      (dmcMutualInformation q (fun t ↦ p.bind (fun a ↦ W₂ (t, a)))) R₂ δ₂ n := by
  classical
  apply (commonInformationCode_bound p q W₁ W₂ R₁ R₂ δ₁ δ₂ hδ₁ hδ₂ hn).trans
  have hfloor₁ : ((dmcMessageCount R₁ n - 1 : ℕ) : ℝ) ≤ Real.exp ((n : ℝ) * R₁) := by
    rw [dmcMessageCount_sub_one]
    exact Nat.floor_le (Real.exp_nonneg _)
  have hfloor₂ : ((dmcMessageCount R₂ n - 1 : ℕ) : ℝ) ≤ Real.exp ((n : ℝ) * R₂) := by
    rw [dmcMessageCount_sub_one]
    exact Nat.floor_le (Real.exp_nonneg _)
  have hmul₁ : ((dmcMessageCount R₁ n - 1 : ℕ) : ℝ) *
      ((Real.exp (dmcMutualInformation p (fun a ↦ q.bind (fun t ↦ W₁ (a, t))) - δ₁)) ^ n)⁻¹ ≤
      Real.exp ((n : ℝ) * R₁) *
        ((Real.exp (dmcMutualInformation p (fun a ↦ q.bind (fun t ↦ W₁ (a, t))) - δ₁)) ^ n)⁻¹ :=
    mul_le_mul_of_nonneg_right hfloor₁ (by positivity)
  have hmul₂ : ((dmcMessageCount R₂ n - 1 : ℕ) : ℝ) *
      ((Real.exp (dmcMutualInformation q (fun t ↦ p.bind (fun a ↦ W₂ (t, a))) - δ₂)) ^ n)⁻¹ ≤
      Real.exp ((n : ℝ) * R₂) *
        ((Real.exp (dmcMutualInformation q (fun t ↦ p.bind (fun a ↦ W₂ (t, a))) - δ₂)) ^ n)⁻¹ :=
    mul_le_mul_of_nonneg_right hfloor₂ (by positivity)
  rw [exp_mul_inv_exp_pow] at hmul₁ hmul₂
  have hn₀ : (n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
  have hvar₁ : dmcInformationVariance p (fun a ↦ q.bind (fun t ↦ W₁ (a, t))) /
      ((n : ℝ) * δ₁ ^ 2) =
      (dmcInformationVariance p (fun a ↦ q.bind (fun t ↦ W₁ (a, t))) / δ₁ ^ 2) / (n : ℝ) := by
    have hδ₀ : δ₁ ≠ 0 := ne_of_gt hδ₁
    field_simp
  have hvar₂ : dmcInformationVariance q (fun t ↦ p.bind (fun a ↦ W₂ (t, a))) /
      ((n : ℝ) * δ₂ ^ 2) =
      (dmcInformationVariance q (fun t ↦ p.bind (fun a ↦ W₂ (t, a))) / δ₂ ^ 2) / (n : ℝ) := by
    have hδ₀ : δ₂ ≠ 0 := ne_of_gt hδ₂
    field_simp
  unfold dmcInformationMajorant
  rw [← hvar₁, ← hvar₂]
  exact add_le_add (add_le_add le_rfl hmul₁) (add_le_add le_rfl hmul₂)

/-- Both actual mixed-book errors vanish together whenever the two strict
rate-gap hypotheses hold. -/
lemma commonInformationCode_error_tendsto
    {X : Type u} {S : Type s} {Y₁ Y₂ : Type w}
    [Fintype X] [Fintype S] [Fintype Y₁] [Fintype Y₂]
    [Nonempty X] [Nonempty S]
    [MeasurableSpace X] [MeasurableSpace S] [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    [MeasurableSingletonClass X] [MeasurableSingletonClass S]
    [MeasurableSingletonClass Y₁] [MeasurableSingletonClass Y₂]
    (p : PMF X) (q : PMF S) (W₁ : X × S → PMF Y₁) (W₂ : S × X → PMF Y₂)
    (R₁ R₂ δ₁ δ₂ : ℝ) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (hgap₁ : R₁ < dmcMutualInformation p (fun a ↦ q.bind (fun t ↦ W₁ (a, t))) - δ₁)
    (hgap₂ : R₂ < dmcMutualInformation q (fun t ↦ p.bind (fun a ↦ W₂ (t, a))) - δ₂) :
    Tendsto (fun n ↦ commonInformationCodeError p q W₁ W₂ R₁ R₂ δ₁ δ₂ hδ₁ hδ₂ n)
      atTop (nhds 0) := by
  classical
  have h₁ := tendsto_informationCode_majorant p
    (fun a ↦ q.bind (fun t ↦ W₁ (a, t))) R₁ δ₁ hgap₁
  have h₂ := tendsto_informationCode_majorant q
    (fun t ↦ p.bind (fun a ↦ W₂ (t, a))) R₂ δ₂ hgap₂
  have hmajor : Tendsto (fun n ↦
      dmcInformationMajorant
        (dmcInformationVariance p (fun a ↦ q.bind (fun t ↦ W₁ (a, t))))
        (dmcMutualInformation p (fun a ↦ q.bind (fun t ↦ W₁ (a, t)))) R₁ δ₁ n +
      dmcInformationMajorant
        (dmcInformationVariance q (fun t ↦ p.bind (fun a ↦ W₂ (t, a))))
        (dmcMutualInformation q (fun t ↦ p.bind (fun a ↦ W₂ (t, a)))) R₂ δ₂ n)
      atTop (nhds 0) := by
    simpa only [dmcInformationMajorant, zero_add] using h₁.add h₂
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmajor
  · exact Eventually.of_forall fun n ↦ by
      unfold commonInformationCodeError commonMixedRealError
      exact add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact commonInformationCode_error_le p q W₁ W₂ R₁ R₂ δ₁ δ₂ hδ₁ hδ₂ hn

/-- **Common superposition books below the two effective mutual informations.**
The message cardinalities are the explicit integer counts from direction A,
their logarithmic rates are exact, and one common pair of deterministic books
controls both actual mixed channels. -/
lemma commonInformationCode_achieves_below_mutualInformation
    {X : Type u} {S : Type s} {Y₁ Y₂ : Type w}
    [Fintype X] [Fintype S] [Fintype Y₁] [Fintype Y₂]
    [Nonempty X] [Nonempty S]
    [MeasurableSpace X] [MeasurableSpace S] [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    [MeasurableSingletonClass X] [MeasurableSingletonClass S]
    [MeasurableSingletonClass Y₁] [MeasurableSingletonClass Y₂]
    (p : PMF X) (q : PMF S) (W₁ : X × S → PMF Y₁) (W₂ : S × X → PMF Y₂)
    {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (hRI₁ : R₁ < dmcMutualInformation p (fun a ↦ q.bind (fun t ↦ W₁ (a, t))))
    (hRI₂ : R₂ < dmcMutualInformation q (fun t ↦ p.bind (fun a ↦ W₂ (t, a)))) :
    Tendsto (fun n ↦ Real.log (dmcMessageCount R₁ n) / (n : ℝ)) atTop (nhds R₁) ∧
    Tendsto (fun n ↦ Real.log (dmcMessageCount R₂ n) / (n : ℝ)) atTop (nhds R₂) ∧
    Tendsto (fun n ↦ commonInformationCodeError p q W₁ W₂ R₁ R₂
      ((dmcMutualInformation p (fun a ↦ q.bind (fun t ↦ W₁ (a, t))) - R₁) / 2)
      ((dmcMutualInformation q (fun t ↦ p.bind (fun a ↦ W₂ (t, a))) - R₂) / 2)
      (by linarith) (by linarith) n) atTop (nhds 0) := by
  have hδ₁ : 0 < (dmcMutualInformation p (fun a ↦ q.bind (fun t ↦ W₁ (a, t))) - R₁) / 2 := by
    linarith
  have hδ₂ : 0 < (dmcMutualInformation q (fun t ↦ p.bind (fun a ↦ W₂ (t, a))) - R₂) / 2 := by
    linarith
  have hgap₁ : R₁ < dmcMutualInformation p (fun a ↦ q.bind (fun t ↦ W₁ (a, t))) -
      (dmcMutualInformation p (fun a ↦ q.bind (fun t ↦ W₁ (a, t))) - R₁) / 2 := by
    linarith
  have hgap₂ : R₂ < dmcMutualInformation q (fun t ↦ p.bind (fun a ↦ W₂ (t, a))) -
      (dmcMutualInformation q (fun t ↦ p.bind (fun a ↦ W₂ (t, a))) - R₂) / 2 := by
    linarith
  exact ⟨dmcMessageCount_rate_tendsto hR₁, dmcMessageCount_rate_tendsto hR₂,
    commonInformationCode_error_tendsto p q W₁ W₂ R₁ R₂ _ _ hδ₁ hδ₂ hgap₁ hgap₂⟩

end
end GaussianZ.FiniteDMC

#print axioms GaussianZ.FiniteDMC.exists_common_pairChannel_information_bound_real
#print axioms GaussianZ.FiniteDMC.commonInformationCode_bound
#print axioms GaussianZ.FiniteDMC.commonInformationCode_error_le
#print axioms GaussianZ.FiniteDMC.commonInformationCode_error_tendsto
#print axioms GaussianZ.FiniteDMC.commonInformationCode_achieves_below_mutualInformation
