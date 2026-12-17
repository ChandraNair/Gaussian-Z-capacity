import GaussianZ.CommonFourResidualSelection
import GaussianZ.CommonSuperpositionInformation

/-!
# Information bounds for the common four-residual selection

This file instantiates the common finite selection with the four effective
memoryless channels.  In particular, receiver two uses the exact channel
obtained by averaging its two independent context inputs.  The selected books
are deterministic finite codebooks; no law is imposed on them after selection.
-/

namespace GaussianZ.FiniteDMC

open scoped BigOperators ENNReal NNReal
open MeasureTheory Filter Topology

noncomputable section

set_option maxHeartbeats 1000000

universe u s t w

/-- A one-letter channel after averaging one independent context input. -/
noncomputable def contextDMC {A : Type u} {S : Type s} {B : Type w}
    [Fintype A] [Fintype S] [Fintype B]
    (q : PMF S) (W : A × S → PMF B) : A → PMF B :=
  fun a ↦ q.bind (fun s ↦ W (a, s))

/-- The exact receiver-two channel after averaging its two independent
context inputs.  This is deliberately not a product of two separate error
bounds. -/
noncomputable def pairContextDMC {A : Type u} {S : Type s} {U : Type t} {B : Type w}
    [Fintype A] [Fintype S] [Fintype U] [Fintype B]
    (q : PMF S) (t : PMF U) (W : A × S × U → PMF B) : A → PMF B :=
  fun a ↦ (pairPMF q t).bind (fun z ↦ W (a, z.1, z.2))

/-- The four actual mixed-book errors, transported to real numbers. -/
noncomputable def commonFourMixedRealError
    {A : Type u} {S : Type s} {U : Type t}
    {B₁ B₂ B₃ B₄ : Type w} {Mc Mp M₂ : ℕ}
    [NeZero Mc] [NeZero Mp] [NeZero M₂]
    [Fintype A] [Fintype S] [Fintype U]
    [Fintype B₁] [Fintype B₂] [Fintype B₃] [Fintype B₄]
    (P : PMF A) (Q : PMF S) (T : PMF U)
    (K₁ : A → S → PMF B₁) (r₁ : ℝ≥0)
    (K₂ : S → A → PMF B₂) (r₂ : ℝ≥0)
    (K₃ : A → S → U → PMF B₃) (r₃ : ℝ≥0)
    (K₄ : U → S → PMF B₄) (r₄ : ℝ≥0)
    (c : Fin Mc → A) (d : Fin Mp → S) (e : Fin M₂ → U) : ℝ :=
  (mixedAverageThresholdError P Q K₁ r₁ c d).toReal +
    (mixedAverageThresholdError Q P K₂ r₂ d c).toReal +
    (pairMixedAverageThresholdError P Q T K₃ r₃ c d e).toReal +
    (mixedAverageThresholdError T Q K₄ r₄ e d).toReal

/-- One deterministic triple attains the sum of the four explicit
information-variance and rate-gap bounds.  All bounds concern the exact
one-letter effective channels appearing in the finite block selection. -/
lemma exists_common_triple_pairChannel_information_bound_real
    {X : Type u} {S : Type s} {U : Type t}
    {Y₁ Y₂ Y₃ Y₄ : Type w}
    [Fintype X] [Fintype S] [Fintype U]
    [Fintype Y₁] [Fintype Y₂] [Fintype Y₃] [Fintype Y₄]
    [Nonempty X] [Nonempty S] [Nonempty U]
    [MeasurableSpace X] [MeasurableSpace S] [MeasurableSpace U]
    [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    [MeasurableSpace Y₃] [MeasurableSpace Y₄]
    [MeasurableSingletonClass X] [MeasurableSingletonClass S]
    [MeasurableSingletonClass U] [MeasurableSingletonClass Y₁]
    [MeasurableSingletonClass Y₂] [MeasurableSingletonClass Y₃]
    [MeasurableSingletonClass Y₄]
    (p : PMF X) (q : PMF S) (t : PMF U)
    (W₁ : X × S → PMF Y₁) (W₂ : S × X → PMF Y₂)
    (W₃ : X × S × U → PMF Y₃) (W₄ : U × S → PMF Y₄)
    {Mc Mp M₂ : ℕ} [NeZero Mc] [NeZero Mp] [NeZero M₂]
    {n : ℕ} (hn : 0 < n)
    {δ₁ δ₂ δ₃ δ₄ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (hδ₃ : 0 < δ₃) (hδ₄ : 0 < δ₄) :
    ∃ (c : Fin Mc → Fin n → X) (d : Fin Mp → Fin n → S)
      (e : Fin M₂ → Fin n → U),
      commonFourMixedRealError
        (codewordPMF n p) (codewordPMF n q) (codewordPMF n t)
        (pairChannelPMF n W₁)
          (expThreshold (dmcMutualInformation p (contextDMC q W₁) - δ₁) ^ n)
        (pairChannelPMF n W₂)
          (expThreshold (dmcMutualInformation q
            (fun s ↦ p.bind (fun a ↦ W₂ (s, a))) - δ₂) ^ n)
        (tripleChannelPMF n W₃)
          (expThreshold (dmcMutualInformation p (pairContextDMC q t W₃) - δ₃) ^ n)
        (pairChannelPMF n W₄)
          (expThreshold (dmcMutualInformation t
            (fun u ↦ q.bind (fun s ↦ W₄ (u, s))) - δ₄) ^ n)
        c d e ≤
      (dmcInformationVariance p (contextDMC q W₁) / ((n : ℝ) * δ₁ ^ 2) +
        ((Mc - 1 : ℕ) : ℝ) *
          ((Real.exp (dmcMutualInformation p (contextDMC q W₁) - δ₁)) ^ n)⁻¹) +
      (dmcInformationVariance q (fun s ↦ p.bind (fun a ↦ W₂ (s, a))) /
          ((n : ℝ) * δ₂ ^ 2) +
        ((Mp - 1 : ℕ) : ℝ) *
          ((Real.exp (dmcMutualInformation q
            (fun s ↦ p.bind (fun a ↦ W₂ (s, a))) - δ₂)) ^ n)⁻¹) +
      (dmcInformationVariance p (pairContextDMC q t W₃) / ((n : ℝ) * δ₃ ^ 2) +
        ((Mc - 1 : ℕ) : ℝ) *
          ((Real.exp (dmcMutualInformation p (pairContextDMC q t W₃) - δ₃)) ^ n)⁻¹) +
      (dmcInformationVariance t (fun u ↦ q.bind (fun s ↦ W₄ (u, s))) /
          ((n : ℝ) * δ₄ ^ 2) +
        ((M₂ - 1 : ℕ) : ℝ) *
          ((Real.exp (dmcMutualInformation t
            (fun u ↦ q.bind (fun s ↦ W₄ (u, s))) - δ₄)) ^ n)⁻¹) := by
  classical
  let K₁ := contextDMC q W₁
  let K₂ := fun s ↦ p.bind (fun a ↦ W₂ (s, a))
  let K₃ := pairContextDMC q t W₃
  let K₄ := fun u ↦ q.bind (fun s ↦ W₄ (u, s))
  obtain ⟨c, d, e, h⟩ := exists_common_triple_four_pairChannelThresholdError_le_inv
    (Mc := Mc) (Mp := Mp) (M₂ := M₂) n p q t W₁
      (r₁ := expThreshold (dmcMutualInformation p K₁ - δ₁))
      (expThreshold_pos _) W₂
      (r₂ := expThreshold (dmcMutualInformation q K₂ - δ₂))
      (expThreshold_pos _) W₃
      (r₃ := expThreshold (dmcMutualInformation p K₃ - δ₃))
      (expThreshold_pos _) W₄
      (r₄ := expThreshold (dmcMutualInformation t K₄ - δ₄))
      (expThreshold_pos _)
  have ht₁ := trueThresholdMass_le_information_variance p K₁ hn hδ₁
  have ht₂ := trueThresholdMass_le_information_variance q K₂ hn hδ₂
  have ht₃ := trueThresholdMass_le_information_variance p K₃ hn hδ₃
  have ht₄ := trueThresholdMass_le_information_variance t K₄ hn hδ₄
  have hcd' := h.trans (add_le_add
    (add_le_add
      (add_le_add (add_le_add ht₁ le_rfl) (add_le_add ht₂ le_rfl))
      (add_le_add ht₃ le_rfl))
    (add_le_add ht₄ le_rfl))
  have hr₀ (r : ℝ) : (((expThreshold r ^ n : ℝ≥0) : ℝ≥0∞)) ≠ 0 := by
    exact_mod_cast (ne_of_gt (pow_pos (expThreshold_pos r) n))
  have hw₁ : ((Mc - 1 : ℕ) : ℝ≥0∞) *
      (((expThreshold (dmcMutualInformation p K₁ - δ₁) ^ n : ℝ≥0) : ℝ≥0∞)⁻¹) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.inv_ne_top.mpr (hr₀ _))
  have hw₂ : ((Mp - 1 : ℕ) : ℝ≥0∞) *
      (((expThreshold (dmcMutualInformation q K₂ - δ₂) ^ n : ℝ≥0) : ℝ≥0∞)⁻¹) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.inv_ne_top.mpr (hr₀ _))
  have hw₃ : ((Mc - 1 : ℕ) : ℝ≥0∞) *
      (((expThreshold (dmcMutualInformation p K₃ - δ₃) ^ n : ℝ≥0) : ℝ≥0∞)⁻¹) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.inv_ne_top.mpr (hr₀ _))
  have hw₄ : ((M₂ - 1 : ℕ) : ℝ≥0∞) *
      (((expThreshold (dmcMutualInformation t K₄ - δ₄) ^ n : ℝ≥0) : ℝ≥0∞)⁻¹) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.inv_ne_top.mpr (hr₀ _))
  have hF₁ : ENNReal.ofReal (dmcInformationVariance p K₁ / ((n : ℝ) * δ₁ ^ 2)) +
      ((Mc - 1 : ℕ) : ℝ≥0∞) *
        (((expThreshold (dmcMutualInformation p K₁ - δ₁) ^ n : ℝ≥0) : ℝ≥0∞)⁻¹) ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hw₁⟩
  have hF₂ : ENNReal.ofReal (dmcInformationVariance q K₂ / ((n : ℝ) * δ₂ ^ 2)) +
      ((Mp - 1 : ℕ) : ℝ≥0∞) *
        (((expThreshold (dmcMutualInformation q K₂ - δ₂) ^ n : ℝ≥0) : ℝ≥0∞)⁻¹) ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hw₂⟩
  have hF₃ : ENNReal.ofReal (dmcInformationVariance p K₃ / ((n : ℝ) * δ₃ ^ 2)) +
      ((Mc - 1 : ℕ) : ℝ≥0∞) *
        (((expThreshold (dmcMutualInformation p K₃ - δ₃) ^ n : ℝ≥0) : ℝ≥0∞)⁻¹) ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hw₃⟩
  have hF₄ : ENNReal.ofReal (dmcInformationVariance t K₄ / ((n : ℝ) * δ₄ ^ 2)) +
      ((M₂ - 1 : ℕ) : ℝ≥0∞) *
        (((expThreshold (dmcMutualInformation t K₄ - δ₄) ^ n : ℝ≥0) : ℝ≥0∞)⁻¹) ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hw₄⟩
  have hF₁₂ := ENNReal.add_ne_top.mpr ⟨hF₁, hF₂⟩
  have hF₁₂₃ := ENNReal.add_ne_top.mpr ⟨hF₁₂, hF₃⟩
  have hF := ENNReal.add_ne_top.mpr ⟨hF₁₂₃, hF₄⟩
  have hsumtop : mixedAverageThresholdError (codewordPMF n p) (codewordPMF n q)
        (pairChannelPMF n W₁)
        (expThreshold (dmcMutualInformation p K₁ - δ₁) ^ n) c d +
      mixedAverageThresholdError (codewordPMF n q) (codewordPMF n p)
        (pairChannelPMF n W₂)
        (expThreshold (dmcMutualInformation q K₂ - δ₂) ^ n) d c +
      pairMixedAverageThresholdError (codewordPMF n p) (codewordPMF n q)
        (codewordPMF n t) (tripleChannelPMF n W₃)
        (expThreshold (dmcMutualInformation p K₃ - δ₃) ^ n) c d e +
      mixedAverageThresholdError (codewordPMF n t) (codewordPMF n q)
        (pairChannelPMF n W₄)
        (expThreshold (dmcMutualInformation t K₄ - δ₄) ^ n) e d ≠ ∞ :=
    ne_top_of_le_ne_top hF hcd'
  have hE₁₂₃ := (ENNReal.add_ne_top.mp hsumtop).1
  have hE₁₂ := (ENNReal.add_ne_top.mp hE₁₂₃).1
  have hE₁ := (ENNReal.add_ne_top.mp hE₁₂).1
  have hE₂ := (ENNReal.add_ne_top.mp hE₁₂).2
  have hE₃ := (ENNReal.add_ne_top.mp hE₁₂₃).2
  have hE₄ := (ENNReal.add_ne_top.mp hsumtop).2
  have hreal := ENNReal.toReal_mono hF hcd'
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr
      ⟨ENNReal.add_ne_top.mpr ⟨hE₁, hE₂⟩, hE₃⟩) hE₄,
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hE₁, hE₂⟩) hE₃,
    ENNReal.toReal_add hE₁ hE₂,
    ENNReal.toReal_add hF₁₂₃ hF₄, ENNReal.toReal_add hF₁₂ hF₃,
    ENNReal.toReal_add hF₁ hF₂,
    ENNReal.toReal_add ENNReal.ofReal_ne_top hw₁,
    ENNReal.toReal_add ENNReal.ofReal_ne_top hw₂,
    ENNReal.toReal_add ENNReal.ofReal_ne_top hw₃,
    ENNReal.toReal_add ENNReal.ofReal_ne_top hw₄,
    ENNReal.toReal_ofReal (div_nonneg (dmcInformationVariance_nonneg _ _) (by positivity)),
    ENNReal.toReal_ofReal (div_nonneg (dmcInformationVariance_nonneg _ _) (by positivity)),
    ENNReal.toReal_ofReal (div_nonneg (dmcInformationVariance_nonneg _ _) (by positivity)),
    ENNReal.toReal_ofReal (div_nonneg (dmcInformationVariance_nonneg _ _) (by positivity)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_inv] at hreal
  simp only [ENNReal.toReal_natCast] at hreal
  refine ⟨c, d, e, ?_⟩
  simpa only [commonFourMixedRealError, K₁, K₂, K₃, K₄,
    ENNReal.coe_pow, ENNReal.toReal_pow, ENNReal.coe_toReal, coe_expThreshold] using hreal


/-- Convert one finite wrong-pair bound to its asymptotic majorant. -/
lemma dmcPackingTerm_le_informationMajorant (V I R δ : ℝ) (n : ℕ)
    (hn : 0 < n) (hδ : 0 < δ) :
    V / ((n : ℝ) * δ ^ 2) +
        ((dmcMessageCount R n - 1 : ℕ) : ℝ) *
          ((Real.exp (I - δ)) ^ n)⁻¹ ≤
      dmcInformationMajorant V I R δ n := by
  have hfloor : ((dmcMessageCount R n - 1 : ℕ) : ℝ) ≤ Real.exp ((n : ℝ) * R) := by
    rw [dmcMessageCount_sub_one]
    exact Nat.floor_le (Real.exp_nonneg _)
  have hmul : ((dmcMessageCount R n - 1 : ℕ) : ℝ) *
      ((Real.exp (I - δ)) ^ n)⁻¹ ≤
      Real.exp ((n : ℝ) * R) * ((Real.exp (I - δ)) ^ n)⁻¹ :=
    mul_le_mul_of_nonneg_right hfloor (by positivity)
  rw [exp_mul_inv_exp_pow] at hmul
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
  have hδ0 : δ ≠ 0 := ne_of_gt hδ
  have hvar : V / ((n : ℝ) * δ ^ 2) = (V / δ ^ 2) / (n : ℝ) := by
    field_simp
  unfold dmcInformationMajorant
  rw [← hvar]
  exact add_le_add le_rfl hmul

/-- **Common finite codes below all four effective mutual informations.**
There are only three message rates: the cloud rate is shared by receiver one's
cloud stage and receiver two's cloud stage.  The existential witnesses are
actual deterministic finite books at every blocklength, with the usual exact
integer-cardinality rate limits. -/
lemma exists_commonFour_informationCode_achieves_below_mutualInformation
    {X : Type u} {S : Type s} {U : Type t}
    {Y₁ Y₂ Y₃ Y₄ : Type w}
    [Fintype X] [Fintype S] [Fintype U]
    [Fintype Y₁] [Fintype Y₂] [Fintype Y₃] [Fintype Y₄]
    [Nonempty X] [Nonempty S] [Nonempty U]
    [MeasurableSpace X] [MeasurableSpace S] [MeasurableSpace U]
    [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    [MeasurableSpace Y₃] [MeasurableSpace Y₄]
    [MeasurableSingletonClass X] [MeasurableSingletonClass S]
    [MeasurableSingletonClass U] [MeasurableSingletonClass Y₁]
    [MeasurableSingletonClass Y₂] [MeasurableSingletonClass Y₃]
    [MeasurableSingletonClass Y₄]
    (p : PMF X) (q : PMF S) (t : PMF U)
    (W₁ : X × S → PMF Y₁) (W₂ : S × X → PMF Y₂)
    (W₃ : X × S × U → PMF Y₃) (W₄ : U × S → PMF Y₄)
    {Rc Rp R₂ : ℝ} (hRc : 0 ≤ Rc) (hRp : 0 ≤ Rp) (hR₂ : 0 ≤ R₂)
    (hRI₁ : Rc < dmcMutualInformation p (contextDMC q W₁))
    (hRI₂ : Rp < dmcMutualInformation q (fun s ↦ p.bind (fun a ↦ W₂ (s, a))))
    (hRI₃ : Rc < dmcMutualInformation p (pairContextDMC q t W₃))
    (hRI₄ : R₂ < dmcMutualInformation t (fun u ↦ q.bind (fun s ↦ W₄ (u, s)))) :
    ∃ (c : ∀ n : ℕ, Fin (dmcMessageCount Rc n) → Fin n → X)
      (d : ∀ n : ℕ, Fin (dmcMessageCount Rp n) → Fin n → S)
      (e : ∀ n : ℕ, Fin (dmcMessageCount R₂ n) → Fin n → U),
      Tendsto (fun n ↦ Real.log (dmcMessageCount Rc n) / (n : ℝ)) atTop (nhds Rc) ∧
      Tendsto (fun n ↦ Real.log (dmcMessageCount Rp n) / (n : ℝ)) atTop (nhds Rp) ∧
      Tendsto (fun n ↦ Real.log (dmcMessageCount R₂ n) / (n : ℝ)) atTop (nhds R₂) ∧
      Tendsto (fun n ↦ commonFourMixedRealError
        (codewordPMF n p) (codewordPMF n q) (codewordPMF n t)
        (pairChannelPMF n W₁)
          (expThreshold (dmcMutualInformation p (contextDMC q W₁) -
            (dmcMutualInformation p (contextDMC q W₁) - Rc) / 2) ^ n)
        (pairChannelPMF n W₂)
          (expThreshold (dmcMutualInformation q (fun s ↦ p.bind (fun a ↦ W₂ (s, a))) -
            (dmcMutualInformation q (fun s ↦ p.bind (fun a ↦ W₂ (s, a))) - Rp) / 2) ^ n)
        (tripleChannelPMF n W₃)
          (expThreshold (dmcMutualInformation p (pairContextDMC q t W₃) -
            (dmcMutualInformation p (pairContextDMC q t W₃) - Rc) / 2) ^ n)
        (pairChannelPMF n W₄)
          (expThreshold (dmcMutualInformation t (fun u ↦ q.bind (fun s ↦ W₄ (u, s))) -
            (dmcMutualInformation t (fun u ↦ q.bind (fun s ↦ W₄ (u, s))) - R₂) / 2) ^ n)
        (c n) (d n) (e n)) atTop (nhds 0) := by
  classical
  let K₁ := contextDMC q W₁
  let K₂ := fun s ↦ p.bind (fun a ↦ W₂ (s, a))
  let K₃ := pairContextDMC q t W₃
  let K₄ := fun u ↦ q.bind (fun s ↦ W₄ (u, s))
  let δ₁ := (dmcMutualInformation p K₁ - Rc) / 2
  let δ₂ := (dmcMutualInformation q K₂ - Rp) / 2
  let δ₃ := (dmcMutualInformation p K₃ - Rc) / 2
  let δ₄ := (dmcMutualInformation t K₄ - R₂) / 2
  have hδ₁ : 0 < δ₁ := by dsimp [δ₁, K₁]; linarith
  have hδ₂ : 0 < δ₂ := by dsimp [δ₂, K₂]; linarith
  have hδ₃ : 0 < δ₃ := by dsimp [δ₃, K₃]; linarith
  have hδ₄ : 0 < δ₄ := by dsimp [δ₄, K₄]; linarith
  have hgap₁ : Rc < dmcMutualInformation p K₁ - δ₁ := by dsimp [δ₁]; linarith
  have hgap₂ : Rp < dmcMutualInformation q K₂ - δ₂ := by dsimp [δ₂]; linarith
  have hgap₃ : Rc < dmcMutualInformation p K₃ - δ₃ := by dsimp [δ₃]; linarith
  have hgap₄ : R₂ < dmcMutualInformation t K₄ - δ₄ := by dsimp [δ₄]; linarith
  have H : ∀ n : ℕ, ∃ (c : Fin (dmcMessageCount Rc n) → Fin n → X)
      (d : Fin (dmcMessageCount Rp n) → Fin n → S)
      (e : Fin (dmcMessageCount R₂ n) → Fin n → U), 0 < n →
      commonFourMixedRealError
        (codewordPMF n p) (codewordPMF n q) (codewordPMF n t)
        (pairChannelPMF n W₁) (expThreshold (dmcMutualInformation p K₁ - δ₁) ^ n)
        (pairChannelPMF n W₂) (expThreshold (dmcMutualInformation q K₂ - δ₂) ^ n)
        (tripleChannelPMF n W₃) (expThreshold (dmcMutualInformation p K₃ - δ₃) ^ n)
        (pairChannelPMF n W₄) (expThreshold (dmcMutualInformation t K₄ - δ₄) ^ n)
        c d e ≤
      dmcInformationMajorant (dmcInformationVariance p K₁)
          (dmcMutualInformation p K₁) Rc δ₁ n +
        dmcInformationMajorant (dmcInformationVariance q K₂)
          (dmcMutualInformation q K₂) Rp δ₂ n +
        dmcInformationMajorant (dmcInformationVariance p K₃)
          (dmcMutualInformation p K₃) Rc δ₃ n +
        dmcInformationMajorant (dmcInformationVariance t K₄)
          (dmcMutualInformation t K₄) R₂ δ₄ n := by
    intro n
    by_cases hn : 0 < n
    · obtain ⟨c, d, e, h⟩ := exists_common_triple_pairChannel_information_bound_real
        (Mc := dmcMessageCount Rc n) (Mp := dmcMessageCount Rp n)
        (M₂ := dmcMessageCount R₂ n) p q t W₁ W₂ W₃ W₄ hn hδ₁ hδ₂ hδ₃ hδ₄
      refine ⟨c, d, e, fun _ ↦ h.trans ?_⟩
      exact add_le_add
        (add_le_add
          (add_le_add
            (dmcPackingTerm_le_informationMajorant _ _ _ _ n hn hδ₁)
            (dmcPackingTerm_le_informationMajorant _ _ _ _ n hn hδ₂))
          (dmcPackingTerm_le_informationMajorant _ _ _ _ n hn hδ₃))
        (dmcPackingTerm_le_informationMajorant _ _ _ _ n hn hδ₄)
    · let c : Fin (dmcMessageCount Rc n) → Fin n → X :=
        fun _ _ ↦ Classical.choice (show Nonempty X from inferInstance)
      let d : Fin (dmcMessageCount Rp n) → Fin n → S :=
        fun _ _ ↦ Classical.choice (show Nonempty S from inferInstance)
      let e : Fin (dmcMessageCount R₂ n) → Fin n → U :=
        fun _ _ ↦ Classical.choice (show Nonempty U from inferInstance)
      exact ⟨c, d, e, fun h ↦ (hn h).elim⟩
  choose c d e hbound using H
  refine ⟨c, d, e, dmcMessageCount_rate_tendsto hRc,
    dmcMessageCount_rate_tendsto hRp, dmcMessageCount_rate_tendsto hR₂, ?_⟩
  have hmajor : Tendsto (fun n ↦
      dmcInformationMajorant (dmcInformationVariance p K₁)
          (dmcMutualInformation p K₁) Rc δ₁ n +
        dmcInformationMajorant (dmcInformationVariance q K₂)
          (dmcMutualInformation q K₂) Rp δ₂ n +
        dmcInformationMajorant (dmcInformationVariance p K₃)
          (dmcMutualInformation p K₃) Rc δ₃ n +
        dmcInformationMajorant (dmcInformationVariance t K₄)
          (dmcMutualInformation t K₄) R₂ δ₄ n) atTop (nhds 0) := by
    have h₁ := tendsto_informationCode_majorant p K₁ Rc δ₁ hgap₁
    have h₂ := tendsto_informationCode_majorant q K₂ Rp δ₂ hgap₂
    have h₃ := tendsto_informationCode_majorant p K₃ Rc δ₃ hgap₃
    have h₄ := tendsto_informationCode_majorant t K₄ R₂ δ₄ hgap₄
    simpa only [dmcInformationMajorant, add_zero] using ((h₁.add h₂).add h₃).add h₄
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmajor
  · exact Eventually.of_forall fun n ↦ by
      unfold commonFourMixedRealError
      positivity
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact hbound n hn


end
end GaussianZ.FiniteDMC

#print axioms GaussianZ.FiniteDMC.exists_common_triple_pairChannel_information_bound_real
#print axioms GaussianZ.FiniteDMC.dmcPackingTerm_le_informationMajorant
#print axioms GaussianZ.FiniteDMC.exists_commonFour_informationCode_achieves_below_mutualInformation
