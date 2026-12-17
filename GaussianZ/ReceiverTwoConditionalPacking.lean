import GaussianZ.ReceiverTwoResidual
import GaussianZ.FiniteDMCPacking

/-!
# Finite threshold packing on an exactly quantized additive-noise channel

The noise measure is arbitrary.  In particular it may be the finite mixed
interference law induced by an already selected private codebook.  The finite
DMC decoder is lifted to the physical output by the same quantization map used
to form the channel; no Gaussian or product-form law is imposed on `ν`.
-/

namespace GaussianZ.LayeredAchievability.ReceiverTwoResidual

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
open GaussianZ.FiniteDMC
open GaussianZ.FiniteCode

universe u v w

/-- A finite-output additive channel obtained by quantizing the physical
received vector.  Its output law is the actual pushforward of the supplied
noise law, not a Gaussian approximation. -/
noncomputable def quantizedAdditiveChannel
    {A : Type u} {E : Type v} {B : Type w}
    [NormedAddCommGroup E] [MeasurableSpace E]
    [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    (ν : Measure E) [IsProbabilityMeasure ν] (s : A → E) (q : E → B) : A → PMF B :=
  fun x ↦ (ν.map (fun z ↦ q (s x + z))).toPMF

@[simp] lemma quantizedAdditiveChannel_toMeasure
    {A : Type u} {E : Type v} {B : Type w}
    [NormedAddCommGroup E] [MeasurableSpace E]
    [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    (ν : Measure E) [IsProbabilityMeasure ν] (s : A → E) (q : E → B) (x : A) :
    (quantizedAdditiveChannel ν s q x).toMeasure =
      ν.map (fun z ↦ q (s x + z)) :=
  Measure.toPMF_toMeasure _

/-- A finite-output threshold decoder composed with the channel quantizer is
measurable on the original physical output space. -/
lemma measurable_quantizedThresholdDecoder
    {A : Type u} {E : Type v} {B : Type w} {M : ℕ} [NeZero M]
    [Fintype A] [NormedAddCommGroup E] [MeasurableSpace E]
    [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    (P : PMF A) (K : A → PMF B) (r : ℝ≥0) (c : Fin M → A)
    (q : E → B) (hq : Measurable q) :
    Measurable (fun y ↦ thresholdDecoder c K (outputPMF P K) r (q y)) := by
  have ht : Measurable (thresholdDecoder c K (outputPMF P K) r) :=
    measurable_of_finite _
  exact ht.comp hq

/-- The probability of a finite-PMF decoding failure as a sum of point
masses. -/
lemma pmf_failure_sum_eq_toMeasure {B : Type w} {M : ℕ}
    [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    (Q : PMF B) (d : B → Fin M) (m : Fin M) :
    (∑ b, Q b * if d b ≠ m then 1 else 0) =
      Q.toMeasure {b | d b ≠ m} := by
  classical
  rw [PMF.toMeasure_apply_fintype]
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : d b = m <;> simp [Set.indicator, h]

/-- For a fixed message, finite threshold decoding on the quantized channel
has exactly the probability of the corresponding physical noise event. -/
lemma messageThresholdError_quantizedAdditiveChannel
    {A : Type u} {E : Type v} {B : Type w} {M : ℕ} [NeZero M]
    [Fintype A] [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E]
    [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    (ν : Measure E) [IsProbabilityMeasure ν] (s : A → E)
    (q : E → B) (hq : Measurable q) (P : PMF A) (r : ℝ≥0)
    (c : Fin M → A) (m : Fin M) :
    messageThresholdError P (quantizedAdditiveChannel ν s q) r c m =
      ν {z | thresholdDecoder c (quantizedAdditiveChannel ν s q)
        (outputPMF P (quantizedAdditiveChannel ν s q)) r
          (q (s (c m) + z)) ≠ m} := by
  let K := quantizedAdditiveChannel ν s q
  let d := thresholdDecoder c K (outputPMF P K) r
  have hqadd : Measurable (fun z : E ↦ q (s (c m) + z)) :=
    hq.comp (measurable_const.add measurable_id)
  have hS : MeasurableSet {b : B | d b ≠ m} := (Set.toFinite _).measurableSet
  unfold messageThresholdError
  change (∑ b, K (c m) b * if d b ≠ m then 1 else 0) = _
  rw [pmf_failure_sum_eq_toMeasure, quantizedAdditiveChannel_toMeasure,
    Measure.map_apply hqadd hS]
  rfl

/-- **Exact finite-error transport.**  The real part of the finite-DMC average
threshold error is the public arbitrary-noise average error for the lifted
physical decoder.  This holds for every selected real codebook `s ∘ c`. -/
lemma averageThresholdError_toReal_quantizedAdditiveChannel
    {A : Type u} {E : Type v} {B : Type w} {M : ℕ} [NeZero M]
    [Fintype A] [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E]
    [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    (ν : Measure E) [IsProbabilityMeasure ν] (s : A → E)
    (q : E → B) (hq : Measurable q) (P : PMF A) (r : ℝ≥0) (c : Fin M → A) :
    (averageThresholdError P (quantizedAdditiveChannel ν s q) r c).toReal =
      noisyAverageError ν (fun m ↦ s (c m))
        (fun y ↦ thresholdDecoder c (quantizedAdditiveChannel ν s q)
          (outputPMF P (quantizedAdditiveChannel ν s q)) r (q y)) := by
  let K := quantizedAdditiveChannel ν s q
  let d : E → Fin M := fun y ↦ thresholdDecoder c K (outputPMF P K) r (q y)
  have hd : Measurable d := measurable_quantizedThresholdDecoder P K r c q hq
  rw [noisyAverageError_eq_sum ν _ d hd]
  unfold averageThresholdError
  simp_rw [messageThresholdError_quantizedAdditiveChannel ν s q hq P r c]
  rw [ENNReal.toReal_mul, ENNReal.toReal_sum]
  · simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, measureReal_def]
    rw [Finset.mul_sum]
  · intro m _
    exact measure_ne_top _ _

/-- The sent-codeword threshold failure probability is at most one, hence the
real-valued packing bounds below never involve `∞`. -/
lemma trueThresholdMass_le_one {A : Type u} {B : Type w}
    [Fintype A] [Fintype B] (P : PMF A) (K : A → PMF B) (r : ℝ≥0) :
    trueThresholdMass P K r ≤ 1 := by
  classical
  have hinner (x : A) :
      (∑ y, K x y * if ¬ (r : ℝ≥0∞) * outputPMF P K y ≤ K x y then 1 else 0) ≤ 1 := by
    calc
      _ ≤ ∑ y, K x y := by
        apply Finset.sum_le_sum
        intro y _
        split_ifs <;> simp
      _ = 1 := by simpa only [tsum_fintype] using PMF.tsum_coe (K x)
  unfold trueThresholdMass
  calc
    _ ≤ ∑ x, P x * 1 := by
      apply Finset.sum_le_sum
      intro x _
      simpa only [mul_comm] using mul_le_mul_left (hinner x) (P x)
    _ = 1 := by
      simp only [mul_one]
      simpa only [tsum_fintype] using PMF.tsum_coe P

/-- **Selected finite real codebook on an arbitrary additive-noise channel.**
The same book and lifted measurable decoder satisfy the operational real
error bound.  In particular the decoder and all wrong-codeword comparisons use
this channel's own output marginal. -/
theorem exists_codebook_noisyAverageError_le_inv
    {A : Type u} {E : Type v} {B : Type w} {M : ℕ} [NeZero M]
    [Fintype A] [Nonempty A] [NormedAddCommGroup E] [MeasurableSpace E]
    [MeasurableAdd₂ E] [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    (ν : Measure E) [IsProbabilityMeasure ν] (s : A → E)
    (q : E → B) (hq : Measurable q) (P : PMF A) {r : ℝ≥0} (hr : 0 < r) :
    ∃ c : Fin M → A,
      noisyAverageError ν (fun m ↦ s (c m))
        (fun y ↦ thresholdDecoder c (quantizedAdditiveChannel ν s q)
          (outputPMF P (quantizedAdditiveChannel ν s q)) r (q y)) ≤
        (trueThresholdMass P (quantizedAdditiveChannel ν s q) r).toReal +
          ((M - 1 : ℕ) : ℝ) * ((r : ℝ)⁻¹) := by
  let K := quantizedAdditiveChannel ν s q
  obtain ⟨c, hc⟩ := exists_codebook_averageThresholdError_le_inv (M := M) P K hr
  refine ⟨c, ?_⟩
  have hr0 : (r : ℝ≥0∞) ≠ 0 := by exact_mod_cast hr.ne'
  have hinv : (r : ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hr0
  have hmul : ((M - 1 : ℕ) : ℝ≥0∞) * (r : ℝ≥0∞)⁻¹ ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hinv
  have htrue : trueThresholdMass P K r ≠ ∞ :=
    ne_of_lt (lt_of_le_of_lt (trueThresholdMass_le_one P K r) ENNReal.one_lt_top)
  have hB : trueThresholdMass P K r + ((M - 1 : ℕ) : ℝ≥0∞) * (r : ℝ≥0∞)⁻¹ ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨htrue, hmul⟩
  have hreal := ENNReal.toReal_mono hB hc
  rw [averageThresholdError_toReal_quantizedAdditiveChannel ν s q hq P r c,
    ENNReal.toReal_add htrue hmul, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.coe_toReal] at hreal
  exact hreal

instance privateInterferenceLaw_isProbability {Mp n : ℕ} [NeZero Mp]
    (a : ℝ) (vp : Fin Mp → Block n) :
    IsProbabilityMeasure (privateInterferenceLaw a vp) := by
  unfold privateInterferenceLaw
  infer_instance

instance cloudInterferenceLaw_isProbability {Mp M₂ n : ℕ} [NeZero Mp] [NeZero M₂]
    (a : ℝ) (vp : Fin Mp → Block n) (c₂ : Fin M₂ → Block n) :
    IsProbabilityMeasure (cloudInterferenceLaw a vp c₂) := by
  unfold cloudInterferenceLaw
  infer_instance

/-- Receiver two's private-residual specialization.  The noise is exactly the
uniform mixture over the already selected private book plus Gaussian noise. -/
theorem exists_privateInterference_codebook_noisyAverageError_le_inv
    {A : Type u} {B : Type w} {Mp M₂ n : ℕ} [NeZero Mp] [NeZero M₂]
    [Fintype A] [Nonempty A] [Fintype B] [MeasurableSpace B]
    [MeasurableSingletonClass B] (a : ℝ) (vp : Fin Mp → Block n)
    (s : A → Block n) (q : Block n → B) (hq : Measurable q)
    (P : PMF A) {r : ℝ≥0} (hr : 0 < r) :
    ∃ c : Fin M₂ → A,
      noisyAverageError (privateInterferenceLaw a vp) (fun m ↦ s (c m))
        (fun y ↦ thresholdDecoder c (quantizedAdditiveChannel (privateInterferenceLaw a vp) s q)
          (outputPMF P (quantizedAdditiveChannel (privateInterferenceLaw a vp) s q)) r
            (q y)) ≤
        (trueThresholdMass P (quantizedAdditiveChannel (privateInterferenceLaw a vp) s q) r).toReal +
          ((M₂ - 1 : ℕ) : ℝ) * ((r : ℝ)⁻¹) :=
  exists_codebook_noisyAverageError_le_inv (privateInterferenceLaw a vp) s q hq P hr

/-- Receiver two's cloud-stage specialization.  Both the selected private and
sender-two books occur in the exact noise measure used for cloud selection. -/
theorem exists_cloudInterference_codebook_noisyAverageError_le_inv
    {A : Type u} {B : Type w} {Mp M₂ n : ℕ} [NeZero Mp] [NeZero M₂]
    [Fintype A] [Nonempty A] [Fintype B] [MeasurableSpace B]
    [MeasurableSingletonClass B] {Mc : ℕ} [NeZero Mc]
    (a : ℝ) (vp : Fin Mp → Block n) (c₂ : Fin M₂ → Block n)
    (s : A → Block n) (q : Block n → B) (hq : Measurable q)
    (P : PMF A) {r : ℝ≥0} (hr : 0 < r) :
    ∃ c : Fin Mc → A,
      noisyAverageError (cloudInterferenceLaw a vp c₂) (fun m ↦ a • s (c m))
        (fun y ↦ thresholdDecoder c
          (quantizedAdditiveChannel (cloudInterferenceLaw a vp c₂) (fun x ↦ a • s x) q)
          (outputPMF P
            (quantizedAdditiveChannel (cloudInterferenceLaw a vp c₂) (fun x ↦ a • s x) q)) r
            (q y)) ≤
        (trueThresholdMass P
          (quantizedAdditiveChannel (cloudInterferenceLaw a vp c₂) (fun x ↦ a • s x) q) r).toReal +
          ((Mc - 1 : ℕ) : ℝ) * ((r : ℝ)⁻¹) :=
  exists_codebook_noisyAverageError_le_inv (cloudInterferenceLaw a vp c₂)
    (fun x ↦ a • s x) q hq P hr

/-- One deterministic book attains the sum of two independent-channel packing
bounds.  No identification of separately selected books is involved. -/
theorem exists_codebook_averageThresholdError_add_le_inv
    {A : Type u} {B₁ B₂ : Type w} {M : ℕ} [NeZero M]
    [Fintype A] [Nonempty A] [Fintype B₁] [Fintype B₂]
    (P : PMF A) (K₁ : A → PMF B₁) (K₂ : A → PMF B₂)
    {r₁ r₂ : ℝ≥0} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    ∃ c : Fin M → A,
      averageThresholdError P K₁ r₁ c + averageThresholdError P K₂ r₂ c ≤
        (trueThresholdMass P K₁ r₁ + ((M - 1 : ℕ) : ℝ≥0∞) * (r₁ : ℝ≥0∞)⁻¹) +
        (trueThresholdMass P K₂ r₂ + ((M - 1 : ℕ) : ℝ≥0∞) * (r₂ : ℝ≥0∞)⁻¹) := by
  classical
  obtain ⟨c, hc⟩ := exists_le_pmf_weighted_sum (piPMF (fun _ : Fin M ↦ P))
    (fun c ↦ averageThresholdError P K₁ r₁ c + averageThresholdError P K₂ r₂ c)
  refine ⟨c, hc.trans ?_⟩
  calc
    (∑ b, piPMF (fun _ : Fin M ↦ P) b *
      (averageThresholdError P K₁ r₁ b + averageThresholdError P K₂ r₂ b)) =
        ensembleThresholdError (M := M) P K₁ r₁ +
          ensembleThresholdError (M := M) P K₂ r₂ := by
      unfold ensembleThresholdError
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro b _
      rw [mul_add]
    _ ≤ (trueThresholdMass P K₁ r₁ +
          ((M - 1 : ℕ) : ℝ≥0∞) * wrongThresholdMass P K₁ r₁) +
        (trueThresholdMass P K₂ r₂ +
          ((M - 1 : ℕ) : ℝ≥0∞) * wrongThresholdMass P K₂ r₂) :=
      add_le_add (ensembleThresholdError_le P K₁ r₁) (ensembleThresholdError_le P K₂ r₂)
    _ ≤ _ := by
      apply add_le_add
      · exact add_le_add le_rfl (mul_le_mul_right (wrongThresholdMass_le P K₁ hr₁) _)
      · exact add_le_add le_rfl (mul_le_mul_right (wrongThresholdMass_le P K₂ hr₂) _)

/-- Physical real-error form of two-channel common-book selection.  The two
noise measures, embeddings, quantizers, and thresholds may all differ; only
the abstract codebook and its drawing law are shared. -/
theorem exists_codebook_noisyAverageError_add_le_inv
    {A : Type u} {E₁ E₂ : Type v} {B₁ B₂ : Type w} {M : ℕ} [NeZero M]
    [Fintype A] [Nonempty A]
    [NormedAddCommGroup E₁] [MeasurableSpace E₁] [MeasurableAdd₂ E₁]
    [NormedAddCommGroup E₂] [MeasurableSpace E₂] [MeasurableAdd₂ E₂]
    [Fintype B₁] [MeasurableSpace B₁] [MeasurableSingletonClass B₁]
    [Fintype B₂] [MeasurableSpace B₂] [MeasurableSingletonClass B₂]
    (ν₁ : Measure E₁) [IsProbabilityMeasure ν₁] (s₁ : A → E₁)
    (q₁ : E₁ → B₁) (hq₁ : Measurable q₁)
    (ν₂ : Measure E₂) [IsProbabilityMeasure ν₂] (s₂ : A → E₂)
    (q₂ : E₂ → B₂) (hq₂ : Measurable q₂)
    (P : PMF A) {r₁ r₂ : ℝ≥0} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    ∃ c : Fin M → A,
      noisyAverageError ν₁ (fun m ↦ s₁ (c m))
        (fun y ↦ thresholdDecoder c (quantizedAdditiveChannel ν₁ s₁ q₁)
          (outputPMF P (quantizedAdditiveChannel ν₁ s₁ q₁)) r₁ (q₁ y)) +
      noisyAverageError ν₂ (fun m ↦ s₂ (c m))
        (fun y ↦ thresholdDecoder c (quantizedAdditiveChannel ν₂ s₂ q₂)
          (outputPMF P (quantizedAdditiveChannel ν₂ s₂ q₂)) r₂ (q₂ y)) ≤
      ((trueThresholdMass P (quantizedAdditiveChannel ν₁ s₁ q₁) r₁).toReal +
          ((M - 1 : ℕ) : ℝ) * ((r₁ : ℝ)⁻¹)) +
      ((trueThresholdMass P (quantizedAdditiveChannel ν₂ s₂ q₂) r₂).toReal +
          ((M - 1 : ℕ) : ℝ) * ((r₂ : ℝ)⁻¹)) := by
  let K₁ := quantizedAdditiveChannel ν₁ s₁ q₁
  let K₂ := quantizedAdditiveChannel ν₂ s₂ q₂
  obtain ⟨c, hc⟩ := exists_codebook_averageThresholdError_add_le_inv (M := M) P K₁ K₂ hr₁ hr₂
  refine ⟨c, ?_⟩
  have hr0₁ : (r₁ : ℝ≥0∞) ≠ 0 := by exact_mod_cast hr₁.ne'
  have hr0₂ : (r₂ : ℝ≥0∞) ≠ 0 := by exact_mod_cast hr₂.ne'
  have hinv₁ : (r₁ : ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hr0₁
  have hinv₂ : (r₂ : ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hr0₂
  have hmul₁ : ((M - 1 : ℕ) : ℝ≥0∞) * (r₁ : ℝ≥0∞)⁻¹ ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hinv₁
  have hmul₂ : ((M - 1 : ℕ) : ℝ≥0∞) * (r₂ : ℝ≥0∞)⁻¹ ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hinv₂
  have htrue₁ : trueThresholdMass P K₁ r₁ ≠ ∞ :=
    ne_of_lt (lt_of_le_of_lt (trueThresholdMass_le_one P K₁ r₁) ENNReal.one_lt_top)
  have htrue₂ : trueThresholdMass P K₂ r₂ ≠ ∞ :=
    ne_of_lt (lt_of_le_of_lt (trueThresholdMass_le_one P K₂ r₂) ENNReal.one_lt_top)
  have hB₁ : trueThresholdMass P K₁ r₁ +
      ((M - 1 : ℕ) : ℝ≥0∞) * (r₁ : ℝ≥0∞)⁻¹ ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨htrue₁, hmul₁⟩
  have hB₂ : trueThresholdMass P K₂ r₂ +
      ((M - 1 : ℕ) : ℝ≥0∞) * (r₂ : ℝ≥0∞)⁻¹ ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨htrue₂, hmul₂⟩
  have hB : (trueThresholdMass P K₁ r₁ +
      ((M - 1 : ℕ) : ℝ≥0∞) * (r₁ : ℝ≥0∞)⁻¹) +
      (trueThresholdMass P K₂ r₂ +
        ((M - 1 : ℕ) : ℝ≥0∞) * (r₂ : ℝ≥0∞)⁻¹) ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨hB₁, hB₂⟩
  have herr₁ : averageThresholdError P K₁ r₁ c ≠ ∞ :=
    ne_top_of_le_ne_top hB (hc.trans' (le_add_right le_rfl))
  have herr₂ : averageThresholdError P K₂ r₂ c ≠ ∞ :=
    ne_top_of_le_ne_top hB (hc.trans' (le_add_left le_rfl))
  have hreal := ENNReal.toReal_mono hB hc
  rw [ENNReal.toReal_add herr₁ herr₂,
    averageThresholdError_toReal_quantizedAdditiveChannel ν₁ s₁ q₁ hq₁ P r₁ c,
    averageThresholdError_toReal_quantizedAdditiveChannel ν₂ s₂ q₂ hq₂ P r₂ c,
    ENNReal.toReal_add hB₁ hB₂, ENNReal.toReal_add htrue₁ hmul₁,
    ENNReal.toReal_add htrue₂ hmul₂] at hreal
  simpa only [K₁, K₂, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_inv, ENNReal.coe_toReal] using hreal

end
end GaussianZ.LayeredAchievability.ReceiverTwoResidual

#print axioms GaussianZ.LayeredAchievability.ReceiverTwoResidual.quantizedAdditiveChannel_toMeasure
#print axioms GaussianZ.LayeredAchievability.ReceiverTwoResidual.messageThresholdError_quantizedAdditiveChannel
#print axioms GaussianZ.LayeredAchievability.ReceiverTwoResidual.averageThresholdError_toReal_quantizedAdditiveChannel
#print axioms GaussianZ.LayeredAchievability.ReceiverTwoResidual.trueThresholdMass_le_one
#print axioms GaussianZ.LayeredAchievability.ReceiverTwoResidual.exists_codebook_noisyAverageError_le_inv
#print axioms GaussianZ.LayeredAchievability.ReceiverTwoResidual.exists_privateInterference_codebook_noisyAverageError_le_inv
#print axioms GaussianZ.LayeredAchievability.ReceiverTwoResidual.exists_cloudInterference_codebook_noisyAverageError_le_inv
#print axioms GaussianZ.LayeredAchievability.ReceiverTwoResidual.exists_codebook_averageThresholdError_add_le_inv
#print axioms GaussianZ.LayeredAchievability.ReceiverTwoResidual.exists_codebook_noisyAverageError_add_le_inv
#print axioms GaussianZ.LayeredAchievability.ReceiverTwoResidual.quantizedAdditiveChannel
#print axioms GaussianZ.LayeredAchievability.ReceiverTwoResidual.measurable_quantizedThresholdDecoder
#print axioms GaussianZ.LayeredAchievability.ReceiverTwoResidual.pmf_failure_sum_eq_toMeasure
#print axioms GaussianZ.LayeredAchievability.ReceiverTwoResidual.privateInterferenceLaw_isProbability
#print axioms GaussianZ.LayeredAchievability.ReceiverTwoResidual.cloudInterferenceLaw_isProbability
