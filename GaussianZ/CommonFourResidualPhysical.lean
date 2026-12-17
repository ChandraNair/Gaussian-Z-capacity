import GaussianZ.CommonFourResidualSelection
import GaussianZ.CommonSuperpositionPhysical

/-!
# Physical transport of the common four-residual selection

This module identifies the two-context threshold average with the exact
finite-mixture/Gaussian noise law on a real additive output.  It does not assert
power control, centering, or achieving any particular mutual information.
-/

namespace GaussianZ.FiniteDMC

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory
open GaussianZ.LayeredAchievability.ReceiverTwoResidual

noncomputable section

set_option maxHeartbeats 1000000

universe u s t v w

/-- Two nested uniform context indices and an arbitrary additive noise law. -/
lemma noisyAverageError_map_two_uniform_prod_eq_sum
    {M N L : ℕ} [NeZero M] [NeZero N] [NeZero L]
    {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E]
    [MeasurableSpace F]
    (ν : Measure F) [IsFiniteMeasure ν]
    (h : Fin N × (Fin L × F) → E) (hh : Measurable h)
    (c : Fin M → E) (d : E → Fin M) (hd : Measurable d) :
    noisyAverageError
      (((GaussianZ.FiniteCode.uniformMessageLaw N).prod
        ((GaussianZ.FiniteCode.uniformMessageLaw L).prod ν)).map h) c d =
      ∑ m : Fin M, (M : ℝ)⁻¹ * ∑ k : Fin N, (N : ℝ)⁻¹ * ∑ l : Fin L, (L : ℝ)⁻¹ *
        ν.real {z | d (c m + h (k, (l, z))) ≠ m} := by
  rw [noisyAverageError_eq_sum _ c d hd]
  apply Finset.sum_congr rfl
  intro m _
  have hS : MeasurableSet {z : E | d (c m + z) ≠ m} := by
    have heq : MeasurableSet {z : E | d (c m + z) = m} := measurableSet_eq_fun
      (hd.comp (measurable_const.add measurable_id)) measurable_const
    exact heq.compl
  rw [map_uniform_prod_real_eq_sum
    ((GaussianZ.FiniteCode.uniformMessageLaw L).prod ν) h hh _ hS]
  apply congrArg (fun z ↦ (M : ℝ)⁻¹ * z)
  apply Finset.sum_congr rfl
  intro k _
  have hSk : MeasurableSet {z : Fin L × F | d (c m + h (k, z)) ≠ m} := by
    have hk : Measurable (fun z : Fin L × F ↦ d (c m + h (k, z))) := by
      exact hd.comp (measurable_const.add
        (hh.comp (measurable_const.prodMk measurable_id)))
    have heq : MeasurableSet {z : Fin L × F | d (c m + h (k, z)) = m} :=
      measurableSet_eq_fun hk measurable_const
    exact heq.compl
  apply congrArg (fun z ↦ (N : ℝ)⁻¹ * z)
  change ((GaussianZ.FiniteCode.uniformMessageLaw L).prod ν).real
    {z | d (c m + h (k, z)) ≠ m} = _
  rw [uniform_prod_real_eq_sum ν _ hSk]
  rfl

/-- Additive channel with two independent context inputs. -/
noncomputable def tripleAdditiveChannel
    {A : Type u} {S : Type s} {U : Type t} {E : Type v} {B : Type w}
    [NormedAddCommGroup E] [MeasurableSpace E]
    [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (s : A → E) (t : S → E) (u : U → E) (q : E → B) : A → S → U → PMF B :=
  fun a b j ↦ (ν.map (fun z ↦ q (s a + (t b + (u j + z))))).toPMF

@[simp] lemma tripleAdditiveChannel_toMeasure
    {A : Type u} {S : Type s} {U : Type t} {E : Type v} {B : Type w}
    [NormedAddCommGroup E] [MeasurableSpace E]
    [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (s : A → E) (t : S → E) (u : U → E) (q : E → B) (a : A) (b : S) (j : U) :
    (tripleAdditiveChannel ν s t u q a b j).toMeasure =
      ν.map (fun z ↦ q (s a + (t b + (u j + z)))) := by
  rw [tripleAdditiveChannel, Measure.toPMF_toMeasure]

/-- Conditional on all three selected messages, the finite threshold failure is
exactly the physical additive-noise event. -/
lemma pairMixedMessageThresholdError_tripleAdditiveChannel
    {A : Type u} {S : Type s} {U : Type t} {E : Type v} {B : Type w}
    {M N L : ℕ} [NeZero M] [NeZero N] [NeZero L]
    [Fintype A] [Fintype S] [Fintype U]
    [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E]
    [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (s : A → E) (t : S → E) (u : U → E) (q : E → B) (hq : Measurable q)
    (P : PMF A) (Q : PMF S) (T : PMF U) (r : ℝ≥0)
    (c : Fin M → A) (d : Fin N → S) (e : Fin L → U)
    (m : Fin M) (k : Fin N) (l : Fin L) :
    pairMixedMessageThresholdError P Q T (tripleAdditiveChannel ν s t u q) r c d e m k l =
      ν {z | thresholdDecoder c
        (mixtureChannel (pairPMF Q T)
          (pairContextChannel (tripleAdditiveChannel ν s t u q)))
        (outputPMF P (mixtureChannel (pairPMF Q T)
          (pairContextChannel (tripleAdditiveChannel ν s t u q)))) r
          (q (s (c m) + (t (d k) + (u (e l) + z)))) ≠ m} := by
  let K := tripleAdditiveChannel ν s t u q
  let Kbar := mixtureChannel (pairPMF Q T) (pairContextChannel K)
  let dec := thresholdDecoder c Kbar (outputPMF P Kbar) r
  have hqa : Measurable (fun z : E ↦ q (s (c m) + (t (d k) + (u (e l) + z)))) :=
    hq.comp (measurable_const.add (measurable_const.add
      (measurable_const.add measurable_id)))
  have hS : MeasurableSet {b : B | dec b ≠ m} := (Set.toFinite _).measurableSet
  unfold pairMixedMessageThresholdError
  change (∑ b, K (c m) (d k) (e l) b * if dec b ≠ m then 1 else 0) = _
  rw [pmf_failure_sum_eq_toMeasure,
    show (K (c m) (d k) (e l)).toMeasure =
      ν.map (fun z ↦ q (s (c m) + (t (d k) + (u (e l) + z)))) by
        exact tripleAdditiveChannel_toMeasure ν s t u q (c m) (d k) (e l),
    Measure.map_apply hqa hS]
  rfl

/-- Exact real-error transport to the selected two-context physical noise law. -/
lemma pairMixedAverageThresholdError_toReal_tripleAdditiveChannel
    {A : Type u} {S : Type s} {U : Type t} {E : Type v} {B : Type w}
    {M N L : ℕ} [NeZero M] [NeZero N] [NeZero L]
    [Fintype A] [Fintype S] [Fintype U]
    [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E]
    [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (s : A → E) (t : S → E) (u : U → E) (q : E → B) (hq : Measurable q)
    (P : PMF A) (Q : PMF S) (T : PMF U) (r : ℝ≥0)
    (c : Fin M → A) (d : Fin N → S) (e : Fin L → U) :
    (pairMixedAverageThresholdError P Q T (tripleAdditiveChannel ν s t u q) r c d e).toReal =
      noisyAverageError
        (((GaussianZ.FiniteCode.uniformMessageLaw N).prod
          ((GaussianZ.FiniteCode.uniformMessageLaw L).prod ν)).map
          (fun z : Fin N × (Fin L × E) ↦ t (d z.1) + (u (e z.2.1) + z.2.2)))
        (fun m ↦ s (c m))
        (fun y ↦ thresholdDecoder c
          (mixtureChannel (pairPMF Q T)
            (pairContextChannel (tripleAdditiveChannel ν s t u q)))
          (outputPMF P (mixtureChannel (pairPMF Q T)
            (pairContextChannel (tripleAdditiveChannel ν s t u q)))) r (q y)) := by
  letI : MeasurableSpace S := ⊤
  letI : MeasurableSpace U := ⊤
  let K := tripleAdditiveChannel ν s t u q
  let Kbar := mixtureChannel (pairPMF Q T) (pairContextChannel K)
  let dec : E → Fin M := fun y ↦ thresholdDecoder c Kbar (outputPMF P Kbar) r (q y)
  have hd : Measurable dec := measurable_quantizedThresholdDecoder P Kbar r c q hq
  have hh : Measurable (fun z : Fin N × (Fin L × E) ↦
      t (d z.1) + (u (e z.2.1) + z.2.2)) := by
    exact (((measurable_of_finite t).comp
      ((measurable_of_finite d).comp measurable_fst))).add
      ((((measurable_of_finite u).comp
        ((measurable_of_finite e).comp (measurable_fst.comp measurable_snd)))).add
        (measurable_snd.comp measurable_snd))
  rw [noisyAverageError_map_two_uniform_prod_eq_sum ν _ hh (fun m ↦ s (c m)) dec hd]
  unfold pairMixedAverageThresholdError
  simp_rw [pairMixedMessageThresholdError_tripleAdditiveChannel ν s t u q hq P Q T r c]
  rw [ENNReal.toReal_mul, ENNReal.toReal_sum]
  · simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, measureReal_def]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [ENNReal.toReal_mul, ENNReal.toReal_sum]
    · simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, measureReal_def]
      conv_lhs => rw [Finset.mul_sum]
      apply congrArg (fun z ↦ (M : ℝ)⁻¹ * z)
      apply Finset.sum_congr rfl
      intro k _
      rw [ENNReal.toReal_mul, ENNReal.toReal_sum]
      · simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, measureReal_def]
        conv_lhs => rw [Finset.mul_sum]
      · intro l _
        exact measure_ne_top _ _
    · intro k _
      exact ENNReal.mul_ne_top (by simp [NeZero.ne L])
        (ENNReal.sum_ne_top.mpr (fun l _ ↦ measure_ne_top _ _))
  · intro m _
    exact ENNReal.mul_ne_top (by simp [NeZero.ne N])
      (ENNReal.sum_ne_top.mpr (fun k _ ↦ ENNReal.mul_ne_top (by simp [NeZero.ne L])
        (ENNReal.sum_ne_top.mpr (fun l _ ↦ measure_ne_top _ _))))

/-- Exact physical residual error associated with a two-book additive
threshold construction. -/
noncomputable def mixedAdditivePhysicalError
    {A : Type u} {S : Type s} {E : Type v} {B : Type w}
    {M N : ℕ} [NeZero M] [NeZero N]
    [Fintype A] [Fintype S] [NormedAddCommGroup E] [MeasurableSpace E]
    [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (s : A → E) (t : S → E) (q : E → B)
    (P : PMF A) (Q : PMF S) (r : ℝ≥0) (c : Fin M → A) (d : Fin N → S) : ℝ :=
  noisyAverageError
    (((GaussianZ.FiniteCode.uniformMessageLaw N).prod ν).map
      (fun z : Fin N × E ↦ t (d z.1) + z.2))
    (fun m ↦ s (c m))
    (fun y ↦ thresholdDecoder c (mixtureChannel Q (mixedAdditiveChannel ν s t q))
      (outputPMF P (mixtureChannel Q (mixedAdditiveChannel ν s t q))) r (q y))

/-- Exact physical residual error when two independently indexed context books
enter the additive noise. -/
noncomputable def pairMixedAdditivePhysicalError
    {A : Type u} {S : Type s} {U : Type t} {E : Type v} {B : Type w}
    {M N L : ℕ} [NeZero M] [NeZero N] [NeZero L]
    [Fintype A] [Fintype S] [Fintype U]
    [NormedAddCommGroup E] [MeasurableSpace E]
    [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (s : A → E) (t : S → E) (u : U → E) (q : E → B)
    (P : PMF A) (Q : PMF S) (T : PMF U) (r : ℝ≥0)
    (c : Fin M → A) (d : Fin N → S) (e : Fin L → U) : ℝ :=
  noisyAverageError
    (((GaussianZ.FiniteCode.uniformMessageLaw N).prod
      ((GaussianZ.FiniteCode.uniformMessageLaw L).prod ν)).map
      (fun z : Fin N × (Fin L × E) ↦ t (d z.1) + (u (e z.2.1) + z.2.2)))
    (fun m ↦ s (c m))
    (fun y ↦ thresholdDecoder c (mixtureChannel (pairPMF Q T)
      (pairContextChannel (tripleAdditiveChannel ν s t u q)))
      (outputPMF P (mixtureChannel (pairPMF Q T)
        (pairContextChannel (tripleAdditiveChannel ν s t u q)))) r (q y))

lemma mixedAverageThresholdError_toReal_eq_mixedAdditivePhysicalError
    {A : Type u} {S : Type s} {E : Type v} {B : Type w}
    {M N : ℕ} [NeZero M] [NeZero N]
    [Fintype A] [Fintype S] [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E]
    [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (s : A → E) (t : S → E) (q : E → B) (hq : Measurable q)
    (P : PMF A) (Q : PMF S) (r : ℝ≥0) (c : Fin M → A) (d : Fin N → S) :
    (mixedAverageThresholdError P Q (mixedAdditiveChannel ν s t q) r c d).toReal =
      mixedAdditivePhysicalError ν s t q P Q r c d := by
  exact mixedAverageThresholdError_toReal_mixedAdditiveChannel ν s t q hq P Q r c d

lemma pairMixedAverageThresholdError_toReal_eq_pairMixedAdditivePhysicalError
    {A : Type u} {S : Type s} {U : Type t} {E : Type v} {B : Type w}
    {M N L : ℕ} [NeZero M] [NeZero N] [NeZero L]
    [Fintype A] [Fintype S] [Fintype U]
    [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E]
    [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (s : A → E) (t : S → E) (u : U → E) (q : E → B) (hq : Measurable q)
    (P : PMF A) (Q : PMF S) (T : PMF U) (r : ℝ≥0)
    (c : Fin M → A) (d : Fin N → S) (e : Fin L → U) :
    (pairMixedAverageThresholdError P Q T (tripleAdditiveChannel ν s t u q) r c d e).toReal =
      pairMixedAdditivePhysicalError ν s t u q P Q T r c d e := by
  exact pairMixedAverageThresholdError_toReal_tripleAdditiveChannel ν s t u q hq P Q T r c d e

/-- The positive-threshold packing majorant is finite. -/
lemma thresholdPackingBound_ne_top {A : Type u} {B : Type w} {M : ℕ}
    [Fintype A] [Fintype B] (P : PMF A) (K : A → PMF B) {r : ℝ≥0} (hr : 0 < r) :
    trueThresholdMass P K r + ((M - 1 : ℕ) : ℝ≥0∞) * (r : ℝ≥0∞)⁻¹ ≠ ∞ := by
  have ht : trueThresholdMass P K r ≠ ∞ :=
    ne_of_lt (lt_of_le_of_lt (trueThresholdMass_le_one P K r) ENNReal.one_lt_top)
  have hr0 : (r : ℝ≥0∞) ≠ 0 := by exact_mod_cast hr.ne'
  have hi : (r : ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hr0
  exact ENNReal.add_ne_top.mpr ⟨ht, ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hi⟩

lemma thresholdPackingBound_toReal {A : Type u} {B : Type w} {M : ℕ}
    [Fintype A] [Fintype B] (P : PMF A) (K : A → PMF B) {r : ℝ≥0} (hr : 0 < r) :
    (trueThresholdMass P K r + ((M - 1 : ℕ) : ℝ≥0∞) * (r : ℝ≥0∞)⁻¹).toReal =
      (trueThresholdMass P K r).toReal + ((M - 1 : ℕ) : ℝ) * (r : ℝ)⁻¹ := by
  have ht : trueThresholdMass P K r ≠ ∞ :=
    ne_of_lt (lt_of_le_of_lt (trueThresholdMass_le_one P K r) ENNReal.one_lt_top)
  have hr0 : (r : ℝ≥0∞) ≠ 0 := by exact_mod_cast hr.ne'
  have hi : (r : ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hr0
  rw [ENNReal.toReal_add ht (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hi),
    ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.coe_toReal]

/-- **One selected physical triple controls all four residual errors.**  Each
noise law contains the actual selected finite context codewords; only the
likelihood comparisons use drawing-law mixtures. -/
lemma exists_common_triple_four_mixedAdditivePhysicalError_le
    {A : Type u} {S : Type s} {U : Type t}
    {E₁ E₂ E₃ E₄ : Type v} {B₁ B₂ B₃ B₄ : Type w} {Mc Mp M₂ : ℕ}
    [NeZero Mc] [NeZero Mp] [NeZero M₂]
    [Fintype A] [Fintype S] [Fintype U] [Nonempty A] [Nonempty S] [Nonempty U]
    [NormedAddCommGroup E₁] [MeasurableSpace E₁] [MeasurableAdd₂ E₁]
    [NormedAddCommGroup E₂] [MeasurableSpace E₂] [MeasurableAdd₂ E₂]
    [NormedAddCommGroup E₃] [MeasurableSpace E₃] [MeasurableAdd₂ E₃]
    [NormedAddCommGroup E₄] [MeasurableSpace E₄] [MeasurableAdd₂ E₄]
    [Fintype B₁] [MeasurableSpace B₁] [MeasurableSingletonClass B₁]
    [Fintype B₂] [MeasurableSpace B₂] [MeasurableSingletonClass B₂]
    [Fintype B₃] [MeasurableSpace B₃] [MeasurableSingletonClass B₃]
    [Fintype B₄] [MeasurableSpace B₄] [MeasurableSingletonClass B₄]
    (ν₁ : Measure E₁) [IsProbabilityMeasure ν₁]
    (ν₂ : Measure E₂) [IsProbabilityMeasure ν₂]
    (ν₃ : Measure E₃) [IsProbabilityMeasure ν₃]
    (ν₄ : Measure E₄) [IsProbabilityMeasure ν₄]
    (s₁ : A → E₁) (t₁ : S → E₁) (q₁ : E₁ → B₁) (hq₁ : Measurable q₁)
    (s₂ : S → E₂) (t₂ : A → E₂) (q₂ : E₂ → B₂) (hq₂ : Measurable q₂)
    (s₃ : A → E₃) (t₃ : S → E₃) (u₃ : U → E₃) (q₃ : E₃ → B₃) (hq₃ : Measurable q₃)
    (s₄ : U → E₄) (t₄ : S → E₄) (q₄ : E₄ → B₄) (hq₄ : Measurable q₄)
    (P : PMF A) (Q : PMF S) (T : PMF U)
    {r₁ r₂ r₃ r₄ : ℝ≥0} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr₃ : 0 < r₃) (hr₄ : 0 < r₄) :
    ∃ (c : Fin Mc → A) (d : Fin Mp → S) (e : Fin M₂ → U),
      mixedAdditivePhysicalError ν₁ s₁ t₁ q₁ P Q r₁ c d +
      mixedAdditivePhysicalError ν₂ s₂ t₂ q₂ Q P r₂ d c +
      pairMixedAdditivePhysicalError ν₃ s₃ t₃ u₃ q₃ P Q T r₃ c d e +
      mixedAdditivePhysicalError ν₄ s₄ t₄ q₄ T Q r₄ e d ≤
      ((trueThresholdMass P (mixtureChannel Q (mixedAdditiveChannel ν₁ s₁ t₁ q₁)) r₁).toReal +
        ((Mc - 1 : ℕ) : ℝ) * (r₁ : ℝ)⁻¹) +
      ((trueThresholdMass Q (mixtureChannel P (mixedAdditiveChannel ν₂ s₂ t₂ q₂)) r₂).toReal +
        ((Mp - 1 : ℕ) : ℝ) * (r₂ : ℝ)⁻¹) +
      ((trueThresholdMass P (mixtureChannel (pairPMF Q T)
        (pairContextChannel (tripleAdditiveChannel ν₃ s₃ t₃ u₃ q₃))) r₃).toReal +
        ((Mc - 1 : ℕ) : ℝ) * (r₃ : ℝ)⁻¹) +
      ((trueThresholdMass T (mixtureChannel Q (mixedAdditiveChannel ν₄ s₄ t₄ q₄)) r₄).toReal +
        ((M₂ - 1 : ℕ) : ℝ) * (r₄ : ℝ)⁻¹) := by
  let K₁ := mixedAdditiveChannel ν₁ s₁ t₁ q₁
  let K₂ := mixedAdditiveChannel ν₂ s₂ t₂ q₂
  let K₃ := tripleAdditiveChannel ν₃ s₃ t₃ u₃ q₃
  let K₄ := mixedAdditiveChannel ν₄ s₄ t₄ q₄
  obtain ⟨c, d, e, h⟩ := exists_common_triple_four_mixedAverageThresholdError_le_inv
    (Mc := Mc) (Mp := Mp) (M₂ := M₂) P Q T K₁ hr₁ K₂ hr₂ K₃ hr₃ K₄ hr₄
  let E₁ := mixedAverageThresholdError P Q K₁ r₁ c d
  let E₂ := mixedAverageThresholdError Q P K₂ r₂ d c
  let E₃ := pairMixedAverageThresholdError P Q T K₃ r₃ c d e
  let E₄ := mixedAverageThresholdError T Q K₄ r₄ e d
  have hB₁ := thresholdPackingBound_ne_top (M := Mc) P (mixtureChannel Q K₁) hr₁
  have hB₂ := thresholdPackingBound_ne_top (M := Mp) Q (mixtureChannel P K₂) hr₂
  have hB₃ := thresholdPackingBound_ne_top (M := Mc) P
    (mixtureChannel (pairPMF Q T) (pairContextChannel K₃)) hr₃
  have hB₄ := thresholdPackingBound_ne_top (M := M₂) T (mixtureChannel Q K₄) hr₄
  have hB₁₂ := ENNReal.add_ne_top.mpr ⟨hB₁, hB₂⟩
  have hB₁₂₃ := ENNReal.add_ne_top.mpr ⟨hB₁₂, hB₃⟩
  have hB := ENNReal.add_ne_top.mpr ⟨hB₁₂₃, hB₄⟩
  change E₁ + E₂ + E₃ + E₄ ≤ _ at h
  have herr₁ : E₁ ≠ ∞ := ne_top_of_le_ne_top hB (h.trans' (by
    calc
      E₁ ≤ E₁ + E₂ := le_add_right le_rfl
      _ ≤ E₁ + E₂ + E₃ := le_add_right le_rfl
      _ ≤ E₁ + E₂ + E₃ + E₄ := le_add_right le_rfl))
  have herr₂ : E₂ ≠ ∞ := ne_top_of_le_ne_top hB (h.trans' (by
    calc
      E₂ ≤ E₁ + E₂ := le_add_left le_rfl
      _ ≤ E₁ + E₂ + E₃ := le_add_right le_rfl
      _ ≤ E₁ + E₂ + E₃ + E₄ := le_add_right le_rfl))
  have herr₃ : E₃ ≠ ∞ := ne_top_of_le_ne_top hB (h.trans' (by
    calc
      E₃ ≤ E₁ + E₂ + E₃ := le_add_left le_rfl
      _ ≤ E₁ + E₂ + E₃ + E₄ := le_add_right le_rfl))
  have herr₄ : E₄ ≠ ∞ := ne_top_of_le_ne_top hB (h.trans' (le_add_left le_rfl))
  have hreal := ENNReal.toReal_mono hB h
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr
      ⟨ENNReal.add_ne_top.mpr ⟨herr₁, herr₂⟩, herr₃⟩) herr₄,
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨herr₁, herr₂⟩) herr₃,
    ENNReal.toReal_add herr₁ herr₂,
    ENNReal.toReal_add hB₁₂₃ hB₄, ENNReal.toReal_add hB₁₂ hB₃,
    ENNReal.toReal_add hB₁ hB₂,
    thresholdPackingBound_toReal P (mixtureChannel Q K₁) hr₁,
    thresholdPackingBound_toReal Q (mixtureChannel P K₂) hr₂,
    thresholdPackingBound_toReal P
      (mixtureChannel (pairPMF Q T) (pairContextChannel K₃)) hr₃,
    thresholdPackingBound_toReal T (mixtureChannel Q K₄) hr₄] at hreal
  refine ⟨c, d, e, ?_⟩
  have hp₁ : E₁.toReal = mixedAdditivePhysicalError ν₁ s₁ t₁ q₁ P Q r₁ c d :=
    mixedAverageThresholdError_toReal_eq_mixedAdditivePhysicalError ν₁ s₁ t₁ q₁ hq₁ P Q r₁ c d
  have hp₂ : E₂.toReal = mixedAdditivePhysicalError ν₂ s₂ t₂ q₂ Q P r₂ d c :=
    mixedAverageThresholdError_toReal_eq_mixedAdditivePhysicalError ν₂ s₂ t₂ q₂ hq₂ Q P r₂ d c
  have hp₃ : E₃.toReal = pairMixedAdditivePhysicalError ν₃ s₃ t₃ u₃ q₃ P Q T r₃ c d e :=
    pairMixedAverageThresholdError_toReal_eq_pairMixedAdditivePhysicalError
      ν₃ s₃ t₃ u₃ q₃ hq₃ P Q T r₃ c d e
  have hp₄ : E₄.toReal = mixedAdditivePhysicalError ν₄ s₄ t₄ q₄ T Q r₄ e d :=
    mixedAverageThresholdError_toReal_eq_mixedAdditivePhysicalError ν₄ s₄ t₄ q₄ hq₄ T Q r₄ e d
  change E₁.toReal + E₂.toReal + E₃.toReal + E₄.toReal ≤ _ at hreal
  rw [hp₁, hp₂, hp₃, hp₄] at hreal
  exact hreal

end
end GaussianZ.FiniteDMC

#print axioms GaussianZ.FiniteDMC.exists_common_triple_four_mixedAdditivePhysicalError_le
#print axioms GaussianZ.FiniteDMC.mixedAverageThresholdError_toReal_eq_mixedAdditivePhysicalError
#print axioms GaussianZ.FiniteDMC.pairMixedAverageThresholdError_toReal_eq_pairMixedAdditivePhysicalError
#print axioms GaussianZ.FiniteDMC.noisyAverageError_map_two_uniform_prod_eq_sum
#print axioms GaussianZ.FiniteDMC.pairMixedMessageThresholdError_tripleAdditiveChannel
#print axioms GaussianZ.FiniteDMC.pairMixedAverageThresholdError_toReal_tripleAdditiveChannel
