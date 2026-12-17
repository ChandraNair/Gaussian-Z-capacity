import GaussianZ.FiniteDMCPacking
import Mathlib.Probability.Moments.Variance

/-!
# Quantitative information-density typicality for finite DMCs

This file adds the missing second-moment estimate to `FiniteDMCPacking`.
All probability laws remain finite PMFs.  Logarithmic identities are proved
only on positive joint-law atoms, since `Real.log 0 = 0` in Lean.
-/

namespace GaussianZ.FiniteDMC

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter Set Topology

universe u v

/-- A finite product second-moment tail bound, in the original product PMF. -/
lemma piPMF_measure_abs_deviation_le {A : Type u} [Fintype A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (P : PMF A) (f : A → ℝ) (n : ℕ) {c : ℝ} (hc : 0 < c) :
    (piPMF (fun _ : Fin n ↦ P)).toMeasure
      {z | c ≤ |∑ i, f (z i) - n * (∫ a, f a ∂P.toMeasure)|} ≤
    ENNReal.ofReal ((n : ℝ) * variance f P.toMeasure / c ^ 2) := by
  classical
  let μ : Measure (Fin n → A) := (piPMF (fun _ : Fin n ↦ P)).toMeasure
  have hμ : μ = Measure.pi (fun _ : Fin n ↦ P.toMeasure) := piPMF_toMeasure _
  have hmem (i : Fin n) : MemLp (fun z : Fin n → A ↦ f (z i)) 2 μ :=
    MemLp.of_discrete
  have hind : (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).Pairwise
      (fun i j ↦ IndepFun (fun z : Fin n → A ↦ f (z i))
        (fun z : Fin n → A ↦ f (z j)) μ) := by
    intro i _ j _ hij
    rw [hμ]
    exact ((iIndepFun_pi (μ := fun _ : Fin n ↦ P.toMeasure)
      (X := fun _ a ↦ a) (fun _ ↦ measurable_id.aemeasurable)).indepFun hij).comp
        (measurable_of_finite f) (measurable_of_finite f)
  have hvar : variance (fun z : Fin n → A ↦ ∑ i, f (z i)) μ =
      (n : ℝ) * variance f P.toMeasure := by
    have hs := IndepFun.variance_sum (s := Finset.univ)
      (X := fun i (z : Fin n → A) ↦ f (z i)) (fun i _ ↦ hmem i) hind
    have heq : (∑ i, (fun z : Fin n → A ↦ f (z i))) =
        (fun z : Fin n → A ↦ ∑ i, f (z i)) := by
      funext z
      simp
    rw [heq] at hs
    rw [hs]
    have heach (i : Fin n) :
        variance (fun z : Fin n → A ↦ f (z i)) μ = variance f P.toMeasure := by
      rw [hμ]
      exact (measurePreserving_eval (fun _ : Fin n ↦ P.toMeasure) i).variance_fun_comp
        (measurable_of_finite f).aemeasurable
    simp_rw [heach]
    simp
  have hint : (∫ z : Fin n → A, (∑ i, f (z i)) ∂μ) =
      (n : ℝ) * (∫ a, f a ∂P.toMeasure) := by
    rw [integral_finsetSum]
    · have heach (i : Fin n) : (∫ z : Fin n → A, f (z i) ∂μ) =
          ∫ a, f a ∂P.toMeasure := by
        rw [hμ]
        have hm := measurePreserving_eval (fun _ : Fin n ↦ P.toMeasure) i
        calc
          (∫ z : Fin n → A, f (z i) ∂Measure.pi (fun _ : Fin n ↦ P.toMeasure)) =
              ∫ a, f a ∂Measure.map (Function.eval i)
                (Measure.pi (fun _ : Fin n ↦ P.toMeasure)) :=
            (integral_map hm.measurable.aemeasurable
              (measurable_of_finite f).aestronglyMeasurable).symm
          _ = ∫ a, f a ∂P.toMeasure := by rw [hm.map_eq]
      simp_rw [heach]
      simp
    · intro i _
      exact (hmem i).integrable (by norm_num)
  change μ {z | c ≤ |∑ i, f (z i) - (n : ℝ) * (∫ a, f a ∂P.toMeasure)|} ≤ _
  rw [← hint]
  have hmemsum : MemLp (fun z : Fin n → A ↦ ∑ i, f (z i)) 2 μ :=
    memLp_finsetSum Finset.univ (fun i _ ↦ hmem i)
  have h := meas_ge_le_variance_div_sq hmemsum hc
  rw [hvar] at h
  exact h


/-- One-sided Chebyshev bound as a finite PMF sum. -/
lemma piPMF_sum_low_deviation_le {A : Type u} [Fintype A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (P : PMF A) (f : A → ℝ) {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    (∑ z, piPMF (fun _ : Fin n ↦ P) z *
      if (∑ i, f (z i)) < (n : ℝ) * (∫ a, f a ∂P.toMeasure) - (n : ℝ) * δ
        then 1 else 0) ≤
      ENNReal.ofReal (variance f P.toMeasure / ((n : ℝ) * δ ^ 2)) := by
  classical
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : 0 < (n : ℝ) * δ := mul_pos hnR hδ
  let μ : Measure (Fin n → A) := (piPMF (fun _ : Fin n ↦ P)).toMeasure
  let m : ℝ := ∫ a, f a ∂P.toMeasure
  calc
    (∑ z, piPMF (fun _ : Fin n ↦ P) z *
        if (∑ i, f (z i)) < (n : ℝ) * m - (n : ℝ) * δ then 1 else 0) =
        μ {z | (∑ i, f (z i)) < (n : ℝ) * m - (n : ℝ) * δ} := by
      rw [show μ = (piPMF (fun _ : Fin n ↦ P)).toMeasure from rfl,
        PMF.toMeasure_apply _ MeasurableSet.of_discrete, tsum_fintype]
      apply Finset.sum_congr rfl
      intro z _
      by_cases h : (∑ i, f (z i)) < (n : ℝ) * m - (n : ℝ) * δ <;>
        simp [Set.indicator, h]
    _ ≤ μ {z | (n : ℝ) * δ ≤ |∑ i, f (z i) - (n : ℝ) * m|} := by
      apply measure_mono
      intro z hz
      simp only [Set.mem_setOf_eq] at hz ⊢
      have h := neg_le_abs ((∑ i, f (z i)) - (n : ℝ) * m)
      linarith
    _ ≤ ENNReal.ofReal ((n : ℝ) * variance f P.toMeasure / ((n : ℝ) * δ) ^ 2) :=
      piPMF_measure_abs_deviation_le P f n hc
    _ = ENNReal.ofReal (variance f P.toMeasure / ((n : ℝ) * δ ^ 2)) := by
      congr 1
      field_simp


/-- Positive real threshold with logarithm `t`. -/
noncomputable def expThreshold (t : ℝ) : ℝ≥0 := ⟨Real.exp t, (Real.exp_pos t).le⟩

@[simp] lemma coe_expThreshold (t : ℝ) : (expThreshold t : ℝ) = Real.exp t := rfl

/-- One-letter information density against the actual induced output marginal. -/
noncomputable def informationDensity {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
    (p : PMF X) (W : X → PMF Y) (x : X) (y : Y) : ℝ :=
  Real.log ((W x y).toReal / (outputPMF p W y).toReal)

/-- Its mean under the genuine joint input/channel law. -/
noncomputable def dmcMutualInformation {X : Type u} {Y : Type v}
    [Fintype X] [Fintype Y] (p : PMF X) (W : X → PMF Y) : ℝ :=
  ∑ z : X × Y, (jointPMF p W z).toReal * informationDensity p W z.1 z.2

/-- The one-letter output mass dominates every joint contribution. -/
lemma pmf_mul_channel_le_output {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
    (p : PMF X) (W : X → PMF Y) (x : X) (y : Y) :
    p x * W x y ≤ outputPMF p W y := by
  classical
  rw [outputPMF_apply, tsum_fintype]
  exact Finset.single_le_sum (fun b _ ↦ (show (0 : ℝ≥0∞) ≤ p b * W b y from bot_le)) (Finset.mem_univ x)

lemma outputPMF_ne_zero_of_joint_ne_zero {X : Type u} {Y : Type v}
    [Fintype X] [Fintype Y] (p : PMF X) (W : X → PMF Y) {x : X} {y : Y}
    (hp : p x ≠ 0) (hW : W x y ≠ 0) : outputPMF p W y ≠ 0 := by
  have hpos : 0 < p x * W x y := bot_lt_iff_ne_bot.mpr (mul_ne_zero hp hW)
  exact ne_of_gt (hpos.trans_le (pmf_mul_channel_le_output p W x y))

lemma outputPMF_toReal_ne_zero_of_joint_ne_zero {X : Type u} {Y : Type v}
    [Fintype X] [Fintype Y] (p : PMF X) (W : X → PMF Y) {x : X} {y : Y}
    (hp : p x ≠ 0) (hW : W x y ≠ 0) : (outputPMF p W y).toReal ≠ 0 := by
  exact ENNReal.toReal_ne_zero.mpr
    ⟨outputPMF_ne_zero_of_joint_ne_zero p W hp hW, PMF.apply_ne_top _ _⟩

/-- The joint law of independent input and channel coordinates is the product
of the one-letter joint laws. -/
lemma jointPMF_block_apply {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
    (n : ℕ) (p : PMF X) (W : X → PMF Y) (x : Fin n → X) (y : Fin n → Y) :
    jointPMF (codewordPMF n p) (channelPMF n W) (x, y) =
      piPMF (fun _ : Fin n ↦ jointPMF p W) (fun i ↦ (x i, y i)) := by
  simp only [jointPMF_apply, codewordPMF, channelPMF, piPMF_apply]
  exact Finset.prod_mul_distrib.symm

lemma outputPMF_block_apply {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
    (n : ℕ) (p : PMF X) (W : X → PMF Y) (y : Fin n → Y) :
    outputPMF (codewordPMF n p) (channelPMF n W) y =
      ∏ i, outputPMF p W (y i) := by
  rw [outputPMF_block]
  rfl

/-- On positive one-letter channel and output atoms, the block information
sum is exactly the logarithm of the block likelihood ratio. -/
lemma informationSum_eq_log_ratio {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
    (n : ℕ) (p : PMF X) (W : X → PMF Y) (x : Fin n → X) (y : Fin n → Y)
    (hW : ∀ i, (W (x i) (y i)).toReal ≠ 0)
    (hq : ∀ i, (outputPMF p W (y i)).toReal ≠ 0) :
    (∑ i, informationDensity p W (x i) (y i)) =
      Real.log ((∏ i, (W (x i) (y i)).toReal) / ∏ i, (outputPMF p W (y i)).toReal) := by
  classical
  have hpW : (∏ i, (W (x i) (y i)).toReal) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hW i)
  have hpq : (∏ i, (outputPMF p W (y i)).toReal) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hq i)
  rw [Real.log_div hpW hpq, Real.log_prod (fun i _ ↦ hW i),
    Real.log_prod (fun i _ ↦ hq i), ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [informationDensity, Real.log_div (hW i) (hq i)]

/-- Sum formula for the mean, using the finite joint PMF as its measure. -/
lemma integral_informationDensity {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (p : PMF X) (W : X → PMF Y) :
    (∫ z : X × Y, informationDensity p W z.1 z.2 ∂(jointPMF p W).toMeasure) =
      dmcMutualInformation p W := by
  classical
  rw [integral_fintype (Integrable.of_finite)]
  unfold dmcMutualInformation
  apply Finset.sum_congr rfl
  intro z _
  rw [Measure.real_def, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]
  simp [smul_eq_mul]


/-- Failure of the block likelihood threshold implies a small information sum
on every atom carrying true joint-law mass. -/
lemma informationSum_lt_of_threshold_failure {X : Type u} {Y : Type v}
    [Fintype X] [Fintype Y] (n : ℕ) (p : PMF X) (W : X → PMF Y)
    (x : Fin n → X) (y : Fin n → Y) (t : ℝ)
    (hjoint : jointPMF (codewordPMF n p) (channelPMF n W) (x, y) ≠ 0)
    (hfail : ¬ ((expThreshold t ^ n : ℝ≥0) : ℝ≥0∞) *
      outputPMF (codewordPMF n p) (channelPMF n W) y ≤ channelPMF n W x y) :
    (∑ i, informationDensity p W (x i) (y i)) < (n : ℝ) * t := by
  classical
  rw [jointPMF_block_apply] at hjoint
  simp only [piPMF_apply, jointPMF_apply] at hjoint
  have hpW (i : Fin n) : p (x i) ≠ 0 ∧ W (x i) (y i) ≠ 0 :=
    mul_ne_zero_iff.mp ((Finset.prod_ne_zero_iff.mp hjoint) i (Finset.mem_univ i))
  have hW (i : Fin n) : (W (x i) (y i)).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨(hpW i).2, PMF.apply_ne_top _ _⟩
  have hq (i : Fin n) : (outputPMF p W (y i)).toReal ≠ 0 :=
    outputPMF_toReal_ne_zero_of_joint_ne_zero p W (hpW i).1 (hpW i).2
  have hWpos (i : Fin n) : 0 < (W (x i) (y i)).toReal :=
    lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm (hW i))
  have hqpos (i : Fin n) : 0 < (outputPMF p W (y i)).toReal :=
    lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm (hq i))
  have hlt : channelPMF n W x y < ((expThreshold t ^ n : ℝ≥0) : ℝ≥0∞) *
      outputPMF (codewordPMF n p) (channelPMF n W) y := lt_of_not_ge hfail
  have hreal : (channelPMF n W x y).toReal <
      (((expThreshold t ^ n : ℝ≥0) : ℝ≥0∞) *
        outputPMF (codewordPMF n p) (channelPMF n W) y).toReal :=
    (ENNReal.toReal_lt_toReal (PMF.apply_ne_top _ _)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ _))).mpr hlt
  simp only [channelPMF, piPMF_apply, outputPMF_block_apply, ENNReal.toReal_mul,
    ENNReal.toReal_prod, ENNReal.coe_pow, ENNReal.toReal_pow] at hreal
  have hpWreal : 0 < ∏ i, (W (x i) (y i)).toReal :=
    Finset.prod_pos (fun i _ ↦ hWpos i)
  have hpqreal : 0 < ∏ i, (outputPMF p W (y i)).toReal :=
    Finset.prod_pos (fun i _ ↦ hqpos i)
  have hratio : (∏ i, (W (x i) (y i)).toReal) /
      (∏ i, (outputPMF p W (y i)).toReal) < (Real.exp t) ^ n :=
    (div_lt_iff₀ hpqreal).mpr hreal
  have hlog := Real.log_lt_log (div_pos hpWreal hpqreal) hratio
  rw [informationSum_eq_log_ratio n p W x y hW hq]
  simpa only [Real.log_pow, Real.log_exp] using hlog


/-- Reindex functions into a product alphabet as pairs of functions. -/
lemma sum_pi_pair {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (n : ℕ)
    (F : (Fin n → X × Y) → ℝ≥0∞) :
    (∑ z : Fin n → X × Y, F z) =
      ∑ x : Fin n → X, ∑ y : Fin n → Y, F (fun i ↦ (x i, y i)) := by
  classical
  calc
    (∑ z : Fin n → X × Y, F z) =
        ∑ w : (Fin n → X) × (Fin n → Y), F (fun i ↦ (w.1 i, w.2 i)) := by
      let e := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ ↦ X) (fun _ ↦ Y)
      have h := Equiv.sum_comp e (fun w : (Fin n → X) × (Fin n → Y) ↦
        F (fun i ↦ (w.1 i, w.2 i)))
      simpa [e] using h
    _ = _ := Fintype.sum_prod_type
      (fun w : (Fin n → X) × (Fin n → Y) ↦ F (fun i ↦ (w.1 i, w.2 i)))

/-- The true-sent-codeword failure term is controlled by the ordinary
one-sided information-density tail. -/
lemma trueThresholdMass_le_information_tail {X : Type u} {Y : Type v}
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] (n : ℕ) (p : PMF X) (W : X → PMF Y) (t : ℝ) :
    trueThresholdMass (codewordPMF n p) (channelPMF n W) (expThreshold t ^ n) ≤
      ∑ z : Fin n → X × Y, piPMF (fun _ : Fin n ↦ jointPMF p W) z *
        if (∑ i, informationDensity p W (z i).1 (z i).2) < (n : ℝ) * t then 1 else 0 := by
  classical
  let bad (x : Fin n → X) (y : Fin n → Y) :=
    ¬ (((expThreshold t ^ n : ℝ≥0) : ℝ≥0∞) *
      outputPMF (codewordPMF n p) (channelPMF n W) y ≤ channelPMF n W x y)
  calc
    trueThresholdMass (codewordPMF n p) (channelPMF n W) (expThreshold t ^ n) =
        ∑ x : Fin n → X, ∑ y : Fin n → Y,
          jointPMF (codewordPMF n p) (channelPMF n W) (x, y) *
            if bad x y then 1 else 0 := by
      unfold trueThresholdMass
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      rw [← mul_assoc, ← jointPMF_apply]
    _ = ∑ z : Fin n → X × Y, piPMF (fun _ : Fin n ↦ jointPMF p W) z *
          if bad (fun i ↦ (z i).1) (fun i ↦ (z i).2) then 1 else 0 := by
      symm
      calc
        (∑ z : Fin n → X × Y, piPMF (fun _ : Fin n ↦ jointPMF p W) z *
          if bad (fun i ↦ (z i).1) (fun i ↦ (z i).2) then 1 else 0) =
            ∑ x : Fin n → X, ∑ y : Fin n → Y,
              piPMF (fun _ : Fin n ↦ jointPMF p W) (fun i ↦ (x i, y i)) *
                if bad x y then 1 else 0 := sum_pi_pair n _
        _ = _ := by
          apply Finset.sum_congr rfl
          intro x _
          apply Finset.sum_congr rfl
          intro y _
          rw [jointPMF_block_apply]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro z _
      by_cases hjoint : piPMF (fun _ : Fin n ↦ jointPMF p W) z = 0
      · simp [hjoint]
      by_cases hbad : bad (fun i ↦ (z i).1) (fun i ↦ (z i).2)
      · have hinfo : (∑ i, informationDensity p W (z i).1 (z i).2) < (n : ℝ) * t := by
          apply informationSum_lt_of_threshold_failure n p W
            (fun i ↦ (z i).1) (fun i ↦ (z i).2) t
          · rwa [jointPMF_block_apply]
          · exact hbad
        simp [hbad, hinfo]
      · simp [hbad]

/-- Explicit `O(1/n)` information-density typicality bound for the finite DMC. -/
lemma trueThresholdMass_le_information_variance {X : Type u} {Y : Type v}
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (p : PMF X) (W : X → PMF Y) {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    trueThresholdMass (codewordPMF n p) (channelPMF n W)
      (expThreshold (dmcMutualInformation p W - δ) ^ n) ≤
    ENNReal.ofReal (variance (fun z : X × Y ↦ informationDensity p W z.1 z.2)
      (jointPMF p W).toMeasure / ((n : ℝ) * δ ^ 2)) := by
  classical
  apply (trueThresholdMass_le_information_tail n p W
    (dmcMutualInformation p W - δ)).trans
  have h := piPMF_sum_low_deviation_le (jointPMF p W)
    (fun z : X × Y ↦ informationDensity p W z.1 z.2) hn hδ
  rw [integral_informationDensity] at h
  simpa only [mul_sub] using h


lemma expThreshold_pos (t : ℝ) : 0 < expThreshold t := Real.exp_pos t

/-- Variance of the actual one-letter information density. -/
noncomputable def dmcInformationVariance {X : Type u} {Y : Type v}
    [Fintype X] [Fintype Y] [MeasurableSpace X] [MeasurableSpace Y]
    (p : PMF X) (W : X → PMF Y) : ℝ :=
  variance (fun z : X × Y ↦ informationDensity p W z.1 z.2) (jointPMF p W).toMeasure

lemma dmcInformationVariance_nonneg {X : Type u} {Y : Type v}
    [Fintype X] [Fintype Y] [MeasurableSpace X] [MeasurableSpace Y]
    (p : PMF X) (W : X → PMF Y) : 0 ≤ dmcInformationVariance p W :=
  variance_nonneg _ _

lemma messageThresholdError_le_one {A : Type*} {B : Type*} {M : ℕ}
    [NeZero M] [Fintype A] [Fintype B]
    (P : PMF A) (K : A → PMF B) (r : ℝ≥0) (c : Fin M → A) (m : Fin M) :
    messageThresholdError P K r c m ≤ 1 := by
  classical
  unfold messageThresholdError
  calc
    _ ≤ ∑ y, K (c m) y := by
      apply Finset.sum_le_sum
      intro y _
      by_cases h : thresholdDecoder c K (outputPMF P K) r y ≠ m <;> simp [h]
    _ = 1 := by simpa only [tsum_fintype] using PMF.tsum_coe (K (c m))

lemma averageThresholdError_le_one {A : Type*} {B : Type*} {M : ℕ}
    [NeZero M] [Fintype A] [Fintype B]
    (P : PMF A) (K : A → PMF B) (r : ℝ≥0) (c : Fin M → A) :
    averageThresholdError P K r c ≤ 1 := by
  classical
  have hM0 : (M : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  unfold averageThresholdError
  calc
    _ ≤ (M : ℝ≥0∞)⁻¹ * ∑ _m : Fin M, 1 :=
      mul_le_mul_right (Finset.sum_le_sum (fun m _ ↦ messageThresholdError_le_one P K r c m)) _
    _ = 1 := by simp [ENNReal.inv_mul_cancel hM0 (ENNReal.natCast_ne_top M)]

lemma averageThresholdError_ne_top {A : Type*} {B : Type*} {M : ℕ}
    [NeZero M] [Fintype A] [Fintype B]
    (P : PMF A) (K : A → PMF B) (r : ℝ≥0) (c : Fin M → A) :
    averageThresholdError P K r c ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (averageThresholdError_le_one P K r c)

/-- Deterministic finite books with both the true-information tail and the
independent wrong-codeword contribution explicit. -/
lemma exists_dmc_codebook_information_bound {X : Type u} {Y : Type v}
    [Fintype X] [Fintype Y] [Nonempty X]
    [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (p : PMF X) (W : X → PMF Y) {M : ℕ} [NeZero M] {n : ℕ}
    (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : Fin M → Fin n → X,
      averageThresholdError (codewordPMF n p) (channelPMF n W)
        (expThreshold (dmcMutualInformation p W - δ) ^ n) c ≤
      ENNReal.ofReal (dmcInformationVariance p W / ((n : ℝ) * δ ^ 2)) +
        ((M - 1 : ℕ) : ℝ≥0∞) *
          (((expThreshold (dmcMutualInformation p W - δ) ^ n : ℝ≥0) : ℝ≥0∞)⁻¹) := by
  classical
  obtain ⟨c, hc⟩ := exists_dmc_codebook_averageThresholdError_le_inv
    (M := M) n p W (pow_pos (expThreshold_pos _) n)
  refine ⟨c, hc.trans ?_⟩
  have ht := trueThresholdMass_le_information_variance p W hn hδ
  exact add_le_add ht le_rfl

/-- Real-valued form of the same exact finite deterministic-code estimate. -/
lemma exists_dmc_codebook_information_bound_real {X : Type u} {Y : Type v}
    [Fintype X] [Fintype Y] [Nonempty X]
    [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (p : PMF X) (W : X → PMF Y) {M : ℕ} [NeZero M] {n : ℕ}
    (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : Fin M → Fin n → X,
      (averageThresholdError (codewordPMF n p) (channelPMF n W)
        (expThreshold (dmcMutualInformation p W - δ) ^ n) c).toReal ≤
      dmcInformationVariance p W / ((n : ℝ) * δ ^ 2) +
        ((M - 1 : ℕ) : ℝ) * ((Real.exp (dmcMutualInformation p W - δ)) ^ n)⁻¹ := by
  classical
  obtain ⟨c, hc⟩ := exists_dmc_codebook_information_bound p W hn hδ (M := M)
  refine ⟨c, ?_⟩
  have hnonneg : 0 ≤ dmcInformationVariance p W / ((n : ℝ) * δ ^ 2) := by
    apply div_nonneg (dmcInformationVariance_nonneg p W)
    positivity
  have hr0 : (((expThreshold (dmcMutualInformation p W - δ) ^ n : ℝ≥0) : ℝ≥0∞) ≠ 0) := by
    exact_mod_cast (ne_of_gt (pow_pos (expThreshold_pos _) n))
  have hri : ((((expThreshold (dmcMutualInformation p W - δ) ^ n : ℝ≥0) : ℝ≥0∞)⁻¹) ≠ ∞) :=
    ENNReal.inv_ne_top.mpr hr0
  have hwrong : ((M - 1 : ℕ) : ℝ≥0∞) *
      (((expThreshold (dmcMutualInformation p W - δ) ^ n : ℝ≥0) : ℝ≥0∞)⁻¹) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hri
  have hadd : ENNReal.ofReal (dmcInformationVariance p W / ((n : ℝ) * δ ^ 2)) +
      ((M - 1 : ℕ) : ℝ≥0∞) *
        (((expThreshold (dmcMutualInformation p W - δ) ^ n : ℝ≥0) : ℝ≥0∞)⁻¹) ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hwrong⟩
  have hreal := ENNReal.toReal_mono hadd hc
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hwrong,
    ENNReal.toReal_ofReal hnonneg, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast] at hreal
  simpa only [ENNReal.coe_pow, ENNReal.toReal_pow, ENNReal.coe_toReal,
    coe_expThreshold] using hreal


/-- Exact integer message count used below mutual information. -/
noncomputable def dmcMessageCount (R : ℝ) (n : ℕ) : ℕ :=
  ⌊Real.exp ((n : ℝ) * R)⌋₊ + 1

instance dmcMessageCount_neZero (R : ℝ) (n : ℕ) : NeZero (dmcMessageCount R n) :=
  ⟨by simp [dmcMessageCount]⟩

@[simp] lemma dmcMessageCount_sub_one (R : ℝ) (n : ℕ) :
    dmcMessageCount R n - 1 = ⌊Real.exp ((n : ℝ) * R)⌋₊ := by
  simp [dmcMessageCount]

lemma exp_lt_dmcMessageCount (R : ℝ) (n : ℕ) :
    Real.exp ((n : ℝ) * R) < (dmcMessageCount R n : ℝ) := by
  simp only [dmcMessageCount, Nat.cast_add, Nat.cast_one]
  exact Nat.lt_floor_add_one _

lemma dmcMessageCount_le_two_mul_exp {R : ℝ} (hR : 0 ≤ R) (n : ℕ) :
    (dmcMessageCount R n : ℝ) ≤ 2 * Real.exp ((n : ℝ) * R) := by
  simp only [dmcMessageCount, Nat.cast_add, Nat.cast_one]
  have hf := Nat.floor_le (Real.exp_nonneg ((n : ℝ) * R))
  have he := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg n) hR)
  linarith

lemma exp_mul_inv_exp_pow (R t : ℝ) (n : ℕ) :
    Real.exp ((n : ℝ) * R) * ((Real.exp t) ^ n)⁻¹ =
      Real.exp ((n : ℝ) * (R - t)) := by
  rw [← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_add]
  congr 1
  ring

/-- Deterministic selected book at every blocklength. -/
noncomputable def informationCode {X : Type u} {Y : Type v}
    [Fintype X] [Fintype Y] [Nonempty X]
    [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (p : PMF X) (W : X → PMF Y) (R δ : ℝ) (hδ : 0 < δ) (n : ℕ) :
    Fin (dmcMessageCount R n) → Fin n → X :=
  if hn : 0 < n then
    Classical.choose (exists_dmc_codebook_information_bound_real
      (M := dmcMessageCount R n) p W hn hδ)
  else fun _ _ ↦ Classical.choice (show Nonempty X from inferInstance)

lemma informationCode_bound {X : Type u} {Y : Type v}
    [Fintype X] [Fintype Y] [Nonempty X]
    [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (p : PMF X) (W : X → PMF Y) (R δ : ℝ) (hδ : 0 < δ) {n : ℕ}
    (hn : 0 < n) :
    (averageThresholdError (codewordPMF n p) (channelPMF n W)
      (expThreshold (dmcMutualInformation p W - δ) ^ n)
      (informationCode p W R δ hδ n)).toReal ≤
    dmcInformationVariance p W / ((n : ℝ) * δ ^ 2) +
      ((dmcMessageCount R n - 1 : ℕ) : ℝ) *
        ((Real.exp (dmcMutualInformation p W - δ)) ^ n)⁻¹ := by
  classical
  rw [informationCode, dif_pos hn]
  exact Classical.choose_spec (exists_dmc_codebook_information_bound_real
    (M := dmcMessageCount R n) p W hn hδ)

/-- Selected-book error bound with an exponential rate-gap majorant. -/
lemma informationCode_error_le {X : Type u} {Y : Type v}
    [Fintype X] [Fintype Y] [Nonempty X]
    [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (p : PMF X) (W : X → PMF Y) (R δ : ℝ) (hδ : 0 < δ) {n : ℕ}
    (hn : 0 < n) :
    (averageThresholdError (codewordPMF n p) (channelPMF n W)
      (expThreshold (dmcMutualInformation p W - δ) ^ n)
      (informationCode p W R δ hδ n)).toReal ≤
    (dmcInformationVariance p W / δ ^ 2) / (n : ℝ) +
      Real.exp ((n : ℝ) * (R - (dmcMutualInformation p W - δ))) := by
  classical
  apply (informationCode_bound p W R δ hδ hn).trans
  have hfloor : ((dmcMessageCount R n - 1 : ℕ) : ℝ) ≤ Real.exp ((n : ℝ) * R) := by
    rw [dmcMessageCount_sub_one]
    exact Nat.floor_le (Real.exp_nonneg _)
  have hmul : ((dmcMessageCount R n - 1 : ℕ) : ℝ) *
      ((Real.exp (dmcMutualInformation p W - δ)) ^ n)⁻¹ ≤
      Real.exp ((n : ℝ) * R) * ((Real.exp (dmcMutualInformation p W - δ)) ^ n)⁻¹ :=
    mul_le_mul_of_nonneg_right hfloor (by positivity)
  rw [exp_mul_inv_exp_pow] at hmul
  have hvar : dmcInformationVariance p W / ((n : ℝ) * δ ^ 2) =
      (dmcInformationVariance p W / δ ^ 2) / (n : ℝ) := by
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
    have hd0 : δ ≠ 0 := ne_of_gt hδ
    field_simp
  rw [← hvar]
  exact add_le_add le_rfl hmul

lemma tendsto_informationCode_majorant {X : Type u} {Y : Type v}
    [Fintype X] [Fintype Y] [MeasurableSpace X] [MeasurableSpace Y]
    (p : PMF X) (W : X → PMF Y) (R δ : ℝ)
    (hgap : R < dmcMutualInformation p W - δ) :
    Tendsto (fun n : ℕ ↦ (dmcInformationVariance p W / δ ^ 2) / (n : ℝ) +
      Real.exp ((n : ℝ) * (R - (dmcMutualInformation p W - δ)))) atTop (nhds 0) := by
  have h₁ := tendsto_const_div_atTop_nhds_zero_nat (dmcInformationVariance p W / δ ^ 2)
  have hneg : R - (dmcMutualInformation p W - δ) < 0 := sub_neg.mpr hgap
  have hlin : Tendsto (fun n : ℕ ↦ (n : ℝ) * (R - (dmcMutualInformation p W - δ)))
      atTop atBot := tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg hneg
  have h₂ : Tendsto (fun n : ℕ ↦
      Real.exp ((n : ℝ) * (R - (dmcMutualInformation p W - δ)))) atTop (nhds 0) :=
    Real.tendsto_exp_comp_nhds_zero.mpr hlin
  simpa using h₁.add h₂

/-- The real threshold-decoder errors of the selected deterministic books vanish. -/
lemma informationCode_error_tendsto {X : Type u} {Y : Type v}
    [Fintype X] [Fintype Y] [Nonempty X]
    [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (p : PMF X) (W : X → PMF Y) (R δ : ℝ) (hδ : 0 < δ)
    (hgap : R < dmcMutualInformation p W - δ) :
    Tendsto (fun n : ℕ ↦
      (averageThresholdError (codewordPMF n p) (channelPMF n W)
        (expThreshold (dmcMutualInformation p W - δ) ^ n)
        (informationCode p W R δ hδ n)).toReal) atTop (nhds 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_informationCode_majorant p W R δ hgap)
  · exact Eventually.of_forall (fun n ↦ ENNReal.toReal_nonneg)
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact informationCode_error_le p W R δ hδ hn


/-- Exact finite-cardinality rate limit of the integer message counts. -/
lemma dmcMessageCount_rate_tendsto {R : ℝ} (hR : 0 ≤ R) :
    Tendsto (fun n : ℕ ↦ Real.log (dmcMessageCount R n) / (n : ℝ)) atTop (nhds R) := by
  have hupper : Tendsto (fun n : ℕ ↦ R + Real.log 2 / (n : ℝ)) atTop (nhds R) := by
    have h := tendsto_const_div_atTop_nhds_zero_nat (Real.log 2)
    simpa using (tendsto_const_nhds.add h : Tendsto
      (fun n : ℕ ↦ R + Real.log 2 / (n : ℝ)) atTop (nhds (R + 0)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hlt := exp_lt_dmcMessageCount R n
    have hlog := Real.log_lt_log (Real.exp_pos ((n : ℝ) * R)) hlt
    rw [Real.log_exp] at hlog
    apply (le_div_iff₀ hnR).mpr
    nlinarith
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hlt := exp_lt_dmcMessageCount R n
    have hMpos : 0 < (dmcMessageCount R n : ℝ) := (Real.exp_pos _).trans hlt
    have hlog := Real.log_le_log hMpos (dmcMessageCount_le_two_mul_exp hR n)
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt (Real.exp_pos _)),
      Real.log_exp] at hlog
    calc
      Real.log (dmcMessageCount R n) / (n : ℝ) ≤
          (Real.log 2 + (n : ℝ) * R) / (n : ℝ) :=
        (div_le_div_iff_of_pos_right hnR).mpr hlog
      _ = R + Real.log 2 / (n : ℝ) := by
        field_simp
        <;> ring

/-- Genuine finite-DMC achievability below the mutual information of the
chosen one-letter input: deterministic books, their exact cardinality rates,
and their actual uniform-message threshold-decoder errors. -/
lemma informationCode_achieves_below_dmcMutualInformation {X : Type u} {Y : Type v}
    [Fintype X] [Fintype Y] [Nonempty X]
    [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (p : PMF X) (W : X → PMF Y) {R : ℝ} (hR : 0 ≤ R)
    (hRI : R < dmcMutualInformation p W) :
    Tendsto (fun n : ℕ ↦ Real.log (dmcMessageCount R n) / (n : ℝ)) atTop (nhds R) ∧
    Tendsto (fun n : ℕ ↦
      (averageThresholdError (codewordPMF n p) (channelPMF n W)
        (expThreshold (dmcMutualInformation p W - (dmcMutualInformation p W - R) / 2) ^ n)
        (informationCode p W R ((dmcMutualInformation p W - R) / 2)
          (by linarith) n)).toReal) atTop (nhds 0) := by
  have hδ : 0 < (dmcMutualInformation p W - R) / 2 := by linarith
  have hgap : R < dmcMutualInformation p W -
      (dmcMutualInformation p W - R) / 2 := by linarith
  exact ⟨dmcMessageCount_rate_tendsto hR,
    informationCode_error_tendsto p W R ((dmcMutualInformation p W - R) / 2) hδ hgap⟩

end GaussianZ.FiniteDMC

#print axioms GaussianZ.FiniteDMC.piPMF_measure_abs_deviation_le
#print axioms GaussianZ.FiniteDMC.piPMF_sum_low_deviation_le
#print axioms GaussianZ.FiniteDMC.expThreshold
#print axioms GaussianZ.FiniteDMC.informationDensity
#print axioms GaussianZ.FiniteDMC.dmcMutualInformation
#print axioms GaussianZ.FiniteDMC.pmf_mul_channel_le_output
#print axioms GaussianZ.FiniteDMC.jointPMF_block_apply
#print axioms GaussianZ.FiniteDMC.informationSum_eq_log_ratio
#print axioms GaussianZ.FiniteDMC.integral_informationDensity
#print axioms GaussianZ.FiniteDMC.informationSum_lt_of_threshold_failure
#print axioms GaussianZ.FiniteDMC.sum_pi_pair
#print axioms GaussianZ.FiniteDMC.trueThresholdMass_le_information_tail
#print axioms GaussianZ.FiniteDMC.trueThresholdMass_le_information_variance
#print axioms GaussianZ.FiniteDMC.exists_dmc_codebook_information_bound
#print axioms GaussianZ.FiniteDMC.exists_dmc_codebook_information_bound_real
#print axioms GaussianZ.FiniteDMC.informationCode_bound
#print axioms GaussianZ.FiniteDMC.informationCode_error_le
#print axioms GaussianZ.FiniteDMC.informationCode_error_tendsto
#print axioms GaussianZ.FiniteDMC.dmcMessageCount_rate_tendsto
#print axioms GaussianZ.FiniteDMC.informationCode_achieves_below_dmcMutualInformation
