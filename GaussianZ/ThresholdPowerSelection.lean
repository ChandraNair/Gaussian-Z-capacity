import GaussianZ.GaussianBlockThreshold
import GaussianZ.SelectedPower
import GaussianZ.SemanticInterfaceAudit
import GaussianZ.DirectPhysicalTransport

/-!
# Power-constrained selection of finite Gaussian threshold books

This is a coding component, not a Gaussian--Z capacity theorem. It upgrades
finite likelihood-threshold packing by selecting one deterministic real book
with both its average threshold error and its empirical second moment under
control. The exact-budget version starts with generating variance `v < P`;
the multiplicative error loss is `P / (P - v)`. Empirical centering then
reduces energy and, for the physical residual decoders, must be paired with
`SemanticInterfaceAudit.translatedLayeredDecoders`.

No selected finite book is asserted to have a Gaussian law.
-/

namespace GaussianZ.DirectGaussianBlock.PowerSelection

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal NNReal InnerProductSpace
open GaussianZ GaussianZ.ProductGaussian GaussianZ.RealMeasureCoding
open GaussianZ.DirectGaussianBlock
open GaussianZ.GaussianEnsemble.PowerSelection
open GaussianZ.PositiveRateBase

/-- Total empirical second moment of a finite real-coordinate book. -/
noncomputable def realBookEnergy {M n : ℕ} [NeZero M]
    (c : Fin M → (Fin n → ℝ)) : ℝ :=
  (M : ℝ)⁻¹ * ∑ w, ∑ i, (c w i) ^ 2

lemma realBookEnergy_nonneg {M n : ℕ} [NeZero M]
    (c : Fin M → (Fin n → ℝ)) : 0 ≤ realBookEnergy c := by
  unfold realBookEnergy
  positivity

lemma integrable_realCodewordEnergy (n : ℕ) (v : ℝ≥0) :
    Integrable (fun x : Fin n → ℝ ↦ ∑ i, (x i) ^ 2) (inputLaw v n) := by
  apply integrable_finsetSum
  intro i hi
  exact integrable_comp_eval
    (μ := fun _ : Fin n ↦ gaussianReal 0 v) (i := i)
    (f := fun x : ℝ ↦ x ^ 2) (integrable_sq_gaussianReal_zero v)

lemma integral_realCodewordEnergy (n : ℕ) (v : ℝ≥0) :
    (∫ x : Fin n → ℝ, (∑ i, (x i) ^ 2) ∂inputLaw v n) = (n : ℝ) * (v : ℝ) := by
  have hi (i : Fin n) : Integrable (fun x : Fin n → ℝ ↦ (x i) ^ 2) (inputLaw v n) :=
    integrable_comp_eval
      (μ := fun _ : Fin n ↦ gaussianReal 0 v) (i := i)
      (f := fun x : ℝ ↦ x ^ 2) (integrable_sq_gaussianReal_zero v)
  have he (i : Fin n) : (∫ x : Fin n → ℝ, (x i) ^ 2 ∂inputLaw v n) = (v : ℝ) := by
    rw [integral_comp_eval (μ := fun _ : Fin n ↦ gaussianReal 0 v)
      (i := i) (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)]
    exact integral_sq_gaussianReal_zero v
  rw [integral_finsetSum _ (fun i _ ↦ hi i)]
  simp_rw [he]
  simp

lemma integrable_realBookEnergy (M n : ℕ) [NeZero M] (v : ℝ≥0) :
    Integrable (fun c : Fin M → (Fin n → ℝ) ↦ realBookEnergy c)
      (codebookLaw (inputLaw v n) M) := by
  unfold realBookEnergy codebookLaw
  apply Integrable.const_mul
  apply integrable_finsetSum
  intro w hw
  exact integrable_comp_eval
    (μ := fun _ : Fin M ↦ inputLaw v n) (i := w)
    (f := fun x : Fin n → ℝ ↦ ∑ i, (x i) ^ 2)
    (integrable_realCodewordEnergy n v)

lemma integral_realBookEnergy (M n : ℕ) [NeZero M] (v : ℝ≥0) :
    (∫ c : Fin M → (Fin n → ℝ), realBookEnergy c ∂codebookLaw (inputLaw v n) M) =
      (n : ℝ) * (v : ℝ) := by
  have hM : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have hi (w : Fin M) : Integrable (fun c : Fin M → (Fin n → ℝ) ↦ ∑ i, (c w i) ^ 2)
      (codebookLaw (inputLaw v n) M) := by
    unfold codebookLaw
    exact integrable_comp_eval
      (μ := fun _ : Fin M ↦ inputLaw v n) (i := w)
      (f := fun x : Fin n → ℝ ↦ ∑ i, (x i) ^ 2)
      (integrable_realCodewordEnergy n v)
  have he (w : Fin M) :
      (∫ c : Fin M → (Fin n → ℝ), (∑ i, (c w i) ^ 2)
        ∂codebookLaw (inputLaw v n) M) = (n : ℝ) * (v : ℝ) := by
    unfold codebookLaw
    rw [integral_comp_eval (μ := fun _ : Fin M ↦ inputLaw v n)
      (i := w) (f := fun x : Fin n → ℝ ↦ ∑ i, (x i) ^ 2)
      (integrable_realCodewordEnergy n v).aestronglyMeasurable]
    exact integral_realCodewordEnergy n v
  unfold realBookEnergy
  rw [integral_const_mul, integral_finsetSum _ (fun w _ ↦ hi w)]
  simp_rw [he]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

lemma averageThresholdError_nonneg {A B : Type*} {M : ℕ} [MeasurableSpace A]
    [MeasurableSpace B] [NeZero M]
    (P : Measure A) (K : Kernel A B) (r : ℝ≥0) (c : Fin M → A) :
    0 ≤ averageThresholdError P K r c := by
  unfold averageThresholdError messageThresholdError
  positivity

end
end GaussianZ.DirectGaussianBlock.PowerSelection


namespace GaussianZ.DirectGaussianBlock.PowerSelection

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal NNReal InnerProductSpace
open GaussianZ GaussianZ.ProductGaussian GaussianZ.RealMeasureCoding
open GaussianZ.DirectGaussianBlock
open GaussianZ.GaussianEnsemble.PowerSelection
open GaussianZ.PositiveRateBase

universe u w

variable {A : Type u} {B : Type w} [MeasurableSpace A] [MeasurableSpace B]
variable {M : ℕ} [NeZero M]

/-- Ensemble mean of the actual finite threshold-decoding error obeys the
same true-low/wrong-high packing bound as its selected-book counterpart. -/
lemma integral_averageThresholdError_le (P : Measure A) (K : Kernel A B)
    [IsProbabilityMeasure P] [IsMarkovKernel K] (r : ℝ≥0) :
    (∫ c, averageThresholdError P K r c ∂codebookLaw P M) ≤
      (trueThresholdMass P K r).toReal +
        ((M - 1 : ℕ) : ℝ) * (wrongThresholdMass P K r).toReal := by
  have hM : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  rw [integral_averageThresholdError P K r]
  calc
    (M : ℝ)⁻¹ * ∑ m : Fin M, ensembleMessageError (M := M) P K r m ≤
        (M : ℝ)⁻¹ * ∑ _m : Fin M, ((trueThresholdMass P K r).toReal +
          ((M - 1 : ℕ) : ℝ) * (wrongThresholdMass P K r).toReal) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 (Nat.cast_nonneg M))
      exact Finset.sum_le_sum fun m _ ↦ ensembleMessageError_le_simple P K r m
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← mul_assoc, inv_mul_cancel₀ hM, one_mul]

lemma integral_averageThresholdError_le_inv (P : Measure A) (K : Kernel A B)
    [IsProbabilityMeasure P] [IsMarkovKernel K]
    (hAC : (P ⊗ₘ K) ≪ reference P K) {r : ℝ≥0} (hr : 0 < r) :
    (∫ c, averageThresholdError P K r c ∂codebookLaw P M) ≤
      (trueThresholdMass P K r).toReal + ((M - 1 : ℕ) : ℝ) * (r : ℝ)⁻¹ := by
  refine (integral_averageThresholdError_le P K r).trans ?_
  apply add_le_add le_rfl
  exact mul_le_mul_of_nonneg_left (wrongThresholdMass_toReal_le P K hAC hr)
    (Nat.cast_nonneg _)

/-- Simultaneous selection of one deterministic real finite book. The small
positive `δ` avoids assuming that the ensemble error has strictly positive
integral; in particular, the argument remains valid when that error is zero
almost surely. Both bounds hold for the same book. -/
lemma exists_codebook_thresholdError_and_realBookEnergy
    {n : ℕ} (v : ℝ≥0) (κ : Kernel (Fin n → ℝ) (Fin n → ℝ))
    [IsMarkovKernel κ] {K L δ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hKL : K⁻¹ + L⁻¹ ≤ 1) (hδ : 0 < δ)
    (hn : 0 < n) (hv : 0 < v) {r : ℝ≥0} (hr : 0 < r)
    (hAC : ((inputLaw v n) ⊗ₘ κ) ≪
      reference (inputLaw v n) κ) :
    ∃ c : Fin M → (Fin n → ℝ),
      averageThresholdError (inputLaw v n) κ r c ≤
        K * ((trueThresholdMass (inputLaw v n) κ r).toReal +
          ((M - 1 : ℕ) : ℝ) * (r : ℝ)⁻¹ + δ) ∧
      realBookEnergy c ≤ L * ((n : ℝ) * (v : ℝ)) := by
  let μ := codebookLaw (inputLaw v n) M
  let e : (Fin M → (Fin n → ℝ)) → ℝ := averageThresholdError (inputLaw v n) κ r
  let f : (Fin M → (Fin n → ℝ)) → ℝ := fun c ↦ e c + δ
  have heint : Integrable e μ := integrable_averageThresholdError _ _ _
  have hfint : Integrable f μ := heint.add (integrable_const δ)
  have hgint : Integrable (fun c : Fin M → (Fin n → ℝ) ↦ realBookEnergy c) μ :=
    integrable_realBookEnergy M n v
  have he_nonneg (c : Fin M → (Fin n → ℝ)) : 0 ≤ e c :=
    averageThresholdError_nonneg _ _ _ _
  have hf_nonneg (c : Fin M → (Fin n → ℝ)) : 0 ≤ f c :=
    add_nonneg (he_nonneg c) hδ.le
  have hfmean : (∫ c, f c ∂μ) = (∫ c, e c ∂μ) + δ := by
    dsimp only [f]
    rw [integral_add heint (integrable_const δ), integral_const, probReal_univ, one_smul]
  have hf_pos : 0 < ∫ c, f c ∂μ := by
    rw [hfmean]
    have he0 : 0 ≤ ∫ c, e c ∂μ := integral_nonneg (fun _ ↦ he_nonneg _)
    linarith
  have hg_pos : 0 < ∫ c : Fin M → (Fin n → ℝ), realBookEnergy c ∂μ := by
    rw [integral_realBookEnergy]
    exact mul_pos (Nat.cast_pos.mpr hn) (by exact_mod_cast hv)
  obtain ⟨c, hcf, hcg⟩ := exists_le_mul_integral_and_of_inv_sum_le μ hK hL hKL
    hfint hgint hf_nonneg realBookEnergy_nonneg hf_pos hg_pos
  have hemean := integral_averageThresholdError_le_inv
    (M := M) (inputLaw v n) κ hAC hr
  refine ⟨c, ?_, ?_⟩
  · calc
      e c ≤ f c := le_add_of_nonneg_right hδ.le
      _ ≤ K * ∫ x, f x ∂μ := hcf
      _ = K * ((∫ x, e x ∂μ) + δ) := by rw [← hfmean]
      _ ≤ K * ((trueThresholdMass (inputLaw v n) κ r).toReal +
          ((M - 1 : ℕ) : ℝ) * (r : ℝ)⁻¹ + δ) := by
        exact mul_le_mul_of_nonneg_left (add_le_add hemean le_rfl) hK.le
  · calc
      realBookEnergy c ≤ L * ∫ x : Fin M → (Fin n → ℝ), realBookEnergy x ∂μ := hcg
      _ = L * ((n : ℝ) * (v : ℝ)) := by rw [integral_realBookEnergy]

/-- Exact expected-power budget with generating variance strictly below the
budget. The reciprocal selection budgets sum exactly to one, so no remaining
power backoff factor is hidden in the conclusion. -/
lemma exists_codebook_thresholdError_and_realBookEnergy_exactPower
    {n : ℕ} (v : ℝ≥0) (κ : Kernel (Fin n → ℝ) (Fin n → ℝ))
    [IsMarkovKernel κ] {P δ : ℝ}
    (hv : 0 < v) (hvP : (v : ℝ) < P) (hδ : 0 < δ) (hn : 0 < n)
    {r : ℝ≥0} (hr : 0 < r)
    (hAC : ((inputLaw v n) ⊗ₘ κ) ≪
      reference (inputLaw v n) κ) :
    ∃ c : Fin M → (Fin n → ℝ),
      averageThresholdError (inputLaw v n) κ r c ≤
        (P / (P - (v : ℝ))) *
          ((trueThresholdMass (inputLaw v n) κ r).toReal +
            ((M - 1 : ℕ) : ℝ) * (r : ℝ)⁻¹ + δ) ∧
      realBookEnergy c ≤ (n : ℝ) * P := by
  have hvR : (0 : ℝ) < v := by exact_mod_cast hv
  have hd : 0 < P - (v : ℝ) := sub_pos.mpr hvP
  have hP : 0 < P := hvR.trans hvP
  have hK : 0 < P / (P - (v : ℝ)) := div_pos hP hd
  have hL : 0 < P / (v : ℝ) := div_pos hP hvR
  have hKL : (P / (P - (v : ℝ)))⁻¹ + (P / (v : ℝ))⁻¹ ≤ 1 := by
    rw [inv_div, inv_div, ← add_div, sub_add_cancel, div_self hP.ne']
  obtain ⟨c, hc, hpow⟩ := exists_codebook_thresholdError_and_realBookEnergy
    (M := M) v κ hK hL hKL hδ hn hv hr hAC
  refine ⟨c, hc, hpow.trans_eq ?_⟩
  field_simp

end
end GaussianZ.DirectGaussianBlock.PowerSelection


namespace GaussianZ.DirectGaussianBlock.PowerSelection

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal NNReal InnerProductSpace
open GaussianZ GaussianZ.ProductGaussian GaussianZ.RealMeasureCoding
open GaussianZ.DirectGaussianBlock
open GaussianZ.GaussianEnsemble.PowerSelection
open GaussianZ.PositiveRateBase

/-- Positive ancillary selection slack; unlike a constant error backoff, this
vanishes with blocklength. -/
noncomputable def selectionDelta (n : ℕ) : ℝ := (Real.exp (-1)) ^ n

lemma selectionDelta_pos (n : ℕ) : 0 < selectionDelta n := by
  unfold selectionDelta
  positivity

lemma tendsto_selectionDelta : Tendsto selectionDelta atTop (nhds 0) := by
  unfold selectionDelta
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (by norm_num))

lemma exists_poweredBelow_exactPower (v : ℝ≥0) (R T : ℝ) {P : ℝ}
    (hv : 0 < v) (hvP : (v : ℝ) < P) (n : ℕ) (hn : 0 < n) :
    ∃ c : Fin (floorPowTwoCard (R / Real.log 2) n) → (Fin n → ℝ),
      averageThresholdError (inputLaw v n) piAWGNKernel (gaussianThreshold T n) c ≤
        (P / (P - (v : ℝ))) *
          ((trueThresholdMass (inputLaw v n) piAWGNKernel
            (gaussianThreshold T n)).toReal +
          ((floorPowTwoCard (R / Real.log 2) n - 1 : ℕ) : ℝ) *
            (gaussianThreshold T n : ℝ)⁻¹ + selectionDelta n) ∧
      realBookEnergy c ≤ (n : ℝ) * P := by
  exact exists_codebook_thresholdError_and_realBookEnergy_exactPower
    v piAWGNKernel hv hvP (selectionDelta_pos n) hn (gaussianThreshold_pos T n)
    (blockJoint_absolutelyContinuous_blockReference v n)

/-- The chosen finite real books. At blocklength zero the previous selection
is used; every operational specification below is stated for positive `n`. -/
noncomputable def poweredBelow (v : ℝ≥0) (R T : ℝ) {P : ℝ}
    (hv : 0 < v) (hvP : (v : ℝ) < P) (n : ℕ) :
    Fin (floorPowTwoCard (R / Real.log 2) n) → (Fin n → ℝ) :=
  if hn : 0 < n then
    Classical.choose (exists_poweredBelow_exactPower v R T hv hvP n hn)
  else selectedBelow v R T n

lemma poweredBelow_error_spec (v : ℝ≥0) (R T : ℝ) {P : ℝ}
    (hv : 0 < v) (hvP : (v : ℝ) < P) {n : ℕ} (hn : 0 < n) :
    averageThresholdError (inputLaw v n) piAWGNKernel (gaussianThreshold T n)
        (poweredBelow v R T hv hvP n) ≤
      (P / (P - (v : ℝ))) *
        ((trueThresholdMass (inputLaw v n) piAWGNKernel
          (gaussianThreshold T n)).toReal +
        ((floorPowTwoCard (R / Real.log 2) n - 1 : ℕ) : ℝ) *
          (gaussianThreshold T n : ℝ)⁻¹ + selectionDelta n) := by
  rw [poweredBelow, dif_pos hn]
  exact (Classical.choose_spec (exists_poweredBelow_exactPower v R T hv hvP n hn)).1

lemma poweredBelow_power_spec (v : ℝ≥0) (R T : ℝ) {P : ℝ}
    (hv : 0 < v) (hvP : (v : ℝ) < P) {n : ℕ} (hn : 0 < n) :
    realBookEnergy (poweredBelow v R T hv hvP n) ≤ (n : ℝ) * P := by
  rw [poweredBelow, dif_pos hn]
  exact (Classical.choose_spec (exists_poweredBelow_exactPower v R T hv hvP n hn)).2

lemma tendsto_poweredBelow_error_zero (v : ℝ≥0) {R T P : ℝ}
    (hv : 0 < v) (hvP : (v : ℝ) < P)
    (hR : 0 ≤ R) (hRT : R < T)
    (hTC : T < (1 / 2 : ℝ) * Real.log (1 + (v : ℝ))) :
    Tendsto (fun n : ℕ ↦ averageThresholdError (inputLaw v n) piAWGNKernel
      (gaussianThreshold T n) (poweredBelow v R T hv hvP n)) atTop (nhds 0) := by
  have hTpos : 0 < T := lt_of_le_of_lt hR hRT
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hα : 0 ≤ R / Real.log 2 := div_nonneg hR hlog2.le
  have hdecay : R / Real.log 2 * Real.log 2 + Real.log (Real.exp (-T)) < 0 := by
    rw [Real.log_exp, div_mul_cancel₀ _ (ne_of_gt hlog2)]
    linarith
  have hwrong := tendsto_floorPowTwoCard_mul_pow_zero hα (Real.exp_pos (-T)) hdecay
  have hwrong' : Tendsto (fun n : ℕ ↦ (floorPowTwoCard (R / Real.log 2) n : ℝ) *
      (gaussianThreshold T n : ℝ)⁻¹) atTop (nhds 0) := by
    apply hwrong.congr'
    exact Eventually.of_forall fun n ↦ by
      dsimp only
      rw [gaussianThreshold_inv T n]
  have hwrong_sub : Tendsto (fun n : ℕ ↦
      ((floorPowTwoCard (R / Real.log 2) n - 1 : ℕ) : ℝ) *
        (gaussianThreshold T n : ℝ)⁻¹) atTop (nhds 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hwrong'
    · apply Eventually.of_forall
      intro n
      positivity
    · apply Eventually.of_forall
      intro n
      apply mul_le_mul_of_nonneg_right _ (inv_nonneg.2 (by positivity))
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr
        (NeZero.ne (floorPowTwoCard (R / Real.log 2) n)))]
      norm_num
  have htrue := tendsto_trueThresholdMass_below_capacity v hTpos hTC
  have hsum := (htrue.add hwrong_sub).add tendsto_selectionDelta
  have hscaled := hsum.const_mul (P / (P - (v : ℝ)))
  simp only [add_zero, mul_zero] at hscaled
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hscaled
  · exact Eventually.of_forall fun n ↦ averageThresholdError_nonneg _ _ _ _
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact poweredBelow_error_spec v R T hv hvP hn

lemma tendsto_poweredBelow_rate (v : ℝ≥0) {R : ℝ} (hR : 0 ≤ R) (T : ℝ) :
    Tendsto (fun n : ℕ ↦ Real.log (floorPowTwoCard (R / Real.log 2) n) / (n : ℝ))
      atTop (nhds R) :=
  tendsto_selectedBelow_rate v hR T

end
end GaussianZ.DirectGaussianBlock.PowerSelection


namespace GaussianZ.DirectGaussianBlock.PowerSelection

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal NNReal InnerProductSpace
open GaussianZ GaussianZ.ProductGaussian GaussianZ.RealMeasureCoding
open GaussianZ DirectPhysicalTransport
open GaussianZ.DirectGaussianBlock
open GaussianZ.GaussianEnsemble.PowerSelection
open GaussianZ.PositiveRateBase
open GaussianZ.LayeredAchievability GaussianZ.LayeredAchievability.ReceiverTwoResidual
open GaussianZ.LayeredAchievability.ExpectedResidualAssembly
open GaussianZ.SemanticInterfaceAudit

/-- The public-block representation of the same deterministically selected
finite real book. -/
noncomputable def poweredBlockBelow (v : ℝ≥0) (R T : ℝ) {P : ℝ}
    (hv : 0 < v) (hvP : (v : ℝ) < P) (n : ℕ) :
    Fin (floorPowTwoCard (R / Real.log 2) n) → FiniteCode.Block n :=
  liftBook (poweredBelow v R T hv hvP n)

/-- Its actual finite likelihood-threshold decoder, represented on blocks. -/
noncomputable def poweredBlockDecoderBelow (v : ℝ≥0) (R T : ℝ) {P : ℝ}
    (hv : 0 < v) (hvP : (v : ℝ) < P) (n : ℕ) :
    FiniteCode.Block n → Fin (floorPowTwoCard (R / Real.log 2) n) :=
  liftDecoder (thresholdDecoder (likelihood (inputLaw v n) piAWGNKernel)
    (gaussianThreshold T n) (poweredBelow v R T hv hvP n))

lemma measurable_poweredBlockDecoderBelow (v : ℝ≥0) (R T : ℝ) {P : ℝ}
    (hv : 0 < v) (hvP : (v : ℝ) < P) (n : ℕ) :
    Measurable (poweredBlockDecoderBelow v R T hv hvP n) := by
  apply measurable_liftDecoder
  exact measurable_thresholdDecoder (Measure.measurable_rnDeriv _ _) _ _

/-- `bookEnergy` is exactly the coordinate second moment used in joint
selection; the `WithLp` representation introduces no norm conversion error. -/
lemma bookEnergy_liftBook_eq_realBookEnergy {M n : ℕ} [NeZero M]
    (c : Fin M → (Fin n → ℝ)) : bookEnergy (liftBook c) = realBookEnergy c := by
  unfold bookEnergy realBookEnergy liftBook
  congr 1
  apply Finset.sum_congr rfl
  intro w hw
  simpa only [WithLp.ofLp_toLp] using
    (EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 (c w) : FiniteCode.Block n))

lemma poweredBlockBelow_noisyAverageError (v : ℝ≥0) (R T : ℝ) {P : ℝ}
    (hv : 0 < v) (hvP : (v : ℝ) < P) (n : ℕ) :
    noisyAverageError (stdGaussian (FiniteCode.Block n))
      (poweredBlockBelow v R T hv hvP n) (poweredBlockDecoderBelow v R T hv hvP n) =
    averageThresholdError (inputLaw v n) piAWGNKernel (gaussianThreshold T n)
      (poweredBelow v R T hv hvP n) := by
  apply (noisyAverageError_liftBook (poweredBelow v R T hv hvP n) _
    (measurable_thresholdDecoder (Measure.measurable_rnDeriv _ _) _ _)).trans
  exact (averageThresholdError_eq_noisyAverageError v n _ _).symm

/-- Empirical centering of the selected physical finite book. -/
noncomputable def centeredPoweredBlockBelow (v : ℝ≥0) (R T : ℝ) {P : ℝ}
    (hv : 0 < v) (hvP : (v : ℝ) < P) (n : ℕ) :
    Fin (floorPowTwoCard (R / Real.log 2) n) → FiniteCode.Block n :=
  centeredBook (poweredBlockBelow v R T hv hvP n)

/-- The decoder is translated by the empirical mean exactly as required by
`SemanticInterfaceAudit`; it is not left unchanged after centering. -/
noncomputable def centeredPoweredBlockDecoderBelow (v : ℝ≥0) (R T : ℝ) {P : ℝ}
    (hv : 0 < v) (hvP : (v : ℝ) < P) (n : ℕ) :
    FiniteCode.Block n → Fin (floorPowTwoCard (R / Real.log 2) n) :=
  translateDecoder (bookMean (poweredBlockBelow v R T hv hvP n))
    (poweredBlockDecoderBelow v R T hv hvP n)

lemma measurable_centeredPoweredBlockDecoderBelow (v : ℝ≥0) (R T : ℝ) {P : ℝ}
    (hv : 0 < v) (hvP : (v : ℝ) < P) (n : ℕ) :
    Measurable (centeredPoweredBlockDecoderBelow v R T hv hvP n) := by
  exact measurable_translateDecoder _ (measurable_poweredBlockDecoderBelow v R T hv hvP n)

lemma centeredPoweredBlockBelow_noisyAverageError (v : ℝ≥0) (R T : ℝ) {P : ℝ}
    (hv : 0 < v) (hvP : (v : ℝ) < P) (n : ℕ) :
    noisyAverageError (stdGaussian (FiniteCode.Block n))
      (centeredPoweredBlockBelow v R T hv hvP n)
      (centeredPoweredBlockDecoderBelow v R T hv hvP n) =
    averageThresholdError (inputLaw v n) piAWGNKernel (gaussianThreshold T n)
      (poweredBelow v R T hv hvP n) := by
  rw [centeredPoweredBlockBelow, centeredPoweredBlockDecoderBelow,
    noisyAverageError_centeredBook_translateDecoder]
  exact poweredBlockBelow_noisyAverageError v R T hv hvP n

lemma bookMean_centeredPoweredBlockBelow (v : ℝ≥0) (R T : ℝ) {P : ℝ}
    (hv : 0 < v) (hvP : (v : ℝ) < P) (n : ℕ) :
    bookMean (centeredPoweredBlockBelow v R T hv hvP n) = 0 := by
  exact bookMean_centeredBook _

lemma centeredPoweredBlockBelow_power (v : ℝ≥0) (R T : ℝ) {P : ℝ}
    (hv : 0 < v) (hvP : (v : ℝ) < P) {n : ℕ} (hn : 0 < n) :
    bookEnergy (centeredPoweredBlockBelow v R T hv hvP n) ≤ (n : ℝ) * P := by
  calc
    bookEnergy (centeredPoweredBlockBelow v R T hv hvP n) ≤
        bookEnergy (poweredBlockBelow v R T hv hvP n) :=
      bookEnergy_centeredBook_le _
    _ = realBookEnergy (poweredBelow v R T hv hvP n) :=
      bookEnergy_liftBook_eq_realBookEnergy _
    _ ≤ (n : ℝ) * P := poweredBelow_power_spec v R T hv hvP hn

/-- The centered public finite physical book has zero empirical mean, obeys
its exact total-energy budget at every positive blocklength, and retains the
vanishing threshold error with the translated decoder. -/
lemma centeredPoweredBlockBelow_strict_rate_error_power
    (v : ℝ≥0) {R T P : ℝ} (hv : 0 < v) (hvP : (v : ℝ) < P)
    (hR : 0 ≤ R) (hRT : R < T)
    (hTC : T < (1 / 2 : ℝ) * Real.log (1 + (v : ℝ))) :
    Tendsto (fun n : ℕ ↦ Real.log (floorPowTwoCard (R / Real.log 2) n) / (n : ℝ))
        atTop (nhds R) ∧
    Tendsto (fun n : ℕ ↦ noisyAverageError (stdGaussian (FiniteCode.Block n))
        (centeredPoweredBlockBelow v R T hv hvP n)
        (centeredPoweredBlockDecoderBelow v R T hv hvP n)) atTop (nhds 0) ∧
    (∀ n : ℕ, bookMean (centeredPoweredBlockBelow v R T hv hvP n) = 0) ∧
    (∀ n : ℕ, 0 < n → bookEnergy (centeredPoweredBlockBelow v R T hv hvP n) ≤
      (n : ℝ) * P) := by
  refine ⟨tendsto_poweredBelow_rate v hR T, ?_,
    fun n ↦ bookMean_centeredPoweredBlockBelow v R T hv hvP n,
    fun n hn ↦ centeredPoweredBlockBelow_power v R T hv hvP hn⟩
  have h := tendsto_poweredBelow_error_zero v hv hvP hR hRT hTC
  apply h.congr'
  exact Eventually.of_forall fun n ↦
    (centeredPoweredBlockBelow_noisyAverageError v R T hv hvP n).symm

/-- Install the centered power-controlled threshold decoder in the private
field of a supplied layered decoder tuple. This lemma concerns only the
receiver-one ordinary-AWGN private residual, not the other three residuals. -/
noncomputable def centeredPoweredPrivateDecoders {Mc M₂ n : ℕ}
    (v : ℝ≥0) (R T : ℝ) {P : ℝ} (hv : 0 < v) (hvP : (v : ℝ) < P)
    (D : LayeredDecoders Mc (floorPowTwoCard (R / Real.log 2) n) M₂ n) :
    LayeredDecoders Mc (floorPowTwoCard (R / Real.log 2) n) M₂ n :=
  { D with
    private₁ := centeredPoweredBlockDecoderBelow v R T hv hvP n
    private₁_measurable := measurable_centeredPoweredBlockDecoderBelow v R T hv hvP n }

lemma receiverOnePrivateResidualError_centeredPowered
    {Mc M₂ n : ℕ} [NeZero Mc] [NeZero M₂]
    (v : ℝ≥0) (R T : ℝ) {P : ℝ} (hv : 0 < v) (hvP : (v : ℝ) < P)
    (D : LayeredDecoders Mc (floorPowTwoCard (R / Real.log 2) n) M₂ n) :
    (codingLaw (Mc * floorPowTwoCard (R / Real.log 2) n) M₂ n).real
        (receiverOnePrivateResidualError
          (centeredPoweredPrivateDecoders v R T hv hvP D)
          (centeredPoweredBlockBelow v R T hv hvP n)) =
      averageThresholdError (inputLaw v n) piAWGNKernel (gaussianThreshold T n)
        (poweredBelow v R T hv hvP n) := by
  rw [receiverOnePrivateResidualError_eq_noisyAverageError]
  exact centeredPoweredBlockBelow_noisyAverageError v R T hv hvP n

lemma tendsto_receiverOnePrivateResidualError_centeredPowered
    (v : ℝ≥0) {R T P : ℝ} (hv : 0 < v) (hvP : (v : ℝ) < P)
    (hR : 0 ≤ R) (hRT : R < T)
    (hTC : T < (1 / 2 : ℝ) * Real.log (1 + (v : ℝ)))
    {Mc M₂ : ℕ → ℕ} [∀ n, NeZero (Mc n)] [∀ n, NeZero (M₂ n)]
    (D : ∀ n, LayeredDecoders (Mc n) (floorPowTwoCard (R / Real.log 2) n) (M₂ n) n) :
    Tendsto (fun n : ℕ ↦
      (codingLaw (Mc n * floorPowTwoCard (R / Real.log 2) n) (M₂ n) n).real
        (receiverOnePrivateResidualError
          (centeredPoweredPrivateDecoders v R T hv hvP (D n))
          (centeredPoweredBlockBelow v R T hv hvP n))) atTop (nhds 0) := by
  have h := tendsto_poweredBelow_error_zero v hv hvP hR hRT hTC
  apply h.congr'
  exact Eventually.of_forall fun n ↦
    (receiverOnePrivateResidualError_centeredPowered v R T hv hvP (D n)).symm

end
end GaussianZ.DirectGaussianBlock.PowerSelection


namespace GaussianZ.DirectGaussianBlock.PowerSelection

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal NNReal InnerProductSpace
open GaussianZ GaussianZ.ProductGaussian GaussianZ.RealMeasureCoding
open GaussianZ DirectPhysicalTransport
open GaussianZ.DirectGaussianBlock
open GaussianZ.GaussianEnsemble.PowerSelection
open GaussianZ.PositiveRateBase
open GaussianZ.LayeredAchievability GaussianZ.LayeredAchievability.ReceiverTwoResidual
open GaussianZ.LayeredAchievability.ExpectedResidualAssembly
open GaussianZ.SemanticInterfaceAudit

/-- Before centering, put the new likelihood decoder only in the private
field; the other three decoders remain those explicitly supplied by `D`. -/
noncomputable def poweredBaseLayeredDecoders {Mc M₂ n : ℕ}
    (v : ℝ≥0) (R T : ℝ) {P : ℝ} (hv : 0 < v) (hvP : (v : ℝ) < P)
    (D : LayeredDecoders Mc (floorPowTwoCard (R / Real.log 2) n) M₂ n) :
    LayeredDecoders Mc (floorPowTwoCard (R / Real.log 2) n) M₂ n :=
  { D with
    private₁ := poweredBlockDecoderBelow v R T hv hvP n
    private₁_measurable := measurable_poweredBlockDecoderBelow v R T hv hvP n }

/-- Correct full-layer assembly: center an arbitrary supplied cloud book and
the new finite private book, while translating all four residual decoders by
their respective physical signal shifts. -/
noncomputable def centeredPoweredLayeredDecoders {Mc M₂ n : ℕ}
    (a : ℝ) (v : ℝ≥0) (R T : ℝ) {P : ℝ} (hv : 0 < v) (hvP : (v : ℝ) < P)
    (u : Fin Mc → FiniteCode.Block n)
    (D : LayeredDecoders Mc (floorPowTwoCard (R / Real.log 2) n) M₂ n) :
    LayeredDecoders Mc (floorPowTwoCard (R / Real.log 2) n) M₂ n :=
  centeredLayeredDecoders a u (poweredBlockBelow v R T hv hvP n)
    (poweredBaseLayeredDecoders v R T hv hvP D)

@[simp] lemma centeredPoweredLayeredDecoders_private₁ {Mc M₂ n : ℕ}
    (a : ℝ) (v : ℝ≥0) (R T : ℝ) {P : ℝ} (hv : 0 < v) (hvP : (v : ℝ) < P)
    (u : Fin Mc → FiniteCode.Block n)
    (D : LayeredDecoders Mc (floorPowTwoCard (R / Real.log 2) n) M₂ n) :
    (centeredPoweredLayeredDecoders a v R T hv hvP u D).private₁ =
      centeredPoweredBlockDecoderBelow v R T hv hvP n := rfl

/-- All four exact physical residual laws are retained by the full centered
assembly. No error is asserted to vanish here except where separately proved;
in particular the three supplied stages are not replaced by Gaussian-mixture
approximations. -/
lemma centeredPoweredLayered_residual_errors_eq {Mc M₂ n : ℕ}
    [NeZero Mc] [NeZero M₂]
    (a : ℝ) (v : ℝ≥0) (R T : ℝ) {P : ℝ} (hv : 0 < v) (hvP : (v : ℝ) < P)
    (u : Fin Mc → FiniteCode.Block n) (c₂ : Fin M₂ → FiniteCode.Block n)
    (D : LayeredDecoders Mc (floorPowTwoCard (R / Real.log 2) n) M₂ n) :
    (codingLaw (Mc * floorPowTwoCard (R / Real.log 2) n) M₂ n).real
        (receiverOneCloudError
          (centeredPoweredLayeredDecoders a v R T hv hvP u D)
          (centeredBook u) (centeredPoweredBlockBelow v R T hv hvP n)) =
      (codingLaw (Mc * floorPowTwoCard (R / Real.log 2) n) M₂ n).real
        (receiverOneCloudError D u (poweredBlockBelow v R T hv hvP n)) ∧
    (codingLaw (Mc * floorPowTwoCard (R / Real.log 2) n) M₂ n).real
        (receiverOnePrivateResidualError
          (centeredPoweredLayeredDecoders a v R T hv hvP u D)
          (centeredPoweredBlockBelow v R T hv hvP n)) =
      averageThresholdError (inputLaw v n) piAWGNKernel (gaussianThreshold T n)
        (poweredBelow v R T hv hvP n) ∧
    (codingLaw (Mc * floorPowTwoCard (R / Real.log 2) n) M₂ n).real
        (receiverTwoCloudError a
          (centeredPoweredLayeredDecoders a v R T hv hvP u D)
          (centeredBook u) (centeredPoweredBlockBelow v R T hv hvP n) c₂) =
      (codingLaw (Mc * floorPowTwoCard (R / Real.log 2) n) M₂ n).real
        (receiverTwoCloudError a D u (poweredBlockBelow v R T hv hvP n) c₂) ∧
    (codingLaw (Mc * floorPowTwoCard (R / Real.log 2) n) M₂ n).real
        (receiverTwoMessageResidualError a
          (centeredPoweredLayeredDecoders a v R T hv hvP u D)
          (centeredPoweredBlockBelow v R T hv hvP n) c₂) =
      (codingLaw (Mc * floorPowTwoCard (R / Real.log 2) n) M₂ n).real
        (receiverTwoMessageResidualError a D (poweredBlockBelow v R T hv hvP n) c₂) := by
  have h := centered_residual_errors_eq a
    (poweredBaseLayeredDecoders v R T hv hvP D)
    u (poweredBlockBelow v R T hv hvP n) c₂
  refine ⟨h.1, ?_, h.2.2.1, h.2.2.2⟩
  calc
    _ = (codingLaw (Mc * floorPowTwoCard (R / Real.log 2) n) M₂ n).real
        (receiverOnePrivateResidualError (poweredBaseLayeredDecoders v R T hv hvP D)
          (poweredBlockBelow v R T hv hvP n)) := h.2.1
    _ = noisyAverageError (stdGaussian (FiniteCode.Block n))
        (poweredBlockBelow v R T hv hvP n) (poweredBlockDecoderBelow v R T hv hvP n) := by
      rw [receiverOnePrivateResidualError_eq_noisyAverageError]
      rfl
    _ = _ := poweredBlockBelow_noisyAverageError v R T hv hvP n

lemma tendsto_receiverOnePrivateResidualError_centeredPoweredLayered
    (a : ℝ) (v : ℝ≥0) {R T P : ℝ} (hv : 0 < v) (hvP : (v : ℝ) < P)
    (hR : 0 ≤ R) (hRT : R < T)
    (hTC : T < (1 / 2 : ℝ) * Real.log (1 + (v : ℝ)))
    {Mc M₂ : ℕ → ℕ} [∀ n, NeZero (Mc n)] [∀ n, NeZero (M₂ n)]
    (u : ∀ n, Fin (Mc n) → FiniteCode.Block n)
    (D : ∀ n, LayeredDecoders (Mc n) (floorPowTwoCard (R / Real.log 2) n) (M₂ n) n) :
    Tendsto (fun n : ℕ ↦
      (codingLaw (Mc n * floorPowTwoCard (R / Real.log 2) n) (M₂ n) n).real
        (receiverOnePrivateResidualError
          (centeredPoweredLayeredDecoders a v R T hv hvP (u n) (D n))
          (centeredPoweredBlockBelow v R T hv hvP n))) atTop (nhds 0) := by
  have h := tendsto_poweredBelow_error_zero v hv hvP hR hRT hTC
  apply h.congr'
  filter_upwards with n
  exact (centeredPoweredLayered_residual_errors_eq a v R T hv hvP (u n)
    (fun w ↦ (0 : FiniteCode.Block n)) (D n)).2.1.symm

end
end GaussianZ.DirectGaussianBlock.PowerSelection

#print axioms GaussianZ.DirectGaussianBlock.PowerSelection.integral_realBookEnergy
#print axioms GaussianZ.DirectGaussianBlock.PowerSelection.integral_averageThresholdError_le_inv
#print axioms GaussianZ.DirectGaussianBlock.PowerSelection.exists_codebook_thresholdError_and_realBookEnergy_exactPower
#print axioms GaussianZ.DirectGaussianBlock.PowerSelection.tendsto_poweredBelow_error_zero
#print axioms GaussianZ.DirectGaussianBlock.PowerSelection.bookEnergy_liftBook_eq_realBookEnergy
#print axioms GaussianZ.DirectGaussianBlock.PowerSelection.centeredPoweredBlockBelow_noisyAverageError
#print axioms GaussianZ.DirectGaussianBlock.PowerSelection.centeredPoweredBlockBelow_power
#print axioms GaussianZ.DirectGaussianBlock.PowerSelection.centeredPoweredBlockBelow_strict_rate_error_power
#print axioms GaussianZ.DirectGaussianBlock.PowerSelection.receiverOnePrivateResidualError_centeredPowered
#print axioms GaussianZ.DirectGaussianBlock.PowerSelection.centeredPoweredLayered_residual_errors_eq
#print axioms GaussianZ.DirectGaussianBlock.PowerSelection.tendsto_receiverOnePrivateResidualError_centeredPoweredLayered


namespace GaussianZ.DirectGaussianBlock.PowerSelection

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal NNReal InnerProductSpace
open GaussianZ GaussianZ.ProductGaussian GaussianZ.RealMeasureCoding
open GaussianZ DirectPhysicalTransport
open GaussianZ.DirectGaussianBlock
open GaussianZ.GaussianEnsemble.PowerSelection
open GaussianZ.PositiveRateBase
open GaussianZ.LayeredAchievability GaussianZ.LayeredAchievability.ReceiverTwoResidual
open GaussianZ.LayeredAchievability.ExpectedResidualAssembly
open GaussianZ.SemanticInterfaceAudit

/-- Public operational power predicate for the full centered physical layered
code. The cloud book and sender-two expected power remain supplied premises;
only the new private-book energy bound is contributed here. -/
lemma centeredPoweredLayered_powerConstrained {Mc M₂ n : ℕ}
    [NeZero Mc] [NeZero M₂]
    (a : ℝ) (v : ℝ≥0) (R T : ℝ) {P Q P₂ : ℝ}
    (hv : 0 < v) (hvP : (v : ℝ) < P) (hn : 0 < n)
    (u : Fin Mc → FiniteCode.Block n) (c₂ : Fin M₂ → FiniteCode.Block n)
    (D : LayeredDecoders Mc (floorPowTwoCard (R / Real.log 2) n) M₂ n)
    (huenergy : bookEnergy (centeredBook u) ≤ (n : ℝ) * Q)
    (h₂ : (∫ ω : CodingExperiment (Mc * floorPowTwoCard (R / Real.log 2) n) M₂ n,
      ‖c₂ (message₂ ω)‖ ^ 2 ∂codingLaw (Mc * floorPowTwoCard (R / Real.log 2) n) M₂ n) ≤
        (n : ℝ) * P₂) :
    (layeredSuperpositionCode a (centeredBook u)
      (centeredPoweredBlockBelow v R T hv hvP n) c₂
      (centeredPoweredLayeredDecoders a v R T hv hvP u D)).PowerConstrained (Q + P) P₂ := by
  apply layeredSuperpositionCode_powerConstrained_of_bookMean_eq_zero
    a (centeredBook u) (centeredPoweredBlockBelow v R T hv hvP n) c₂
    (centeredPoweredLayeredDecoders a v R T hv hvP u D)
    (bookMean_centeredBook u) (bookMean_centeredPoweredBlockBelow v R T hv hvP n) _ h₂
  calc
    bookEnergy (centeredBook u) +
        bookEnergy (centeredPoweredBlockBelow v R T hv hvP n) ≤
      (n : ℝ) * Q + (n : ℝ) * P :=
        add_le_add huenergy (centeredPoweredBlockBelow_power v R T hv hvP hn)
    _ = (n : ℝ) * (Q + P) := by rw [mul_add]

end
end GaussianZ.DirectGaussianBlock.PowerSelection

#print axioms GaussianZ.DirectGaussianBlock.PowerSelection.exists_codebook_thresholdError_and_realBookEnergy
#print axioms GaussianZ.DirectGaussianBlock.PowerSelection.centeredPoweredLayered_powerConstrained
