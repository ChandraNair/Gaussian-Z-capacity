import GaussianZ.GaussianEnsemble
import GaussianZ.OperationalRatePowerAudit

/-!
# Error-preserving empirical centering and finite-book power selection

This file works only with genuine finite deterministic codebooks.  Centering
uses the empirical uniform-message mean of the selected book itself.  No
continuum codeword is substituted for a finite code, and independence is not
used to make a cross inner product vanish.
-/

namespace GaussianZ.GaussianEnsemble.PowerSelection

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal NNReal InnerProductSpace
open GaussianZ GaussianZ.FiniteCode GaussianZ.PositiveRateBase
open GaussianZ.LayeredAchievability GaussianZ.GaussianEnsemble
open GaussianZ.OperationalRatePowerAudit

variable {M n : ℕ} [NeZero M]

/-- Uniform empirical mean of a finite codebook. -/
noncomputable def bookMean (c : Fin M → Block n) : Block n :=
  (M : ℝ)⁻¹ • ∑ w, c w

/-- The same finite messages, with their empirical mean subtracted. -/
noncomputable def centeredBook (c : Fin M → Block n) : Fin M → Block n :=
  fun w ↦ c w - bookMean c

/-- Uniform empirical mean squared norm of a finite codebook. -/
noncomputable def bookEnergy (c : Fin M → Block n) : ℝ :=
  (M : ℝ)⁻¹ * ∑ w, ‖c w‖ ^ 2

lemma bookMean_zero : bookMean (fun _ : Fin M ↦ (0 : Block n)) = 0 := by
  simp [bookMean]

@[simp] lemma centeredBook_apply (c : Fin M → Block n) (w : Fin M) :
    centeredBook c w = c w - bookMean c := rfl

@[simp] lemma centeredBook_sub (c : Fin M → Block n) (j w : Fin M) :
    centeredBook c j - centeredBook c w = c j - c w := by
  simp only [centeredBook_apply]
  abel

@[simp] lemma firstPairwiseBound_centeredBook (c : Fin M → Block n) :
    firstPairwiseBound (centeredBook c) = firstPairwiseBound c := by
  simp [firstPairwiseBound]

@[simp] lemma bookMean_centeredBook (c : Fin M → Block n) :
    bookMean (centeredBook c) = 0 := by
  have hM : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  simp only [bookMean, centeredBook_apply, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_smul,
    smul_sub]
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  simp [smul_smul, hM]

lemma bookEnergy_nonneg (c : Fin M → Block n) : 0 ≤ bookEnergy c := by
  unfold bookEnergy
  positivity

/-- Centering has the exact finite-population variance identity. -/
lemma bookEnergy_centeredBook (c : Fin M → Block n) :
    bookEnergy (centeredBook c) = bookEnergy c - ‖bookMean c‖ ^ 2 := by
  have hM : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have hsum : ∑ w : Fin M, ⟪c w, bookMean c⟫_ℝ =
      (M : ℝ) * ‖bookMean c‖ ^ 2 := by
    rw [← sum_inner]
    unfold bookMean
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    simp only [norm_smul, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (M : ℝ)⁻¹)]
    field_simp
  simp only [bookEnergy, centeredBook_apply, norm_sub_sq_real]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum, hsum]
  field_simp
  ring

lemma bookEnergy_centeredBook_le (c : Fin M → Block n) :
    bookEnergy (centeredBook c) ≤ bookEnergy c := by
  rw [bookEnergy_centeredBook]
  nlinarith [sq_nonneg ‖bookMean c‖]


/-- Second moments of the centered scalar Gaussian, including zero variance. -/
lemma integrable_sq_gaussianReal_zero (v : ℝ≥0) :
    Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 v) := by
  simpa only [id_eq] using
    (IsGaussian.memLp_two_id (μ := gaussianReal 0 v)).integrable_sq

lemma integral_sq_gaussianReal_zero (v : ℝ≥0) :
    (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 v) = (v : ℝ) := by
  have hvar := variance_eq_integral
    (μ := gaussianReal 0 v) (X := fun x : ℝ ↦ x) (by fun_prop)
  rw [integral_id_gaussianReal, variance_fun_id_gaussianReal] at hvar
  simpa using hvar.symm

/-- Integrable total energy of one operational-block Gaussian codeword. -/
lemma integrable_codeword_energy (n : ℕ) (v : ℝ≥0) :
    Integrable (fun x : Block n ↦ ‖x‖ ^ 2) (gaussianCodewordLaw n v) := by
  rw [gaussianCodewordLaw]
  apply (integrable_map_measure (by fun_prop) (by fun_prop)).2
  let ν := Measure.pi (fun _ : Fin n ↦ gaussianReal 0 v)
  have hi (i : Fin n) : Integrable (fun x : Fin n → ℝ ↦ (x i) ^ 2) ν := by
    dsimp [ν]
    exact integrable_comp_eval (μ := fun _ : Fin n ↦ gaussianReal 0 v)
      (i := i) (f := fun x : ℝ ↦ x ^ 2) (integrable_sq_gaussianReal_zero v)
  have hsum : Integrable (fun x : Fin n → ℝ ↦ ∑ i, (x i) ^ 2) ν :=
    integrable_finsetSum _ (fun i _ ↦ hi i)
  apply hsum.congr
  filter_upwards with x
  simpa only [Function.comp_apply] using
    (EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x : Block n)).symm

/-- Exact total second moment of one codeword: no factor-two power backoff. -/
lemma integral_codeword_energy (n : ℕ) (v : ℝ≥0) :
    (∫ x : Block n, ‖x‖ ^ 2 ∂gaussianCodewordLaw n v) = (n : ℝ) * (v : ℝ) := by
  rw [gaussianCodewordLaw, integral_map (by fun_prop) (by fun_prop)]
  let ν := Measure.pi (fun _ : Fin n ↦ gaussianReal 0 v)
  change (∫ x : Fin n → ℝ, ‖(WithLp.toLp 2 x : Block n)‖ ^ 2 ∂ν) = _
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  have hi (i : Fin n) : Integrable (fun x : Fin n → ℝ ↦ (x i) ^ 2) ν := by
    dsimp [ν]
    exact integrable_comp_eval (μ := fun _ : Fin n ↦ gaussianReal 0 v)
      (i := i) (f := fun x : ℝ ↦ x ^ 2) (integrable_sq_gaussianReal_zero v)
  have he (i : Fin n) : (∫ x : Fin n → ℝ, (x i) ^ 2 ∂ν) = (v : ℝ) := by
    dsimp [ν]
    rw [integral_comp_eval (μ := fun _ : Fin n ↦ gaussianReal 0 v)
      (i := i) (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)]
    exact integral_sq_gaussianReal_zero v
  rw [integral_finsetSum _ (fun i _ ↦ hi i)]
  simp_rw [he]
  simp

/-- Integrable empirical energy over the actual finite-codebook ensemble. -/
lemma integrable_bookEnergy_gaussianCodebookLaw (M n : ℕ) [NeZero M] (v : ℝ≥0) :
    Integrable (fun c : Fin M → Block n ↦ bookEnergy c)
      (gaussianCodebookLaw M n v) := by
  unfold bookEnergy gaussianCodebookLaw
  apply Integrable.const_mul
  apply integrable_finsetSum
  intro w hw
  exact integrable_comp_eval
    (μ := fun _ : Fin M ↦ gaussianCodewordLaw n v) (i := w)
    (f := fun x : Block n ↦ ‖x‖ ^ 2) (integrable_codeword_energy n v)

/-- The finite-book empirical energy has ensemble mean exactly `n * v`. -/
lemma integral_bookEnergy_gaussianCodebookLaw (M n : ℕ) [NeZero M] (v : ℝ≥0) :
    (∫ c : Fin M → Block n, bookEnergy c ∂gaussianCodebookLaw M n v) =
      (n : ℝ) * (v : ℝ) := by
  have hM : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  unfold bookEnergy gaussianCodebookLaw
  have hi (w : Fin M) : Integrable (fun c : Fin M → Block n ↦ ‖c w‖ ^ 2)
      (Measure.pi (fun _ : Fin M ↦ gaussianCodewordLaw n v)) :=
    integrable_comp_eval
      (μ := fun _ : Fin M ↦ gaussianCodewordLaw n v) (i := w)
      (f := fun x : Block n ↦ ‖x‖ ^ 2) (integrable_codeword_energy n v)
  have he (w : Fin M) : (∫ c : Fin M → Block n, ‖c w‖ ^ 2
      ∂Measure.pi (fun _ : Fin M ↦ gaussianCodewordLaw n v)) = (n : ℝ) * (v : ℝ) := by
    rw [integral_comp_eval (μ := fun _ : Fin M ↦ gaussianCodewordLaw n v)
      (i := w) (f := fun x : Block n ↦ ‖x‖ ^ 2) (by fun_prop)]
    exact integral_codeword_energy n v
  rw [integral_const_mul, integral_finsetSum _ (fun w _ ↦ hi w)]
  simp_rw [he]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- Bochner expectation under the public uniform finite-message law. -/
lemma integral_uniformMessageLaw {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (M : ℕ) [NeZero M] (f : Fin M → E) :
    (∫ w, f w ∂uniformMessageLaw M) = (M : ℝ)⁻¹ • ∑ w, f w := by
  rw [integral_fintype Integrable.of_finite]
  simp [GaussianZ.FiniteCode.uniformMessageLaw, Measure.real,
    Measure.uniformOfFinset_apply_singleton, ENNReal.toReal_inv, Finset.smul_sum]

lemma integral_privateMessage {Mc Mp M₂ n : ℕ}
    [NeZero Mc] [NeZero Mp] [NeZero M₂] (v : Fin Mp → Block n) :
    (∫ ω : CodingExperiment (Mc * Mp) M₂ n,
      v (privateMessage ω) ∂codingLaw (Mc * Mp) M₂ n) = bookMean v := by
  calc
    _ = ∫ w, v w ∂(codingLaw (Mc * Mp) M₂ n).map privateMessage := by
      rw [integral_map measurable_privateMessage.aemeasurable (by fun_prop)]
    _ = ∫ w, v w ∂uniformMessageLaw Mp := by rw [map_privateMessage]
    _ = bookMean v := integral_uniformMessageLaw Mp v

lemma integral_privateMessage_energy {Mc Mp M₂ n : ℕ}
    [NeZero Mc] [NeZero Mp] [NeZero M₂] (v : Fin Mp → Block n) :
    (∫ ω : CodingExperiment (Mc * Mp) M₂ n,
      ‖v (privateMessage ω)‖ ^ 2 ∂codingLaw (Mc * Mp) M₂ n) = bookEnergy v := by
  calc
    _ = ∫ w, ‖v w‖ ^ 2 ∂(codingLaw (Mc * Mp) M₂ n).map privateMessage := by
      rw [integral_map measurable_privateMessage.aemeasurable (by fun_prop)]
    _ = ∫ w, ‖v w‖ ^ 2 ∂uniformMessageLaw Mp := by rw [map_privateMessage]
    _ = (Mp : ℝ)⁻¹ • ∑ w, ‖v w‖ ^ 2 := integral_uniformMessageLaw Mp _
    _ = bookEnergy v := by simp [bookEnergy, smul_eq_mul]

lemma integral_cloudMessage {Mc Mp M₂ n : ℕ}
    [NeZero Mc] [NeZero Mp] [NeZero M₂] (u : Fin Mc → Block n) :
    (∫ ω : CodingExperiment (Mc * Mp) M₂ n,
      u (cloudMessage ω) ∂codingLaw (Mc * Mp) M₂ n) = bookMean u := by
  calc
    _ = ∫ w, u w ∂(codingLaw (Mc * Mp) M₂ n).map cloudMessage := by
      rw [integral_map measurable_cloudMessage.aemeasurable (by fun_prop)]
    _ = ∫ w, u w ∂uniformMessageLaw Mc := by rw [map_cloudMessage]
    _ = bookMean u := integral_uniformMessageLaw Mc u

lemma integral_cloudMessage_energy {Mc Mp M₂ n : ℕ}
    [NeZero Mc] [NeZero Mp] [NeZero M₂] (u : Fin Mc → Block n) :
    (∫ ω : CodingExperiment (Mc * Mp) M₂ n,
      ‖u (cloudMessage ω)‖ ^ 2 ∂codingLaw (Mc * Mp) M₂ n) = bookEnergy u := by
  calc
    _ = ∫ w, ‖u w‖ ^ 2 ∂(codingLaw (Mc * Mp) M₂ n).map cloudMessage := by
      rw [integral_map measurable_cloudMessage.aemeasurable (by fun_prop)]
    _ = ∫ w, ‖u w‖ ^ 2 ∂uniformMessageLaw Mc := by rw [map_cloudMessage]
    _ = (Mc : ℝ)⁻¹ • ∑ w, ‖u w‖ ^ 2 := integral_uniformMessageLaw Mc _
    _ = bookEnergy u := by simp [bookEnergy, smul_eq_mul]


/-- Two nonnegative real-valued statistics can be controlled simultaneously on
one realization, with an explicit factor of two on each ensemble mean. -/
lemma exists_le_two_mul_integral_and {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f g : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hf_nonneg : ∀ ω, 0 ≤ f ω) (hg_nonneg : ∀ ω, 0 ≤ g ω)
    (hf_pos : 0 < ∫ ω, f ω ∂μ) (hg_pos : 0 < ∫ ω, g ω ∂μ) :
    ∃ ω, f ω ≤ 2 * ∫ x, f x ∂μ ∧ g ω ≤ 2 * ∫ x, g x ∂μ := by
  let F : ℝ := ∫ ω, f ω ∂μ
  let G : ℝ := ∫ ω, g ω ∂μ
  have hF : 0 < F := hf_pos
  have hG : 0 < G := hg_pos
  have hint : Integrable (fun ω ↦ f ω / (2 * F) + g ω / (2 * G)) μ :=
    (hf.div_const _).add (hg.div_const _)
  have hmean : (∫ ω, (f ω / (2 * F) + g ω / (2 * G)) ∂μ) = 1 := by
    rw [integral_add (hf.div_const _) (hg.div_const _), integral_div, integral_div]
    dsimp only [F, G]
    field_simp
    norm_num
  obtain ⟨ω, hω⟩ := exists_le_integral hint
  rw [hmean] at hω
  have hf1 : f ω / (2 * F) ≤ 1 :=
    (le_add_of_nonneg_right (div_nonneg (hg_nonneg ω) (by positivity))).trans hω
  have hg1 : g ω / (2 * G) ≤ 1 :=
    (le_add_of_nonneg_left (div_nonneg (hf_nonneg ω) (by positivity))).trans hω
  exact ⟨ω, (div_le_one (by positivity)).mp hf1,
    (div_le_one (by positivity)).mp hg1⟩

/-- One finite Gaussian-codebook realization controls both the established
nearest-neighbor majorant and empirical energy. -/
lemma exists_codebook_firstPairwiseBound_and_bookEnergy
    {M n : ℕ} [NeZero M] (v : ℝ≥0) (hM : 1 < M) (hn : 0 < n) (hv : 0 < v) :
    ∃ c : Fin M → Block n,
      firstPairwiseBound c ≤
        2 * (((M - 1 : ℕ) : ℝ) * gaussianPairwiseFactor v ^ n) ∧
      bookEnergy c ≤ 2 * ((n : ℝ) * (v : ℝ)) := by
  have hpair_nonneg (c : Fin M → Block n) : 0 ≤ firstPairwiseBound c :=
    firstPairwiseBound_nonneg c
  have hf_pos : 0 < ∫ c : Fin M → Block n,
      firstPairwiseBound c ∂gaussianCodebookLaw M n v := by
    rw [integral_firstPairwiseBound_gaussianCodebookLaw]
    have hcast : 0 < ((M - 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_pos_of_lt hM
    exact mul_pos hcast (pow_pos (gaussianPairwiseFactor_pos v) n)
  have hg_pos : 0 < ∫ c : Fin M → Block n,
      bookEnergy c ∂gaussianCodebookLaw M n v := by
    rw [integral_bookEnergy_gaussianCodebookLaw]
    have hv' : (0 : ℝ) < v := by exact_mod_cast hv
    positivity
  obtain ⟨c, hpair, henergy⟩ := exists_le_two_mul_integral_and
    (gaussianCodebookLaw M n v)
    (integrable_firstPairwiseBound_gaussianCodebookLaw v)
    (integrable_bookEnergy_gaussianCodebookLaw M n v)
    hpair_nonneg bookEnergy_nonneg hf_pos hg_pos
  rw [integral_firstPairwiseBound_gaussianCodebookLaw] at hpair
  rw [integral_bookEnergy_gaussianCodebookLaw] at henergy
  exact ⟨c, hpair, henergy⟩

/-- The selected book can be empirically centered without losing either
bound.  Its mean is exactly zero, not merely zero in ensemble expectation. -/
lemma exists_centeredCodebook_firstPairwiseBound_and_bookEnergy
    {M n : ℕ} [NeZero M] (v : ℝ≥0) (hM : 1 < M) (hn : 0 < n) (hv : 0 < v) :
    ∃ c : Fin M → Block n,
      firstPairwiseBound c ≤
        2 * (((M - 1 : ℕ) : ℝ) * gaussianPairwiseFactor v ^ n) ∧
      bookMean c = 0 ∧ bookEnergy c ≤ 2 * ((n : ℝ) * (v : ℝ)) := by
  obtain ⟨c, hpair, henergy⟩ :=
    exists_codebook_firstPairwiseBound_and_bookEnergy v hM hn hv
  exact ⟨centeredBook c, by simpa using hpair, bookMean_centeredBook c,
    (bookEnergy_centeredBook_le c).trans henergy⟩


/-- Weighted simultaneous realization with separate explicit loss factors.
The reciprocal-budget condition is exactly what makes a single expectation
argument suffice. -/
lemma exists_le_mul_integral_and_of_inv_sum_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f g : Ω → ℝ} {K L : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hKL : K⁻¹ + L⁻¹ ≤ 1)
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hf_nonneg : ∀ ω, 0 ≤ f ω) (hg_nonneg : ∀ ω, 0 ≤ g ω)
    (hf_pos : 0 < ∫ ω, f ω ∂μ) (hg_pos : 0 < ∫ ω, g ω ∂μ) :
    ∃ ω, f ω ≤ K * ∫ x, f x ∂μ ∧ g ω ≤ L * ∫ x, g x ∂μ := by
  let F : ℝ := ∫ ω, f ω ∂μ
  let G : ℝ := ∫ ω, g ω ∂μ
  have hF : 0 < F := hf_pos
  have hG : 0 < G := hg_pos
  have hint : Integrable (fun ω ↦ f ω / (K * F) + g ω / (L * G)) μ :=
    (hf.div_const _).add (hg.div_const _)
  have hmean : (∫ ω, (f ω / (K * F) + g ω / (L * G)) ∂μ) = K⁻¹ + L⁻¹ := by
    rw [integral_add (hf.div_const _) (hg.div_const _), integral_div, integral_div]
    dsimp only [F, G]
    field_simp
  obtain ⟨ω, hω⟩ := exists_le_integral hint
  rw [hmean] at hω
  have hω1 := hω.trans hKL
  have hf1 : f ω / (K * F) ≤ 1 :=
    (le_add_of_nonneg_right (div_nonneg (hg_nonneg ω) (by positivity))).trans hω1
  have hg1 : g ω / (L * G) ≤ 1 :=
    (le_add_of_nonneg_left (div_nonneg (hf_nonneg ω) (by positivity))).trans hω1
  exact ⟨ω, (div_le_one (by positivity)).mp hf1,
    (div_le_one (by positivity)).mp hg1⟩

/-- Arbitrarily small multiplicative power loss costs only a reciprocal
multiplicative factor in the exponentially small pairwise majorant. -/
lemma exists_centeredCodebook_firstPairwiseBound_and_bookEnergy_of_slack
    {M n : ℕ} [NeZero M] (v : ℝ≥0) {ε : ℝ} (hε : 0 < ε)
    (hM : 1 < M) (hn : 0 < n) (hv : 0 < v) :
    ∃ c : Fin M → Block n,
      firstPairwiseBound c ≤
        ((1 + ε) / ε) * (((M - 1 : ℕ) : ℝ) * gaussianPairwiseFactor v ^ n) ∧
      bookMean c = 0 ∧ bookEnergy c ≤ (1 + ε) * ((n : ℝ) * (v : ℝ)) := by
  have hε1 : 0 < 1 + ε := by linarith
  have hK : 0 < (1 + ε) / ε := div_pos hε1 hε
  have hKL : ((1 + ε) / ε)⁻¹ + (1 + ε)⁻¹ ≤ 1 := by
    have hε0 := ne_of_gt hε
    have hε10 := ne_of_gt hε1
    field_simp
    linarith
  have hpair_nonneg (c : Fin M → Block n) : 0 ≤ firstPairwiseBound c :=
    firstPairwiseBound_nonneg c
  have hf_pos : 0 < ∫ c : Fin M → Block n,
      firstPairwiseBound c ∂gaussianCodebookLaw M n v := by
    rw [integral_firstPairwiseBound_gaussianCodebookLaw]
    have hcast : 0 < ((M - 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_pos_of_lt hM
    exact mul_pos hcast (pow_pos (gaussianPairwiseFactor_pos v) n)
  have hg_pos : 0 < ∫ c : Fin M → Block n,
      bookEnergy c ∂gaussianCodebookLaw M n v := by
    rw [integral_bookEnergy_gaussianCodebookLaw]
    have hv' : (0 : ℝ) < v := by exact_mod_cast hv
    positivity
  obtain ⟨c', hpair', henergy'⟩ := exists_le_mul_integral_and_of_inv_sum_le
    (gaussianCodebookLaw M n v) hK hε1 hKL
    (integrable_firstPairwiseBound_gaussianCodebookLaw v)
    (integrable_bookEnergy_gaussianCodebookLaw M n v)
    hpair_nonneg bookEnergy_nonneg hf_pos hg_pos
  rw [integral_firstPairwiseBound_gaussianCodebookLaw] at hpair'
  rw [integral_bookEnergy_gaussianCodebookLaw] at henergy'
  exact ⟨centeredBook c', by
      simpa only [firstPairwiseBound_centeredBook, gaussianPairwiseFactor, inv_pow] using hpair',
    bookMean_centeredBook c', (bookEnergy_centeredBook_le c').trans henergy'⟩

/-- On the actual operational message/noise law, two empirically centered
layers have exactly additive expected power. -/
lemma integral_layered_power_of_bookMean_eq_zero {Mc Mp M₂ n : ℕ}
    [NeZero Mc] [NeZero Mp] [NeZero M₂]
    (u : Fin Mc → Block n) (v : Fin Mp → Block n)
    (hu : bookMean u = 0) (hv : bookMean v = 0) :
    (∫ ω : CodingExperiment (Mc * Mp) M₂ n,
      ‖layeredCodeword u v (message₁ ω)‖ ^ 2 ∂codingLaw (Mc * Mp) M₂ n) =
      bookEnergy u + bookEnergy v := by
  rw [integral_layered_power, integral_cloudMessage_energy,
    integral_privateMessage_energy, integral_cloudMessage, integral_privateMessage,
    hu, hv]
  simp

/-- The public layered power constructor can consume the selected finite-book
centered means directly; no pathwise energy hypothesis is needed. -/
lemma layeredSuperpositionCode_powerConstrained_of_bookMean_eq_zero
    {Mc Mp M₂ n : ℕ} [NeZero Mc] [NeZero Mp] [NeZero M₂] {P₁ P₂ : ℝ}
    (a : ℝ) (u : Fin Mc → Block n) (v : Fin Mp → Block n)
    (c₂ : Fin M₂ → Block n) (D : LayeredDecoders Mc Mp M₂ n)
    (hu : bookMean u = 0) (hv : bookMean v = 0)
    (h₁ : bookEnergy u + bookEnergy v ≤ (n : ℝ) * P₁)
    (h₂ : (∫ ω : CodingExperiment (Mc * Mp) M₂ n,
      ‖c₂ (message₂ ω)‖ ^ 2 ∂codingLaw (Mc * Mp) M₂ n) ≤ (n : ℝ) * P₂) :
    (layeredSuperpositionCode a u v c₂ D).PowerConstrained P₁ P₂ := by
  apply layeredSuperpositionCode_powerConstrained_of_expected_bounds a u v c₂ D _ h₂
  rw [integral_layered_power_of_bookMean_eq_zero u v hu hv]
  exact h₁


/-- Fixed-budget selected finite books with an actual nearest-decoder error
bound.  The ensemble is backed off by `1 + ε`; after selection its empirical
energy is at most the unbacked-off target `n * v`, exactly. -/
lemma exists_centeredCodebook_averageError_and_bookEnergy_le_budget
    {M n : ℕ} [NeZero M] (v ε : ℝ≥0) (hε : 0 < ε)
    (hM : 1 < M) (hn : 0 < n) (hv : 0 < v) :
    ∃ c : Fin M → Block n,
      averageError c (nearestDecoder c) ≤
        ((1 + (ε : ℝ)) / (ε : ℝ)) *
          (((M - 1 : ℕ) : ℝ) * gaussianPairwiseFactor (v / (1 + ε)) ^ n) ∧
      bookMean c = 0 ∧ bookEnergy c ≤ (n : ℝ) * (v : ℝ) := by
  have hεr : (0 : ℝ) < ε := by exact_mod_cast hε
  have hden : (0 : ℝ≥0) < 1 + ε := by positivity
  have hb : 0 < v / (1 + ε) := div_pos hv hden
  obtain ⟨c, hpair, hmean, henergy⟩ :=
    exists_centeredCodebook_firstPairwiseBound_and_bookEnergy_of_slack
      (v / (1 + ε)) hεr hM hn hb
  have herror := (averageError_nearestDecoder_le c).trans hpair
  have henergy_eq : (1 + (ε : ℝ)) *
      ((n : ℝ) * ((v / (1 + ε) : ℝ≥0) : ℝ)) = (n : ℝ) * (v : ℝ) := by
    have hdenr : ((1 : ℝ) + (ε : ℝ)) ≠ 0 := by positivity
    push_cast
    field_simp
  exact ⟨c, herror, hmean, henergy.trans_eq henergy_eq⟩

end
end GaussianZ.GaussianEnsemble.PowerSelection

#print axioms GaussianZ.GaussianEnsemble.PowerSelection.firstPairwiseBound_centeredBook
#print axioms GaussianZ.GaussianEnsemble.PowerSelection.bookMean_centeredBook
#print axioms GaussianZ.GaussianEnsemble.PowerSelection.bookEnergy_centeredBook

#print axioms GaussianZ.GaussianEnsemble.PowerSelection.integral_codeword_energy
#print axioms GaussianZ.GaussianEnsemble.PowerSelection.integral_bookEnergy_gaussianCodebookLaw
#print axioms GaussianZ.GaussianEnsemble.PowerSelection.integral_privateMessage
#print axioms GaussianZ.GaussianEnsemble.PowerSelection.integral_privateMessage_energy
#print axioms GaussianZ.GaussianEnsemble.PowerSelection.integral_cloudMessage
#print axioms GaussianZ.GaussianEnsemble.PowerSelection.integral_cloudMessage_energy

#print axioms GaussianZ.GaussianEnsemble.PowerSelection.exists_le_two_mul_integral_and
#print axioms GaussianZ.GaussianEnsemble.PowerSelection.exists_codebook_firstPairwiseBound_and_bookEnergy
#print axioms GaussianZ.GaussianEnsemble.PowerSelection.exists_centeredCodebook_firstPairwiseBound_and_bookEnergy

#print axioms GaussianZ.GaussianEnsemble.PowerSelection.exists_le_mul_integral_and_of_inv_sum_le
#print axioms GaussianZ.GaussianEnsemble.PowerSelection.exists_centeredCodebook_firstPairwiseBound_and_bookEnergy_of_slack
#print axioms GaussianZ.GaussianEnsemble.PowerSelection.integral_layered_power_of_bookMean_eq_zero
#print axioms GaussianZ.GaussianEnsemble.PowerSelection.layeredSuperpositionCode_powerConstrained_of_bookMean_eq_zero

#print axioms GaussianZ.GaussianEnsemble.PowerSelection.exists_centeredCodebook_averageError_and_bookEnergy_le_budget
