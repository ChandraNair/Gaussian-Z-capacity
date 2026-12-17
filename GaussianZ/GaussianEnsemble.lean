import GaussianZ.Coding.RademacherPositiveRate
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Quadratic moments for finite Gaussian random-coding ensembles

The nearest-codeword analysis in `Coding/GaussianPacking` leaves an
expectation over the random codebook.  This file evaluates the corresponding
quadratic Gaussian moments exactly, including degenerate Gaussian laws.
-/

namespace GaussianZ.GaussianEnsemble

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal NNReal InnerProductSpace

/-- The quadratic exponential moment of a centred real Gaussian, including
`v = 0`.  The right-hand side uses an ordinary real square root, not an
extended-real truncation. -/
lemma integral_exp_neg_mul_sq_gaussianReal_zero (v : ℝ≥0) {t : ℝ} (ht : 0 < t) :
    ∫ x, Real.exp (-t * x ^ 2) ∂gaussianReal 0 v =
      (√(1 + 2 * t * v))⁻¹ := by
  by_cases hv : v = 0
  · subst v
    simp [gaussianReal_zero_var]
  have hvpos : (0 : ℝ) < v := by
    exact_mod_cast (pos_iff_ne_zero.mpr hv)
  have hb : 0 < t + 1 / (2 * (v : ℝ)) := by positivity
  rw [integral_gaussianReal_eq_integral_smul hv]
  have hintegrand :
      (fun x : ℝ ↦ gaussianPDFReal 0 v x • Real.exp (-t * x ^ 2)) =
        (fun x : ℝ ↦ (√(2 * Real.pi * (v : ℝ)))⁻¹ *
          Real.exp (-(t + 1 / (2 * (v : ℝ))) * x ^ 2)) := by
    funext x
    simp only [gaussianPDFReal, sub_zero, smul_eq_mul]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [hintegrand, integral_const_mul]
  have hgauss :
      ∫ x : ℝ, Real.exp (-(t + 1 / (2 * (v : ℝ))) * x ^ 2) =
        (Real.pi / (t + 1 / (2 * (v : ℝ)))) ^ (1 / 2 : ℝ) := by
    simpa [Real.norm_eq_abs, sq_abs] using
      (GaussianFourier.integral_rexp_neg_mul_sq_norm (V := ℝ) hb)
  rw [hgauss, ← Real.sqrt_eq_rpow, ← Real.sqrt_inv (2 * Real.pi * (v : ℝ)),
    ← Real.sqrt_mul (by positivity : 0 ≤ (2 * Real.pi * (v : ℝ))⁻¹)]
  congr 1
  have hpos : 0 < 1 + 2 * t * (v : ℝ) := by positivity
  field_simp [Real.sqrt_ne_zero'.mpr hpos]
  ring
  rw [Real.sqrt_inv]
  apply inv_mul_cancel₀
  apply Real.sqrt_ne_zero'.mpr
  positivity

/-- The same moment for `n` independent coordinates. -/
lemma integral_exp_neg_mul_sum_sq_pi_gaussianReal_zero
    (n : ℕ) (v : ℝ≥0) {t : ℝ} (ht : 0 < t) :
    ∫ x : Fin n → ℝ, Real.exp (-t * ∑ i, x i ^ 2)
        ∂Measure.pi (fun _ : Fin n ↦ gaussianReal 0 v) =
      ((√(1 + 2 * t * v))⁻¹) ^ n := by
  simp_rw [Finset.mul_sum, Real.exp_sum]
  rw [integral_fintype_prod_eq_prod
    (fun (_ : Fin n) (x : ℝ) ↦ Real.exp (-t * x ^ 2))
    (μ := fun _ : Fin n ↦ gaussianReal 0 v)]
  simp_rw [integral_exp_neg_mul_sq_gaussianReal_zero v ht]
  simp

/-- Subtracting two independent centred real Gaussians of variance `v` has
law `gaussianReal 0 (v + v)` on the coordinate product experiment. -/
lemma map_sub_pi_gaussianReal_zero_prod (n : ℕ) (v : ℝ≥0) :
    (Measure.pi (fun _ : Fin n ↦
        (gaussianReal 0 v).prod (gaussianReal 0 v))).map
      (fun p i ↦ (p i).1 - (p i).2) =
    Measure.pi (fun _ : Fin n ↦ gaussianReal 0 (v + v)) := by
  have hcoord :
      ((gaussianReal 0 v).prod (gaussianReal 0 v)).map
        (fun p : ℝ × ℝ ↦ p.1 - p.2) = gaussianReal 0 (v + v) := by
    have hfst : HasLaw (fun p : ℝ × ℝ ↦ p.1) (gaussianReal 0 v)
        ((gaussianReal 0 v).prod (gaussianReal 0 v)) := by
      constructor
      · exact measurable_fst.aemeasurable
      · change Measure.map Prod.fst ((gaussianReal 0 v).prod (gaussianReal 0 v)) =
          gaussianReal 0 v
        simp
    have hsnd : HasLaw (fun p : ℝ × ℝ ↦ p.2) (gaussianReal 0 v)
        ((gaussianReal 0 v).prod (gaussianReal 0 v)) := by
      constructor
      · exact measurable_snd.aemeasurable
      · change Measure.map Prod.snd ((gaussianReal 0 v).prod (gaussianReal 0 v)) =
          gaussianReal 0 v
        simp
    have hneg : HasLaw (fun p : ℝ × ℝ ↦ -p.2) (gaussianReal 0 v) ((gaussianReal 0 v).prod (gaussianReal 0 v)) := by
      simpa using gaussianReal_mul_const hsnd (-1)
    have hind : IndepFun (fun p : ℝ × ℝ ↦ p.1) (fun p : ℝ × ℝ ↦ -p.2) ((gaussianReal 0 v).prod (gaussianReal 0 v)) := by
      simpa using (indepFun_prod
        (μ := gaussianReal 0 v) (ν := gaussianReal 0 v)
        measurable_id measurable_neg)
    have hfun : (fun p : ℝ × ℝ ↦ p.1 - p.2) =
        (fun p : ℝ × ℝ ↦ p.1) + (fun p : ℝ × ℝ ↦ -p.2) := by
      funext p
      simp [Pi.add_apply, sub_eq_add_neg]
    calc
      _ = Measure.map ((fun p : ℝ × ℝ ↦ p.1) + (fun p : ℝ × ℝ ↦ -p.2))
          ((gaussianReal 0 v).prod (gaussianReal 0 v)) :=
        congrArg (fun f : ℝ × ℝ → ℝ ↦ Measure.map f
          ((gaussianReal 0 v).prod (gaussianReal 0 v))) hfun
      _ = _ := by simpa using gaussianReal_add_gaussianReal_of_indepFun hind hfst hneg
  calc
    _ = Measure.pi (fun _ : Fin n ↦
        ((gaussianReal 0 v).prod (gaussianReal 0 v)).map
          (fun p : ℝ × ℝ ↦ p.1 - p.2)) :=
      Measure.pi_map_pi
        (f := fun _ : Fin n ↦ fun p : ℝ × ℝ ↦ p.1 - p.2)
        (fun _ : Fin n ↦ (measurable_fst.sub measurable_snd).aemeasurable)
    _ = _ := by simp only [hcoord]

/-- Exact expectation of the nearest-codeword pairwise exponential for two
independent codewords whose coordinates are centred Gaussians of variance
`v`.  There is no hypothesis `v ≠ 0`. -/
lemma integral_pairwise_exp_pi_gaussianReal_zero (n : ℕ) (v : ℝ≥0) :
    ∫ p : Fin n → ℝ × ℝ,
        Real.exp (-(1 / 8 : ℝ) * ∑ i, ((p i).1 - (p i).2) ^ 2)
        ∂Measure.pi (fun _ : Fin n ↦
          (gaussianReal 0 v).prod (gaussianReal 0 v)) =
      ((√(1 + (v : ℝ) / 2))⁻¹) ^ n := by
  let T := fun (p : Fin n → ℝ × ℝ) (i : Fin n) ↦ (p i).1 - (p i).2
  have hT : Measurable T := by fun_prop
  have hF : Measurable (fun d : Fin n → ℝ ↦
      Real.exp (-(1 / 8 : ℝ) * ∑ i, d i ^ 2)) := by fun_prop
  have hmap : (Measure.pi (fun _ : Fin n ↦
      (gaussianReal 0 v).prod (gaussianReal 0 v))).map T =
      Measure.pi (fun _ : Fin n ↦ gaussianReal 0 (v + v)) :=
    map_sub_pi_gaussianReal_zero_prod n v
  calc
    _ = ∫ d : Fin n → ℝ, Real.exp (-(1 / 8 : ℝ) * ∑ i, d i ^ 2)
          ∂(Measure.pi (fun _ : Fin n ↦
            (gaussianReal 0 v).prod (gaussianReal 0 v))).map T := by
      rw [integral_map hT.aemeasurable hF.aestronglyMeasurable]
    _ = ∫ d : Fin n → ℝ, Real.exp (-(1 / 8 : ℝ) * ∑ i, d i ^ 2)
          ∂Measure.pi (fun _ : Fin n ↦ gaussianReal 0 (v + v)) := by rw [hmap]
    _ = ((√(1 + 2 * (1 / 8 : ℝ) * (v + v : ℝ≥0)))⁻¹) ^ n :=
      integral_exp_neg_mul_sum_sq_pi_gaussianReal_zero n (v + v)
        (by norm_num : (0 : ℝ) < 1 / 8)
    _ = ((√(1 + (v : ℝ) / 2))⁻¹) ^ n := by
      congr 3
      push_cast
      ring


/-- Law of an i.i.d. centred Gaussian codeword on the actual operational
block type.  This is a pushforward of the independent-coordinate law. -/
noncomputable def gaussianCodewordLaw (n : ℕ) (v : ℝ≥0) :
    Measure (GaussianZ.FiniteCode.Block n) :=
  (Measure.pi (fun _ : Fin n ↦ gaussianReal 0 v)).map (WithLp.toLp 2)

private lemma norm_toLp_sub_sq {n : ℕ} (x y : Fin n → ℝ) :
    ‖(WithLp.toLp 2 x : GaussianZ.FiniteCode.Block n) - WithLp.toLp 2 y‖ ^ 2 =
      ∑ i, (x i - y i) ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq]

/-- Exact pairwise nearest-codeword exponential moment for the product of two
independent copies of `gaussianCodewordLaw`.  The independence is supplied by
the product measure, not by a separate code field. -/
lemma integral_pairwise_exp_gaussianCodewordLaw_prod (n : ℕ) (v : ℝ≥0) :
    ∫ q : GaussianZ.FiniteCode.Block n × GaussianZ.FiniteCode.Block n,
        Real.exp (-(1 / 8 : ℝ) * ‖q.1 - q.2‖ ^ 2)
        ∂(gaussianCodewordLaw n v).prod (gaussianCodewordLaw n v) =
      ((√(1 + (v : ℝ) / 2))⁻¹) ^ n := by
  let e := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  let ν := Measure.pi (fun _ : Fin n ↦ gaussianReal 0 v)
  let ρ := Measure.pi (fun _ : Fin n ↦ (gaussianReal 0 v).prod (gaussianReal 0 v))
  let S := Prod.map e e ∘ (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n))
  have he : MeasurePreserving e ν (gaussianCodewordLaw n v) := by
    constructor
    · exact e.measurable
    · rfl
  have harr : MeasurePreserving (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n))
      ρ (ν.prod ν) := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
        (fun _ ↦ gaussianReal 0 v) (fun _ ↦ gaussianReal 0 v)
  have hS : MeasurePreserving S ρ
      ((gaussianCodewordLaw n v).prod (gaussianCodewordLaw n v)) :=
    (he.prod he).comp harr
  have hF : Measurable (fun q : GaussianZ.FiniteCode.Block n ×
      GaussianZ.FiniteCode.Block n ↦ Real.exp (-(1 / 8 : ℝ) * ‖q.1 - q.2‖ ^ 2)) := by
    fun_prop
  calc
    _ = ∫ q : GaussianZ.FiniteCode.Block n × GaussianZ.FiniteCode.Block n,
          Real.exp (-(1 / 8 : ℝ) * ‖q.1 - q.2‖ ^ 2) ∂ρ.map S := by rw [hS.map_eq]
    _ = ∫ p : Fin n → ℝ × ℝ,
          Real.exp (-(1 / 8 : ℝ) * ‖(S p).1 - (S p).2‖ ^ 2) ∂ρ :=
      integral_map hS.measurable.aemeasurable hF.aestronglyMeasurable
    _ = ∫ p : Fin n → ℝ × ℝ,
          Real.exp (-(1 / 8 : ℝ) * ∑ i, ((p i).1 - (p i).2) ^ 2) ∂ρ := by
      apply integral_congr_ae
      filter_upwards with p
      congr 2
      change ‖(WithLp.toLp 2 (fun i ↦ (p i).1) : GaussianZ.FiniteCode.Block n) -
        WithLp.toLp 2 (fun i ↦ (p i).2)‖ ^ 2 = _
      exact norm_toLp_sub_sq _ _
    _ = ((√(1 + (v : ℝ) / 2))⁻¹) ^ n :=
      integral_pairwise_exp_pi_gaussianReal_zero n v


/-- Product law of a finite independent Gaussian codebook. -/
noncomputable def gaussianCodebookLaw (M n : ℕ) (v : ℝ≥0) :
    Measure ((Fin M) → GaussianZ.FiniteCode.Block n) :=
  Measure.pi (fun _ : Fin M ↦ gaussianCodewordLaw n v)

instance (n : ℕ) (v : ℝ≥0) : IsProbabilityMeasure (gaussianCodewordLaw n v) := by
  unfold gaussianCodewordLaw
  infer_instance

instance (M n : ℕ) (v : ℝ≥0) : IsProbabilityMeasure (gaussianCodebookLaw M n v) := by
  unfold gaussianCodebookLaw
  infer_instance

/-- A convenient form matching the exponential in `firstPairwiseBound`. -/
lemma integral_pairFailureFactor_gaussianCodewordLaw_prod (n : ℕ) (v : ℝ≥0) :
    ∫ q : GaussianZ.FiniteCode.Block n × GaussianZ.FiniteCode.Block n,
        Real.exp (-‖q.1 - q.2‖ ^ 2 / 8)
        ∂(gaussianCodewordLaw n v).prod (gaussianCodewordLaw n v) =
      ((√(1 + (v : ℝ) / 2))⁻¹) ^ n := by
  have heq : (fun q : GaussianZ.FiniteCode.Block n × GaussianZ.FiniteCode.Block n ↦
      Real.exp (-‖q.1 - q.2‖ ^ 2 / 8)) =
      (fun q ↦ Real.exp (-(1 / 8 : ℝ) * ‖q.1 - q.2‖ ^ 2)) := by
    funext q
    congr 1
    ring
  rw [heq]
  exact integral_pairwise_exp_gaussianCodewordLaw_prod n v

/-- Every distinct pair of messages has the same exact exponential moment
under the independent finite-codebook law. -/
lemma integral_pairFailureFactor_gaussianCodebookLaw
    {M n : ℕ} (v : ℝ≥0) {w j : Fin M} (hwj : w ≠ j) :
    ∫ c : (Fin M) → GaussianZ.FiniteCode.Block n,
        Real.exp (-‖c w - c j‖ ^ 2 / 8) ∂gaussianCodebookLaw M n v =
      ((√(1 + (v : ℝ) / 2))⁻¹) ^ n := by
  have hi : iIndepFun (fun w (c : (Fin M) → GaussianZ.FiniteCode.Block n) ↦ c w)
      (gaussianCodebookLaw M n v) := by
    unfold gaussianCodebookLaw
    exact iIndepFun_pi (fun _ : Fin M ↦ measurable_id.aemeasurable)
  have heval (k : Fin M) : (gaussianCodebookLaw M n v).map (fun c ↦ c k) =
      gaussianCodewordLaw n v := by
    simp [gaussianCodebookLaw, Measure.pi_map_eval]
  have hpair := (hi.indepFun hwj).map_prod_eq_prod_map_map
    (measurable_pi_apply w).aemeasurable (measurable_pi_apply j).aemeasurable
  rw [heval w, heval j] at hpair
  have hF : Measurable (fun q : GaussianZ.FiniteCode.Block n ×
      GaussianZ.FiniteCode.Block n ↦ Real.exp (-‖q.1 - q.2‖ ^ 2 / 8)) := by fun_prop
  calc
    _ = ∫ q : GaussianZ.FiniteCode.Block n × GaussianZ.FiniteCode.Block n,
          Real.exp (-‖q.1 - q.2‖ ^ 2 / 8)
          ∂(gaussianCodebookLaw M n v).map (fun c ↦ (c w, c j)) := by
      rw [integral_map ((measurable_pi_apply w).prodMk
        (measurable_pi_apply j)).aemeasurable hF.aestronglyMeasurable]
    _ = ∫ q : GaussianZ.FiniteCode.Block n × GaussianZ.FiniteCode.Block n,
          Real.exp (-‖q.1 - q.2‖ ^ 2 / 8)
          ∂(gaussianCodewordLaw n v).prod (gaussianCodewordLaw n v) := by rw [hpair]
    _ = _ := integral_pairFailureFactor_gaussianCodewordLaw_prod n v

/-- Each bounded pairwise exponential is genuinely integrable, including in
infinite block type before specializing to a finite message set. -/
lemma integrable_pairFailureFactor_gaussianCodebookLaw
    {M n : ℕ} (v : ℝ≥0) (w j : Fin M) :
    Integrable (fun c : (Fin M) → GaussianZ.FiniteCode.Block n ↦
      Real.exp (-‖c w - c j‖ ^ 2 / 8)) (gaussianCodebookLaw M n v) := by
  apply Integrable.of_bound (by fun_prop) 1
  filter_upwards with c
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
  apply Real.exp_le_one_iff.mpr
  have hsq : 0 ≤ ‖c w - c j‖ ^ 2 := sq_nonneg _
  linarith


/-- Exact expectation of the operational first-receiver pairwise majorant
under the finite i.i.d. Gaussian codebook law. -/
lemma integral_firstPairwiseBound_gaussianCodebookLaw
    {M n : ℕ} [NeZero M] (v : ℝ≥0) :
    ∫ c : (Fin M) → GaussianZ.FiniteCode.Block n,
      GaussianZ.PositiveRateBase.firstPairwiseBound c ∂gaussianCodebookLaw M n v =
      ((M - 1 : ℕ) : ℝ) * ((√(1 + (v : ℝ) / 2))⁻¹) ^ n := by
  let q : ℝ := ((√(1 + (v : ℝ) / 2))⁻¹) ^ n
  have hint (w : Fin M) : Integrable (fun c : (Fin M) → GaussianZ.FiniteCode.Block n ↦
      ∑ j ∈ Finset.univ.erase w, Real.exp (-‖c j - c w‖ ^ 2 / 8))
      (gaussianCodebookLaw M n v) := by
    apply integrable_finsetSum
    intro j hj
    exact integrable_pairFailureFactor_gaussianCodebookLaw v j w
  have heval (w : Fin M) :
      ∫ c : (Fin M) → GaussianZ.FiniteCode.Block n,
        ∑ j ∈ Finset.univ.erase w, Real.exp (-‖c j - c w‖ ^ 2 / 8)
        ∂gaussianCodebookLaw M n v = ∑ _j ∈ Finset.univ.erase w, q := by
    rw [integral_finsetSum _ (fun j hj ↦
      integrable_pairFailureFactor_gaussianCodebookLaw v j w)]
    apply Finset.sum_congr rfl
    intro j hj
    exact integral_pairFailureFactor_gaussianCodebookLaw v
      (Finset.mem_erase.mp hj).1
  unfold GaussianZ.PositiveRateBase.firstPairwiseBound
  rw [integral_const_mul, integral_finsetSum _ (fun w _ ↦ hint w)]
  simp_rw [heval]
  simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hM : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (NeZero.ne M))]
  dsimp only [q]
  field_simp

/-- The first pairwise majorant is integrable under the codebook ensemble. -/
lemma integrable_firstPairwiseBound_gaussianCodebookLaw
    {M n : ℕ} [NeZero M] (v : ℝ≥0) :
    Integrable (fun c : (Fin M) → GaussianZ.FiniteCode.Block n ↦
      GaussianZ.PositiveRateBase.firstPairwiseBound c) (gaussianCodebookLaw M n v) := by
  unfold GaussianZ.PositiveRateBase.firstPairwiseBound
  apply Integrable.const_mul
  apply integrable_finsetSum
  intro w hw
  apply integrable_finsetSum
  intro j hj
  exact integrable_pairFailureFactor_gaussianCodebookLaw v j w

/-- A genuine finite deterministic codebook realization attaining at most the
ensemble-average nearest-codeword estimate. -/
lemma exists_codebook_firstPairwiseBound_le
    {M n : ℕ} [NeZero M] (v : ℝ≥0) :
    ∃ c : (Fin M) → GaussianZ.FiniteCode.Block n,
      GaussianZ.PositiveRateBase.firstPairwiseBound c ≤
        ((M - 1 : ℕ) : ℝ) * ((√(1 + (v : ℝ) / 2))⁻¹) ^ n := by
  obtain ⟨c, hc⟩ := exists_le_integral (integrable_firstPairwiseBound_gaussianCodebookLaw
    (M := M) (n := n) v)
  rw [integral_firstPairwiseBound_gaussianCodebookLaw v] at hc
  exact ⟨c, hc⟩

/-- The selected finite codebook and the explicit measurable nearest decoder
have the corresponding average-error bound under the genuine uniform-message,
standard-Gaussian-noise product experiment. -/
lemma exists_codebook_averageError_nearestDecoder_le
    {M n : ℕ} [NeZero M] (v : ℝ≥0) :
    ∃ c : (Fin M) → GaussianZ.FiniteCode.Block n,
      GaussianZ.PositiveRateBase.averageError c
        (GaussianZ.PositiveRateBase.nearestDecoder c) ≤
        ((M - 1 : ℕ) : ℝ) * ((√(1 + (v : ℝ) / 2))⁻¹) ^ n := by
  obtain ⟨c, hc⟩ := exists_codebook_firstPairwiseBound_le (M := M) (n := n) v
  exact ⟨c, (GaussianZ.PositiveRateBase.averageError_nearestDecoder_le c).trans hc⟩


/-- The per-coordinate exponential decay factor of the Gaussian pairwise
analysis. -/
noncomputable def gaussianPairwiseFactor (v : ℝ≥0) : ℝ := (√(1 + (v : ℝ) / 2))⁻¹

lemma gaussianPairwiseFactor_pos (v : ℝ≥0) : 0 < gaussianPairwiseFactor v := by
  unfold gaussianPairwiseFactor
  positivity

/-- A selected Gaussian codebook at each blocklength and each base-two
message exponent.  Selection is from the actual ensemble, not a continuous
random variable substituted for a code. -/
noncomputable def selectedGaussianCodebook (v : ℝ≥0) (α : ℝ) (n : ℕ) :
    Fin (GaussianZ.PositiveRateBase.floorPowTwoCard α n) →
      GaussianZ.FiniteCode.Block n :=
  Classical.choose (exists_codebook_firstPairwiseBound_le
    (M := GaussianZ.PositiveRateBase.floorPowTwoCard α n) (n := n) v)

lemma selectedGaussianCodebook_spec (v : ℝ≥0) (α : ℝ) (n : ℕ) :
    GaussianZ.PositiveRateBase.firstPairwiseBound (selectedGaussianCodebook v α n) ≤
      ((GaussianZ.PositiveRateBase.floorPowTwoCard α n - 1 : ℕ) : ℝ) *
        gaussianPairwiseFactor v ^ n := by
  exact Classical.choose_spec (exists_codebook_firstPairwiseBound_le
    (M := GaussianZ.PositiveRateBase.floorPowTwoCard α n) (n := n) v)

lemma selectedGaussianCodebook_bound (v : ℝ≥0) (α : ℝ) (n : ℕ) :
    GaussianZ.PositiveRateBase.firstPairwiseBound (selectedGaussianCodebook v α n) ≤
      (GaussianZ.PositiveRateBase.floorPowTwoCard α n : ℝ) *
        gaussianPairwiseFactor v ^ n := by
  refine (selectedGaussianCodebook_spec v α n).trans ?_
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (gaussianPairwiseFactor_pos v).le n)
  rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr
    (NeZero.ne (GaussianZ.PositiveRateBase.floorPowTwoCard α n)))]
  norm_num

/-- The selected finite Gaussian codes have vanishing nearest-decoder error
whenever the base-two exponent leaves strict exponential slack.  Power control
is deliberately not asserted. -/
lemma tendsto_selectedGaussianCodebook_averageError_zero
    (v : ℝ≥0) {α : ℝ} (hα : 0 ≤ α)
    (hdecay : α * Real.log 2 + Real.log (gaussianPairwiseFactor v) < 0) :
    Filter.Tendsto (fun n ↦ GaussianZ.PositiveRateBase.averageError
      (selectedGaussianCodebook v α n)
      (GaussianZ.PositiveRateBase.nearestDecoder (selectedGaussianCodebook v α n)))
      Filter.atTop (nhds 0) := by
  have hdecay' := GaussianZ.PositiveRateBase.tendsto_floorPowTwoCard_mul_pow_zero
    hα (gaussianPairwiseFactor_pos v) hdecay
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdecay'
  · exact Filter.Eventually.of_forall fun n ↦ measureReal_nonneg
  · exact Filter.Eventually.of_forall fun n ↦
      (GaussianZ.PositiveRateBase.averageError_nearestDecoder_le
        (selectedGaussianCodebook v α n)).trans (selectedGaussianCodebook_bound v α n)


lemma log_gaussianPairwiseFactor (v : ℝ≥0) :
    Real.log (gaussianPairwiseFactor v) = -Real.log (1 + (v : ℝ) / 2) / 2 := by
  unfold gaussianPairwiseFactor
  rw [Real.log_inv, Real.log_sqrt (by positivity)]
  ring

lemma gaussianPairwiseFactor_lt_one {v : ℝ≥0} (hv : 0 < v) :
    gaussianPairwiseFactor v < 1 := by
  have hvpos : (0 : ℝ) < v := by exact_mod_cast hv
  have hroot : 1 < √(1 + (v : ℝ) / 2) := by
    have h := Real.sqrt_lt_sqrt (show (0 : ℝ) ≤ 1 by norm_num)
      (show (1 : ℝ) < 1 + (v : ℝ) / 2 by linarith)
    simpa using h
  exact (inv_lt_one₀ (by positivity)).2 hroot

/-- A fixed positive nonvacuity rate, strictly below the pairwise exponent.
The general theorem above permits any exponent with strict slack; this choice
merely avoids an additional minimization parameter. -/
noncomputable def gaussianPairwiseRate (v : ℝ≥0) : ℝ := Real.log (1 + (v : ℝ) / 2) / 4

noncomputable def gaussianPairwiseExponent (v : ℝ≥0) : ℝ :=
  gaussianPairwiseRate v / Real.log 2

lemma gaussianPairwiseRate_pos {v : ℝ≥0} (hv : 0 < v) :
    0 < gaussianPairwiseRate v := by
  have hvpos : (0 : ℝ) < v := by exact_mod_cast hv
  unfold gaussianPairwiseRate
  exact div_pos (Real.log_pos (by linarith)) (by norm_num)

lemma gaussianPairwiseExponent_log_two (v : ℝ≥0) :
    gaussianPairwiseExponent v * Real.log 2 = gaussianPairwiseRate v := by
  unfold gaussianPairwiseExponent
  exact div_mul_cancel₀ _ (ne_of_gt (Real.log_pos (by norm_num)))

lemma gaussianPairwiseExponent_nonneg (v : ℝ≥0) : 0 ≤ gaussianPairwiseExponent v := by
  apply div_nonneg
  · unfold gaussianPairwiseRate
    exact div_nonneg (Real.log_nonneg (by
      have hv : (0 : ℝ) ≤ v := v.coe_nonneg
      linarith)) (by norm_num)
  · exact (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le

lemma gaussianPairwiseExponent_decay (v : ℝ≥0) :
    gaussianPairwiseExponent v * Real.log 2 +
      Real.log (gaussianPairwiseFactor v) = -gaussianPairwiseRate v := by
  rw [gaussianPairwiseExponent_log_two, log_gaussianPairwiseFactor]
  unfold gaussianPairwiseRate
  ring

/-- Nonvacuous positive-rate error decay for the selected finite Gaussian
books at every positive ensemble variance. -/
lemma tendsto_selectedGaussianCodebook_averageError_zero_pairwiseRate
    {v : ℝ≥0} (hv : 0 < v) :
    Filter.Tendsto (fun n ↦ GaussianZ.PositiveRateBase.averageError
      (selectedGaussianCodebook v (gaussianPairwiseExponent v) n)
      (GaussianZ.PositiveRateBase.nearestDecoder
        (selectedGaussianCodebook v (gaussianPairwiseExponent v) n)))
      Filter.atTop (nhds 0) := by
  apply tendsto_selectedGaussianCodebook_averageError_zero v
    (gaussianPairwiseExponent_nonneg v)
  rw [gaussianPairwiseExponent_decay]
  linarith [gaussianPairwiseRate_pos hv]

/-- The selected nonvacuity books have exactly the advertised positive
log-message limit. -/
lemma tendsto_selectedGaussianCodebook_rate_pairwiseRate (v : ℝ≥0) :
    Filter.Tendsto (fun n ↦ Real.log (GaussianZ.PositiveRateBase.floorPowTwoCard
      (gaussianPairwiseExponent v) n) / (n : ℝ)) Filter.atTop
      (nhds (gaussianPairwiseRate v)) := by
  simpa only [gaussianPairwiseExponent_log_two] using
    GaussianZ.PositiveRateBase.floorPowTwoCard_rate (gaussianPairwiseExponent_nonneg v)

end

end GaussianZ.GaussianEnsemble

#print axioms GaussianZ.GaussianEnsemble.integral_exp_neg_mul_sq_gaussianReal_zero
#print axioms GaussianZ.GaussianEnsemble.integral_exp_neg_mul_sum_sq_pi_gaussianReal_zero
#print axioms GaussianZ.GaussianEnsemble.map_sub_pi_gaussianReal_zero_prod
#print axioms GaussianZ.GaussianEnsemble.integral_pairwise_exp_pi_gaussianReal_zero
#print axioms GaussianZ.GaussianEnsemble.integral_pairwise_exp_gaussianCodewordLaw_prod
#print axioms GaussianZ.GaussianEnsemble.integral_pairFailureFactor_gaussianCodebookLaw
#print axioms GaussianZ.GaussianEnsemble.integral_firstPairwiseBound_gaussianCodebookLaw
#print axioms GaussianZ.GaussianEnsemble.exists_codebook_firstPairwiseBound_le
#print axioms GaussianZ.GaussianEnsemble.exists_codebook_averageError_nearestDecoder_le
#print axioms GaussianZ.GaussianEnsemble.tendsto_selectedGaussianCodebook_averageError_zero
#print axioms GaussianZ.GaussianEnsemble.tendsto_selectedGaussianCodebook_averageError_zero_pairwiseRate
#print axioms GaussianZ.GaussianEnsemble.tendsto_selectedGaussianCodebook_rate_pairwiseRate
