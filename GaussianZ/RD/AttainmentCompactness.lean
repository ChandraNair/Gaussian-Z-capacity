import Mathlib

/-!
# Compactness and weak-limit steps for rate--distortion attainment

This file develops the measure-theoretic compactness and distortion steps of
the appendix RD attainment argument.  It does not postulate attainment or a
joint lower-semicontinuity theorem for KL divergence.
-/

namespace GaussianZ.RD.Attainment

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction

/-- The extended nonnegative second moment of a measure on a normed group. -/
def secondMoment {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    (μ : Measure E) : ℝ≥0∞ := ∫⁻ x, ‖x‖ₑ ^ 2 ∂μ

/-- Markov's inequality for the tail, with the exact finite numerator used
later in the tightness estimate. -/
lemma measure_norm_gt_le_secondMoment_div {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [BorelSpace E] (μ : Measure E) {r : ℝ} (hr : 0 < r) :
    μ {x | r < ‖x‖} ≤ secondMoment μ / (ENNReal.ofReal r) ^ 2 := by
  have hε0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  have hεtop : ENNReal.ofReal r ≠ ∞ := ENNReal.ofReal_ne_top
  calc
    μ {x | r < ‖x‖} ≤ μ {x | (ENNReal.ofReal r) ^ 2 ≤ ‖x‖ₑ ^ 2} := by
      apply measure_mono
      intro x hx
      have hx' : ENNReal.ofReal r ≤ ‖x‖ₑ := by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal hx.le
      exact pow_le_pow_left' hx' 2
    _ ≤ secondMoment μ / (ENNReal.ofReal r) ^ 2 := by
      apply meas_ge_le_lintegral_div (by fun_prop)
      · exact pow_ne_zero 2 hε0
      · exact ENNReal.pow_ne_top hεtop

/-- A uniform finite second-moment bound gives tightness of a sequence of
probability measures on any proper normed space, including dimension zero. -/
theorem isTightMeasureSet_range_of_secondMoment_le {E : Type*}
    [MeasurableSpace E] [NormedAddCommGroup E] [BorelSpace E] [ProperSpace E]
    (μ : ℕ → Measure E) [∀ n, IsProbabilityMeasure (μ n)] (C : ℝ≥0)
    (hC : ∀ n, secondMoment (μ n) ≤ C) :
    IsTightMeasureSet (Set.range μ) := by
  rw [isTightMeasureSet_iff_tendsto_measure_norm_gt]
  simp_rw [iSup_range]
  have hpow : Tendsto (fun r : ℝ ↦ (ENNReal.ofReal r) ^ 2) atTop (𝓝 ∞) := by
    simpa only [Function.comp_def, ENNReal.top_pow (by norm_num : (2 : ℕ) ≠ 0)] using
      (ENNReal.continuous_pow 2).continuousAt.tendsto.comp ENNReal.tendsto_ofReal_atTop
  have hdiv : Tendsto (fun r : ℝ ↦ (C : ℝ≥0∞) / (ENNReal.ofReal r) ^ 2)
      atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_div hpow (a := (C : ℝ≥0∞))
      (Or.inr ENNReal.coe_ne_top)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv
  · exact Eventually.of_forall fun _ ↦ zero_le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    refine iSup_le fun n ↦ ?_
    exact (measure_norm_gt_le_secondMoment_div (μ n) hr).trans (by gcongr; exact hC n)

/-- Prokhorov extraction in the sequentially usable (second-countable,
pseudometric) case.  The limit is an actual probability measure. -/
theorem exists_probabilityMeasure_tendsto_subseq {E : Type*}
    [MeasurableSpace E] [PseudoMetricSpace E] [T2Space E] [SecondCountableTopology E]
    [BorelSpace E] (P : ℕ → ProbabilityMeasure E)
    (htight : IsTightMeasureSet (Set.range fun n ↦ (P n : Measure E))) :
    ∃ Q : ProbabilityMeasure E, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n ↦ P (φ n)) atTop (𝓝 Q) := by
  let S : Set (ProbabilityMeasure E) := Set.range P
  have hS : IsTightMeasureSet {((Q : ProbabilityMeasure E) : Measure E) | Q ∈ S} := by
    rw [show {((Q : ProbabilityMeasure E) : Measure E) | Q ∈ S} =
      Set.range (fun n ↦ (P n : Measure E)) by
      ext ν
      constructor
      · rintro ⟨Q, ⟨n, rfl⟩, rfl⟩
        exact ⟨n, rfl⟩
      · rintro ⟨n, rfl⟩
        exact ⟨P n, ⟨n, rfl⟩, rfl⟩]
    exact htight
  have hcompact : IsCompact (closure S) := isCompact_closure_of_isTightMeasureSet hS
  obtain ⟨Q, hQ, φ, hφ, hlim⟩ := hcompact.isSeqCompact
    (fun n ↦ subset_closure (Set.mem_range_self n) : ∀ n, P n ∈ closure S)
  exact ⟨Q, φ, hφ, hlim⟩

/-- Weak convergence is preserved by products.  In particular both product
factors may vary; this is the varying-product-reference step in RD attainment. -/
theorem tendsto_probabilityMeasure_prod {X Y ι : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    [TopologicalSpace X] [TopologicalSpace Y]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    [TopologicalSpace.PseudoMetrizableSpace X]
    [TopologicalSpace.PseudoMetrizableSpace Y]
    [OpensMeasurableSpace X] [OpensMeasurableSpace Y]
    {L : Filter ι} {μ : ι → ProbabilityMeasure X} {ν : ι → ProbabilityMeasure Y}
    {μ₀ : ProbabilityMeasure X} {ν₀ : ProbabilityMeasure Y}
    (hμ : Tendsto μ L (𝓝 μ₀)) (hν : Tendsto ν L (𝓝 ν₀)) :
    Tendsto (fun i ↦ (μ i).prod (ν i)) L (𝓝 (μ₀.prod ν₀)) := by
  exact ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
    (hμ.prodMk_nhds hν)

/-- The squared metric distortion on a joint input/reproduction space. -/
def sqDist {E : Type*} [PseudoMetricSpace E] (p : E × E) : ℝ := dist p.1 p.2 ^ 2

lemma continuous_sqDist {E : Type*} [PseudoMetricSpace E] :
    Continuous (sqDist (E := E)) := by
  exact continuous_dist.pow 2

lemma sqDist_nonneg {E : Type*} [PseudoMetricSpace E] : 0 ≤ (sqDist (E := E)) := by
  intro p
  exact sq_nonneg _

/-- Weak lower semicontinuity of untruncated quadratic distortion.  Mathlib's
Portmanteau proof contains the usual truncation/monotone-convergence argument;
no finiteness or `toReal` convention is used in the conclusion. -/
theorem lintegral_sqDist_le_liminf_of_tendsto {E : Type*}
    [MeasurableSpace E] [PseudoMetricSpace E] [SecondCountableTopology E] [BorelSpace E]
    {P : ℕ → ProbabilityMeasure (E × E)} {Q : ProbabilityMeasure (E × E)}
    (hlim : Tendsto P atTop (𝓝 Q)) :
    (∫⁻ p, ENNReal.ofReal (sqDist p) ∂(Q : Measure (E × E))) ≤
      liminf (fun n ↦ ∫⁻ p, ENNReal.ofReal (sqDist p) ∂(P n : Measure (E × E))) atTop := by
  apply lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    continuous_sqDist sqDist_nonneg
  intro G hG
  exact Q.le_liminf_measure_open_of_tendsto hlim hG

end
end GaussianZ.RD.Attainment

namespace GaussianZ.RD.Attainment

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction

/-- The product of the two actual marginals of a joint probability law. -/
def productReference {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [TopologicalSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [OpensMeasurableSpace Y]
    (P : ProbabilityMeasure (X × Y)) : ProbabilityMeasure (X × Y) :=
  (P.map Prod.fst).prod (P.map Prod.snd)

/-- Along any weakly convergent sequence of joint laws, the corresponding
product-of-marginals references converge to the product reference of the limit. -/
theorem tendsto_productReference {X Y ι : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    [TopologicalSpace X] [TopologicalSpace Y]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    [TopologicalSpace.PseudoMetrizableSpace X]
    [TopologicalSpace.PseudoMetrizableSpace Y]
    [BorelSpace X] [BorelSpace Y]
    {L : Filter ι} {P : ι → ProbabilityMeasure (X × Y)}
    {Q : ProbabilityMeasure (X × Y)} (hlim : Tendsto P L (𝓝 Q)) :
    Tendsto (fun i ↦ productReference (P i)) L (𝓝 (productReference Q)) := by
  apply tendsto_probabilityMeasure_prod
  · exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous P Q hlim continuous_fst
  · exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous P Q hlim continuous_snd

/-- Prokhorov extraction with a prescribed first marginal and simultaneous
convergence of the changing product-of-marginals references. -/
theorem exists_subseq_fixed_fst_and_tendsto_productReference {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [T2Space X] [T2Space Y]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    [BorelSpace X] [BorelSpace Y]
    (P : ℕ → ProbabilityMeasure (X × Y)) (μ : ProbabilityMeasure X)
    (hfst : ∀ n, (P n).map Prod.fst = μ)
    (htight : IsTightMeasureSet (Set.range fun n ↦ (P n : Measure (X × Y)))) :
    ∃ Q : ProbabilityMeasure (X × Y), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Q.map Prod.fst = μ ∧ Tendsto (fun n ↦ P (φ n)) atTop (𝓝 Q) ∧
      Tendsto (fun n ↦ productReference (P (φ n))) atTop
        (𝓝 (productReference Q)) := by
  obtain ⟨Q, φ, hφ, hlim⟩ := exists_probabilityMeasure_tendsto_subseq P htight
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    (fun n ↦ P (φ n)) Q hlim continuous_fst
  have hconst : Tendsto (fun n ↦ (P (φ n)).map Prod.fst) atTop (𝓝 μ) := by
    simpa only [hfst] using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ μ) atTop (𝓝 μ))
  have hfstlim : Q.map Prod.fst = μ := tendsto_nhds_unique hmap hconst
  exact ⟨Q, φ, hφ, hfstlim, hlim, tendsto_productReference hlim⟩

/-- A uniform bound on distortion passes to a weak subsequential (or ordinary)
limit, with no finiteness assumption hidden in `toReal`. -/
theorem lintegral_sqDist_le_of_tendsto_of_le {E : Type*}
    [MeasurableSpace E] [PseudoMetricSpace E] [SecondCountableTopology E] [BorelSpace E]
    {P : ℕ → ProbabilityMeasure (E × E)} {Q : ProbabilityMeasure (E × E)}
    (hlim : Tendsto P atTop (𝓝 Q)) {C : ℝ≥0∞}
    (hC : ∀ n, (∫⁻ p, ENNReal.ofReal (sqDist p) ∂(P n : Measure (E × E))) ≤ C) :
    (∫⁻ p, ENNReal.ofReal (sqDist p) ∂(Q : Measure (E × E))) ≤ C := by
  exact (lintegral_sqDist_le_liminf_of_tendsto hlim).trans
    (liminf_le_of_frequently_le' (Frequently.of_forall hC))

/-- Quadratic distortion truncated at a nonnegative real level. -/
def truncatedSqDist {E : Type*} [PseudoMetricSpace E] (M : ℝ≥0) : (E × E) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun p ↦ min (sqDist p) (M : ℝ), continuous_sqDist.min continuous_const⟩
    (2 * (M : ℝ)) (fun x y ↦ by
      apply BoundedContinuousFunction.dist_le_two_norm'
      intro z
      rw [Real.norm_eq_abs, abs_of_nonneg]
      · exact min_le_right _ _
      · exact le_min (sqDist_nonneg z) M.2)

@[simp] lemma truncatedSqDist_apply {E : Type*} [PseudoMetricSpace E]
    (M : ℝ≥0) (p : E × E) :
    truncatedSqDist M p = min (sqDist p) (M : ℝ) := rfl

/-- At each fixed truncation level, distortion integrals converge under weak
convergence.  This is the bounded-continuous step before monotone convergence. -/
theorem tendsto_integral_truncatedSqDist {E : Type*}
    [MeasurableSpace E] [PseudoMetricSpace E] [SecondCountableTopology E] [BorelSpace E]
    {ι : Type*} {L : Filter ι} {P : ι → ProbabilityMeasure (E × E)}
    {Q : ProbabilityMeasure (E × E)} (hlim : Tendsto P L (𝓝 Q)) (M : ℝ≥0) :
    Tendsto (fun i ↦ ∫ p, truncatedSqDist M p ∂(P i : Measure (E × E))) L
      (𝓝 (∫ p, truncatedSqDist M p ∂(Q : Measure (E × E)))) := by
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim (truncatedSqDist M)

end
end GaussianZ.RD.Attainment

namespace GaussianZ.RD.Attainment

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open InformationTheory
open scoped ENNReal NNReal Topology BoundedContinuousFunction

/-- Mutual information as the extended KL divergence between the genuine joint
law and its product of marginals.  Infinite values are retained. -/
def mutualInformation {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [TopologicalSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [OpensMeasurableSpace Y]
    (P : ProbabilityMeasure (X × Y)) : ℝ≥0∞ :=
  klDiv (P : Measure (X × Y)) (productReference P : Measure (X × Y))

/-- The joint law of the input and the constant zero reproduction. -/
def zeroReproduction {E : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [OpensMeasurableSpace E] [Zero E] (μ : ProbabilityMeasure E) :
    ProbabilityMeasure (E × E) :=
  μ.prod (diracProba 0)

@[simp] lemma zeroReproduction_map_fst {E : Type*} [MeasurableSpace E]
    [TopologicalSpace E] [OpensMeasurableSpace E] [Zero E]
    (μ : ProbabilityMeasure E) :
    (zeroReproduction μ).map Prod.fst = μ := by
  simp [zeroReproduction]

@[simp] lemma zeroReproduction_map_snd {E : Type*} [MeasurableSpace E]
    [TopologicalSpace E] [OpensMeasurableSpace E] [Zero E]
    (μ : ProbabilityMeasure E) :
    (zeroReproduction μ).map Prod.snd = diracProba 0 := by
  simp [zeroReproduction]

@[simp] lemma productReference_zeroReproduction {E : Type*} [MeasurableSpace E]
    [TopologicalSpace E] [OpensMeasurableSpace E] [Zero E]
    (μ : ProbabilityMeasure E) :
    productReference (zeroReproduction μ) = zeroReproduction μ := by
  simp [productReference, zeroReproduction]

/-- The constant reproduction has exactly zero mutual information. -/
theorem mutualInformation_zeroReproduction {E : Type*} [MeasurableSpace E]
    [TopologicalSpace E] [OpensMeasurableSpace E] [Zero E]
    (μ : ProbabilityMeasure E) : mutualInformation (zeroReproduction μ) = 0 := by
  rw [mutualInformation, productReference_zeroReproduction]
  exact klDiv_self _

/-- Its quadratic distortion is exactly the input second moment. -/
theorem lintegral_sqDist_zeroReproduction {E : Type*}
    [MeasurableSpace E] [NormedAddCommGroup E] [SecondCountableTopology E] [BorelSpace E]
    (μ : ProbabilityMeasure E) :
    (∫⁻ p, ENNReal.ofReal (sqDist p) ∂(zeroReproduction μ : Measure (E × E))) =
      secondMoment (μ : Measure E) := by
  change (∫⁻ p, ENNReal.ofReal (sqDist p) ∂((μ : Measure E).prod (Measure.dirac 0))) = _
  rw [Measure.prod_dirac, lintegral_map]
  · apply lintegral_congr
    intro y
    simp [sqDist, ← ofReal_norm, ENNReal.ofReal_pow]
  · exact ENNReal.measurable_ofReal.comp continuous_sqDist.measurable
  · fun_prop

end
end GaussianZ.RD.Attainment

namespace GaussianZ.RD.Attainment

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open InformationTheory
open scoped ENNReal NNReal Topology BoundedContinuousFunction

/-- The extended RD objective: mutual information plus priced quadratic
 distortion.  The coefficient is exactly `(2ℓ)⁻¹` when `ℓ > 0`. -/
def rdObjective {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [BorelSpace E]
    (ell : ℝ) (P : ProbabilityMeasure (E × E)) : ℝ≥0∞ :=
  mutualInformation P + ENNReal.ofReal (1 / (2 * ell)) *
    ∫⁻ p, ENNReal.ofReal (sqDist p) ∂(P : Measure (E × E))

theorem rdObjective_zeroReproduction {E : Type*}
    [MeasurableSpace E] [NormedAddCommGroup E] [SecondCountableTopology E] [BorelSpace E]
    (ell : ℝ) (μ : ProbabilityMeasure E) :
    rdObjective ell (zeroReproduction μ) =
      ENNReal.ofReal (1 / (2 * ell)) * secondMoment (μ : Measure E) := by
  simp [rdObjective, mutualInformation_zeroReproduction, lintegral_sqDist_zeroReproduction]

theorem rdObjective_zeroReproduction_ne_top {E : Type*}
    [MeasurableSpace E] [NormedAddCommGroup E] [SecondCountableTopology E] [BorelSpace E]
    (ell : ℝ) (μ : ProbabilityMeasure E)
    (hsecond : secondMoment (μ : Measure E) ≠ ∞) :
    rdObjective ell (zeroReproduction μ) ≠ ∞ := by
  rw [rdObjective_zeroReproduction]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hsecond

lemma secondMoment_fst_eq_lintegral {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup X] [BorelSpace X]
    (P : Measure (X × Y)) :
    secondMoment P.fst = ∫⁻ p, ‖p.1‖ₑ ^ 2 ∂P := by
  rw [secondMoment, Measure.fst, lintegral_map (by fun_prop) measurable_fst]

lemma secondMoment_snd_eq_lintegral {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup Y] [BorelSpace Y]
    (P : Measure (X × Y)) :
    secondMoment P.snd = ∫⁻ p, ‖p.2‖ₑ ^ 2 ∂P := by
  rw [secondMoment, Measure.snd, lintegral_map (by fun_prop) measurable_snd]

/-- Pointwise form of the reproduction-moment bound in a normed group. -/
lemma norm_sq_le_two_norm_sq_add_two_dist_sq {E : Type*} [NormedAddCommGroup E]
    (y q : E) : ‖q‖ ^ 2 ≤ 2 * ‖y‖ ^ 2 + 2 * dist y q ^ 2 := by
  have htri : ‖q‖ ≤ ‖y‖ + dist y q := by
    simpa [dist_eq_norm] using norm_sub_le y (y - q)
  have hsq := (sq_le_sq₀ (norm_nonneg q)
    (add_nonneg (norm_nonneg y) dist_nonneg)).2 htri
  nlinarith [sq_nonneg (‖y‖ - dist y q)]

lemma enorm_snd_sq_le_two_mul {E : Type*} [NormedAddCommGroup E]
    (p : E × E) :
    ‖p.2‖ₑ ^ 2 ≤ 2 * ‖p.1‖ₑ ^ 2 + 2 * ENNReal.ofReal (sqDist p) := by
  have h := ENNReal.ofReal_le_ofReal (norm_sq_le_two_norm_sq_add_two_dist_sq p.1 p.2)
  rw [← ofReal_norm, ← ofReal_norm]
  unfold sqDist
  calc
    (ENNReal.ofReal ‖p.2‖) ^ 2 ≤
        ENNReal.ofReal (2 * ‖p.1‖ ^ 2 + 2 * dist p.1 p.2 ^ 2) := by
      rw [← ENNReal.ofReal_pow (norm_nonneg _)]
      exact h
    _ = ENNReal.ofReal (2 * ‖p.1‖ ^ 2) + ENNReal.ofReal (2 * dist p.1 p.2 ^ 2) :=
      ENNReal.ofReal_add (by positivity) (by positivity)
    _ = 2 * (ENNReal.ofReal ‖p.1‖) ^ 2 + 2 * ENNReal.ofReal (dist p.1 p.2 ^ 2) := by
      rw [ENNReal.ofReal_mul (show 0 ≤ (2 : ℝ) by norm_num),
        ENNReal.ofReal_mul (show 0 ≤ (2 : ℝ) by norm_num), ENNReal.ofReal_ofNat,
        ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow dist_nonneg]

/-- The reproduction second moment is bounded by the input second moment and
untruncated quadratic distortion, all in `ℝ≥0∞`. -/
theorem secondMoment_snd_le_two_mul {E : Type*}
    [MeasurableSpace E] [NormedAddCommGroup E] [BorelSpace E]
    (P : Measure (E × E)) :
    secondMoment P.snd ≤ 2 * secondMoment P.fst +
      2 * ∫⁻ p, ENNReal.ofReal (sqDist p) ∂P := by
  rw [secondMoment_fst_eq_lintegral, secondMoment_snd_eq_lintegral]
  calc
    (∫⁻ p, ‖p.2‖ₑ ^ 2 ∂P) ≤
        ∫⁻ p, (2 * ‖p.1‖ₑ ^ 2 + 2 * ENNReal.ofReal (sqDist p)) ∂P := by
      apply lintegral_mono
      intro p
      exact enorm_snd_sq_le_two_mul p
    _ = (∫⁻ p, 2 * ‖p.1‖ₑ ^ 2 ∂P) +
        ∫⁻ p, 2 * ENNReal.ofReal (sqDist p) ∂P := by
      rw [lintegral_add_left (by fun_prop)]
    _ = 2 * (∫⁻ p, ‖p.1‖ₑ ^ 2 ∂P) +
        2 * ∫⁻ p, ENNReal.ofReal (sqDist p) ∂P := by
      rw [lintegral_const_mul' 2 _ (by simp), lintegral_const_mul' 2 _ (by simp)]

/-- Tightness of joint laws follows from uniform second-moment bounds on the
two actual marginals; no joint-norm or covariance-matrix reformulation is used. -/
theorem isTightMeasureSet_range_of_marginal_secondMoment_le {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup X] [NormedAddCommGroup Y] [BorelSpace X] [BorelSpace Y]
    [ProperSpace X] [ProperSpace Y]
    (P : ℕ → ProbabilityMeasure (X × Y)) (B C : ℝ≥0)
    (hB : ∀ n, secondMoment (P n : Measure (X × Y)).fst ≤ B)
    (hC : ∀ n, secondMoment (P n : Measure (X × Y)).snd ≤ C) :
    IsTightMeasureSet (Set.range fun n ↦ (P n : Measure (X × Y))) := by
  apply IsTightMeasureSet.prodMk
  · rw [show Measure.fst '' Set.range (fun n ↦ (P n : Measure (X × Y))) =
      Set.range (fun n ↦ (P n : Measure (X × Y)).fst) by
      ext ν
      constructor
      · rintro ⟨ρ, ⟨n, rfl⟩, rfl⟩
        exact ⟨n, rfl⟩
      · rintro ⟨n, rfl⟩
        exact ⟨P n, ⟨n, rfl⟩, rfl⟩]
    exact isTightMeasureSet_range_of_secondMoment_le _ B hB
  · rw [show Measure.snd '' Set.range (fun n ↦ (P n : Measure (X × Y))) =
      Set.range (fun n ↦ (P n : Measure (X × Y)).snd) by
      ext ν
      constructor
      · rintro ⟨ρ, ⟨n, rfl⟩, rfl⟩
        exact ⟨n, rfl⟩
      · rintro ⟨n, rfl⟩
        exact ⟨P n, ⟨n, rfl⟩, rfl⟩]
    exact isTightMeasureSet_range_of_secondMoment_le _ C hC

end
end GaussianZ.RD.Attainment

namespace GaussianZ.RD.Attainment

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open InformationTheory
open scoped ENNReal NNReal Topology BoundedContinuousFunction

/-- A bound on the extended RD objective implies the exact extended-real
 distortion bound `D ≤ 2ℓ K`; positive `ℓ` makes division cancellable. -/
theorem lintegral_sqDist_le_of_rdObjective_le {E : Type*}
    [MeasurableSpace E] [NormedAddCommGroup E] [SecondCountableTopology E] [BorelSpace E]
    {ell : ℝ} (hell : 0 < ell) (P : ProbabilityMeasure (E × E)) {K : ℝ≥0∞}
    (hK : rdObjective ell P ≤ K) :
    (∫⁻ p, ENNReal.ofReal (sqDist p) ∂(P : Measure (E × E))) ≤
      K * ENNReal.ofReal (2 * ell) := by
  let a : ℝ≥0∞ := ENNReal.ofReal (2 * ell)
  let D : ℝ≥0∞ := ∫⁻ p, ENNReal.ofReal (sqDist p) ∂(P : Measure (E × E))
  have ha0 : a ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have ha : a⁻¹ = ENNReal.ofReal (1 / (2 * ell)) := by
    dsimp [a]
    rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
  have hpriced : D / a ≤ K := by
    calc
      D / a = ENNReal.ofReal (1 / (2 * ell)) * D := by
        rw [div_eq_mul_inv, ha, mul_comm D]
      _ ≤ mutualInformation P + ENNReal.ofReal (1 / (2 * ell)) * D := self_le_add_left _ _
      _ = rdObjective ell P := rfl
      _ ≤ K := hK
  have hD : D ≤ K * a := (ENNReal.div_le_iff_le_mul
    (Or.inl ha0) (Or.inl ENNReal.ofReal_ne_top)).mp hpriced
  exact hD

/-- The exact `2B + 4ℓK` reproduction-moment bound for a trial of priced RD
cost at most `K` and input second moment at most `B`. -/
theorem secondMoment_snd_le_two_mul_add_four_mul_of_rdObjective_le {E : Type*}
    [MeasurableSpace E] [NormedAddCommGroup E] [SecondCountableTopology E] [BorelSpace E]
    {ell : ℝ} (hell : 0 < ell) (P : ProbabilityMeasure (E × E)) {B K : ℝ≥0∞}
    (hB : secondMoment (P : Measure (E × E)).fst ≤ B)
    (hK : rdObjective ell P ≤ K) :
    secondMoment (P : Measure (E × E)).snd ≤
      2 * B + 4 * K * ENNReal.ofReal ell := by
  calc
    secondMoment (P : Measure (E × E)).snd ≤
        2 * secondMoment (P : Measure (E × E)).fst +
          2 * ∫⁻ p, ENNReal.ofReal (sqDist p) ∂(P : Measure (E × E)) :=
      secondMoment_snd_le_two_mul _
    _ ≤ 2 * B + 2 * (K * ENNReal.ofReal (2 * ell)) := by
      gcongr
      exact lintegral_sqDist_le_of_rdObjective_le hell P hK
    _ = 2 * B + 4 * K * ENNReal.ofReal ell := by
      rw [ENNReal.ofReal_mul (show 0 ≤ (2 : ℝ) by norm_num), ENNReal.ofReal_ofNat]
      ring

/-- Uniform finite priced-cost and input-moment bounds give tightness, with the
same reproduction-moment constant used in the appendix attainment argument. -/
theorem isTightMeasureSet_range_of_rdObjective_le {E : Type*}
    [MeasurableSpace E] [NormedAddCommGroup E] [BorelSpace E] [ProperSpace E]
    {ell : ℝ≥0} (hell : 0 < ell) (P : ℕ → ProbabilityMeasure (E × E)) (B K : ℝ≥0)
    (hB : ∀ n, secondMoment (P n : Measure (E × E)).fst ≤ B)
    (hK : ∀ n, rdObjective (ell : ℝ) (P n) ≤ K) :
    IsTightMeasureSet (Set.range fun n ↦ (P n : Measure (E × E))) := by
  apply isTightMeasureSet_range_of_marginal_secondMoment_le P B (2 * B + 4 * K * ell) hB
  intro n
  have h := secondMoment_snd_le_two_mul_add_four_mul_of_rdObjective_le
    (ell := (ell : ℝ)) (by exact_mod_cast hell) (P n) (hB n) (hK n)
  calc
    secondMoment (P n : Measure (E × E)).snd ≤
        2 * (B : ℝ≥0∞) + 4 * (K : ℝ≥0∞) * ENNReal.ofReal (ell : ℝ) := h
    _ = ((2 * B + 4 * K * ell : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.ofReal_coe_nnreal]
      push_cast
      ring

end
end GaussianZ.RD.Attainment

namespace GaussianZ.RD.Attainment

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open InformationTheory
open scoped ENNReal NNReal Topology BoundedContinuousFunction

/-- Non-KL part of RD attainment.  A sequence with fixed first marginal and
uniform finite priced-cost/input-moment bounds has a genuine weak-limit joint
law with the same first marginal, convergent changing product references, and
the expected distortion/reproduction-moment bounds.  No lower-semicontinuity
or finiteness claim for `mutualInformation Q` is made here. -/
theorem exists_subseq_rd_limit_of_rdObjective_le {E : Type*}
    [MeasurableSpace E] [NormedAddCommGroup E] [BorelSpace E] [ProperSpace E]
    {ell : ℝ≥0} (hell : 0 < ell) (P : ℕ → ProbabilityMeasure (E × E))
    (μ : ProbabilityMeasure E) (B K : ℝ≥0)
    (hfst : ∀ n, (P n).map Prod.fst = μ)
    (hB : ∀ n, secondMoment (P n : Measure (E × E)).fst ≤ B)
    (hK : ∀ n, rdObjective (ell : ℝ) (P n) ≤ K) :
    ∃ Q : ProbabilityMeasure (E × E), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Q.map Prod.fst = μ ∧ Tendsto (fun n ↦ P (φ n)) atTop (𝓝 Q) ∧
      Tendsto (fun n ↦ productReference (P (φ n))) atTop (𝓝 (productReference Q)) ∧
      (∫⁻ p, ENNReal.ofReal (sqDist p) ∂(Q : Measure (E × E))) ≤
        K * ENNReal.ofReal (2 * (ell : ℝ)) ∧
      secondMoment (Q : Measure (E × E)).snd ≤
        2 * (B : ℝ≥0∞) + 4 * (K : ℝ≥0∞) * ENNReal.ofReal (ell : ℝ) := by
  have htight : IsTightMeasureSet (Set.range fun n ↦ (P n : Measure (E × E))) :=
    isTightMeasureSet_range_of_rdObjective_le hell P B K hB hK
  obtain ⟨Q, φ, hφ, hfstlim, hlim, hreflim⟩ :=
    exists_subseq_fixed_fst_and_tendsto_productReference P μ hfst htight
  have hD (n : ℕ) :
      (∫⁻ p, ENNReal.ofReal (sqDist p) ∂(P n : Measure (E × E))) ≤
        K * ENNReal.ofReal (2 * (ell : ℝ)) :=
    lintegral_sqDist_le_of_rdObjective_le (by exact_mod_cast hell) (P n) (hK n)
  have hDQ := lintegral_sqDist_le_of_tendsto_of_le hlim (fun n ↦ hD (φ n))
  have hfstraw : (Q : Measure (E × E)).fst = (μ : Measure E) :=
    congrArg ProbabilityMeasure.toMeasure hfstlim
  have hfirstzero : (P 0 : Measure (E × E)).fst = (μ : Measure E) :=
    congrArg ProbabilityMeasure.toMeasure (hfst 0)
  have hBQ : secondMoment (Q : Measure (E × E)).fst ≤ B := by
    rw [hfstraw, ← hfirstzero]
    exact hB 0
  have hQsecond : secondMoment (Q : Measure (E × E)).snd ≤
      2 * (B : ℝ≥0∞) + 4 * (K : ℝ≥0∞) * ENNReal.ofReal (ell : ℝ) := by
    calc
      secondMoment (Q : Measure (E × E)).snd ≤
          2 * secondMoment (Q : Measure (E × E)).fst +
            2 * ∫⁻ p, ENNReal.ofReal (sqDist p) ∂(Q : Measure (E × E)) :=
        secondMoment_snd_le_two_mul _
      _ ≤ 2 * (B : ℝ≥0∞) + 2 * (K * ENNReal.ofReal (2 * (ell : ℝ))) := by
        gcongr
      _ = 2 * (B : ℝ≥0∞) + 4 * (K : ℝ≥0∞) * ENNReal.ofReal (ell : ℝ) := by
        rw [ENNReal.ofReal_mul (show 0 ≤ (2 : ℝ) by norm_num), ENNReal.ofReal_ofNat]
        ring
  exact ⟨Q, φ, hφ, hfstlim, hlim, hreflim, hDQ, hQsecond⟩

end
end GaussianZ.RD.Attainment

namespace GaussianZ.RD.Attainment

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open InformationTheory
open scoped ENNReal NNReal Topology BoundedContinuousFunction

/-- Infimum of the actual extended RD objective over joint laws with the
specified first marginal. -/
def rdInf {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [BorelSpace E]
    (ell : ℝ) (μ : ProbabilityMeasure E) : ℝ≥0∞ :=
  sInf (rdObjective ell '' {P : ProbabilityMeasure (E × E) | P.map Prod.fst = μ})

lemma rdInf_le_rdObjective {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [BorelSpace E] (ell : ℝ) (μ : ProbabilityMeasure E)
    {P : ProbabilityMeasure (E × E)} (hP : P.map Prod.fst = μ) :
    rdInf ell μ ≤ rdObjective ell P :=
  sInf_le ⟨P, hP, rfl⟩

lemma rdInf_le_zeroReproduction {E : Type*}
    [MeasurableSpace E] [NormedAddCommGroup E] [BorelSpace E]
    (ell : ℝ) (μ : ProbabilityMeasure E) :
    rdInf ell μ ≤ rdObjective ell (zeroReproduction μ) :=
  rdInf_le_rdObjective ell μ (zeroReproduction_map_fst μ)

lemma rdInf_ne_top_of_secondMoment_ne_top {E : Type*}
    [MeasurableSpace E] [NormedAddCommGroup E] [SecondCountableTopology E] [BorelSpace E]
    (ell : ℝ) (μ : ProbabilityMeasure E)
    (hsecond : secondMoment (μ : Measure E) ≠ ∞) : rdInf ell μ ≠ ∞ := by
  apply ne_top_of_le_ne_top (rdObjective_zeroReproduction_ne_top ell μ hsecond)
  exact rdInf_le_zeroReproduction ell μ

private lemma exists_fixed_fst_rdObjective_lt {E : Type*}
    [MeasurableSpace E] [NormedAddCommGroup E] [BorelSpace E]
    (ell : ℝ) (μ : ProbabilityMeasure E) (hInf : rdInf ell μ ≠ ∞)
    {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ P : ProbabilityMeasure (E × E), P.map Prod.fst = μ ∧
      rdObjective ell P < rdInf ell μ + δ := by
  have hlt : rdInf ell μ < rdInf ell μ + δ := ENNReal.lt_add_right hInf hδ
  have hex : ∃ x ∈ rdObjective ell '' {P : ProbabilityMeasure (E × E) |
      P.map Prod.fst = μ}, x < rdInf ell μ + δ := by
    by_contra! hn
    exact (not_le_of_gt hlt) (le_sInf hn)
  obtain ⟨x, ⟨P, hP, rfl⟩, hx⟩ := hex
  exact ⟨P, hP, hx⟩

/-- A minimizing sequence for the actual fixed-marginal RD problem.  Its costs
converge to `rdInf` and are uniformly capped by the finite number `rdInf + 1`. -/
theorem exists_rd_minimizing_sequence {E : Type*}
    [MeasurableSpace E] [NormedAddCommGroup E] [BorelSpace E]
    (ell : ℝ) (μ : ProbabilityMeasure E) (hInf : rdInf ell μ ≠ ∞) :
    ∃ P : ℕ → ProbabilityMeasure (E × E),
      (∀ n, (P n).map Prod.fst = μ) ∧
      Tendsto (fun n ↦ rdObjective ell (P n)) atTop (𝓝 (rdInf ell μ)) ∧
      ∀ n, rdObjective ell (P n) ≤ rdInf ell μ + 1 := by
  let δ : ℕ → ℝ≥0∞ := fun n ↦ (((n + 1 : ℕ) : ℝ≥0∞))⁻¹
  have hδ (n : ℕ) : δ n ≠ 0 := by simp [δ]
  have hnear (n : ℕ) := exists_fixed_fst_rdObjective_lt ell μ hInf (hδ n)
  choose P hfst hcost using hnear
  have hδlim : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ, Nat.cast_add, Nat.cast_one, Function.comp_def] using
      ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  have hδle (n : ℕ) : δ n ≤ 1 := by
    dsimp only [δ]
    calc
      (((n + 1 : ℕ) : ℝ≥0∞))⁻¹ ≤ (1 : ℝ≥0∞)⁻¹ := by
        gcongr
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
      _ = 1 := by simp
  refine ⟨P, hfst, ?_, fun n ↦ (hcost n).le.trans ?_⟩
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun n ↦ rdInf ell μ + δ n) atTop (𝓝 (rdInf ell μ)) by
        simpa using (tendsto_const_nhds (x := rdInf ell μ) (f := atTop)).add hδlim)
    · intro n
      exact rdInf_le_rdObjective ell μ (hfst n)
    · intro n
      exact (hcost n).le
  · exact add_le_add_right (hδle n) (rdInf ell μ)

end
end GaussianZ.RD.Attainment

namespace GaussianZ.RD.Attainment

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open InformationTheory
open scoped ENNReal NNReal Topology BoundedContinuousFunction

/-- Sharp distortion bound along a weakly convergent subsequence of an actual
RD minimizing sequence. -/
theorem lintegral_sqDist_le_two_ell_mul_rdInf_of_tendsto {E : Type*}
    [MeasurableSpace E] [NormedAddCommGroup E] [SecondCountableTopology E] [BorelSpace E]
    {ell : ℝ} (hell : 0 < ell)
    (μ : ProbabilityMeasure E) (P : ℕ → ProbabilityMeasure (E × E))
    (hcost : Tendsto (fun n ↦ rdObjective ell (P n)) atTop (𝓝 (rdInf ell μ)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {Q : ProbabilityMeasure (E × E)}
    (hlim : Tendsto (fun n ↦ P (φ n)) atTop (𝓝 Q)) :
    (∫⁻ p, ENNReal.ofReal (sqDist p) ∂(Q : Measure (E × E))) ≤
      rdInf ell μ * ENNReal.ofReal (2 * ell) := by
  let D : ℕ → ℝ≥0∞ := fun n ↦ ∫⁻ p, ENNReal.ofReal (sqDist p) ∂(P n : Measure (E × E))
  let A : ℕ → ℝ≥0∞ := fun n ↦ rdObjective ell (P n) * ENNReal.ofReal (2 * ell)
  have hD (n : ℕ) : D n ≤ A n :=
    lintegral_sqDist_le_of_rdObjective_le hell (P n) le_rfl
  have hcostsub : Tendsto (fun n ↦ rdObjective ell (P (φ n))) atTop (𝓝 (rdInf ell μ)) := by
    simpa only [Function.comp_def] using hcost.comp hφ.tendsto_atTop
  have hA : Tendsto (fun n ↦ A (φ n)) atTop
      (𝓝 (rdInf ell μ * ENNReal.ofReal (2 * ell))) := by
    exact ENNReal.Tendsto.mul_const hcostsub (Or.inr ENNReal.ofReal_ne_top)
  calc
    (∫⁻ p, ENNReal.ofReal (sqDist p) ∂(Q : Measure (E × E))) ≤
        liminf (fun n ↦ D (φ n)) atTop := lintegral_sqDist_le_liminf_of_tendsto hlim
    _ ≤ liminf (fun n ↦ A (φ n)) atTop := by
      exact liminf_le_liminf (Eventually.of_forall fun n ↦ hD (φ n))
    _ = rdInf ell μ * ENNReal.ofReal (2 * ell) := hA.liminf_eq

end
end GaussianZ.RD.Attainment

namespace GaussianZ.RD.Attainment

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open InformationTheory
open scoped ENNReal NNReal Topology BoundedContinuousFunction

/-- Complete non-KL attainment package from only finite input second moment.
The selected sequence is minimizing and the extracted joint law has the right
first marginal, varying product-reference convergence, and the source's sharp
moment/distortion bounds.  What remains outside this theorem is precisely
lower semicontinuity of KL against the varying product references. -/
theorem exists_rd_limit_candidate_of_secondMoment_ne_top {E : Type*}
    [MeasurableSpace E] [NormedAddCommGroup E] [BorelSpace E]
    [ProperSpace E] [SecondCountableTopology E]
    {ell : ℝ≥0} (hell : 0 < ell) (μ : ProbabilityMeasure E)
    (hsecond : secondMoment (μ : Measure E) ≠ ∞) :
    ∃ (P : ℕ → ProbabilityMeasure (E × E)) (Q : ProbabilityMeasure (E × E))
      (φ : ℕ → ℕ), StrictMono φ ∧
      (∀ n, (P n).map Prod.fst = μ) ∧
      Tendsto (fun n ↦ rdObjective (ell : ℝ) (P n)) atTop
        (𝓝 (rdInf (ell : ℝ) μ)) ∧
      Q.map Prod.fst = μ ∧ Tendsto (fun n ↦ P (φ n)) atTop (𝓝 Q) ∧
      Tendsto (fun n ↦ productReference (P (φ n))) atTop (𝓝 (productReference Q)) ∧
      (∫⁻ p, ENNReal.ofReal (sqDist p) ∂(Q : Measure (E × E))) ≤
        rdInf (ell : ℝ) μ * ENNReal.ofReal (2 * (ell : ℝ)) ∧
      secondMoment (Q : Measure (E × E)).snd ≤
        2 * secondMoment (μ : Measure E) +
          4 * rdInf (ell : ℝ) μ * ENNReal.ofReal (ell : ℝ) := by
  have hInf : rdInf (ell : ℝ) μ ≠ ∞ :=
    rdInf_ne_top_of_secondMoment_ne_top (ell : ℝ) μ hsecond
  obtain ⟨P, hfst, hcost, hcap⟩ :=
    exists_rd_minimizing_sequence (ell : ℝ) μ hInf
  let B : ℝ≥0 := (secondMoment (μ : Measure E)).toNNReal
  let K : ℝ≥0 := (rdInf (ell : ℝ) μ + 1).toNNReal
  have hKtop : rdInf (ell : ℝ) μ + 1 ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨hInf, ENNReal.one_ne_top⟩
  have hBcoe : (B : ℝ≥0∞) = secondMoment (μ : Measure E) :=
    ENNReal.coe_toNNReal hsecond
  have hKcoe : (K : ℝ≥0∞) = rdInf (ell : ℝ) μ + 1 :=
    ENNReal.coe_toNNReal hKtop
  have hB (n : ℕ) : secondMoment (P n : Measure (E × E)).fst ≤ B := by
    have hfstraw : (P n : Measure (E × E)).fst = (μ : Measure E) :=
      congrArg ProbabilityMeasure.toMeasure (hfst n)
    rw [hfstraw, hBcoe]
  have hK (n : ℕ) : rdObjective (ell : ℝ) (P n) ≤ K := by
    rw [hKcoe]
    exact hcap n
  obtain ⟨Q, φ, hφ, hfstlim, hlim, hreflim, hDQcap, hQsecondcap⟩ :=
    exists_subseq_rd_limit_of_rdObjective_le hell P μ B K hfst hB hK
  have hsharp := lintegral_sqDist_le_two_ell_mul_rdInf_of_tendsto
    (ell := (ell : ℝ)) (by exact_mod_cast hell) μ P hcost hφ hlim
  have hfstraw : (Q : Measure (E × E)).fst = (μ : Measure E) :=
    congrArg ProbabilityMeasure.toMeasure hfstlim
  have hQsecond : secondMoment (Q : Measure (E × E)).snd ≤
      2 * secondMoment (μ : Measure E) +
        4 * rdInf (ell : ℝ) μ * ENNReal.ofReal (ell : ℝ) := by
    calc
      secondMoment (Q : Measure (E × E)).snd ≤
          2 * secondMoment (Q : Measure (E × E)).fst +
            2 * ∫⁻ p, ENNReal.ofReal (sqDist p) ∂(Q : Measure (E × E)) :=
        secondMoment_snd_le_two_mul _
      _ ≤ 2 * secondMoment (μ : Measure E) +
          2 * (rdInf (ell : ℝ) μ * ENNReal.ofReal (2 * (ell : ℝ))) := by
        rw [hfstraw]
        gcongr
      _ = 2 * secondMoment (μ : Measure E) +
          4 * rdInf (ell : ℝ) μ * ENNReal.ofReal (ell : ℝ) := by
        rw [ENNReal.ofReal_mul (show 0 ≤ (2 : ℝ) by norm_num), ENNReal.ofReal_ofNat]
        ring
  exact ⟨P, Q, φ, hφ, hfst, hcost, hfstlim, hlim, hreflim, hsharp, hQsecond⟩

end
end GaussianZ.RD.Attainment
