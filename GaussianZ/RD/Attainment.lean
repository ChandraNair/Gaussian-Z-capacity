import GaussianZ.RD.KLAttainment

/-!
# RD attainment from the varying-reference KL theorem

This file closes the implication left explicit in the public
`RD/AttainmentCompactness.lean`: changing product-of-marginals references are
allowed, and the extracted joint law attains the actual priced RD infimum.
-/

namespace GaussianZ.RD.Attainment

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open InformationTheory
open scoped ENNReal NNReal Topology BoundedContinuousFunction

/-- Mutual information is weakly lower semicontinuous despite the changing
products of marginals. -/
theorem mutualInformation_le_liminf_of_tendsto
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [TopologicalSpace X] [TopologicalSpace Y]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    [TopologicalSpace.PseudoMetrizableSpace X]
    [TopologicalSpace.PseudoMetrizableSpace Y] [BorelSpace X] [BorelSpace Y]
    {P : ℕ → ProbabilityMeasure (X × Y)} {Q : ProbabilityMeasure (X × Y)}
    (hlim : Tendsto P atTop (𝓝 Q)) :
    mutualInformation Q ≤ liminf (fun n ↦ mutualInformation (P n)) atTop := by
  exact klDiv_le_liminf_klDiv_of_tendsto hlim (tendsto_productReference hlim)

/-- Suprema of all strict lower bounds in `ℝ≥0∞`. -/
private lemma iSup_Iio_eq (x : ℝ≥0∞) : (⨆ a : Set.Iio x, (a : ℝ≥0∞)) = x := by
  apply le_antisymm
  · exact iSup_le fun a ↦ le_of_lt a.property
  · rw [le_iSup_iff_forall_lt]
    intro b hb
    obtain ⟨c, hbc, hcx⟩ := exists_between hb
    exact ⟨⟨c, hcx⟩, hbc⟩

/-- Superadditivity of liminf for extended nonnegative reals.  This form does
not discard `∞` and does not require convergence or finite integrals. -/
lemma liminf_add_liminf_le_liminf_add
    {ι : Type*} {L : Filter ι} [L.NeBot] (u v : ι → ℝ≥0∞) :
    liminf u L + liminf v L ≤ liminf (u + v) L := by
  have hbounded (w : ι → ℝ≥0∞) : L.IsBoundedUnder (· ≥ ·) w :=
    ⟨0, Filter.Eventually.of_forall fun i ↦ by simp only [zero_le]⟩
  have add_mono (a : Set.Iio (liminf u L)) (b : Set.Iio (liminf v L)) :
      (a : ℝ≥0∞) + (b : ℝ≥0∞) ≤ liminf (u + v) L := by
    apply le_liminf_of_le (isCoboundedUnder_ge_of_le L (fun _ ↦ le_top))
    filter_upwards [eventually_lt_of_lt_liminf a.property (hbounded u),
      eventually_lt_of_lt_liminf b.property (hbounded v)] with i hai hbi
    exact (add_le_add hai.le hbi.le)
  by_cases hu : liminf u L = 0
  · rw [hu, zero_add]
    exact liminf_le_liminf (Filter.Eventually.of_forall fun i ↦ self_le_add_left (v i) (u i))
      (hbounded v) (isCoboundedUnder_ge_of_le L (fun _ ↦ le_top))
  by_cases hv : liminf v L = 0
  · rw [hv, add_zero]
    exact liminf_le_liminf (Filter.Eventually.of_forall fun i ↦ self_le_add_right (u i) (v i))
      (hbounded u) (isCoboundedUnder_ge_of_le L (fun _ ↦ le_top))
  letI : Nonempty (Set.Iio (liminf u L)) := ⟨⟨0, pos_iff_ne_zero.mpr hu⟩⟩
  letI : Nonempty (Set.Iio (liminf v L)) := ⟨⟨0, pos_iff_ne_zero.mpr hv⟩⟩
  rw [← iSup_Iio_eq (liminf u L), ← iSup_Iio_eq (liminf v L)]
  exact ENNReal.iSup_add_iSup_le add_mono

lemma const_mul_liminf_le_liminf_const_mul
    {ι : Type*} {L : Filter ι} [L.NeBot] (c : ℝ≥0∞) (u : ι → ℝ≥0∞) :
    c * liminf u L ≤ liminf (fun i ↦ c * u i) L := by
  calc
    c * liminf u L = liminf (fun _ : ι ↦ c) L * liminf u L := by rw [liminf_const]
    _ ≤ liminf ((fun _ : ι ↦ c) * u) L := ENNReal.le_liminf_mul
    _ = liminf (fun i ↦ c * u i) L := rfl

/-- The full priced RD objective is lower semicontinuous along a weakly
convergent sequence, with the actual changing product references. -/
theorem rdObjective_le_liminf_of_tendsto
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [BorelSpace E] [SecondCountableTopology E]
    (ell : ℝ) {P : ℕ → ProbabilityMeasure (E × E)} {Q : ProbabilityMeasure (E × E)}
    (hlim : Tendsto P atTop (𝓝 Q)) :
    rdObjective ell Q ≤ liminf (fun n ↦ rdObjective ell (P n)) atTop := by
  let c : ℝ≥0∞ := ENNReal.ofReal (1 / (2 * ell))
  let D : ProbabilityMeasure (E × E) → ℝ≥0∞ := fun R ↦
    ∫⁻ p, ENNReal.ofReal (sqDist p) ∂(R : Measure (E × E))
  have hI := mutualInformation_le_liminf_of_tendsto hlim
  have hD : D Q ≤ liminf (fun n ↦ D (P n)) atTop :=
    lintegral_sqDist_le_liminf_of_tendsto hlim
  have hc : c * D Q ≤ liminf (fun n ↦ c * D (P n)) atTop := by
    apply le_trans _ (const_mul_liminf_le_liminf_const_mul c _)
    gcongr
  change mutualInformation Q + c * D Q ≤
    liminf ((fun n ↦ mutualInformation (P n)) + fun n ↦ c * D (P n)) atTop
  exact (add_le_add hI hc).trans (liminf_add_liminf_le_liminf_add _ _)

/-- Actual attainment of the fixed-first-marginal RD infimum.  Finite input
second moment is the only source-side finiteness assumption. -/
theorem exists_rd_minimizer_of_secondMoment_ne_top
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [BorelSpace E]
    [ProperSpace E] [SecondCountableTopology E]
    {ell : ℝ≥0} (hell : 0 < ell) (μ : ProbabilityMeasure E)
    (hsecond : secondMoment (μ : Measure E) ≠ ∞) :
    ∃ Q : ProbabilityMeasure (E × E),
      Q.map Prod.fst = μ ∧
      rdObjective (ell : ℝ) Q = rdInf (ell : ℝ) μ ∧
      mutualInformation Q ≠ ∞ ∧
      secondMoment (Q : Measure (E × E)).snd ≠ ∞ ∧
      secondMoment (Q : Measure (E × E)).snd ≤
        2 * secondMoment (μ : Measure E) +
          4 * rdInf (ell : ℝ) μ * ENNReal.ofReal (ell : ℝ) := by
  have hInf : rdInf (ell : ℝ) μ ≠ ∞ :=
    rdInf_ne_top_of_secondMoment_ne_top (ell : ℝ) μ hsecond
  obtain ⟨P, Q, φ, hφ, hfst, hcost, hfstlim, hlim, hreflim, hD, hQsecond⟩ :=
    exists_rd_limit_candidate_of_secondMoment_ne_top hell μ hsecond
  have hcostsub : Tendsto (fun n ↦ rdObjective (ell : ℝ) (P (φ n))) atTop
      (𝓝 (rdInf (ell : ℝ) μ)) := by
    simpa only [Function.comp_def] using hcost.comp hφ.tendsto_atTop
  have hobj : rdObjective (ell : ℝ) Q ≤ rdInf (ell : ℝ) μ := by
    rw [← hcostsub.liminf_eq]
    exact rdObjective_le_liminf_of_tendsto (ell : ℝ) hlim
  have hlower : rdInf (ell : ℝ) μ ≤ rdObjective (ell : ℝ) Q :=
    rdInf_le_rdObjective (ell : ℝ) μ hfstlim
  have heq : rdObjective (ell : ℝ) Q = rdInf (ell : ℝ) μ :=
    le_antisymm hobj hlower
  have hMI : mutualInformation Q ≠ ∞ := by
    apply ne_top_of_le_ne_top hInf
    calc
      mutualInformation Q ≤ rdObjective (ell : ℝ) Q := self_le_add_right _ _
      _ = rdInf (ell : ℝ) μ := heq
  have hfiniteBound : 2 * secondMoment (μ : Measure E) +
      4 * rdInf (ell : ℝ) μ * ENNReal.ofReal (ell : ℝ) ≠ ∞ := by
    apply ENNReal.add_ne_top.mpr
    constructor
    · exact ENNReal.mul_ne_top (by norm_num) hsecond
    · exact ENNReal.mul_ne_top
        (ENNReal.mul_ne_top (by norm_num) hInf) ENNReal.ofReal_ne_top
  have hQne : secondMoment (Q : Measure (E × E)).snd ≠ ∞ :=
    ne_top_of_le_ne_top hfiniteBound hQsecond
  exact ⟨Q, hfstlim, heq, hMI, hQne, hQsecond⟩

/-- A subsingleton probability space has zero second moment. -/
lemma secondMoment_eq_zero_of_subsingleton
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [BorelSpace E]
    [Subsingleton E] (μ : Measure E) : secondMoment μ = 0 := by
  unfold secondMoment
  have hzero : (fun x : E ↦ ‖x‖ₑ ^ 2) = fun _ ↦ 0 := by
    funext x
    rw [Subsingleton.elim x 0]
    simp
  rw [hzero, lintegral_zero]

/-- Degenerate/singleton case: attainment applies with the finite-moment
hypothesis discharged explicitly. -/
theorem exists_rd_minimizer_of_subsingleton
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [BorelSpace E]
    [ProperSpace E] [SecondCountableTopology E] [Subsingleton E]
    {ell : ℝ≥0} (hell : 0 < ell) (μ : ProbabilityMeasure E) :
    ∃ Q : ProbabilityMeasure (E × E),
      Q.map Prod.fst = μ ∧
      rdObjective (ell : ℝ) Q = rdInf (ell : ℝ) μ ∧
      mutualInformation Q = 0 := by
  have hsecond : secondMoment (μ : Measure E) ≠ ∞ := by
    rw [secondMoment_eq_zero_of_subsingleton]
    exact ENNReal.zero_ne_top
  obtain ⟨Q, hfst, heq, hMI, hQne, hsecondQ⟩ :=
    exists_rd_minimizer_of_secondMoment_ne_top hell μ hsecond
  refine ⟨Q, hfst, heq, ?_⟩
  have hprod : productReference Q = Q := by
    apply ProbabilityMeasure.toMeasure_injective
    apply Measure.ext
    intro A hA
    by_cases hne : A.Nonempty
    · obtain ⟨a, ha⟩ := hne
      have hAuniv : A = Set.univ := by
        apply Set.eq_univ_iff_forall.mpr
        intro x
        rwa [Subsingleton.elim a x] at ha
      rw [hAuniv]
      simp
    · have hAempty : A = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      rw [hAempty]
      simp
  rw [mutualInformation, hprod, klDiv_self]

end
end GaussianZ.RD.Attainment

#print axioms GaussianZ.RD.Attainment.mutualInformation_le_liminf_of_tendsto
#print axioms GaussianZ.RD.Attainment.liminf_add_liminf_le_liminf_add
#print axioms GaussianZ.RD.Attainment.rdObjective_le_liminf_of_tendsto
#print axioms GaussianZ.RD.Attainment.exists_rd_minimizer_of_secondMoment_ne_top
#print axioms GaussianZ.RD.Attainment.exists_rd_minimizer_of_subsingleton
