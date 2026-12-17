import GaussianZ.RD.OriginalMinimizer
import GaussianZ.RD.Attainment

/-!
# Attained original forward Gibbs theorem

This file combines the independently rebuilt varying-reference attainment
chain with the original-minimizer forward-Gibbs identification.  The source
assumption is exactly finite input second moment; attainment supplies the
actual minimizer and its output-moment bound.
-/

namespace GaussianZ.RD.Forward

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open InformationTheory
open scoped ENNReal NNReal InnerProductSpace Topology

variable {ι : Type*} [Fintype ι]

/-- Extended finite second moment is equivalent here to genuine real
`square` integrability. -/
lemma integrable_norm_sq_of_secondMoment_ne_top
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [BorelSpace E]
    [SecondCountableTopology E]
    (ρ : Measure E) (hsecond : RD.Attainment.secondMoment ρ ≠ ∞) :
    Integrable (fun x : E ↦ ‖x‖ ^ 2) ρ := by
  have hlin : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂ρ) ≠ ∞ := by
    unfold RD.Attainment.secondMoment at hsecond
    rw [show (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂ρ) = ∫⁻ x, ‖x‖ₑ ^ 2 ∂ρ from ?_]
    · exact hsecond
    · apply lintegral_congr
      intro x
      rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  exact (lintegral_ofReal_ne_top_iff_integrable
    (show Continuous (fun x : E ↦ ‖x‖ ^ 2) by fun_prop).aestronglyMeasurable
    (ae_of_all _ fun _ ↦ by positivity)).mp hlin

/-- **Complete original-minimizer forward-Gibbs package from the raw input
second moment.**  An actual RD minimizer exists, is the normalized Gaussian
cloud at its own output law, has that output as the cloud fixed point, and is
optimal against every atom-mixture cloud trial. -/
theorem exists_original_minimizer_forwardGibbs_of_secondMoment
    (μP : ProbabilityMeasure (EuclideanSpace ℝ ι))
    {ell : ℝ≥0} (hell : 0 < ell)
    (hsecond : RD.Attainment.secondMoment
      (μP : Measure (EuclideanSpace ℝ ι)) ≠ ∞) :
    ∃ Q : ProbabilityMeasure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι),
      Q.map Prod.fst = μP ∧
      RD.Attainment.rdObjective (ell : ℝ) Q = RD.Attainment.rdInf (ell : ℝ) μP ∧
      RD.Attainment.mutualInformation Q ≠ ∞ ∧
      let μ : Measure (EuclideanSpace ℝ ι) := μP
      let ξ : Measure (EuclideanSpace ℝ ι) :=
        (Q : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)).snd
      (∀ᵐ y ∂μ, (Q : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)).condKernel y =
        cloudKernel ξ (gaussianWeight (ell : ℝ)) y) ∧
      (Q : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) =
        μ ⊗ₘ cloudKernel ξ (gaussianWeight (ell : ℝ)) ∧
      cloudOutput μ ξ (gaussianWeight (ell : ℝ)) = ξ ∧
      (∀ (j : EuclideanSpace ℝ ι) (n : ℕ),
        cloudTrialObjective μ ξ (ell : ℝ) ≤
          cloudTrialObjective μ (atomMixture ξ (variationEps n) j) (ell : ℝ)) ∧
      (∀ j : EuclideanSpace ℝ ι,
        (∫⁻ y, normalizedCloudDensity ξ (gaussianWeight (ell : ℝ)) y j ∂μ) ≤ 1) ∧
      ∀ (q t : EuclideanSpace ℝ ι),
        (∫⁻ y, ENNReal.ofReal (Real.exp (⟪t, y - q⟫_ℝ))
          ∂(backwardCloudMeasure μ ξ (gaussianWeight (ell : ℝ)) q)) ≤
            ENNReal.ofReal (Real.exp ((ell : ℝ) * ‖t‖ ^ 2 / 2)) := by
  have hInf : RD.Attainment.rdInf (ell : ℝ) μP ≠ ∞ :=
    RD.Attainment.rdInf_ne_top_of_secondMoment_ne_top (ell : ℝ) μP hsecond
  obtain ⟨Q, hfst, hmin, hMI, hQsecondtop, hQsecond⟩ :=
    RD.Attainment.exists_rd_minimizer_of_secondMoment_ne_top hell μP hsecond
  have hμ : Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2)
      (μP : Measure (EuclideanSpace ℝ ι)) :=
    integrable_norm_sq_of_secondMoment_ne_top (μP : Measure (EuclideanSpace ℝ ι)) hsecond
  have hξ : Integrable (fun q : EuclideanSpace ℝ ι ↦ ‖q‖ ^ 2)
      (Q : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)).snd :=
    integrable_norm_sq_of_secondMoment_ne_top _ hQsecondtop
  have hellR : 0 < (ell : ℝ) := by exact_mod_cast hell
  obtain ⟨hker, hjoint, hself⟩ := original_minimizer_eq_gaussianCloud
    Q μP (ell : ℝ) hellR hfst hmin hInf hμ hξ
  have hopt := original_minimizer_cloudTrial_optimality
    Q μP (ell : ℝ) hellR hfst hmin hInf hμ hξ
  have hall := original_minimizer_all_actions
    Q μP (ell : ℝ) hellR hfst hmin hInf hμ hξ
  have hmgf := original_minimizer_backward_mgf
    Q μP (ell : ℝ) hellR hfst hmin hInf hμ hξ
  exact ⟨Q, hfst, hmin, hMI, hker, hjoint, hself, hopt, hall, hmgf⟩

/-- Zero-coordinate degeneration: no finite-second-moment side condition is
needed because the singleton Euclidean space has zero second moment. -/
theorem exists_original_minimizer_forwardGibbs_empty
    (μP : ProbabilityMeasure (EuclideanSpace ℝ Empty))
    {ell : ℝ≥0} (hell : 0 < ell) :
    ∃ Q : ProbabilityMeasure (EuclideanSpace ℝ Empty × EuclideanSpace ℝ Empty),
      Q.map Prod.fst = μP ∧
      RD.Attainment.rdObjective (ell : ℝ) Q = RD.Attainment.rdInf (ell : ℝ) μP ∧
      (Q : Measure (EuclideanSpace ℝ Empty × EuclideanSpace ℝ Empty)) =
        (μP : Measure (EuclideanSpace ℝ Empty)) ⊗ₘ
          cloudKernel (Q : Measure (EuclideanSpace ℝ Empty × EuclideanSpace ℝ Empty)).snd
            (gaussianWeight (ell : ℝ)) ∧
      cloudOutput (μP : Measure (EuclideanSpace ℝ Empty))
        (Q : Measure (EuclideanSpace ℝ Empty × EuclideanSpace ℝ Empty)).snd
          (gaussianWeight (ell : ℝ)) =
        (Q : Measure (EuclideanSpace ℝ Empty × EuclideanSpace ℝ Empty)).snd := by
  have hsecond : RD.Attainment.secondMoment
      (μP : Measure (EuclideanSpace ℝ Empty)) ≠ ∞ := by
    rw [RD.Attainment.secondMoment_eq_zero_of_subsingleton]
    exact ENNReal.zero_ne_top
  obtain ⟨Q, hfst, hmin, hMI, hker, hjoint, hself, hopt, hall, hmgf⟩ :=
    exists_original_minimizer_forwardGibbs_of_secondMoment μP hell hsecond
  exact ⟨Q, hfst, hmin, hjoint, hself⟩

end
end GaussianZ.RD.Forward

#print axioms GaussianZ.RD.Attainment.klDiv_le_liminf_klDiv_of_tendsto_filter
#print axioms GaussianZ.RD.Attainment.exists_rd_minimizer_of_secondMoment_ne_top
#print axioms GaussianZ.RD.Forward.integrable_norm_sq_of_secondMoment_ne_top
#print axioms GaussianZ.RD.Forward.exists_original_minimizer_forwardGibbs_of_secondMoment
#print axioms GaussianZ.RD.Forward.exists_original_minimizer_forwardGibbs_empty
