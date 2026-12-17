import GaussianZ.Analysis.OUGibbs

/-!
# Bounded-test variational machinery for KL divergence

This module proves the bounded-test Gibbs inequality, convergence of a test score
against two weakly convergent probability measures, and joint lower
semicontinuity of KL conditional on the bounded-continuous variational
characterization. The final assumption is kept explicit: proving that
characterization is a separate analytic task and is not hidden in a Lean axiom.
-/

namespace GaussianZ.RD.Variational

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real
open scoped BoundedContinuousFunction ENNReal Topology
open InformationTheory

variable {α : Type*} [MeasurableSpace α] [TopologicalSpace α] [OpensMeasurableSpace α]

/-- The Donsker--Varadhan score attached to one real-valued test. -/
def testScore (μ ν : Measure α) (g : α → ℝ) : ℝ :=
  (∫ x, g x ∂μ) - Real.log (∫ x, Real.exp (g x) ∂ν)

lemma integrable_bcf (μ : Measure α) [IsProbabilityMeasure μ] (g : α →ᵇ ℝ) :
    Integrable (fun x ↦ g x) μ := by
  apply Integrable.of_bound g.continuous.aestronglyMeasurable ‖g‖
  exact ae_of_all μ (g.norm_coe_le_norm)

lemma integrable_exp_bcf (μ : Measure α) [IsProbabilityMeasure μ] (g : α →ᵇ ℝ) :
    Integrable (fun x ↦ Real.exp (g x)) μ := by
  apply Integrable.of_bound
    (Real.continuous_exp.comp_aestronglyMeasurable g.continuous.aestronglyMeasurable)
    (Real.exp ‖g‖)
  exact ae_of_all μ (fun x ↦ by
    simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using
      Real.exp_le_exp.mpr (g.apply_le_norm x))

/-- Every bounded continuous test gives a lower bound for genuine KL divergence.
The wrapper changes only the presentation and sends an infinite KL divergence to `0`
under `ofReal`, never in the other direction. -/
lemma testScore_le_klDiv (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (g : α →ᵇ ℝ) :
    ENNReal.ofReal (testScore μ ν g) ≤ InformationTheory.klDiv μ ν := by
  by_cases htop : InformationTheory.klDiv μ ν = ∞
  · simp [htop]
  have hfin := InformationTheory.klDiv_ne_top_iff.mp htop
  rw [← ENNReal.ofReal_toReal htop]
  apply ENNReal.ofReal_le_ofReal
  exact GaussianZ.OUModel.integral_sub_log_integral_exp_le_toReal_klDiv g
    hfin.1 hfin.2 (integrable_exp_bcf ν g) (integrable_bcf μ g)

omit [MeasurableSpace α] [OpensMeasurableSpace α] in
/-- A bounded continuous exponential of a bounded continuous test. -/
def expBCF (g : α →ᵇ ℝ) : α →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨fun x ↦ Real.exp (g x),
    Real.continuous_exp.comp g.continuous⟩ (2 * Real.exp ‖g‖)
    (fun x y ↦ by
      apply BoundedContinuousFunction.dist_le_two_norm'
      intro z
      change |Real.exp (g z)| ≤ Real.exp ‖g‖
      rw [abs_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (g.apply_le_norm z))

@[simp] lemma expBCF_apply (g : α →ᵇ ℝ) (x : α) : expBCF g x = Real.exp (g x) := rfl

/-- Weak convergence of probability measures gives convergence of every test score. -/
theorem tendsto_testScore {ι : Type*} {L : Filter ι}
    {μ ν : ι → ProbabilityMeasure α} {μ₀ ν₀ : ProbabilityMeasure α}
    (hμ : Tendsto μ L (𝓝 μ₀)) (hν : Tendsto ν L (𝓝 ν₀)) (g : α →ᵇ ℝ) :
    Tendsto (fun i ↦ testScore (μ i : Measure α) (ν i : Measure α) g) L
      (𝓝 (testScore (μ₀ : Measure α) (ν₀ : Measure α) g)) := by
  have hm := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ g
  have hen := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν (expBCF g)
  change Tendsto (fun i ↦ ∫ x, Real.exp (g x) ∂(ν i : Measure α)) L
    (𝓝 (∫ x, Real.exp (g x) ∂(ν₀ : Measure α))) at hen
  have hpos : 0 < ∫ x, Real.exp (g x) ∂(ν₀ : Measure α) :=
    integral_exp_pos (integrable_exp_bcf _ g)
  exact hm.sub ((Real.continuousAt_log hpos.ne').tendsto.comp hen)

/-- A bounded-continuous variational characterization supplies joint lower
semicontinuity of KL divergence against two changing reference laws. -/
theorem klDiv_le_liminf_of_variationalBound {ι : Type*} {L : Filter ι} [NeBot L]
    {μ ν : ι → ProbabilityMeasure α} {μ₀ ν₀ : ProbabilityMeasure α}
    (hμ : Tendsto μ L (𝓝 μ₀)) (hν : Tendsto ν L (𝓝 ν₀))
    (hvariational : ∀ c : ℝ≥0∞, c < InformationTheory.klDiv (μ₀ : Measure α)
        (ν₀ : Measure α) →
      ∃ g : α →ᵇ ℝ, c ≤ ENNReal.ofReal (testScore (μ₀ : Measure α) (ν₀ : Measure α) g)) :
    InformationTheory.klDiv (μ₀ : Measure α) (ν₀ : Measure α) ≤
      liminf (fun i ↦ InformationTheory.klDiv (μ i : Measure α) (ν i : Measure α)) L := by
  by_contra hnot
  have hlt : liminf (fun i ↦ InformationTheory.klDiv (μ i : Measure α)
      (ν i : Measure α)) L < InformationTheory.klDiv (μ₀ : Measure α) (ν₀ : Measure α) :=
    lt_of_not_ge hnot
  obtain ⟨c, hlimc, hdc⟩ := exists_between hlt
  obtain ⟨g, hg⟩ := hvariational c hdc
  have hgc : liminf (fun i ↦ InformationTheory.klDiv (μ i : Measure α) (ν i : Measure α)) L <
      ENNReal.ofReal (testScore (μ₀ : Measure α) (ν₀ : Measure α) g) :=
    hlimc.trans_le hg
  have htend : Tendsto (fun i ↦ ENNReal.ofReal
      (testScore (μ i : Measure α) (ν i : Measure α) g)) L
      (𝓝 (ENNReal.ofReal (testScore (μ₀ : Measure α) (ν₀ : Measure α) g))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_testScore hμ hν g)
  obtain ⟨b, hbLim, hbg⟩ := exists_between hgc
  have hlater : ∀ᶠ i in L, b < ENNReal.ofReal
      (testScore (μ i : Measure α) (ν i : Measure α) g) :=
    htend.eventually (lt_mem_nhds hbg)
  have hb : b ≤ liminf (fun i ↦ ENNReal.ofReal
      (testScore (μ i : Measure α) (ν i : Measure α) g)) L :=
    (le_liminf_iff).2 (fun a ha ↦ hlater.mono (fun i hi ↦ ha.trans hi))
  have hcomp := liminf_le_liminf (f := L) (Eventually.of_forall fun i ↦
    testScore_le_klDiv (μ i : Measure α) (ν i : Measure α) g)
  exact (not_le_of_gt hbLim) (hb.trans hcomp)


end
end GaussianZ.RD.Variational

#print axioms GaussianZ.RD.Variational.integrable_bcf
#print axioms GaussianZ.RD.Variational.integrable_exp_bcf
#print axioms GaussianZ.RD.Variational.testScore_le_klDiv
#print axioms GaussianZ.RD.Variational.tendsto_testScore
#print axioms GaussianZ.RD.Variational.klDiv_le_liminf_of_variationalBound
