import Mathlib

/-!
# Average-power AWGN ingredients

The statements here distinguish actual probability/moment hypotheses from the
remaining channel-entropy and coding inputs.  No coding predicate or scalar
alias for mutual information is introduced.
-/

namespace GaussianZ.PointwisePower

noncomputable section

open Real MeasureTheory Set ProbabilityTheory Filter
open scoped ENNReal NNReal BigOperators Topology

/-- A standard-Gaussian random variable has unit second moment. -/
theorem integral_sq_of_map_eq_standardGaussian
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    {Z : Ω → ℝ} (hZm : Measurable Z) (hZlaw : ν.map Z = gaussianReal 0 1) :
    ∫ ω, (Z ω) ^ 2 ∂ν = 1 := by
  have hmap := integral_map (μ := ν) (φ := Z) hZm.aemeasurable
    (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
  rw [hZlaw] at hmap
  have hG : MemLp (fun x : ℝ ↦ x) 2 (gaussianReal 0 1) := IsGaussian.memLp_two_id
  have hvar := variance_eq_sub hG
  simp only [variance_fun_id_gaussianReal, integral_id_gaussianReal, NNReal.coe_one] at hvar
  rw [← hmap]
  simpa using hvar.symm

/-- A standard-Gaussian random variable has zero mean. -/
theorem integral_of_map_eq_standardGaussian
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    {Z : Ω → ℝ} (hZm : Measurable Z) (hZlaw : ν.map Z = gaussianReal 0 1) :
    ∫ ω, Z ω ∂ν = 0 := by
  have hmap := integral_map (μ := ν) (φ := Z) hZm.aemeasurable
    (f := fun x : ℝ ↦ x) (by fun_prop)
  rw [hZlaw] at hmap
  simpa using hmap.symm

/-- The exact output second moment for a scalar unit-noise AWGN trial.  The
input need not be centered; independence, not a variance shortcut, makes the
cross term vanish. -/
theorem second_moment_add_standardGaussian
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    {X Z : Ω → ℝ} (_hXm : Measurable X) (hZm : Measurable Z)
    (hXZ : IndepFun X Z ν) (hX2 : MemLp X 2 ν)
    (hZlaw : ν.map Z = gaussianReal 0 1) :
    ∫ ω, (X ω + Z ω) ^ 2 ∂ν = (∫ ω, (X ω) ^ 2 ∂ν) + 1 := by
  have hZ2 : MemLp Z 2 ν := by
    have hmp : MeasurePreserving Z ν (gaussianReal 0 1) := ⟨hZm, hZlaw⟩
    have hc := IsGaussian.memLp_two_id.comp_measurePreserving hmp
    simpa [Function.comp_def, id] using hc
  have hmeanZ : ∫ ω, Z ω ∂ν = 0 :=
    integral_of_map_eq_standardGaussian ν hZm hZlaw
  have hsqZ : ∫ ω, (Z ω) ^ 2 ∂ν = 1 :=
    integral_sq_of_map_eq_standardGaussian ν hZm hZlaw
  have hcross : ∫ ω, X ω * Z ω ∂ν = 0 := by
    rw [hXZ.integral_fun_mul_eq_mul_integral hX2.aestronglyMeasurable
      hZ2.aestronglyMeasurable, hmeanZ, mul_zero]
  have hXX : Integrable (fun ω ↦ (X ω) ^ 2) ν := hX2.integrable_sq
  have hZZ : Integrable (fun ω ↦ (Z ω) ^ 2) ν := hZ2.integrable_sq
  have hprod : Integrable (fun ω ↦ X ω * Z ω) ν := hX2.integrable_mul hZ2
  have htwoprod : Integrable (fun ω ↦ 2 * (X ω * Z ω)) ν := hprod.const_mul 2
  have hpoint : (fun ω ↦ (X ω + Z ω) ^ 2) =
      fun ω ↦ (X ω) ^ 2 + 2 * (X ω * Z ω) + (Z ω) ^ 2 := by
    funext ω
    ring
  rw [hpoint]
  have hsplit₁ := integral_add (hXX.add htwoprod) hZZ
  have hsplit₂ := integral_add hXX htwoprod
  simp only [Pi.add_apply] at hsplit₁ hsplit₂
  rw [hsplit₁, hsplit₂, integral_const_mul, hcross, hsqZ]
  ring

/-- Vector/block version of the second-moment identity.  Independence makes
the inner-product cross term vanish; no coordinate independence is assumed. -/
theorem second_moment_add_independent_zeroMean
    {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (ν : Measure Ω) [IsProbabilityMeasure ν] {X Z : Ω → E}
    (hXZ : IndepFun X Z ν) (hX2 : MemLp X 2 ν) (hZ2 : MemLp Z 2 ν)
    (hZmean : ∫ ω, Z ω ∂ν = 0) :
    ∫ ω, ‖X ω + Z ω‖ ^ 2 ∂ν =
      (∫ ω, ‖X ω‖ ^ 2 ∂ν) + ∫ ω, ‖Z ω‖ ^ 2 ∂ν := by
  have hX : Integrable X ν := hX2.integrable (by norm_num)
  have hZ : Integrable Z ν := hZ2.integrable (by norm_num)
  have hinner : Integrable (fun ω ↦ (innerSL ℝ) (X ω) (Z ω)) ν :=
    hXZ.integrable_bilin hX hZ (innerSL ℝ)
  have hinner0 : ∫ ω, (innerSL ℝ) (X ω) (Z ω) ∂ν = 0 := by
    rw [hXZ.integral_bilin hX hZ (innerSL ℝ), hZmean]
    simp
  have hXX : Integrable (fun ω ↦ ‖X ω‖ ^ 2) ν :=
    hX2.integrable_norm_pow (by norm_num)
  have hZZ : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) ν :=
    hZ2.integrable_norm_pow (by norm_num)
  have htwo : Integrable (fun ω ↦ 2 * (innerSL ℝ) (X ω) (Z ω)) ν :=
    hinner.const_mul 2
  have hpoint : (fun ω ↦ ‖X ω + Z ω‖ ^ 2) =
      fun ω ↦ ‖X ω‖ ^ 2 + 2 * (innerSL ℝ) (X ω) (Z ω) + ‖Z ω‖ ^ 2 := by
    funext ω
    exact norm_add_sq_real (X ω) (Z ω)
  rw [hpoint]
  have hsplit₁ := integral_add (hXX.add htwo) hZZ
  have hsplit₂ := integral_add hXX htwo
  simp only [Pi.add_apply] at hsplit₁ hsplit₂
  rw [hsplit₁, hsplit₂, integral_const_mul, hinner0]
  ring

/-- Concave Jensen for fiberwise AWGN bounds.  A uniform budget is needed only
after averaging: individual fibers may use their own `p u`. -/
theorem average_awgn_bound_of_fiberwise
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    {I p : Ω → ℝ} {P : ℝ}
    (hI : Integrable I ν) (hp : Integrable p ν)
    (hlog : Integrable (fun u ↦ Real.log (1 + p u)) ν)
    (hp0 : ∀ᵐ u ∂ν, 0 ≤ p u)
    (hfiber : ∀ᵐ u ∂ν, I u ≤ (1 / 2 : ℝ) * Real.log (1 + p u))
    (hpower : ∫ u, p u ∂ν ≤ P) :
    ∫ u, I u ∂ν ≤ (1 / 2 : ℝ) * Real.log (1 + P) := by
  have hIc : Integrable (fun u ↦ (1 / 2 : ℝ) * Real.log (1 + p u)) ν :=
    hlog.const_mul _
  have hfirst : ∫ u, I u ∂ν ≤
      (1 / 2 : ℝ) * ∫ u, Real.log (1 + p u) ∂ν := by
    have hm := integral_mono_ae hI hIc hfiber
    rw [integral_const_mul] at hm
    exact hm
  have hshift : Integrable (fun u ↦ 1 + p u) ν := (integrable_const 1).add hp
  have hmem : ∀ᵐ u ∂ν, (1 + p u) ∈ Set.Ici (1 : ℝ) := by
    filter_upwards [hp0] with u hu
    exact le_add_of_nonneg_right hu
  have hsubset : Set.Ici (1 : ℝ) ⊆ Set.Ioi (0 : ℝ) := by
    intro x hx
    change 1 ≤ x at hx
    exact lt_of_lt_of_le zero_lt_one hx
  have hlogcont : ContinuousOn Real.log (Set.Ici (1 : ℝ)) := by
    apply Real.continuousOn_log.mono
    intro x hx
    exact ne_of_gt (hsubset hx)
  have hJ : ∫ u, Real.log (1 + p u) ∂ν ≤ Real.log (∫ u, (1 + p u) ∂ν) := by
    exact (strictConcaveOn_log_Ioi.concaveOn.subset hsubset (convex_Ici 1)).le_map_integral
      hlogcont isClosed_Ici hmem hshift (by simpa [Function.comp_def] using hlog)
  have hpint0 : 0 ≤ ∫ u, p u ∂ν := integral_nonneg_of_ae hp0
  have hintpos : (0 : ℝ) < 1 + ∫ u, p u ∂ν := by linarith
  have hmean : 1 + ∫ u, p u ∂ν ≤ 1 + P := by linarith
  have hlogmono : Real.log (1 + ∫ u, p u ∂ν) ≤ Real.log (1 + P) :=
    Real.log_le_log hintpos hmean
  have hmean_eval : (∫ u, (1 + p u) ∂ν) = 1 + ∫ u, p u ∂ν := by
    rw [integral_add (integrable_const 1) hp]
    simp
  rw [hmean_eval] at hJ
  linarith

end
end GaussianZ.PointwisePower

#print axioms GaussianZ.PointwisePower.integral_sq_of_map_eq_standardGaussian
#print axioms GaussianZ.PointwisePower.integral_of_map_eq_standardGaussian
#print axioms GaussianZ.PointwisePower.second_moment_add_standardGaussian
#print axioms GaussianZ.PointwisePower.second_moment_add_independent_zeroMean
#print axioms GaussianZ.PointwisePower.average_awgn_bound_of_fiberwise
