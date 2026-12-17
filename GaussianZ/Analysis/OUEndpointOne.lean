import GaussianZ.Analysis.FiniteFisherEndpoint
import GaussianZ.Analysis.OUDataProcessing
import GaussianZ.Analysis.OUEndpoints
import GaussianZ.RD.KLAttainment

/-!
# The OU endpoint at `z = 1`

The explicit product coupling gives weak convergence without moment assumptions.
Joint weak lower semicontinuity of KL and OU data processing then give the exact
entropy endpoint whenever the original KL is finite.
-/

namespace GaussianZ.OUModel

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set
open scoped ENNReal NNReal RealInnerProductSpace Topology BoundedContinuousFunction

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The OU output law packaged with its genuine probability-measure structure. -/
def ouProbabilityLaw (μ : Measure E) [IsProbabilityMeasure μ] (z : ℝ) :
    ProbabilityMeasure E := by
  letI : IsProbabilityMeasure (ouLaw μ z) := by
    unfold ouLaw
    infer_instance
  exact (ouLaw μ z).toProbabilityMeasure

@[simp] theorem coe_ouProbabilityLaw (μ : Measure E) [IsProbabilityMeasure μ]
    (z : ℝ) : (ouProbabilityLaw μ z : Measure E) = ouLaw μ z := rfl

lemma tendsto_ouMap_one_left (z : ℝ) (p : E × E) :
    Tendsto (fun w : ℝ ↦ ouMap w p) (𝓝[<] z) (𝓝 (ouMap z p)) := by
  have hw : Tendsto (fun w : ℝ ↦ w) (𝓝[<] z) (𝓝 z) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hs : Tendsto (fun w : ℝ ↦ Real.sqrt w) (𝓝[<] z)
      (𝓝 (Real.sqrt z)) := (Real.continuous_sqrt.tendsto z).comp hw
  have ht : Tendsto (fun w : ℝ ↦ Real.sqrt (1 - w)) (𝓝[<] z)
      (𝓝 (Real.sqrt (1 - z))) :=
    (Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.sub hw)
  simpa only [ouMap] using (hs.smul_const p.1).add (ht.smul_const p.2)

/-- **Genuine weak convergence at the identity endpoint of the OU channel.**
Only the probability-measure assumption is used. -/
theorem tendsto_ouProbabilityLaw_one_left (μ : Measure E) [IsProbabilityMeasure μ] :
    Tendsto (ouProbabilityLaw μ) (𝓝[<] (1 : ℝ)) (𝓝 μ.toProbabilityMeasure) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  change Tendsto (fun z : ℝ ↦ ∫ x, f x ∂(ouLaw μ z)) (𝓝[<] (1 : ℝ))
    (𝓝 (∫ x, f x ∂μ))
  have hend : (∫ p : E × E, f (ouMap 1 p) ∂(μ.prod (stdGaussian E))) =
      ∫ x, f x ∂μ := by
    calc
      (∫ p : E × E, f (ouMap 1 p) ∂(μ.prod (stdGaussian E))) =
          ∫ x, f x ∂((μ.prod (stdGaussian E)).map (ouMap 1)) :=
        (integral_map (measurable_ouMap 1).aemeasurable
          f.continuous.aestronglyMeasurable).symm
      _ = ∫ x, f x ∂μ := by
        have h := ouLaw_one (E := E) μ
        unfold ouLaw at h
        rw [h]
  rw [← hend]
  simp_rw [ouLaw, integral_map (measurable_ouMap _).aemeasurable
    f.continuous.aestronglyMeasurable]
  refine tendsto_integral_filter_of_dominated_convergence
    (μ := μ.prod (stdGaussian E)) (l := 𝓝[<] (1 : ℝ)) (G := ℝ)
    (fun _ : E × E ↦ ‖f‖) (.of_forall fun z ↦ ?_) (.of_forall fun z ↦ ?_)
    (integrable_const (μ := μ.prod (stdGaussian E)) _) (.of_forall fun p ↦ ?_)
  · have hcont : Continuous (ouMap z : E × E → E) := by
      unfold ouMap
      fun_prop
    exact (f.continuous.comp hcont).aestronglyMeasurable
  · exact .of_forall fun p ↦ f.norm_coe_le_norm _
  · exact f.continuous.continuousAt.tendsto.comp (tendsto_ouMap_one_left 1 p)

/-- KL is continuous at the large-`z` OU endpoint whenever its original value
is finite. This is an extended-nonnegative-real statement, before `toReal`. -/
theorem tendsto_klDiv_ouLaw_one_left (μ : Measure E) [IsProbabilityMeasure μ] :
    Tendsto (fun z ↦ klDiv (ouLaw μ z) (stdGaussian E)) (𝓝[<] (1 : ℝ))
      (𝓝 (klDiv μ (stdGaussian E))) := by
  have hlsc : klDiv μ (stdGaussian E) ≤
      liminf (fun z ↦ klDiv (ouLaw μ z) (stdGaussian E)) (𝓝[<] (1 : ℝ)) := by
    have h := GaussianZ.RD.Attainment.klDiv_le_liminf_klDiv_of_tendsto_filter
      (tendsto_ouProbabilityLaw_one_left μ)
      (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (stdGaussian E).toProbabilityMeasure)
        (𝓝[<] (1 : ℝ)) (𝓝 (stdGaussian E).toProbabilityMeasure))
    simpa only [Measure.coe_toProbabilityMeasure, coe_ouProbabilityLaw] using h
  have hupper : ∀ᶠ z : ℝ in 𝓝[<] (1 : ℝ),
      klDiv (ouLaw μ z) (stdGaussian E) ≤ klDiv μ (stdGaussian E) := by
    filter_upwards [self_mem_nhdsWithin,
      (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1)
        (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))] with z hz1 hz0
    exact klDiv_ouLaw_le μ z hz0.le hz1.le
  have hsup : limsup (fun z ↦ klDiv (ouLaw μ z) (stdGaussian E))
      (𝓝[<] (1 : ℝ)) ≤ klDiv μ (stdGaussian E) :=
    limsup_le_of_le (by isBoundedDefault) hupper
  exact tendsto_of_le_liminf_of_limsup_le hlsc hsup

/-- The genuine real-valued OU deficit converges to its original value as
`z` approaches one from the interior. -/
theorem tendsto_ouDeficit_one_left (μ : Measure E) [IsProbabilityMeasure μ]
    (hD : klDiv μ (stdGaussian E) ≠ ∞) :
    Tendsto (ouDeficit μ) (𝓝[<] (1 : ℝ)) (𝓝 (ouDeficit μ 1)) := by
  rw [ouDeficit_one]
  exact (ENNReal.tendsto_toReal hD).comp (tendsto_klDiv_ouLaw_one_left μ)

/-- In the frozen smooth finite-relative-Fisher setting the entropy endpoint
holds with no extra moment, MGF, or finite-KL premise. -/
theorem tendsto_ouDeficit_one_left_smoothFiniteRelativeFisher
    (μ : Measure E) [IsProbabilityMeasure μ]
    (h : SmoothFiniteRelativeFisherSetting μ) :
    Tendsto (ouDeficit μ) (𝓝[<] (1 : ℝ)) (𝓝 (ouDeficit μ 1)) :=
  tendsto_ouDeficit_one_left μ
    (klDiv_stdGaussian_ne_top_smoothFiniteRelativeFisher μ h)

end
end GaussianZ.OUModel

#print axioms GaussianZ.OUModel.ouProbabilityLaw
#print axioms GaussianZ.OUModel.tendsto_ouMap_one_left
#print axioms GaussianZ.OUModel.tendsto_ouProbabilityLaw_one_left
#print axioms GaussianZ.OUModel.tendsto_klDiv_ouLaw_one_left
#print axioms GaussianZ.OUModel.tendsto_ouDeficit_one_left
#print axioms GaussianZ.OUModel.tendsto_ouDeficit_one_left_smoothFiniteRelativeFisher
