import GaussianZ.Analysis.OUThirdMoment
import GaussianZ.Analysis.SubGaussianMoments

/-!
# Differentiation from joint-time integrability, without a pointwise majorant

The first theorem is a scalar Fubini/FTC argument. Its time-regularity input is
continuity of the *integrated* derivative, not an integrable pointwise bound on
the derivative over a time interval. -/

namespace GaussianZ.OUModel.Dissipation

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set
open scoped ENNReal NNReal RealInnerProductSpace Topology ContDiff BigOperators Interval

open GaussianZ.OUModel GaussianZ.OUModel.DeBruijn

/-- Joint-time/volume integrability and continuity of the integrated derivative
suffice for differentiation at every interior time. No pointwise-uniform
majorant is assumed. -/
theorem hasDerivAt_integral_of_jointTime_of_continuousOn_integral_deriv
    {α : Type*} [MeasurableSpace α] {ν : Measure α} [SFinite ν]
    (F F' : ℝ → α → ℝ) {a b z : ℝ} (hz : z ∈ Set.Ioo a b)
    (hF : ∀ w ∈ Set.Icc a b, Integrable (F w) ν)
    (hderiv : ∀ w ∈ Set.Icc a b, ∀ y,
      HasDerivAt (fun t ↦ F t y) (F' w y) w)
    (hjoint : Integrable (Function.uncurry F')
      ((volume.restrict (Set.Icc a b)).prod ν))
    (hcont : ContinuousOn (fun w ↦ ∫ y, F' w y ∂ν) (Set.Icc a b)) :
    HasDerivAt (fun w ↦ ∫ y, F w y ∂ν) (∫ y, F' z y ∂ν) z := by
  let G : ℝ → ℝ := fun w ↦ ∫ y, F' w y ∂ν
  have hzI : z ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hz
  have hsub (w : ℝ) (hw : w ∈ Set.Icc a b) :
      Set.uIoc z w ⊆ Set.Icc a b :=
    Set.ordConnected_Icc.uIoc_subset hzI hw
  have hZw (w : ℝ) (hw : w ∈ Set.Icc a b) :
      Integrable (Function.uncurry F') ((volume.restrict (Set.uIoc z w)).prod ν) := by
    apply hjoint.mono_measure
    exact Measure.prod_mono (Measure.restrict_mono (hsub w hw) le_rfl) le_rfl
  have hidentity (w : ℝ) (hw : w ∈ Set.Icc a b) :
      (∫ y, F w y ∂ν) = (∫ y, F z y ∂ν) + ∫ t in z..w, G t := by
    have hpoint : ∀ᵐ y ∂ν, (∫ t in z..w, F' t y) = F w y - F z y := by
      filter_upwards [(hZw w hw).prod_left_ae] with y hy
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      · intro t ht
        exact hderiv t (Set.ordConnected_Icc.uIcc_subset hzI hw ht) y
      · exact intervalIntegrable_iff.mpr hy
    have hswap := MeasureTheory.intervalIntegral_integral_swap (hZw w hw)
    have hdiff : (∫ y, F w y - F z y ∂ν) = ∫ y, (∫ t in z..w, F' t y) ∂ν :=
      integral_congr_ae (hpoint.mono fun _ hy ↦ hy.symm)
    calc
      (∫ y, F w y ∂ν) = (∫ y, F z y ∂ν) +
          ((∫ y, F w y ∂ν) - ∫ y, F z y ∂ν) := by abel
      _ = (∫ y, F z y ∂ν) + ∫ y, (∫ t in z..w, F' t y) ∂ν := by
        rw [← integral_sub (hF w hw) (hF z hzI), hdiff]
      _ = (∫ y, F z y ∂ν) + ∫ t in z..w, G t := by rw [hswap]
  have hGI : ContinuousOn G (Set.Ioo a b) := hcont.mono Set.Ioo_subset_Icc_self
  have hGcont : ContinuousAt G z :=
    (hcont z hzI).continuousAt (Icc_mem_nhds hz.1 hz.2)
  have hGmeas : StronglyMeasurableAtFilter G (𝓝 z) volume :=
    hGI.stronglyMeasurableAtFilter isOpen_Ioo z hz
  have hprimitive : HasDerivAt (fun w ↦ ∫ t in z..w, G t) (G z) z :=
    intervalIntegral.integral_hasDerivAt_right (by simp) hGmeas hGcont
  have hadd : HasDerivAt (fun w ↦ (∫ y, F z y ∂ν) + ∫ t in z..w, G t)
      (G z) z := by
    convert (hasDerivAt_const z (∫ y, F z y ∂ν)).add hprimitive using 1
    simp only [zero_add]
  apply hadd.congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds hz.1 hz.2] with w hw
  exact hidentity w hw

/-- The actual OU derivative with no `HasInteriorCrossEntropyBound` premise.
Joint-time/volume absolute integrability is kept separate from fixed-time
integrability. Continuity is required only for the signed integrated
conditional-score term. -/
theorem hasDerivAt_ouDeficit_of_jointTime_of_thirdMoment
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ]
    (s : SmoothFiniteRelativeFisherSetting μ)
    (hthird : Integrable (fun h : E ↦ ‖h‖ ^ 3) μ)
    {a b z : ℝ} (ha : 0 < a) (hb : b < 1) (hz : z ∈ Set.Ioo a b)
    (hjoint : Integrable (Function.uncurry (ouVolumeCrossEntropyDeriv μ))
      ((volume.restrict (Set.Icc a b)).prod volume))
    (hM : ContinuousOn (fun w ↦ ouConditionalSourceScoreSq μ s w / 2)
      (Set.Icc a b)) :
    HasDerivAt (ouDeficit μ) (ouConditionalSourceScoreSq μ s z / 2) z := by
  have hzI : z ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hz
  have htime (w : ℝ) (hw : w ∈ Set.Icc a b) : 0 < w ∧ w < 1 :=
    ⟨ha.trans_le hw.1, hw.2.trans_lt hb⟩
  have hint (w : ℝ) (hw : w ∈ Set.Icc a b) :
      Integrable (ouVolumeCrossEntropyDeriv μ w) volume :=
    integrable_ouVolumeCrossEntropyDeriv_of_thirdMoment μ
      (htime w hw).1 (htime w hw).2 hthird
  have heval (w : ℝ) (hw : w ∈ Set.Icc a b) :
      (∫ y, ouVolumeCrossEntropyDeriv μ w y ∂volume) =
        ouConditionalSourceScoreSq μ s w / 2 := by
    rw [integral_volumeCrossEntropyDeriv_eq_timeDeriv_mul_logRatio μ s
      (htime w hw).1 (htime w hw).2 (hint w hw)]
    have hweak := noncompactWeak_of_thirdMoment μ s
      (htime w hw).1 (htime w hw).2 hthird
    have hwne : w ≠ 0 := (htime w hw).1.ne'
    field_simp at hweak ⊢
    linarith
  have hG : ContinuousOn (fun w ↦ ∫ y, ouVolumeCrossEntropyDeriv μ w y ∂volume)
      (Set.Icc a b) := by
    apply hM.congr
    intro w hw
    exact heval w hw
  have hF (w : ℝ) (hw : w ∈ Set.Icc a b) :
      Integrable (ouVolumeCrossEntropy μ w) volume :=
    integrable_volume_ouKLIntegrand μ s (htime w hw).1.le (htime w hw).2
  have hderiv (w : ℝ) (hw : w ∈ Set.Icc a b) (y : E) :
      HasDerivAt (fun t ↦ ouVolumeCrossEntropy μ t y)
        (ouVolumeCrossEntropyDeriv μ w y) w :=
    hasDerivAt_ouVolumeCrossEntropy μ s (htime w hw).1 (htime w hw).2 y
  have hd := hasDerivAt_integral_of_jointTime_of_continuousOn_integral_deriv
    (ν := volume) (ouVolumeCrossEntropy μ) (ouVolumeCrossEntropyDeriv μ) hz hF hderiv
      hjoint hG
  rw [heval z hzI] at hd
  have heq : (fun w ↦ ∫ y, ouVolumeCrossEntropy μ w y ∂volume) =ᶠ[𝓝 z]
      ouDeficit μ := by
    filter_upwards [Ioo_mem_nhds hz.1 (hz.2.trans hb)] with w hw
    exact (ouDeficit_eq_integral_volume_ouKLIntegrand μ s
      (ha.trans hw.1).le hw.2).symm
  exact hd.congr_of_eventuallyEq heq.symm

/-- Frozen-MGF form of the preceding theorem. The MGF supplies the third source
moment through the public #157 helper; it is not itself claimed to prove either
of the two remaining time-regularity premises. -/
theorem hasDerivAt_ouDeficit_of_jointTime_of_subGaussianMGF
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {K : ℝ}
    (hK : 1 ≤ K) (hmgf : HasSubgaussianMGF μ K)
    (s : SmoothFiniteRelativeFisherSetting μ)
    {a b z : ℝ} (ha : 0 < a) (hb : b < 1) (hz : z ∈ Set.Ioo a b)
    (hjoint : Integrable (Function.uncurry (ouVolumeCrossEntropyDeriv μ))
      ((volume.restrict (Set.Icc a b)).prod volume))
    (hM : ContinuousOn (fun w ↦ ouConditionalSourceScoreSq μ s w / 2)
      (Set.Icc a b)) :
    HasDerivAt (ouDeficit μ) (ouConditionalSourceScoreSq μ s z / 2) z :=
  hasDerivAt_ouDeficit_of_jointTime_of_thirdMoment μ s
    (integrable_norm_cubed_of_vector_hasSubgaussianMGF (zero_le_one.trans hK) hmgf)
    ha hb hz hjoint hM

end
end GaussianZ.OUModel.Dissipation

#print axioms GaussianZ.OUModel.Dissipation.hasDerivAt_integral_of_jointTime_of_continuousOn_integral_deriv
#print axioms GaussianZ.OUModel.Dissipation.hasDerivAt_ouDeficit_of_jointTime_of_thirdMoment
#print axioms GaussianZ.OUModel.Dissipation.hasDerivAt_ouDeficit_of_jointTime_of_subGaussianMGF
