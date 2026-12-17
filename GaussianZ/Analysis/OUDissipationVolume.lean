import GaussianZ.Analysis.OUDeBruijn
import GaussianZ.Analysis.OUEndpoints
import GaussianZ.Analysis.FiniteFisherEndpoint

/-!
Interior volume calculations for the genuine OU Gaussian-reference KL.

No public source is modified.  The first part identifies the deficit with the
actual volume cross-entropy integral and retains its integrability proof.
-/
namespace GaussianZ.OUModel.Dissipation

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set
open scoped ENNReal NNReal RealInnerProductSpace Topology ContDiff BigOperators

open GaussianZ.OUModel GaussianZ.OUModel.DeBruijn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The actual positive Lebesgue density of `ouLaw μ z`, at positive noise. -/
def ouVolumeDensity (μ : Measure E) [IsProbabilityMeasure μ] (z : ℝ) (y : E) : ℝ :=
  vectorMixtureDensity μ (Real.sqrt z) (ouNoiseVariance z) y

lemma ouVolumeDensity_pos (μ : Measure E) [IsProbabilityMeasure μ]
    {z : ℝ} (hz : z < 1) (y : E) : 0 < ouVolumeDensity μ z y :=
  vectorMixtureDensity_pos μ _ (ouNoiseVariance_ne_zero hz) y

lemma measurable_ouVolumeDensity (μ : Measure E) [IsProbabilityMeasure μ] (z : ℝ) :
    Measurable (ouVolumeDensity μ z) :=
  measurable_vectorMixtureDensity μ _ _

lemma ouLaw_eq_volume_withDensity (μ : Measure E) [IsProbabilityMeasure μ]
    {z : ℝ} (hz : z < 1) :
    ouLaw μ z = volume.withDensity (fun y ↦ ENNReal.ofReal (ouVolumeDensity μ z y)) := by
  letI : NeZero (ouNoiseVariance z) := ⟨ouNoiseVariance_ne_zero hz⟩
  rw [← vectorMixtureLaw_sqrt_eq_ouLaw μ hz.le, vectorMixtureLaw_eq_withDensity]
  rfl

lemma stdGaussian_eq_volume_withDensity_unit :
    stdGaussian E = volume.withDensity
      (fun y ↦ ENNReal.ofReal (vectorGaussianDensity (E := E) 1 0 y)) := by
  rw [stdGaussian_eq_vectorGaussianMeasure, vectorGaussianMeasure]

lemma volume_absolutelyContinuous_stdGaussian :
    (volume : Measure E) ≪ stdGaussian E := by
  rw [stdGaussian_eq_volume_withDensity_unit]
  exact withDensity_absolutelyContinuous'
    (measurable_vectorGaussianDensity (E := E) 1 0).ennreal_ofReal.aemeasurable
    (ae_of_all _ fun x ↦ (ENNReal.ofReal_pos.mpr
      (vectorGaussianDensity_pos (E := E) one_ne_zero 0 x)).ne')

lemma ouLogRatio_def (μ : Measure E) [IsProbabilityMeasure μ] (z : ℝ) :
    ouLogRatio μ z = fun y ↦ Real.log (ouVolumeDensity μ z y) -
      Real.log (vectorGaussianDensity (E := E) 1 0 y) := rfl

/-- The explicit volume log ratio is the genuine measure-theoretic LLR. -/
lemma llr_ouLaw_stdGaussian_ae_eq_ouLogRatio
    (μ : Measure E) [IsProbabilityMeasure μ] {z : ℝ} (hz : z < 1) :
    llr (ouLaw μ z) (stdGaussian E) =ᵐ[ouLaw μ z] ouLogRatio μ z := by
  let q : E → ℝ := ouVolumeDensity μ z
  let g : E → ℝ := vectorGaussianDensity (E := E) 1 0
  have hqmeas : Measurable q := measurable_ouVolumeDensity μ z
  have hgmeas : Measurable g := measurable_vectorGaussianDensity 1 0
  have hqpos (y : E) : 0 < q y := ouVolumeDensity_pos μ hz y
  have hgpos (y : E) : 0 < g y := vectorGaussianDensity_pos one_ne_zero 0 y
  have hlaw : ouLaw μ z = volume.withDensity (fun y ↦ ENNReal.ofReal (q y)) :=
    ouLaw_eq_volume_withDensity μ hz
  have hg : stdGaussian E = volume.withDensity (fun y ↦ ENNReal.ofReal (g y)) :=
    stdGaussian_eq_volume_withDensity_unit
  have hacvol : (volume : Measure E) ≪ stdGaussian E :=
    volume_absolutelyContinuous_stdGaussian
  letI : IsProbabilityMeasure (ouLaw μ z) := by
    rw [← vectorMixtureLaw_sqrt_eq_ouLaw μ hz.le]
    infer_instance
  have hacq : ouLaw μ z ≪ (volume : Measure E) := by
    rw [hlaw]
    exact withDensity_absolutelyContinuous _ _
  have hac : ouLaw μ z ≪ stdGaussian E := hacq.trans hacvol
  have hrnq : (ouLaw μ z).rnDeriv volume =ᵐ[volume] fun y ↦ ENNReal.ofReal (q y) := by
    rw [hlaw]
    exact Measure.rnDeriv_withDensity volume hqmeas.ennreal_ofReal
  have hrng : (ouLaw μ z).rnDeriv (stdGaussian E) =ᵐ[volume]
      fun y ↦ (ENNReal.ofReal (g y))⁻¹ * (ouLaw μ z).rnDeriv volume y := by
    rw [hg]
    exact Measure.rnDeriv_withDensity_right (ouLaw μ z) volume
      hgmeas.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun y ↦ (ENNReal.ofReal_pos.mpr (hgpos y)).ne')
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)
  have hrn : (ouLaw μ z).rnDeriv (stdGaussian E) =ᵐ[ouLaw μ z]
      fun y ↦ (ENNReal.ofReal (g y))⁻¹ * (ouLaw μ z).rnDeriv volume y :=
    hacq.ae_le hrng
  filter_upwards [hrn, hacq.ae_le hrnq] with y hy hyq
  rw [llr, hy, hyq, ouLogRatio]
  change Real.log (((ENNReal.ofReal (g y))⁻¹ * ENNReal.ofReal (q y)).toReal) = _
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (hgpos y).le,
    ENNReal.toReal_ofReal (hqpos y).le, inv_mul_eq_div,
    Real.log_div (hqpos y).ne' (hgpos y).ne']
  rfl

/-- Genuine volume integrability of the OU KL integrand at every interior time. -/
lemma integrable_volume_ouKLIntegrand
    (μ : Measure E) [IsProbabilityMeasure μ]
    (s : SmoothFiniteRelativeFisherSetting μ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    Integrable (fun y ↦ ouVolumeDensity μ z y * ouLogRatio μ z y) volume := by
  have hfin : klDiv (ouLaw μ z) (stdGaussian E) ≠ (∞ : ℝ≥0∞) :=
    klDiv_ouLaw_ne_top_of_kl_ne_top μ z hz0 hz1.le
      (klDiv_stdGaussian_ne_top_smoothFiniteRelativeFisher μ s)
  have hparts := (klDiv_ne_top_iff.mp hfin).2
  have hllr : Integrable (ouLogRatio μ z) (ouLaw μ z) :=
    hparts.congr (llr_ouLaw_stdGaussian_ae_eq_ouLogRatio μ hz1)
  have hlaw := ouLaw_eq_volume_withDensity μ hz1
  rw [hlaw, integrable_withDensity_iff
    (measurable_ouVolumeDensity μ z).ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hllr
  apply hllr.congr
  filter_upwards with y
  rw [ENNReal.toReal_ofReal (ouVolumeDensity_pos μ hz1 y).le]
  ring

/-- The real OU deficit is exactly its genuine volume cross-entropy integral. -/
theorem ouDeficit_eq_integral_volume_ouKLIntegrand
    (μ : Measure E) [IsProbabilityMeasure μ]
    (s : SmoothFiniteRelativeFisherSetting μ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    ouDeficit μ z = ∫ y, ouVolumeDensity μ z y * ouLogRatio μ z y ∂volume := by
  letI : IsProbabilityMeasure (ouLaw μ z) := by
    rw [← vectorMixtureLaw_sqrt_eq_ouLaw μ hz1.le]
    infer_instance
  have hfin : klDiv (ouLaw μ z) (stdGaussian E) ≠ (∞ : ℝ≥0∞) :=
    klDiv_ouLaw_ne_top_of_kl_ne_top μ z hz0 hz1.le
      (klDiv_stdGaussian_ne_top_smoothFiniteRelativeFisher μ s)
  have hac := (klDiv_ne_top_iff.mp hfin).1
  have hint := (klDiv_ne_top_iff.mp hfin).2
  rw [ouDeficit, toReal_klDiv hac hint]
  simp [measureReal_def]
  have hlaw := ouLaw_eq_volume_withDensity μ hz1
  calc
    (∫ y, llr (ouLaw μ z) (stdGaussian E) y ∂ouLaw μ z) =
        ∫ y, ouLogRatio μ z y ∂ouLaw μ z :=
      integral_congr_ae (llr_ouLaw_stdGaussian_ae_eq_ouLogRatio μ hz1)
    _ = ∫ y, ouLogRatio μ z y ∂(volume.withDensity
        (fun y ↦ ENNReal.ofReal (ouVolumeDensity μ z y))) := by rw [← hlaw]
    _ = _ := by
      rw [integral_withDensity_eq_integral_toReal_smul
        (measurable_ouVolumeDensity μ z).ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      apply integral_congr_ae
      filter_upwards with y
      rw [ENNReal.toReal_ofReal (ouVolumeDensity_pos μ hz1 y).le]
      ring

end
end GaussianZ.OUModel.Dissipation

#print axioms GaussianZ.OUModel.Dissipation.integrable_volume_ouKLIntegrand
#print axioms GaussianZ.OUModel.Dissipation.ouDeficit_eq_integral_volume_ouKLIntegrand
