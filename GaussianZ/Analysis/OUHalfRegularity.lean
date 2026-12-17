import GaussianZ.Analysis.FisherInterface
import GaussianZ.Analysis.OUFiniteFisher
import GaussianZ.Analysis.SubGaussianMoments

/-!
# The smooth finite-Fisher interface at the half OU law

The finite-Fisher part follows from the existing positive-noise conditional-L²
argument.  The only additional input in the general constructor is smoothness
of the genuine Gaussian-mixture density.  In particular, no finite-KL, third-
moment, or fourth-moment assumption is added.
-/

namespace GaussianZ.OUModel

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology ContDiff

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The vector mixture score is definitionally the density relative score of
its genuine Gaussian-mixture density. -/
lemma vectorMixtureRelativeScore_eq_densityRelativeScore
    (μ : Measure E) [IsProbabilityMeasure μ] (a : ℝ) (v : ℝ≥0) (y : E) :
    vectorMixtureRelativeScore μ a v y =
      densityRelativeScore (vectorMixtureDensity μ a v) y := rfl

/-- Positive-noise OU smoothing gives finite *density* relative Fisher
information, not merely a finite value of a possibly nonintegrable integral. -/
theorem finiteRelativeFisher_vectorMixture
    (μ : Measure E) [IsProbabilityMeasure μ] (a : ℝ) {v : ℝ≥0}
    (hv : v ≠ 0) (hav : a ^ 2 + (v : ℝ) = 1)
    (hsecond : Integrable (fun h : E ↦ ‖h‖ ^ 2) μ) :
    FiniteRelativeFisher (vectorMixtureLaw μ a v)
      (vectorMixtureDensity μ a v) := by
  unfold FiniteRelativeFisher
  change Integrable (fun y ↦ ‖vectorMixtureRelativeScore μ a v y‖ ^ 2)
    (vectorMixtureLaw μ a v)
  exact (vectorMixtureRelativeScore_sq_integrable_and_relativeFisher_le
    μ hv hav hsecond).1

/-- The exact regularity gap for a general positive-noise mixture is the
single `ContDiff` argument below.  Every other field of the frozen interface
is constructed from the existing OU results. -/
def smoothFiniteRelativeFisherSetting_vectorMixture_of_contDiff
    (μ : Measure E) [IsProbabilityMeasure μ] (a : ℝ) {v : ℝ≥0}
    (hv : v ≠ 0) (hav : a ^ 2 + (v : ℝ) = 1)
    (hsecond : Integrable (fun h : E ↦ ‖h‖ ^ 2) μ)
    (hsmooth : ContDiff ℝ ∞ (vectorMixtureDensity μ a v)) :
    SmoothFiniteRelativeFisherSetting (vectorMixtureLaw μ a v) := by
  letI : NeZero v := ⟨hv⟩
  exact
    { density := vectorMixtureDensity μ a v
      density_law := vectorMixtureLaw_eq_withDensity μ a
      density_positive := vectorMixtureDensity_pos μ a hv
      density_contDiff := hsmooth
      finiteRelativeFisher := finiteRelativeFisher_vectorMixture μ a hv hav hsecond }

lemma vectorHalfScale_sq_add_variance :
    vectorHalfScale ^ 2 + (vectorHalfVariance : ℝ) = 1 := by
  rw [vectorHalfScale, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2),
    vectorHalfVariance_coe]
  norm_num

/-- At half time, finite second moment gives finite relative Fisher
information for the actual density and actual half OU law. -/
theorem finiteRelativeFisher_half
    (μ : Measure E) [IsProbabilityMeasure μ]
    (hsecond : Integrable (fun h : E ↦ ‖h‖ ^ 2) μ) :
    FiniteRelativeFisher (ouLaw μ (1 / 2))
      (vectorMixtureDensity μ vectorHalfScale vectorHalfVariance) := by
  have h := finiteRelativeFisher_vectorMixture μ vectorHalfScale
    vectorHalfVariance_ne_zero vectorHalfScale_sq_add_variance hsecond
  rw [vectorMixtureLaw_half_eq_ouLaw] at h
  exact h

/-- Conditional half-law constructor.  The hypothesis `hsmooth` is precisely
the field not supplied by the public `C¹` mixture-density regularity theorem.
There is no hidden smoothness assumption on the source law `μ`. -/
def smoothFiniteRelativeFisherSetting_half_of_contDiff
    (μ : Measure E) [IsProbabilityMeasure μ]
    (hsecond : Integrable (fun h : E ↦ ‖h‖ ^ 2) μ)
    (hsmooth : ContDiff ℝ ∞
      (vectorMixtureDensity μ vectorHalfScale vectorHalfVariance)) :
    SmoothFiniteRelativeFisherSetting (ouLaw μ (1 / 2)) := by
  have s := smoothFiniteRelativeFisherSetting_vectorMixture_of_contDiff
    μ vectorHalfScale vectorHalfVariance_ne_zero
      vectorHalfScale_sq_add_variance hsecond hsmooth
  rw [vectorMixtureLaw_half_eq_ouLaw] at s
  exact s

/-- In dimension zero the Gaussian-mixture density is literally constant, so
its full smoothness needs no additional analytic argument. -/
lemma contDiff_vectorMixtureDensity_of_subsingleton [Subsingleton E]
    (μ : Measure E) [IsProbabilityMeasure μ] (a : ℝ) (v : ℝ≥0) :
    ContDiff ℝ ∞ (vectorMixtureDensity μ a v) := by
  have heq : vectorMixtureDensity μ a v =
      fun _ : E ↦ vectorGaussianNormalizer (E := E) v := by
    funext y
    unfold vectorMixtureDensity
    calc
      (∫ h : E, vectorGaussianDensity v (a • h) y ∂μ) =
          ∫ _h : E, vectorGaussianNormalizer v ∂μ := by
        apply integral_congr_ae
        filter_upwards with h
        have hzero : y - a • h = 0 := Subsingleton.elim _ _
        simp [vectorGaussianDensity, hzero]
        rfl
      _ = vectorGaussianNormalizer v := by
        rw [integral_const]
        simp
  rw [heq]
  exact contDiff_const

/-- The half-law interface is unconditional in dimension zero. -/
def smoothFiniteRelativeFisherSetting_half_of_subsingleton [Subsingleton E]
    (μ : Measure E) [IsProbabilityMeasure μ] :
    SmoothFiniteRelativeFisherSetting (ouLaw μ (1 / 2)) := by
  apply smoothFiniteRelativeFisherSetting_half_of_contDiff μ
  · have hz : (fun h : E ↦ ‖h‖ ^ 2) = fun _ ↦ 0 := by
      funext h
      rw [Subsingleton.elim h 0]
      simp
    rw [hz]
    exact integrable_const _
  · exact contDiff_vectorMixtureDensity_of_subsingleton μ _ _

/-- Under the frozen directional MGF premise, the second-moment argument is
internal.  Thus the only extra regularity premise is `C∞` of the actual half
mixture density. -/
def smoothFiniteRelativeFisherSetting_half_of_mgf_of_contDiff
    (μ : Measure E) [IsProbabilityMeasure μ] {K : ℝ} (hK : 1 ≤ K)
    (hmgf : HasSubgaussianMGF μ K)
    (hsmooth : ContDiff ℝ ∞
      (vectorMixtureDensity μ vectorHalfScale vectorHalfVariance)) :
    SmoothFiniteRelativeFisherSetting (ouLaw μ (1 / 2)) :=
  smoothFiniteRelativeFisherSetting_half_of_contDiff μ
    (integrable_norm_pow_of_vector_hasSubgaussianMGF
      (zero_le_one.trans hK) hmgf 2) hsmooth

#print axioms GaussianZ.OUModel.vectorMixtureRelativeScore_eq_densityRelativeScore
#print axioms GaussianZ.OUModel.finiteRelativeFisher_vectorMixture
#print axioms GaussianZ.OUModel.smoothFiniteRelativeFisherSetting_vectorMixture_of_contDiff
#print axioms GaussianZ.OUModel.finiteRelativeFisher_half
#print axioms GaussianZ.OUModel.smoothFiniteRelativeFisherSetting_half_of_contDiff
#print axioms GaussianZ.OUModel.contDiff_vectorMixtureDensity_of_subsingleton
#print axioms GaussianZ.OUModel.smoothFiniteRelativeFisherSetting_half_of_subsingleton
#print axioms GaussianZ.OUModel.smoothFiniteRelativeFisherSetting_half_of_mgf_of_contDiff

end
end GaussianZ.OUModel
