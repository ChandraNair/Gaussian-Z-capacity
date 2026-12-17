import GaussianZ.Analysis.FiniteRotationInformation

/-!
# Explicit smooth finite-relative-Fisher interface

This file defines the analytic objects used in the frozen OU argument and
checks them on genuine Gaussian examples.  Its direct finite-information
consequences are in `FiniteRotationInformation.lean`.  The separate proof of
the implication from finite relative Fisher information to finite original KL
is in `FiniteFisherEndpoint.lean`, using the cutoff moments, global Sobolev
control, a Gaussian product lift, and the genuine KL entropy characterization.
-/

namespace GaussianZ.OUModel

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology ContDiff

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A genuine strictly positive smooth volume density for the input law. -/
structure SmoothPositiveDensity (μ : Measure E) : Type u where
  density : E → ℝ
  density_law : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (density x))
  density_positive : ∀ x, 0 < density x
  density_contDiff : ContDiff ℝ ∞ density

/-- The source vector `S = ∇ log p_H + H`, using Fréchet--Riesz duality. -/
def densityRelativeScore (p : E → ℝ) (x : E) : E :=
  (InnerProductSpace.toDual ℝ E).symm
    (fderiv ℝ (fun y ↦ Real.log (p y)) x) + x

/-- Relative Fisher information as the actual second moment of the source
vector.  Finiteness is stated separately by integrability, so a nonintegrable
Bochner integral is never mistaken for a finite Fisher value. -/
def relativeFisher (μ : Measure E) (p : E → ℝ) : ℝ :=
  ∫ x, ‖densityRelativeScore p x‖ ^ 2 ∂μ

/-- The exact finite-relative-Fisher integrability condition. -/
def FiniteRelativeFisher (μ : Measure E) (p : E → ℝ) : Prop :=
  Integrable (fun x ↦ ‖densityRelativeScore p x‖ ^ 2) μ

/-- Frozen smooth positive-density finite-relative-Fisher setting.  The actual
subgaussian moment predicate remains the separate existing
`HasSubgaussianMGF`; neither it nor this structure silently asserts finite KL. -/
structure SmoothFiniteRelativeFisherSetting (μ : Measure E) : Type u where
  density : E → ℝ
  density_law : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (density x))
  density_positive : ∀ x, 0 < density x
  density_contDiff : ContDiff ℝ ∞ density
  finiteRelativeFisher : FiniteRelativeFisher μ density

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Gaussian densities are smooth. -/
lemma contDiff_vectorGaussianDensity (v : ℝ≥0) (m : E) :
    ContDiff ℝ ∞ (vectorGaussianDensity v m) := by
  unfold vectorGaussianDensity vectorGaussianNormalizer
  apply contDiff_const.mul
  apply ContDiff.exp
  exact ((contDiff_id.sub contDiff_const).norm_sq ℝ).neg.div_const _

/-- Every nondegenerate vector Gaussian law instantiates the positive smooth
volume-density interface. -/
def smoothPositiveDensity_vectorGaussian {v : ℝ≥0} (hv : v ≠ 0) (m : E) :
    SmoothPositiveDensity (vectorGaussianMeasure v m) where
  density := vectorGaussianDensity v m
  density_law := rfl
  density_positive := vectorGaussianDensity_pos hv m
  density_contDiff := contDiff_vectorGaussianDensity v m

/-- At unit variance, `∇ log p + x` is the constant mean vector. -/
lemma densityRelativeScore_vectorGaussian_unit (m x : E) :
    densityRelativeScore (vectorGaussianDensity 1 m) x = m := by
  have hd := hasFDerivAt_vectorGaussianDensity
    (E := E) (v := (1 : ℝ≥0)) one_ne_zero m x
  have hlog := hd.log (vectorGaussianDensity_pos
    (E := E) (v := (1 : ℝ≥0)) one_ne_zero m x).ne'
  have hfd := hlog.fderiv
  rw [densityRelativeScore, hfd, map_smul, map_smul, toDual_symm_innerSL]
  simp only [NNReal.coe_one, inv_one, one_smul, smul_smul]
  rw [inv_mul_cancel₀ (vectorGaussianDensity_pos
    (E := E) (v := (1 : ℝ≥0)) one_ne_zero m x).ne', one_smul]
  abel

/-- Unit-variance Gaussians have finite relative Fisher information in every
finite dimension, with exact value `‖m‖²`. -/
def smoothFiniteRelativeFisherSetting_vectorGaussian_unit (m : E) :
    SmoothFiniteRelativeFisherSetting (vectorGaussianMeasure 1 m) where
  density := vectorGaussianDensity 1 m
  density_law := rfl
  density_positive := vectorGaussianDensity_pos one_ne_zero m
  density_contDiff := contDiff_vectorGaussianDensity 1 m
  finiteRelativeFisher := by
    unfold FiniteRelativeFisher
    have heq : (fun x : E ↦ ‖densityRelativeScore (vectorGaussianDensity 1 m) x‖ ^ 2) =
        fun _ : E ↦ ‖m‖ ^ 2 := by
      funext x
      rw [densityRelativeScore_vectorGaussian_unit]
    rw [heq]
    exact integrable_const _

lemma relativeFisher_vectorGaussian_unit (m : E) :
    relativeFisher (vectorGaussianMeasure 1 m) (vectorGaussianDensity 1 m) = ‖m‖ ^ 2 := by
  unfold relativeFisher
  have heq : (fun x : E ↦ ‖densityRelativeScore (vectorGaussianDensity 1 m) x‖ ^ 2) =
      fun _ : E ↦ ‖m‖ ^ 2 := by
    funext x
    rw [densityRelativeScore_vectorGaussian_unit]
  rw [heq, integral_const]
  simp

/-- In particular, the standard Gaussian has zero score and zero relative
Fisher information. -/
lemma relativeFisher_stdGaussian :
    relativeFisher (stdGaussian E) (vectorGaussianDensity 1 0) = 0 := by
  rw [stdGaussian_eq_vectorGaussianMeasure]
  simpa using relativeFisher_vectorGaussian_unit (E := E) (0 : E)

/-- A real Dirac law is excluded by the smooth positive-volume-density setting;
this does not rely on any Fisher or entropy convention. -/
theorem smoothPositiveDensity_dirac_real_isEmpty (x : ℝ) :
    IsEmpty (SmoothPositiveDensity (Measure.dirac x)) := by
  constructor
  intro h
  have hac : Measure.dirac x ≪ (volume : Measure ℝ) := by
    rw [h.density_law]
    exact withDensity_absolutelyContinuous _ _
  have hz : (Measure.dirac x) {x} = 0 := hac (Real.volume_singleton (a := x))
  simp at hz

#print axioms GaussianZ.OUModel.densityRelativeScore
#print axioms GaussianZ.OUModel.relativeFisher
#print axioms GaussianZ.OUModel.contDiff_vectorGaussianDensity
#print axioms GaussianZ.OUModel.smoothPositiveDensity_vectorGaussian
#print axioms GaussianZ.OUModel.densityRelativeScore_vectorGaussian_unit
#print axioms GaussianZ.OUModel.smoothFiniteRelativeFisherSetting_vectorGaussian_unit
#print axioms GaussianZ.OUModel.relativeFisher_vectorGaussian_unit
#print axioms GaussianZ.OUModel.relativeFisher_stdGaussian
#print axioms GaussianZ.OUModel.smoothPositiveDensity_dirac_real_isEmpty

end
end GaussianZ.OUModel
