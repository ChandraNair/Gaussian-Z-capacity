import GaussianZ.RD.ReferenceChain

/-!
# Normalized cloud-posterior kernels

This module implements `K_xi(y,dq) = w(y,q) / cloudMass(y) * xi(dq)`
as an actual Markov kernel.  The reference `xi` may have atoms or be singular:
no density for `xi` and no disintegration theorem is assumed.

The two side conditions on the normalizer are explicit.  They are the exact
normalization conditions, not axioms about Gaussian clouds.
-/

namespace GaussianZ.RD

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open InformationTheory
open scoped ENNReal NNReal

variable {Y Q : Type*} [MeasurableSpace Y] [MeasurableSpace Q]

/-- The unnormalized cloud mass `q ↦ w y q`, integrated against the reference. -/
def cloudMass (ξ : Measure Q) (w : Y → Q → ℝ≥0∞) (y : Y) : ℝ≥0∞ :=
  ∫⁻ q, w y q ∂ξ

/-- The normalized Radon--Nikodym density of the cloud posterior. -/
def normalizedCloudDensity (ξ : Measure Q) (w : Y → Q → ℝ≥0∞) (y : Y) (q : Q) : ℝ≥0∞ :=
  (cloudMass ξ w y)⁻¹ * w y q

/-- The actual cloud-posterior kernel.  If the density is not jointly measurable,
`Kernel.withDensity` is zero; all results below expose the measurability premise. -/
def cloudKernel (ξ : Measure Q) [SFinite ξ] (w : Y → Q → ℝ≥0∞) : Kernel Y Q :=
  Kernel.withDensity (Kernel.const Y ξ) (normalizedCloudDensity ξ w)

lemma measurable_cloudMass (ξ : Measure Q) [SFinite ξ] {w : Y → Q → ℝ≥0∞}
    (hw : Measurable (Function.uncurry w)) : Measurable (cloudMass ξ w) := by
  exact hw.lintegral_kernel_prod_right (κ := Kernel.const Y ξ)

lemma measurable_normalizedCloudDensity (ξ : Measure Q) [SFinite ξ]
    {w : Y → Q → ℝ≥0∞} (hw : Measurable (Function.uncurry w)) :
    Measurable (Function.uncurry (normalizedCloudDensity ξ w)) := by
  change Measurable (fun p : Y × Q ↦ (cloudMass ξ w p.1)⁻¹ * w p.1 p.2)
  exact (((measurable_cloudMass ξ hw).comp
    (measurable_fst : Measurable (Prod.fst : Y × Q → Y))).inv.mul hw)

lemma cloudKernel_apply (ξ : Measure Q) [SFinite ξ] {w : Y → Q → ℝ≥0∞}
    (hw : Measurable (Function.uncurry w)) (y : Y) :
    cloudKernel ξ w y = ξ.withDensity (normalizedCloudDensity ξ w y) := by
  exact Kernel.withDensity_apply _ (measurable_normalizedCloudDensity ξ hw) y

/-- Positive pointwise weights give a strictly positive cloud, including for an atomic `ξ`. -/
lemma cloudMass_pos (ξ : Measure Q) [IsProbabilityMeasure ξ] {w : Y → Q → ℝ≥0∞}
    (hw : Measurable (Function.uncurry w)) (hw_pos : ∀ y q, 0 < w y q) (y : Y) :
    0 < cloudMass ξ w y := by
  rw [cloudMass, lintegral_pos_iff_support hw.of_uncurry_left]
  have hs : Function.support (w y) = Set.univ :=
    Set.eq_univ_of_forall fun q ↦ (hw_pos y q).ne'
  rw [hs]
  simp

/-- A finite reference and a uniformly finite weight bound make the cloud finite. -/
lemma cloudMass_lt_top_of_bounded (ξ : Measure Q) [IsFiniteMeasure ξ]
    {w : Y → Q → ℝ≥0∞} {B : ℝ≥0} (hw_bdd : ∀ y q, w y q ≤ B) (y : Y) :
    cloudMass ξ w y < ∞ := by
  exact IsFiniteMeasure.lintegral_lt_top_of_bounded_to_ennreal ξ ⟨B, hw_bdd y⟩

/-- Normalization is proved measure-theoretically; no `integral_undef = 0` convention is used. -/
lemma isMarkovKernel_cloudKernel (ξ : Measure Q) [IsProbabilityMeasure ξ]
    {w : Y → Q → ℝ≥0∞} (hw : Measurable (Function.uncurry w))
    (hcloud_zero : ∀ y, cloudMass ξ w y ≠ 0)
    (hcloud_top : ∀ y, cloudMass ξ w y ≠ ∞) : IsMarkovKernel (cloudKernel ξ w) := by
  constructor
  intro y
  constructor
  rw [cloudKernel, Kernel.withDensity_apply' _ (measurable_normalizedCloudDensity ξ hw),
    Measure.restrict_univ]
  change (∫⁻ q, (cloudMass ξ w y)⁻¹ * w y q ∂ξ) = 1
  rw [lintegral_const_mul _ hw.of_uncurry_left]
  exact ENNReal.inv_mul_cancel (hcloud_zero y) (hcloud_top y)

lemma cloudKernel_absolutelyContinuous (ξ : Measure Q) [SFinite ξ]
    (w : Y → Q → ℝ≥0∞) (y : Y) : cloudKernel ξ w y ≪ ξ := by
  exact Kernel.withDensity_absolutelyContinuous (κ := Kernel.const Y ξ) _ y

/-- The normalized cloud density really is the posterior/reference RN derivative. -/
lemma rnDeriv_cloudKernel (ξ : Measure Q) [IsProbabilityMeasure ξ]
    {w : Y → Q → ℝ≥0∞} (hw : Measurable (Function.uncurry w)) (y : Y)
    [IsFiniteMeasure (cloudKernel ξ w y)] :
    (cloudKernel ξ w y).rnDeriv ξ =ᵐ[ξ] normalizedCloudDensity ξ w y := by
  rw [cloudKernel_apply ξ hw y]
  exact Measure.rnDeriv_withDensity ξ (measurable_normalizedCloudDensity ξ hw).of_uncurry_left

/-- Bounded normalized densities preserve real integrability under the reference.
The domination happens before any use of the posterior's nonnegativity. -/
lemma integrable_cloudKernel_of_bound (ξ : Measure Q) [SFinite ξ]
    {w : Y → Q → ℝ≥0∞} (hw : Measurable (Function.uncurry w)) (y : Y)
    {g : Q → ℝ} (hg : Integrable g ξ) {C : ℝ}
    (hbound : ∀ q, (normalizedCloudDensity ξ w y q).toReal ≤ C)
    (hfinite : ∀ᵐ q ∂ξ, normalizedCloudDensity ξ w y q < ∞) :
    Integrable g (cloudKernel ξ w y) := by
  rw [cloudKernel_apply ξ hw y]
  rw [integrable_withDensity_iff (measurable_normalizedCloudDensity ξ hw).of_uncurry_left hfinite]
  have hρm : AEStronglyMeasurable (fun q ↦ (normalizedCloudDensity ξ w y q).toReal) ξ :=
    (measurable_normalizedCloudDensity ξ hw).of_uncurry_left.ennreal_toReal.aestronglyMeasurable
  refine (hg.norm.const_mul C).mono' (hg.aestronglyMeasurable.mul hρm) ?_
  exact ae_of_all _ fun q ↦ by
    calc
      ‖g q * (normalizedCloudDensity ξ w y q).toReal‖ =
          ‖g q‖ * (normalizedCloudDensity ξ w y q).toReal := by
        rw [norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
      _ ≤ ‖g q‖ * C := mul_le_mul_of_nonneg_left (hbound q) (norm_nonneg _)
      _ = C * ‖g q‖ := mul_comm _ _

/-- The cloud of an arbitrary reference/atom mixture is affine before normalization. -/
lemma cloudMass_add_smul_dirac (ξ : Measure Q) {w : Y → Q → ℝ≥0∞}
    (hw : Measurable (Function.uncurry w)) (a b : ℝ≥0∞) (j : Q) (y : Y) :
    cloudMass (a • ξ + b • Measure.dirac j) w y =
      a * cloudMass ξ w y + b * w y j := by
  simp only [cloudMass, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]
  rw [lintegral_dirac' j hw.of_uncurry_left]

/-- The real-parameter atomic perturbation `(1-ε)ξ + εδ_j`. -/
def atomMixture (ξ : Measure Q) (ε : ℝ) (j : Q) : Measure Q :=
  ENNReal.ofReal (1 - ε) • ξ + ENNReal.ofReal ε • Measure.dirac j

lemma isProbabilityMeasure_atomMixture (ξ : Measure Q) [IsProbabilityMeasure ξ]
    {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (j : Q) :
    IsProbabilityMeasure (atomMixture ξ ε j) := by
  constructor
  have hsum : ENNReal.ofReal (1 - ε) + ENNReal.ofReal ε = 1 := by
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hε1) hε, sub_add_cancel, ENNReal.ofReal_one]
  simpa only [atomMixture, Measure.add_apply, Measure.smul_apply, measure_univ,
    smul_eq_mul, mul_one] using hsum

lemma cloudMass_atomMixture (ξ : Measure Q) {w : Y → Q → ℝ≥0∞}
    (hw : Measurable (Function.uncurry w)) (ε : ℝ) (j : Q) (y : Y) :
    cloudMass (atomMixture ξ ε j) w y =
      ENNReal.ofReal (1 - ε) * cloudMass ξ w y + ENNReal.ofReal ε * w y j :=
  cloudMass_add_smul_dirac ξ hw _ _ _ _

/-- The unnormalized backward cloud law.  It is a probability on almost every
`q` only after the separate marginal self-consistency argument; we do not assume it. -/
def backwardCloudMeasure (μ : Measure Y) (ξ : Measure Q) [SFinite ξ]
    (w : Y → Q → ℝ≥0∞) (q : Q) : Measure Y :=
  μ.withDensity (fun y ↦ normalizedCloudDensity ξ w y q)

lemma backwardCloudMeasure_univ (μ : Measure Y) (ξ : Measure Q) [SFinite ξ] [SFinite μ]
    (w : Y → Q → ℝ≥0∞) (q : Q) :
    backwardCloudMeasure μ ξ w q Set.univ =
      ∫⁻ y, normalizedCloudDensity ξ w y q ∂μ := by
  rw [backwardCloudMeasure, withDensity_apply' _ Set.univ, Measure.restrict_univ]

/-- The output reference attached to a cloud trial is its genuine second marginal. -/
def cloudOutput (μ : Measure Y) (ξ : Measure Q) [SFinite ξ]
    (w : Y → Q → ℝ≥0∞) : Measure Q := (μ ⊗ₘ cloudKernel ξ w).snd

end
end GaussianZ.RD
