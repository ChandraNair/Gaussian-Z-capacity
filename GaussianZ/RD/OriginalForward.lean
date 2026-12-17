import GaussianZ.RD.ForwardFiniteness
import GaussianZ.Analysis.OUGibbs
import GaussianZ.RD.AttainmentCompactness

/-!
# Original-law forward Gibbs ingredients

This file identifies the normalized Gaussian cloud with an actual exponential
tilt and proves the exact KL defect formula for an arbitrary channel.  These
steps use no RD minimizer.  They are the inputs needed to turn a subsequent
original-minimizer comparison into almost-everywhere conditional equality.
-/

namespace GaussianZ.RD.Forward

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open InformationTheory
open scoped ENNReal NNReal InnerProductSpace Topology

variable {ι : Type*} [Fintype ι]

/-- The Gaussian exponential is integrable against any probability reference
for positive width. -/
lemma integrable_exp_gaussianLogDensity
    (ξ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ξ]
    {ell : ℝ} (hell : 0 < ell) (y : EuclideanSpace ℝ ι) :
    Integrable (fun q ↦ Real.exp (gaussianLogDensity ell (y - q))) ξ := by
  let C : ℝ := -(Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi * ell)
  apply Integrable.mono' (integrable_const (Real.exp C))
  · unfold gaussianLogDensity
    fun_prop
  · filter_upwards [] with q
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    apply Real.exp_le_exp.mpr
    have hsq : 0 ≤ ‖y - q‖ ^ 2 / (2 * ell) := by positivity
    rw [gaussianLogDensity_sub]
    dsimp only [C]
    linarith

/-- At each input, the normalized Gaussian posterior is exactly Mathlib's
exponentially tilted reference law. -/
lemma gaussianCloudKernel_apply_eq_tilted
    (ξ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ξ]
    {ell : ℝ} (hell : 0 < ell) (y : EuclideanSpace ℝ ι) :
    cloudKernel ξ (gaussianWeight ell) y =
      ξ.tilted (fun q ↦ gaussianLogDensity ell (y - q)) := by
  rw [cloudKernel_apply ξ (measurable_gaussianWeight ell) y, Measure.tilted]
  apply congrArg (fun g : EuclideanSpace ℝ ι → ℝ≥0∞ ↦ ξ.withDensity g)
  funext q
  rw [← gaussianCloud_eq_integral ξ ell y]
  unfold normalizedCloudDensity gaussianWeight
  rw [ENNReal.ofReal_div_of_pos (gaussianCloud_pos ξ hell y),
    show ENNReal.ofReal (gaussianCloud ξ ell y) = cloudMass ξ (gaussianWeight ell) y from
      ENNReal.ofReal_toReal (gaussianCloudMass_lt_top ξ hell y).ne]
  change (cloudMass ξ (gaussianWeight ell) y)⁻¹ *
      ENNReal.ofReal (Real.exp (gaussianLogDensity ell (y - q))) = _
  rw [div_eq_mul_inv]
  ring

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Exact Gibbs defect identity for a genuinely normalized exponential tilt.
All real KL values are backed by absolute continuity and LLR integrability. -/
theorem toReal_klDiv_tilted_right_eq
    (ν μ : Measure Ω) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (f : Ω → ℝ)
    (hνμ : ν ≪ μ)
    (hllr : Integrable (llr ν μ) ν)
    (hfν : Integrable f ν)
    (hfexp : Integrable (fun x ↦ Real.exp (f x)) μ) :
    (klDiv ν (μ.tilted f)).toReal =
      (klDiv ν μ).toReal - (∫ x, f x ∂ν) +
        Real.log (∫ x, Real.exp (f x) ∂μ) := by
  letI : IsProbabilityMeasure (μ.tilted f) := isProbabilityMeasure_tilted hfexp
  have hνtilt : ν ≪ μ.tilted f := hνμ.trans (absolutelyContinuous_tilted hfexp)
  have hllr_tilt : Integrable (llr ν (μ.tilted f)) ν :=
    integrable_llr_tilted_right hνμ hfν hllr hfexp
  rw [toReal_klDiv hνtilt hllr_tilt, toReal_klDiv hνμ hllr]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one,
    add_sub_cancel_right]
  exact integral_llr_tilted_right hνμ hfν hfexp hllr

/-- Pointwise forward-Gibbs defect: the fixed-reference channel objective is
the cloud objective plus `D(ν ‖ Kξ(y))`.  `ν` is arbitrary, subject only to
its actual finite reference KL and Gaussian log-density integrability. -/
theorem klDiv_reference_add_distortion_eq_cloud_defect
    (ξ ν : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure ξ] [IsProbabilityMeasure ν]
    {ell : ℝ} (hell : 0 < ell) (y : EuclideanSpace ℝ ι)
    (hνξ : ν ≪ ξ)
    (hllr : Integrable (llr ν ξ) ν)
    (hdist : Integrable (fun q ↦ ‖y - q‖ ^ 2 / (2 * ell)) ν) :
    (klDiv ν ξ).toReal + (∫ q, ‖y - q‖ ^ 2 / (2 * ell) ∂ν) =
      (klDiv ν (cloudKernel ξ (gaussianWeight ell) y)).toReal +
        (-Real.log (gaussianCloud ξ ell y) -
          (Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi * ell)) := by
  let f : EuclideanSpace ℝ ι → ℝ := fun q ↦ gaussianLogDensity ell (y - q)
  have hf : Integrable f ν := by
    have h := (integrable_const (-(Fintype.card ι : ℝ) / 2 *
      Real.log (2 * Real.pi * ell))).sub hdist
    apply h.congr
    exact ae_of_all _ fun q ↦ by simp [f, gaussianLogDensity]
  have hg := toReal_klDiv_tilted_right_eq ν ξ f hνξ hllr hf
    (integrable_exp_gaussianLogDensity ξ hell y)
  rw [← gaussianCloudKernel_apply_eq_tilted ξ hell y] at hg
  have hmass : (∫ q, Real.exp (f q) ∂ξ) = gaussianCloud ξ ell y :=
    (gaussianCloud_eq_integral ξ ell y).symm
  rw [hmass] at hg
  have hfsum : (∫ q, f q ∂ν) = -(Fintype.card ι : ℝ) / 2 *
      Real.log (2 * Real.pi * ell) - ∫ q, ‖y - q‖ ^ 2 / (2 * ell) ∂ν := by
    rw [show f = (fun _q : EuclideanSpace ℝ ι ↦ -(Fintype.card ι : ℝ) / 2 *
      Real.log (2 * Real.pi * ell)) - (fun q ↦ ‖y - q‖ ^ 2 / (2 * ell)) by
        funext q; simp [f, gaussianLogDensity]]
    simp only [Pi.sub_apply]
    rw [integral_sub (integrable_const _) hdist, integral_const]
    simp
  rw [hfsum] at hg
  linarith

end
end GaussianZ.RD.Forward

#print axioms GaussianZ.RD.Forward.integrable_exp_gaussianLogDensity
#print axioms GaussianZ.RD.Forward.gaussianCloudKernel_apply_eq_tilted
#print axioms GaussianZ.RD.Forward.toReal_klDiv_tilted_right_eq
#print axioms GaussianZ.RD.Forward.klDiv_reference_add_distortion_eq_cloud_defect

namespace GaussianZ.RD.Forward

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open InformationTheory
open scoped ENNReal NNReal InnerProductSpace Topology

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable [MeasurableSpace.CountableOrCountablyGenerated X Y]

/-- Kernel RN derivatives make fiber KL a.e. measurable whenever the two
composition products are absolutely continuous. -/
theorem aemeasurable_klDiv_kernel_of_compProd_ac
    (μ : Measure X) [IsFiniteMeasure μ]
    (κ η : Kernel X Y) [IsMarkovKernel κ] [IsMarkovKernel η]
    (hac : μ ⊗ₘ κ ≪ μ ⊗ₘ η) :
    AEMeasurable (fun x ↦ klDiv (κ x) (η x)) μ := by
  have hfiber : ∀ᵐ x ∂μ, κ x ≪ η x :=
    Measure.absolutelyContinuous_compProd_right_iff.mp hac
  let F : X → ℝ≥0∞ := fun x ↦
    ∫⁻ y, ENNReal.ofReal (klFun ((κ.rnDeriv η x y).toReal)) ∂(η x)
  have hF : Measurable F := by
    dsimp only [F]
    fun_prop
  have heq : (fun x ↦ klDiv (κ x) (η x)) =ᵐ[μ] F := by
    filter_upwards [hfiber] with x hx
    rw [klDiv_eq_lintegral_klFun_of_ac hx]
    apply lintegral_congr_ae
    filter_upwards [κ.rnDeriv_eq_rnDeriv_measure (η := η) (a := x)] with y hy
    rw [hy]
  exact hF.aemeasurable.congr heq.symm

/-- Finite joint kernel-reference divergence gives a.e. finite and genuinely
integrable fiber divergences, together with the required a.e. measurability. -/
theorem kernel_kl_regular_of_compProd_ne_top
    (μ : Measure X) [IsProbabilityMeasure μ]
    (κ η : Kernel X Y) [IsMarkovKernel κ] [IsMarkovKernel η]
    (hfin : klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η) ≠ ∞) :
    AEMeasurable (fun x ↦ klDiv (κ x) (η x)) μ ∧
      (∀ᵐ x ∂μ, klDiv (κ x) (η x) ≠ ∞) ∧
      Integrable (fun x ↦ (klDiv (κ x) (η x)).toReal) μ := by
  have hac : μ ⊗ₘ κ ≪ μ ⊗ₘ η := (klDiv_ne_top_iff.mp hfin).1
  have hm := aemeasurable_klDiv_kernel_of_compProd_ac μ κ η hac
  have hchain := GaussianZ.RD.klDiv_compProd_right_eq_lintegral μ κ η hac
  have havg : (∫⁻ x, klDiv (κ x) (η x) ∂μ) ≠ ∞ := by
    rwa [← hchain]
  exact ⟨hm, ae_lt_top' hm havg |>.mono fun _ hx ↦ hx.ne,
    integrable_toReal_of_lintegral_ne_top hm havg⟩

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Finiteness of KL against a normalized exponential tilt follows from
finite reference KL and integrability of the tilt exponent. -/
theorem klDiv_tilted_right_ne_top
    (ν μ : Measure Ω) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (f : Ω → ℝ)
    (hνμ : ν ≪ μ)
    (hllr : Integrable (llr ν μ) ν)
    (hfν : Integrable f ν)
    (hfexp : Integrable (fun x ↦ Real.exp (f x)) μ) :
    klDiv ν (μ.tilted f) ≠ ∞ := by
  letI : IsProbabilityMeasure (μ.tilted f) := isProbabilityMeasure_tilted hfexp
  exact klDiv_ne_top (hνμ.trans (absolutelyContinuous_tilted hfexp))
    (integrable_llr_tilted_right hνμ hfν hllr hfexp)

variable {ι : Type*} [Fintype ι]

/-- Finite Gaussian-cloud defect for an arbitrary channel with finite
reference KL and quadratic distortion. -/
theorem klDiv_gaussianCloud_defect_ne_top
    (ξ ν : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure ξ] [IsProbabilityMeasure ν]
    {ell : ℝ} (hell : 0 < ell) (y : EuclideanSpace ℝ ι)
    (hνξ : ν ≪ ξ)
    (hllr : Integrable (llr ν ξ) ν)
    (hdist : Integrable (fun q ↦ ‖y - q‖ ^ 2 / (2 * ell)) ν) :
    klDiv ν (cloudKernel ξ (gaussianWeight ell) y) ≠ ∞ := by
  let f : EuclideanSpace ℝ ι → ℝ := fun q ↦ gaussianLogDensity ell (y - q)
  have hf : Integrable f ν := by
    have h := (integrable_const (-(Fintype.card ι : ℝ) / 2 *
      Real.log (2 * Real.pi * ell))).sub hdist
    apply h.congr
    exact ae_of_all _ fun q ↦ by simp [f, gaussianLogDensity]
  rw [gaussianCloudKernel_apply_eq_tilted ξ hell y]
  exact klDiv_tilted_right_ne_top ν ξ f hνξ hllr hf
    (integrable_exp_gaussianLogDensity ξ hell y)

end
end GaussianZ.RD.Forward

#print axioms GaussianZ.RD.Forward.aemeasurable_klDiv_kernel_of_compProd_ac
#print axioms GaussianZ.RD.Forward.kernel_kl_regular_of_compProd_ne_top
#print axioms GaussianZ.RD.Forward.klDiv_tilted_right_ne_top
#print axioms GaussianZ.RD.Forward.klDiv_gaussianCloud_defect_ne_top
