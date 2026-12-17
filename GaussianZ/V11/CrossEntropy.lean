import GaussianZ.V11.VectorEntropy
import GaussianZ.V11.RelativeEntropy
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Tactic.Linarith

/-! # Cross-entropy against the actual isotropic Gaussian reference

These identities are dimension independent and apply to arbitrary absolutely
continuous output distributions with finite entropy and the indicated second
moment. The conditional statement integrates the identity over a Markov
kernel. No assumption that the reference mean equals the trial mean is
necessary; the squared displacement then becomes the covariance trace when
the reference mean is chosen to be the trial mean.
-/

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace GaussianZ.V11

/-- The actual Gaussian cross-entropy expansion in Part 1, including finiteness
of the extended-real divergence. -/
theorem entropy_sub_isotropicGaussian {n : ℕ}
    (P : Measure (Block n)) [IsProbabilityMeasure P] (m : Block n) {v : ℝ}
    (hv : 0 < v) (hEntropy : HasFiniteDifferentialEntropy P)
    (hCost : Integrable (fun x => ‖x - m‖ ^ 2) P) :
    KL P (isotropicGaussian m v) ≠ ∞ ∧
    differentialEntropy P - gaussianEntropy n v =
      ((∫ x, ‖x - m‖ ^ 2 ∂P) - (n : ℝ) * v) / (2 * v) -
        KLReal P (isotropicGaussian m v) := by
  let Q := isotropicGaussian m v
  have hLog : llr Q volume =ᵐ[volume] fun x =>
      -((n : ℝ) * Real.log (2 * Real.pi * v) / 2) - ‖x - m‖ ^ 2 / (2 * v) := by
    filter_upwards [isotropicGaussian_llr_ae m hv] with x hx
    rw [hx]
    ring
  obtain ⟨hFin, hEq⟩ := Entropy.entropy_sub_quadratic_reference P Q volume
    (fun x => ‖x - m‖ ^ 2) ((n : ℝ) * Real.log (2 * Real.pi * v) / 2) v
    (hEntropy.1.trans (volume_ac_isotropicGaussian m hv))
    (isotropicGaussian_ac_volume m hv) hLog hCost
    (isotropicGaussian_centered_square_integrable m v) hEntropy.2
  change differentialEntropy P - differentialEntropy Q =
      ((∫ x, ‖x - m‖ ^ 2 ∂P) - (∫ x, ‖x - m‖ ^ 2 ∂Q)) / (2 * v) -
        KLReal P Q at hEq
  rw [isotropicGaussian_entropy m hv |>.2, isotropicGaussian_centered_square_integral m hv.le] at hEq
  exact ⟨hFin,hEq⟩

/-- A measurable reference mean yields an actual Markov kernel of Gaussian
translates at fixed variance. -/
def gaussianReferenceKernel {n : ℕ} {U : Type*} [MeasurableSpace U]
    (m : U → Block n) (hm : Measurable m) (v : ℝ) : Kernel U (Block n) :=
  addIndependent (Kernel.deterministic m hm) (isotropicGaussian 0 v)

instance gaussianReferenceKernel_markov {n : ℕ} {U : Type*} [MeasurableSpace U]
    (m : U → Block n) (hm : Measurable m) (v : ℝ) :
    IsMarkovKernel (gaussianReferenceKernel m hm v) := by
  unfold gaussianReferenceKernel
  infer_instance

theorem gaussianReferenceKernel_apply {n : ℕ} {U : Type*} [MeasurableSpace U]
    (m : U → Block n) (hm : Measurable m) (v : ℝ) (u : U) :
    gaussianReferenceKernel m hm v u = isotropicGaussian (m u) v := by
  unfold gaussianReferenceKernel
  rw [addIndependent_apply, Kernel.deterministic_apply, independentSum,
    Measure.dirac_prod, Measure.map_map (by fun_prop) (by fun_prop)]
  change (isotropicGaussian (0 : Block n) v).map (fun x => m u + x) = _
  rw [isotropicGaussian_map_add, add_zero]

/-- Conditional Gaussian cross-entropy identity, with integrability of the
conditional divergences proved rather than assumed. The pointwise and averaged
quadratic moment hypotheses can alternatively be supplied as one integrable
joint moment (see the next theorem).

This theorem does not require a measurable choice of reference in its proof;
if the supplied mean is measurable, gaussianReferenceKernel realizes the
references as an actual kernel. -/
theorem conditional_entropy_sub_isotropicGaussian {n : ℕ} {U : Type*}
    [MeasurableSpace U] (μ : Measure U) [IsProbabilityMeasure μ]
    (κ : Kernel U (Block n)) [IsMarkovKernel κ]
    (m : U → Block n) {v : ℝ} (hv : 0 < v)
    (hEntropy : HasFiniteConditionalDifferentialEntropy μ κ)
    (hCost : ∀ᵐ u ∂μ, Integrable (fun x => ‖x - m u‖ ^ 2) (κ u))
    (hIntCost : Integrable (fun u => ∫ x, ‖x - m u‖ ^ 2 ∂κ u) μ) :
    (∀ᵐ u ∂μ, KL (κ u) (isotropicGaussian (m u) v) ≠ ∞) ∧
    Integrable (fun u => KLReal (κ u) (isotropicGaussian (m u) v)) μ ∧
    conditionalDifferentialEntropy μ κ - gaussianEntropy n v =
      ((∫ u, ∫ x, ‖x - m u‖ ^ 2 ∂κ u ∂μ) - (n : ℝ) * v) / (2 * v) -
        (∫ u, KLReal (κ u) (isotropicGaussian (m u) v) ∂μ) := by
  have hAE : ∀ᵐ u ∂μ, KL (κ u) (isotropicGaussian (m u) v) ≠ ∞ ∧
      differentialEntropy (κ u) - gaussianEntropy n v =
        ((∫ x, ‖x - m u‖ ^ 2 ∂κ u) - (n : ℝ) * v) / (2 * v) -
          KLReal (κ u) (isotropicGaussian (m u) v) := by
    filter_upwards [hEntropy.1, hCost] with u huEnt huCost using
      entropy_sub_isotropicGaussian (κ u) (m u) hv huEnt huCost
  let cost : U → ℝ := fun u => ∫ x, ‖x - m u‖ ^ 2 ∂κ u
  let h : U → ℝ := fun u => differentialEntropy (κ u)
  let d : U → ℝ := fun u => KLReal (κ u) (isotropicGaussian (m u) v)
  have hd : d =ᵐ[μ] fun u => (cost u - (n : ℝ) * v) / (2 * v) -
      (h u - gaussianEntropy n v) := by
    filter_upwards [hAE] with u hu
    have huEq := hu.2
    change h u - gaussianEntropy n v =
      (cost u - (n : ℝ) * v) / (2 * v) - d u at huEq
    linarith
  have hCost' : Integrable (fun u => cost u - (n : ℝ) * v) μ :=
    hIntCost.sub (integrable_const _)
  have hH' : Integrable (fun u => h u - gaussianEntropy n v) μ :=
    hEntropy.2.sub (integrable_const _)
  have hInt : Integrable d μ :=
    ((hCost'.div_const _).sub hH').congr hd.symm
  refine ⟨hAE.mono (fun u hu => hu.1), hInt, ?_⟩
  have hAvg := integral_congr_ae hd
  rw [integral_sub (hCost'.div_const _) hH', integral_div,
    integral_sub hIntCost (integrable_const _), integral_sub hEntropy.2 (integrable_const _),
    integral_const, integral_const] at hAvg
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at hAvg
  change (∫ u, h u ∂μ) - gaussianEntropy n v =
      ((∫ u, cost u ∂μ) - (n : ℝ) * v) / (2 * v) - (∫ u, d u ∂μ)
  linarith

/-- Conditional cross-entropy against the actual Gaussian translate kernel,
assuming only a finite joint quadratic moment and finite conditional entropy. -/
theorem conditional_entropy_sub_gaussianReferenceKernel {n : ℕ} {U : Type*}
    [MeasurableSpace U] (μ : Measure U) [IsProbabilityMeasure μ]
    (κ : Kernel U (Block n)) [IsMarkovKernel κ]
    (m : U → Block n) (hm : Measurable m) {v : ℝ} (hv : 0 < v)
    (hEntropy : HasFiniteConditionalDifferentialEntropy μ κ)
    (hJointCost : Integrable (fun p : U × Block n => ‖p.2 - m p.1‖ ^ 2) (μ.compProd κ)) :
    (∀ᵐ u ∂μ, KL (κ u) (gaussianReferenceKernel m hm v u) ≠ ∞) ∧
    Integrable (fun u => KLReal (κ u) (gaussianReferenceKernel m hm v u)) μ ∧
    conditionalDifferentialEntropy μ κ - gaussianEntropy n v =
      ((∫ p : U × Block n, ‖p.2 - m p.1‖ ^ 2 ∂(μ.compProd κ)) - (n : ℝ) * v) / (2 * v) -
        (∫ u, KLReal (κ u) (gaussianReferenceKernel m hm v u) ∂μ) := by
  have h := (Measure.integrable_compProd_iff hJointCost.aestronglyMeasurable).1 hJointCost
  have hIntCost : Integrable (fun u => ∫ x, ‖x - m u‖ ^ 2 ∂κ u) μ := by
    have hNorm (u : U) (x : Block n) : ‖‖x - m u‖ ^ 2‖ = ‖x - m u‖ ^ 2 :=
      Real.norm_of_nonneg (sq_nonneg _)
    simpa only [hNorm] using h.2
  have hEq := conditional_entropy_sub_isotropicGaussian μ κ m hv hEntropy h.1 hIntCost
  simp_rw [gaussianReferenceKernel_apply, Measure.integral_compProd hJointCost]
  exact hEq

/-- Integrability and almost-everywhere finiteness of conditional divergences
ensure finiteness of the joint divergence with common first marginal, with
the expected conditional divergence equal to its real value. -/
theorem klDiv_compProd_same_left_of_integrable {U X : Type*}
    [MeasurableSpace U] [MeasurableSpace X]
    [MeasurableSpace.CountableOrCountablyGenerated U X]
    (μ : Measure U) [IsProbabilityMeasure μ]
    (κ η : Kernel U X) [IsMarkovKernel κ] [IsMarkovKernel η]
    (hFin : ∀ᵐ u ∂μ, KL (κ u) (η u) ≠ ∞)
    (hInt : Integrable (fun u => KLReal (κ u) (η u)) μ) :
    KL (μ.compProd κ) (μ.compProd η) ≠ ∞ ∧
    KLReal (μ.compProd κ) (μ.compProd η) = (∫ u, KLReal (κ u) (η u) ∂μ) := by
  have hNonneg : ∀ u, 0 ≤ KLReal (κ u) (η u) := fun _ => ENNReal.toReal_nonneg
  have hL : (∫⁻ u, KL (κ u) (η u) ∂μ) =
      ENNReal.ofReal (∫ u, KLReal (κ u) (η u) ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ hNonneg)]
    apply lintegral_congr_ae
    filter_upwards [hFin] with u hu using (ENNReal.ofReal_toReal hu).symm
  have hJoint : KL (μ.compProd κ) (μ.compProd η) =
      ENNReal.ofReal (∫ u, KLReal (κ u) (η u) ∂μ) := by
    exact (RelativeEntropy.klDiv_compProd_same_left_eq_lintegral κ η μ).trans hL
  refine ⟨by rw [hJoint]; simp, ?_⟩
  unfold KLReal
  rw [hJoint, ENNReal.toReal_ofReal (integral_nonneg hNonneg)]
  rfl

/-- Part 1's conditional cross-entropy formula in joint-divergence form. -/
theorem conditional_entropy_sub_gaussianReferenceKernel_jointKL {n : ℕ} {U : Type*}
    [MeasurableSpace U] (μ : Measure U) [IsProbabilityMeasure μ]
    (κ : Kernel U (Block n)) [IsMarkovKernel κ]
    (m : U → Block n) (hm : Measurable m) {v : ℝ} (hv : 0 < v)
    (hEntropy : HasFiniteConditionalDifferentialEntropy μ κ)
    (hJointCost : Integrable (fun p : U × Block n => ‖p.2 - m p.1‖ ^ 2) (μ.compProd κ)) :
    KL (μ.compProd κ) (μ.compProd (gaussianReferenceKernel m hm v)) ≠ ∞ ∧
    conditionalDifferentialEntropy μ κ - gaussianEntropy n v =
      ((∫ p : U × Block n, ‖p.2 - m p.1‖ ^ 2 ∂(μ.compProd κ)) - (n : ℝ) * v) / (2 * v) -
        KLReal (μ.compProd κ) (μ.compProd (gaussianReferenceKernel m hm v)) := by
  obtain ⟨hFin,hInt,hEq⟩ :=
    conditional_entropy_sub_gaussianReferenceKernel μ κ m hm hv hEntropy hJointCost
  obtain ⟨hJointFin,hJointEq⟩ :=
    klDiv_compProd_same_left_of_integrable μ κ (gaussianReferenceKernel m hm v) hFin hInt
  rw [hJointEq]
  exact ⟨hJointFin,hEq⟩

end GaussianZ.V11
