import GaussianZ.Analysis.Intermediate.Gaussian.FullIntermediate
import GaussianZ.Analysis.Intermediate.LateCloudMixture
import GaussianZ.Analysis.VectorRotatedScore
import GaussianZ.ReceiverTwoAWGN
import GaussianZ.StandardGaussianSmoothing
import GaussianZ.PhysicalBridge.CloudKernel

set_option maxHeartbeats 800000

open Filter MeasureTheory ProbabilityTheory Real Set
open InformationTheory
open scoped ENNReal NNReal InnerProductSpace MeasureTheory

namespace GaussianZ.PhysicalBridge

noncomputable section

variable {ι : Type*} [Fintype ι]
open GaussianZ.Analysis.Intermediate
open GaussianZ.Analysis.Intermediate.LateCloudMixture
open GaussianZ.OUModel
open GaussianZ.PhysicalGaussianSmoothing
open GaussianZ.ConditionalSmoothing

lemma vectorGaussianNormalizer_eq_exp {v : ℝ≥0} (hv : v ≠ 0) :
    vectorGaussianNormalizer (E := EuclideanSpace ℝ ι) v =
      Real.exp (-(Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ) / 2 *
        Real.log (2 * Real.pi * (v : ℝ))) := by
  rw [← Real.exp_log (vectorGaussianNormalizer_pos (E := EuclideanSpace ℝ ι) hv)]
  congr 1
  rw [vectorGaussianNormalizer, Real.log_inv, Real.log_pow,
    Real.log_sqrt (by positivity : 0 ≤ 2 * Real.pi * (v : ℝ))]
  ring

lemma gaussianNoise_eq_vectorGaussianMeasure {ell : ℝ} (hell : 0 < ell) :
    gaussianNoise (ι := ι) ell =
      vectorGaussianMeasure (E := EuclideanSpace ℝ ι) ⟨ell, hell.le⟩ 0 := by
  unfold gaussianNoise vectorGaussianMeasure gaussianNoiseDensity
  congr 1
  funext y
  apply congrArg ENNReal.ofReal
  unfold vectorGaussianDensity
  rw [vectorGaussianNormalizer_eq_exp
    (v := (⟨ell, hell.le⟩ : ℝ≥0)) (by intro h; exact hell.ne' (congrArg Subtype.val h))]
  unfold RD.gaussianLogDensity
  rw [← Real.exp_add]
  congr 1
  rw [finrank_euclideanSpace]
  change -(Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi * ell) -
      ‖(0 : EuclideanSpace ℝ ι) - y‖ ^ 2 / (2 * ell) =
    -(Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi * ell) +
      -‖y - (0 : EuclideanSpace ℝ ι)‖ ^ 2 / (2 * ell)
  simp only [sub_zero, zero_sub, norm_neg]
  ring


lemma conv_gaussianNoise {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    gaussianNoise (ι := ι) s ∗ gaussianNoise (ι := ι) t =
      gaussianNoise (ι := ι) (s + t) := by
  letI := isProbabilityMeasure_gaussianNoise (ι := ι) hs
  letI := isProbabilityMeasure_gaussianNoise (ι := ι) ht
  letI := isProbabilityMeasure_gaussianNoise (ι := ι) (add_pos hs ht)
  apply Measure.ext_of_charFun
  funext u
  rw [charFun_conv, gaussianNoise_eq_vectorGaussianMeasure hs,
    gaussianNoise_eq_vectorGaussianMeasure ht,
    gaussianNoise_eq_vectorGaussianMeasure (add_pos hs ht),
    charFun_vectorGaussianMeasure
      (v := (⟨s, hs.le⟩ : ℝ≥0)) (by intro h; exact hs.ne' (congrArg Subtype.val h)),
    charFun_vectorGaussianMeasure
      (v := (⟨t, ht.le⟩ : ℝ≥0)) (by intro h; exact ht.ne' (congrArg Subtype.val h)),
    charFun_vectorGaussianMeasure
      (v := (⟨s + t, (add_pos hs ht).le⟩ : ℝ≥0))
      (by intro h; exact (add_pos hs ht).ne' (congrArg Subtype.val h))]
  rw [← Complex.exp_add]
  congr 1
  simp only [inner_zero_left, Complex.ofReal_zero, zero_mul]
  change (0 : ℂ) - ((s * ‖u‖ ^ 2 / 2 : ℝ) : ℂ) +
      ((0 : ℂ) - ((t * ‖u‖ ^ 2 / 2 : ℝ) : ℂ)) =
    (0 : ℂ) - (((s + t) * ‖u‖ ^ 2 / 2 : ℝ) : ℂ)
  push_cast
  ring



lemma conv_gaussianNoise_isotropicGaussianNoise {s N : ℝ} (hs : 0 < s) (hN : 0 ≤ N) :
    gaussianNoise (ι := ι) s ∗ isotropicGaussianNoise (ι := ι) N =
      gaussianNoise (ι := ι) (s + N) := by
  letI := isProbabilityMeasure_gaussianNoise (ι := ι) hs
  letI := isProbabilityMeasure_isotropicGaussianNoise (ι := ι) hN
  by_cases h0 : N = 0
  · subst N
    simp [isotropicGaussianNoise]
  · have hp : 0 < N := lt_of_le_of_ne hN (Ne.symm h0)
    rw [isotropicGaussianNoise, if_neg h0, conv_gaussianNoise hs hp]


lemma noisedUncenteredJoint_const_eq_translationJoint_conv
    (ν γ η : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure ν] [IsProbabilityMeasure γ] [IsProbabilityMeasure η] :
    noisedUncenteredJoint ν (Kernel.const _ γ) η =
      GaussianZ.translationJoint ν (γ ∗ η) := by
  let e : ((EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι) ≃ᵐ
      (EuclideanSpace ℝ ι × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) :=
    MeasurableEquiv.prodAssoc
  let a : EuclideanSpace ℝ ι × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) →
      EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
    fun p ↦ (p.1, p.2.1 + p.2.2)
  let sh : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι →
      EuclideanSpace ℝ ι × EuclideanSpace ℝ ι := MeasurableEquiv.shearAddRight _
  have he : Measurable e := e.measurable
  have ha : Measurable a := by fun_prop
  have hsh : Measurable sh := (MeasurableEquiv.shearAddRight _).measurable
  have hassoc : ((ν.prod γ).prod η).map e = ν.prod (γ.prod η) :=
    Measure.prodAssoc_prod
  unfold noisedUncenteredJoint additiveNoiseJoint GaussianZ.translationJoint Measure.conv
  rw [Measure.compProd_const]
  change (((ν.prod γ).prod η).map
      (fun x ↦ (x.1.1, x.1.2 + x.2))).map sh =
    (ν.prod ((γ.prod η).map (fun x ↦ x.1 + x.2))).map sh
  calc
    (((ν.prod γ).prod η).map (fun x ↦ (x.1.1, x.1.2 + x.2))).map sh =
        (((ν.prod γ).prod η).map (sh ∘ a ∘ e)) := by
      rw [Measure.map_map hsh (by fun_prop)]
      rfl
    _ = (((((ν.prod γ).prod η).map e).map a).map sh) := by
      symm
      calc
        (((((ν.prod γ).prod η).map e).map a).map sh) =
            ((((ν.prod γ).prod η).map e).map (sh ∘ a)) := Measure.map_map hsh ha
        _ = (((ν.prod γ).prod η).map ((sh ∘ a) ∘ e)) :=
          Measure.map_map (hsh.comp ha) he
        _ = (((ν.prod γ).prod η).map (sh ∘ a ∘ e)) := rfl
    _ = (((ν.prod (γ.prod η)).map a).map sh) := by rw [hassoc]
    _ = (ν.prod ((γ.prod η).map (fun x ↦ x.1 + x.2))).map sh := by
      congr 1
      rw [← Measure.map_id (μ := ν), Measure.map_prod_map ν (γ.prod η)
        measurable_id (by fun_prop : Measurable (fun x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ x.1 + x.2))]
      simp only [Measure.map_id]
      rfl


lemma llr_gaussianNoise_variance_ae {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    let P := gaussianNoise (ι := ι) s
    let Q := gaussianNoise (ι := ι) t
    llr P Q =ᵐ[P] fun y ↦
      RD.gaussianLogDensity s y - RD.gaussianLogDensity t y := by
  let P := gaussianNoise (ι := ι) s
  let Q := gaussianNoise (ι := ι) t
  letI := isProbabilityMeasure_gaussianNoise (ι := ι) hs
  letI := isProbabilityMeasure_gaussianNoise (ι := ι) ht
  have hPv : P ≪ (volume : Measure (EuclideanSpace ℝ ι)) :=
    withDensity_absolutelyContinuous _ _
  have hvQ : (volume : Measure (EuclideanSpace ℝ ι)) ≪ Q := by
    unfold Q gaussianNoise
    exact withDensity_absolutelyContinuous'
      (measurable_gaussianNoiseDensity t).aemeasurable
      (ae_of_all _ fun y ↦ (RD.gaussianWeight_pos t 0 y).ne')
  have hPQ : P ≪ Q := hPv.trans hvQ
  have hQrepr : Q = volume.withDensity (gaussianNoiseDensity t) := rfl
  letI : IsProbabilityMeasure
      (volume.withDensity (gaussianNoiseDensity (ι := ι) t)) := by
    rw [← hQrepr]
    infer_instance
  have hbase := llr_withDensity_right_ae P volume (gaussianNoiseDensity t)
    (measurable_gaussianNoiseDensity t) (by rwa [← hQrepr])
  have hlogP : llr P volume =ᵐ[P]
      fun y ↦ Real.log (gaussianNoiseDensity s y).toReal := by
    have hrn := hPv.ae_le (Measure.rnDeriv_withDensity volume
      (measurable_gaussianNoiseDensity s))
    filter_upwards [hrn] with y hy
    change Real.log ((P.rnDeriv volume y).toReal) = _
    rw [show P = volume.withDensity (gaussianNoiseDensity s) from rfl, hy]
  filter_upwards [hbase, hlogP] with y hyQ hyP
  change llr P Q y = _
  rw [hQrepr, hyQ, hyP, log_gaussianNoiseDensity_toReal,
    log_gaussianNoiseDensity_toReal]

lemma klDiv_gaussianNoise_variance_ne_top {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    klDiv (gaussianNoise (ι := ι) s) (gaussianNoise (ι := ι) t) ≠ ∞ := by
  let P := gaussianNoise (ι := ι) s
  let Q := gaussianNoise (ι := ι) t
  letI := isProbabilityMeasure_gaussianNoise (ι := ι) hs
  letI := isProbabilityMeasure_gaussianNoise (ι := ι) ht
  have hPQ : P ≪ Q := by
    apply (withDensity_absolutelyContinuous
      (volume : Measure (EuclideanSpace ℝ ι)) (gaussianNoiseDensity s)).trans
    unfold Q gaussianNoise
    exact withDensity_absolutelyContinuous'
      (measurable_gaussianNoiseDensity t).aemeasurable
      (ae_of_all _ fun y ↦ (RD.gaussianWeight_pos t 0 y).ne')
  have hnorm : Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) P :=
    integrable_norm_sq_of_exact_mgf P hs.le
      (integrable_and_integral_exp_inner_gaussianNoise hs)
  have hformula : Integrable (fun y : EuclideanSpace ℝ ι ↦
      RD.gaussianLogDensity s y - RD.gaussianLogDensity t y) P := by
    have hdecomp : (fun y : EuclideanSpace ℝ ι ↦
        RD.gaussianLogDensity s y - RD.gaussianLogDensity t y) =
        fun y ↦ (-(Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi * s) +
          (Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi * t)) +
          (1 / (2 * t) - 1 / (2 * s)) * ‖y‖ ^ 2 := by
      funext y
      unfold RD.gaussianLogDensity
      ring
    rw [hdecomp]
    exact (integrable_const _).add (hnorm.const_mul _)
  apply klDiv_ne_top hPQ
  exact hformula.congr (llr_gaussianNoise_variance_ae (ι := ι) hs ht).symm

lemma klDiv_gaussianNoise_translate_variance_ne_top
    (q : EuclideanSpace ℝ ι) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    klDiv ((gaussianNoise (ι := ι) s).map (fun z ↦ q + z))
      ((gaussianNoise (ι := ι) t).map (fun z ↦ q + z)) ≠ ∞ := by
  letI := isProbabilityMeasure_gaussianNoise (ι := ι) hs
  letI := isProbabilityMeasure_gaussianNoise (ι := ι) ht
  rw [show (fun z : EuclideanSpace ℝ ι ↦ q + z) = MeasurableEquiv.addLeft q from rfl,
    GaussianZ.WeightedInformation.klDiv_map_measurableEquiv]
  exact klDiv_gaussianNoise_variance_ne_top hs ht

lemma klDiv_translationJoint_gaussianNoise_ne_top
    (ν : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ν]
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    klDiv (GaussianZ.translationJoint ν (gaussianNoise s))
      (GaussianZ.translationJoint ν (gaussianNoise t)) ≠ ∞ := by
  letI := isProbabilityMeasure_gaussianNoise (ι := ι) hs
  letI := isProbabilityMeasure_gaussianNoise (ι := ι) ht
  rw [← GaussianZ.compProd_translationKernel ν (gaussianNoise s),
    ← GaussianZ.compProd_translationKernel ν (gaussianNoise t)]
  have hfin (q : EuclideanSpace ℝ ι) :
      klDiv (GaussianZ.translationKernel (gaussianNoise s) q)
        (GaussianZ.translationKernel (gaussianNoise t) q) ≠ ∞ := by
    rw [GaussianZ.translationKernel_apply, GaussianZ.translationKernel_apply]
    exact klDiv_gaussianNoise_translate_variance_ne_top q hs ht
  have hac : ν ⊗ₘ GaussianZ.translationKernel (gaussianNoise s) ≪
      ν ⊗ₘ GaussianZ.translationKernel (gaussianNoise t) :=
    Measure.absolutelyContinuous_compProd_right_iff.2 <| ae_of_all _ fun q ↦
      (klDiv_ne_top_iff.mp (hfin q)).1
  rw [GaussianZ.RDAudit.klDiv_compProd_right_eq_lintegral _ _ _ hac]
  have heq (q : EuclideanSpace ℝ ι) :
      klDiv (GaussianZ.translationKernel (gaussianNoise s) q)
        (GaussianZ.translationKernel (gaussianNoise t) q) =
      klDiv (gaussianNoise (ι := ι) s) (gaussianNoise (ι := ι) t) := by
    rw [GaussianZ.translationKernel_apply, GaussianZ.translationKernel_apply]
    letI := isProbabilityMeasure_gaussianNoise (ι := ι) hs
    letI := isProbabilityMeasure_gaussianNoise (ι := ι) ht
    rw [show (fun z : EuclideanSpace ℝ ι ↦ q + z) = MeasurableEquiv.addLeft q from rfl,
      GaussianZ.WeightedInformation.klDiv_map_measurableEquiv]
  simp_rw [heq]
  simp [klDiv_gaussianNoise_variance_ne_top (ι := ι) hs ht]


lemma integrable_snd_norm_sq_prod
    (ν γ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure γ]
    (hγ : Integrable (fun z : EuclideanSpace ℝ ι ↦ ‖z‖ ^ 2) γ) :
    Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ‖p.2‖ ^ 2)
      (ν.prod γ) := by
  have hiff := integrable_map_measure (μ := ν.prod γ) (f := Prod.snd)
    (g := fun z : EuclideanSpace ℝ ι ↦ ‖z‖ ^ 2) (by fun_prop)
      measurable_snd.aemeasurable
  apply hiff.mp
  have hmap : (ν.prod γ).map Prod.snd = γ := by
    simpa only [measure_univ, one_smul] using Measure.map_snd_prod (μ := ν) (ν := γ)
  rw [hmap]
  exact hγ

lemma integrable_norm_sq_gaussianNoise {s : ℝ} (hs : 0 < s) :
    Integrable (fun z : EuclideanSpace ℝ ι ↦ ‖z‖ ^ 2) (gaussianNoise s) := by
  letI := isProbabilityMeasure_gaussianNoise (ι := ι) hs
  exact integrable_norm_sq_of_exact_mgf _ hs.le
    (integrable_and_integral_exp_inner_gaussianNoise hs)

/-- The first raw Gaussian joint-noise moment is automatic from its Gaussian
second moment, on the actual product with the arbitrary source law. -/

lemma integrable_snd_norm_sq_gaussianNoise_joint
    (ν : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ν]
    {ell : ℝ} (hell : 0 < ell) :
    Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      ‖p.2‖ ^ 2) (ν.prod (gaussianNoise ell)) := by
  letI := isProbabilityMeasure_gaussianNoise (ι := ι) hell
  exact integrable_snd_norm_sq_prod ν _ (integrable_norm_sq_gaussianNoise hell)

/-- The second raw noised joint moment is likewise automatic from the two
independent Gaussian second moments.  The arbitrary input and its second
moment are not used for this integrability fact. -/

lemma integrable_snd_norm_sq_noisedGaussian_joint
    (ν : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ν]
    {ell N : ℝ} (hell : 0 < ell) (hN : 0 ≤ N) :
    Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      ‖p.2‖ ^ 2) (additiveNoiseJoint
        (ν ⊗ₘ (Kernel.const _ (gaussianNoise ell))) (isotropicGaussianNoise N)) := by
  letI := isProbabilityMeasure_gaussianNoise (ι := ι) hell
  letI := isProbabilityMeasure_isotropicGaussianNoise (ι := ι) hN
  have hz : Integrable
      (fun x : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι ↦
        ‖x.1.2‖ ^ 2)
      ((ν.prod (gaussianNoise ell)).prod (isotropicGaussianNoise N)) :=
    (integrable_snd_norm_sq_gaussianNoise_joint ν hell).comp_fst _
  have hn : Integrable
      (fun x : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι ↦
        ‖x.2‖ ^ 2)
      ((ν.prod (gaussianNoise ell)).prod (isotropicGaussianNoise N)) :=
    (integrable_norm_sq_isotropicGaussianNoise (ι := ι) hN).comp_snd _
  have hzmeas : Measurable
      (fun x : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι ↦ x.1.2) := by
    fun_prop
  have hnmeas : Measurable
      (fun x : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι ↦ x.2) := by
    fun_prop
  have hz2 : MemLp
      (fun x : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι ↦ x.1.2)
      2 ((ν.prod (gaussianNoise ell)).prod (isotropicGaussianNoise N)) :=
    (memLp_two_iff_integrable_sq_norm hzmeas.aestronglyMeasurable).2 hz
  have hn2 : MemLp
      (fun x : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι ↦ x.2)
      2 ((ν.prod (gaussianNoise ell)).prod (isotropicGaussianNoise N)) :=
    (memLp_two_iff_integrable_sq_norm hnmeas.aestronglyMeasurable).2 hn
  have hsq := (memLp_two_iff_integrable_sq_norm (hz2.add hn2).aestronglyMeasurable).1
    (hz2.add hn2)
  rw [Measure.compProd_const]
  unfold additiveNoiseJoint
  have hmapmeas : Measurable
      (fun x : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι ↦
        (x.1.1, x.1.2 + x.2)) := by fun_prop
  have hiff := integrable_map_measure
    (μ := (ν.prod (gaussianNoise ell)).prod (isotropicGaussianNoise N))
    (f := fun x : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι ↦
      (x.1.1, x.1.2 + x.2))
    (g := fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ‖p.2‖ ^ 2)
    (by fun_prop) hmapmeas.aemeasurable
  apply hiff.mpr
  simpa only [Function.comp_def, Pi.add_apply] using hsq


lemma noisedUncenteredJoint_eq_actualTranslationJoint
    (ν : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ν]
    {ℓ N : ℝ} (hℓ : 0 < ℓ) (hN : 0 ≤ N) :
    noisedUncenteredJoint ν (Kernel.const _ (gaussianNoise ℓ))
        (isotropicGaussianNoise N) =
      GaussianZ.translationJoint ν (gaussianNoise (ℓ + N)) := by
  letI := isProbabilityMeasure_gaussianNoise (ι := ι) hℓ
  letI := isProbabilityMeasure_isotropicGaussianNoise (ι := ι) hN
  rw [noisedUncenteredJoint_const_eq_translationJoint_conv,
    conv_gaussianNoise_isotropicGaussianNoise hℓ hN]

lemma noisedInformation_ne_top_of_secondMoment
    (ν : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ν]
    {ℓ N : ℝ} (hℓ : 0 < ℓ) (hN : 0 ≤ N)
    (hsecond : Integrable (fun q : EuclideanSpace ℝ ι ↦ ‖q‖ ^ 2) ν) :
    let Un := noisedUncenteredJoint ν (Kernel.const _ (gaussianNoise ℓ))
      (isotropicGaussianNoise N)
    klDiv Un (Un.fst.prod Un.snd) ≠ ∞ := by
  letI := isProbabilityMeasure_gaussianNoise (ι := ι) (add_pos_of_pos_of_nonneg hℓ hN)
  have hZ : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      ‖p.2‖ ^ 2) (ν.prod (gaussianNoise (ℓ + N))) :=
    integrable_snd_norm_sq_prod ν _ (integrable_norm_sq_gaussianNoise
      (add_pos_of_pos_of_nonneg hℓ hN))
  have h := gaussian_jointInformation_ne_top_and_centered_aTerm_integral ν
    (add_pos_of_pos_of_nonneg hℓ hN) hsecond hZ
  rw [noisedUncenteredJoint_eq_actualTranslationJoint ν hℓ hN]
  have hfst : (GaussianZ.translationJoint ν (gaussianNoise (ℓ + N))).fst = ν := by
    rw [← GaussianZ.compProd_translationKernel, Measure.fst_compProd]
  simpa only [hfst] using h.1

lemma noisedReference_and_output_ne_top
    (ν : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ν]
    {ℓ r N : ℝ} (hℓ : 0 < ℓ) (hr : 0 < r) (hN : 0 ≤ N) :
    let Un := noisedUncenteredJoint ν (Kernel.const _ (gaussianNoise ℓ))
      (isotropicGaussianNoise N)
    let S := syntheticJoint ν ℓ r
    klDiv Un S ≠ ∞ ∧ klDiv Un.snd S.snd ≠ ∞ := by
  letI := isProbabilityMeasure_gaussianNoise (ι := ι) hℓ
  letI := isProbabilityMeasure_gaussianNoise (ι := ι) (div_pos hℓ hr)
  letI := isProbabilityMeasure_gaussianNoise (ι := ι)
    (add_pos_of_pos_of_nonneg hℓ hN)
  letI := isProbabilityMeasure_isotropicGaussianNoise (ι := ι) hN
  letI : IsProbabilityMeasure
      (noisedUncenteredJoint ν (Kernel.const _ (gaussianNoise ℓ))
        (isotropicGaussianNoise N)) := by
    unfold noisedUncenteredJoint additiveNoiseJoint
    infer_instance
  letI : IsProbabilityMeasure (syntheticJoint (ι := ι) ν ℓ r) := by
    unfold syntheticJoint GaussianZ.translationJoint
    infer_instance
  have hPS : klDiv
      (noisedUncenteredJoint ν (Kernel.const _ (gaussianNoise ℓ))
        (isotropicGaussianNoise N)) (syntheticJoint ν ℓ r) ≠ ∞ := by
    rw [noisedUncenteredJoint_eq_actualTranslationJoint ν hℓ hN]
    exact klDiv_translationJoint_gaussianNoise_ne_top ν
      (add_pos_of_pos_of_nonneg hℓ hN) (div_pos hℓ hr)
  refine ⟨hPS, ?_⟩
  have hDPI := klDiv_map_le
    (noisedUncenteredJoint ν (Kernel.const _ (gaussianNoise ℓ))
      (isotropicGaussianNoise N)) (syntheticJoint ν ℓ r) measurable_snd
  exact ne_top_of_le_ne_top hPS hDPI


/-- The actual Gaussian/noised intermediate comparison with every finite-KL
and both Gaussian joint-noise moments discharged from the genuine channel
laws.  The remaining hypotheses are the original parameter inequalities and
the arbitrary input's raw second moment. -/
theorem gaussianZ_weighted_sourceWidth_cloudInformation_le_actualGaussianInformation_of_rawMoments
    (ν : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ν]
    {θ N ℓ w : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hN : 0 ≤ N) (hℓ : 0 < ℓ) (hw : 0 < w)
    (h : 4 * (N / ℓ) * (ℓ * (1 - θ)^2 + w * θ) ≤ (1 - θ) * (w - 4 * ℓ))
    (hsecond : Integrable (fun q : EuclideanSpace ℝ ι ↦ ‖q‖ ^ 2) ν) :
    let P := GaussianZ.translationJoint ν (gaussianNoise ℓ)
    let Un := noisedUncenteredJoint ν (Kernel.const _ (gaussianNoise ℓ))
      (isotropicGaussianNoise N)
    klDiv P (ν.prod P.snd) ≠ ∞ ∧
      θ * (klDiv P (ν.prod P.snd)).toReal + (1 - θ) * cloudInformation ν w ≤
        (klDiv Un (Un.fst.prod Un.snd)).toReal := by
  letI := isProbabilityMeasure_isotropicGaussianNoise (ι := ι) hN
  have hr : 0 < rStar θ (N / ℓ) := rStar_pos hθ0 hθ1 (div_nonneg hN hℓ.le)
  have href := noisedReference_and_output_ne_top ν hℓ hr hN
  have hinfo := noisedInformation_ne_top_of_secondMoment ν hℓ hN hsecond
  exact gaussianZ_weighted_sourceWidth_cloudInformation_le_actualGaussianInformation
    ν hθ0 hθ1 hN hℓ hw h hsecond
    (integrable_snd_norm_sq_gaussianNoise_joint ν hℓ)
    (integrable_snd_norm_sq_noisedGaussian_joint ν hℓ hN) href.1 hinfo href.2


lemma llr_stdGaussian_mixtureLaw_ae {n : ℕ}
    (ξ : Measure (GaussianZ.BlockGaussian.Block n)) [IsProbabilityMeasure ξ]
    {w : ℝ} (hw : 0 < w) :
    llr (stdGaussian (GaussianZ.BlockGaussian.Block n)) (mixtureLaw ξ w) =ᵐ[
      stdGaussian (GaussianZ.BlockGaussian.Block n)]
      fun y ↦ Real.log (blockStdGaussianDensity y).toReal -
        Real.log (RD.cloudMass ξ (RD.gaussianWeight w) y).toReal := by
  let S := stdGaussian (GaussianZ.BlockGaussian.Block n)
  let M := mixtureLaw ξ w
  letI := isProbabilityMeasure_mixtureLaw ξ hw
  have hSv : S ≪ (volume : Measure (GaussianZ.BlockGaussian.Block n)) := by
    rw [show S = volume.withDensity blockStdGaussianDensity from
      stdGaussian_block_eq_withDensity]
    exact withDensity_absolutelyContinuous _ _
  have hvM : (volume : Measure (GaussianZ.BlockGaussian.Block n)) ≪ M :=
    volume_absolutelyContinuous_mixtureLaw ξ hw
  have hSM : S ≪ M := hSv.trans hvM
  have hMrepr : M = volume.withDensity (RD.cloudMass ξ (RD.gaussianWeight w)) :=
    mixtureLaw_eq_withDensity ξ hw
  letI : IsProbabilityMeasure
      (volume.withDensity (RD.cloudMass ξ (RD.gaussianWeight w))) := by
    rw [← hMrepr]
    infer_instance
  have hbase := llr_withDensity_right_ae S volume
    (RD.cloudMass ξ (RD.gaussianWeight w))
    (RD.measurable_cloudMass ξ (RD.measurable_gaussianWeight w)) (by rwa [← hMrepr])
  have hlogS : llr S volume =ᵐ[S]
      fun y ↦ Real.log (blockStdGaussianDensity y).toReal := by
    have hrn := hSv.ae_le (Measure.rnDeriv_withDensity volume
      measurable_blockStdGaussianDensity)
    filter_upwards [hrn] with y hy
    change Real.log ((S.rnDeriv volume y).toReal) = _
    rw [show S = volume.withDensity blockStdGaussianDensity from
      stdGaussian_block_eq_withDensity, hy]
  filter_upwards [hbase, hlogS] with y hyM hyS
  change llr S M y = _
  rw [hMrepr, hyM, hyS]

/-- A genuinely Gaussian-smoothed output has finite divergence to every
Gaussian-mixture late-cloud reference, from the two raw second-moment inputs. -/
theorem klDiv_additiveJoint_stdGaussian_snd_mixtureLaw_ne_top {n : ℕ}
    (ρ ξ : Measure (GaussianZ.BlockGaussian.Block n))
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure ξ]
    (f : GaussianZ.BlockGaussian.Block n → GaussianZ.BlockGaussian.Block n)
    (hf : Measurable f)
    (hmoment : Integrable (fun x ↦ ‖f x‖ ^ 2 / 2) ρ)
    (hξ : Integrable (fun q : GaussianZ.BlockGaussian.Block n ↦ ‖q‖ ^ 2) ξ)
    {w : ℝ} (hw : 0 < w) :
    klDiv (additiveJoint ρ (stdGaussian (GaussianZ.BlockGaussian.Block n)) f hf).snd
      (mixtureLaw ξ w) ≠ ∞ := by
  let μ := (additiveJoint ρ (stdGaussian (GaussianZ.BlockGaussian.Block n)) f hf).snd
  let S := stdGaussian (GaussianZ.BlockGaussian.Block n)
  let M := mixtureLaw ξ w
  letI := isProbabilityMeasure_mixtureLaw ξ hw
  have hμS : klDiv μ S ≠ ∞ := by
    dsimp only [μ, S]
    rw [additiveJoint_stdGaussian_eq_compProd ρ f hf]
    exact (GaussianZ.InformationFiniteness.klDiv_mi_ne_top_of_reference_ne_top ρ
      (GaussianZ.OriginalInformation.shiftedAWGNKernel f hf) S
      (GaussianZ.OriginalInformation.klDiv_compProd_shiftedAWGN_ne_top
        ρ f hf hmoment)).2
  have hSv : S ≪ (volume : Measure (GaussianZ.BlockGaussian.Block n)) := by
    rw [show S = volume.withDensity blockStdGaussianDensity from
      stdGaussian_block_eq_withDensity]
    exact withDensity_absolutelyContinuous _ _
  have hSM : S ≪ M := hSv.trans (volume_absolutelyContinuous_mixtureLaw ξ hw)
  have hμsecond : Integrable (fun y : GaussianZ.BlockGaussian.Block n ↦ ‖y‖ ^ 2) μ :=
    integrable_norm_sq_additiveJoint_stdGaussian_snd ρ f hf hmoment
  have hformula : llr S M =ᵐ[μ] fun y ↦
      Real.log (blockStdGaussianDensity y).toReal -
        Real.log (RD.cloudMass ξ (RD.gaussianWeight w) y).toReal :=
    (klDiv_ne_top_iff.mp hμS).1.ae_le (llr_stdGaussian_mixtureLaw_ae ξ hw)
  have hstd : Integrable (fun y ↦ Real.log (blockStdGaussianDensity y).toReal) μ :=
    integrable_log_blockStdGaussianDensity_of_secondMoment μ hμsecond
  have hcloud : Integrable
      (fun y ↦ Real.log (RD.cloudMass ξ (RD.gaussianWeight w) y).toReal) μ := by
    exact RD.Forward.integrable_log_gaussianCloud_of_secondMoment μ ξ hw hμsecond hξ
  have hlog : Integrable (llr S M) μ :=
    (hstd.sub hcloud).congr hformula.symm
  exact (llr_change_of_right_reference μ S M hμS hSM hlog).1


/-- Swapping a finite-information joint law and disintegrating it supplies the
exact composition-product information guard, with no orientation mismatch. -/
theorem klDiv_swap_compProd_condKernel_ne_top {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (P : Measure (E × E)) [IsProbabilityMeasure P]
    (hMI : klDiv P (P.fst.prod P.snd) ≠ ∞) :
    let J := P.map (MeasurableEquiv.prodComm : E × E ≃ᵐ E × E)
    klDiv (J.fst ⊗ₘ J.condKernel)
      (J.fst.prod (J.fst ⊗ₘ J.condKernel).snd) ≠ ∞ := by
  let e : E × E ≃ᵐ E × E := MeasurableEquiv.prodComm
  let J := P.map e
  change klDiv (J.fst ⊗ₘ J.condKernel)
    (J.fst.prod (J.fst ⊗ₘ J.condKernel).snd) ≠ ∞
  have hdis : J.fst ⊗ₘ J.condKernel = J := J.disintegrate J.condKernel
  have hprod : (P.fst.prod P.snd).map e = J.fst.prod J.snd := by
    dsimp only [J, e]
    change (P.fst.prod P.snd).map Prod.swap =
      (P.map Prod.swap).fst.prod (P.map Prod.swap).snd
    rw [Measure.prod_swap, Measure.fst_map_swap, Measure.snd_map_swap]
  have hswap : klDiv J (J.fst.prod J.snd) = klDiv P (P.fst.prod P.snd) := by
    calc
      klDiv J (J.fst.prod J.snd) = klDiv (P.map e) ((P.fst.prod P.snd).map e) := by
        rw [hprod]
      _ = klDiv P (P.fst.prod P.snd) :=
        GaussianZ.WeightedInformation.klDiv_map_measurableEquiv _ _ e
  rw [hdis, hswap]
  exact hMI



/-- A subgaussian MGF majorant centered at zero forces zero mean.  The proof
uses only the MGF derivative and the resulting local maximum at zero. -/
theorem integral_eq_zero_of_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0}
    (hX : ProbabilityTheory.HasSubgaussianMGF X c μ) :
    (∫ ω, X ω ∂μ) = 0 := by
  have ht : 0 ∈ interior (integrableExpSet X μ) := by
    simp [hX.integrableExpSet_eq_univ]
  have hg : HasDerivAt (fun t : ℝ ↦ (c : ℝ) * t ^ 2 / 2) 0 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).pow 2).const_mul ((c : ℝ) / 2)
    have heq : (fun y : ℝ ↦ (c : ℝ) / 2 * y ^ 2) =
        (fun y : ℝ ↦ (c : ℝ) * y ^ 2 / 2) := by
      funext y
      ring
    rw [← heq]
    simpa using h
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp ((c : ℝ) * t ^ 2 / 2)) 0 0 := by
    simpa using hg.exp
  have hmax : IsLocalMax
      (fun t ↦ mgf X μ t - Real.exp ((c : ℝ) * t ^ 2 / 2)) 0 := by
    filter_upwards [] with t
    have hle := hX.mgf_le t
    have hzero : mgf X μ 0 = 1 := by simp [mgf]
    rw [hzero]
    simpa using sub_le_sub_right hle 1
  have hsub := (hasDerivAt_mgf ht).sub hexp
  have hz := hmax.hasDerivAt_eq_zero hsub
  simpa using hz



/-- Centered vector MGF bounds force the vector mean to be the center. -/
theorem integral_eq_center_of_centered_mgf {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (P : Measure E) [IsProbabilityMeasure P] (q : E) {K : ℝ} (hK : 0 ≤ K)
    (hid : Integrable (fun y : E ↦ y) P)
    (hmgf : ∀ t : E,
      Integrable (fun y ↦ Real.exp (inner ℝ t (y - q))) P ∧
        (∫ y, Real.exp (inner ℝ t (y - q)) ∂P) ≤
          Real.exp (K * ‖t‖ ^ 2 / 2)) :
    (∫ y, y ∂P) = q := by
  have hidsub : Integrable (fun y : E ↦ y - q) P := hid.sub (integrable_const q)
  have hinner (u : E) : (∫ y, inner ℝ u (y - q) ∂P) = 0 := by
    let c : ℝ≥0 := ⟨K * ‖u‖ ^ 2, mul_nonneg hK (sq_nonneg _)⟩
    have hscalar : ProbabilityTheory.HasSubgaussianMGF
        (fun y : E ↦ inner ℝ u (y - q)) c P := by
      constructor
      · intro s
        have hi := (hmgf (s • u)).1
        apply hi.congr
        filter_upwards [] with y
        rw [real_inner_smul_left]
      · intro s
        have hb := (hmgf (s • u)).2
        unfold mgf
        convert hb using 1
        · congr 1
          funext y
          congr 1
          rw [real_inner_smul_left]
        · simp only [c, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
          congr 1
          change K * ‖u‖ ^ 2 * s ^ 2 / 2 = K * (s ^ 2 * ‖u‖ ^ 2) / 2
          ring
    exact integral_eq_zero_of_hasSubgaussianMGF P hscalar
  have hcenter : (∫ y, y - q ∂P) = 0 := by
    apply ext_inner_left ℝ
    intro u
    rw [← integral_inner hidsub u]
    simp [hinner u]
  have hsplit := integral_sub hid (integrable_const q)
  simp at hsplit
  rw [hcenter] at hsplit
  exact sub_eq_zero.mp hsplit.symm



lemma cloudOutput_gaussian_eq_withDensity
    (μ ξ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ξ] {ell : ℝ} (hell : 0 < ell) :
    letI := RD.isMarkovKernel_gaussianCloud ξ hell
    RD.cloudOutput μ ξ (RD.gaussianWeight ell) =
      ξ.withDensity (fun q ↦ ∫⁻ y,
        RD.normalizedCloudDensity ξ (RD.gaussianWeight ell) y q ∂μ) := by
  letI := RD.isMarkovKernel_gaussianCloud ξ hell
  have hnorm := RD.measurable_normalizedCloudDensity ξ
    (RD.measurable_gaussianWeight ell)
  have hF : Measurable (fun q ↦ ∫⁻ y,
      RD.normalizedCloudDensity ξ (RD.gaussianWeight ell) y q ∂μ) :=
    hnorm.lintegral_prod_left'
  refine Measure.ext_of_lintegral _ (fun φ hφ ↦ ?_)
  change (∫⁻ q, φ q ∂((μ ⊗ₘ RD.cloudKernel ξ (RD.gaussianWeight ell)).snd)) = _
  rw [Measure.snd, lintegral_map hφ measurable_snd,
    Measure.lintegral_compProd (f := fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ φ p.2) (hφ.comp measurable_snd)]
  simp_rw [RD.cloudKernel, Kernel.lintegral_withDensity _ hnorm _ hφ]
  simp only [Kernel.const_apply]
  rw [lintegral_lintegral_swap (μ := μ) (ν := ξ)
    (f := fun y q ↦ RD.normalizedCloudDensity ξ (RD.gaussianWeight ell) y q * φ q)
    (by exact (hnorm.mul (hφ.comp measurable_snd)).aemeasurable)]
  rw [lintegral_withDensity_eq_lintegral_mul _ hF hφ]
  apply lintegral_congr
  intro q
  rw [lintegral_mul_const (φ q) (hnorm.of_uncurry_right (y := q))]
  rfl

lemma isProbabilityMeasure_backwardCloudMeasure_ae_of_cloudOutput_self
    (μ ξ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ξ] {ell : ℝ} (hell : 0 < ell)
    (hself : RD.cloudOutput μ ξ (RD.gaussianWeight ell) = ξ) :
    ∀ᵐ q ∂ξ, IsProbabilityMeasure
      (RD.backwardCloudMeasure μ ξ (RD.gaussianWeight ell) q) := by
  letI := RD.isMarkovKernel_gaussianCloud ξ hell
  let F : EuclideanSpace ℝ ι → ℝ≥0∞ := fun q ↦ ∫⁻ y,
    RD.normalizedCloudDensity ξ (RD.gaussianWeight ell) y q ∂μ
  have hnorm := RD.measurable_normalizedCloudDensity ξ
    (RD.measurable_gaussianWeight ell)
  have hF : Measurable F := hnorm.lintegral_prod_left'
  have hout : ξ.withDensity F = ξ.withDensity 1 := by
    rw [← cloudOutput_gaussian_eq_withDensity μ ξ hell, hself, withDensity_one]
  have hae : F =ᵐ[ξ] 1 :=
    (withDensity_eq_iff_of_sigmaFinite hF.aemeasurable measurable_const.aemeasurable).mp hout
  filter_upwards [hae] with q hq
  constructor
  rw [RD.backwardCloudMeasure_univ]
  change F q = 1
  exact hq



/-- The attained cloud's self-consistency and all-action MGF bound imply the
conditional center required by late-cloud Jensen, on the actual backward
probability fibers. -/
theorem backwardCloud_mean_ae_of_self_and_all_actions
    (μ ξ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ξ] {ell : ℝ} (hell : 0 < ell)
    (hself : RD.cloudOutput μ ξ (RD.gaussianWeight ell) = ξ)
    (h_all : ∀ j : EuclideanSpace ℝ ι,
      (∫⁻ y, RD.normalizedCloudDensity ξ (RD.gaussianWeight ell) y j ∂μ) ≤ 1)
    (hid : ∀ᵐ q ∂ξ,
      Integrable (fun y : EuclideanSpace ℝ ι ↦ y)
        (RD.backwardCloudMeasure μ ξ (RD.gaussianWeight ell) q)) :
    ∀ᵐ q ∂ξ, (∫ y, y ∂RD.backwardCloudMeasure μ ξ (RD.gaussianWeight ell) q) = q := by
  filter_upwards [isProbabilityMeasure_backwardCloudMeasure_ae_of_cloudOutput_self
    μ ξ hell hself, hid] with q hqP hqid
  letI := hqP
  apply integral_eq_center_of_centered_mgf _ q hell.le hqid
  intro t
  have hi := RD.integrable_exp_inner_backwardCloud_of_all_actions μ ξ hell q t (h_all)
  refine ⟨hi, ?_⟩
  have hb := RD.gaussian_backward_mgf_le_of_all_actions μ ξ hell q t (h_all)
  apply (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp
  rw [ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
  exact hb




/-- Regular-kernel form of the backward conditional center for the actual
swapped forward-cloud disintegration. -/
theorem condKernel_swap_mean_ae_of_self_and_all_actions
    (μ ξ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ξ] {ell : ℝ} (hell : 0 < ell)
    (hself : RD.cloudOutput μ ξ (RD.gaussianWeight ell) = ξ)
    (h_all : ∀ j : EuclideanSpace ℝ ι,
      (∫⁻ y, RD.normalizedCloudDensity ξ (RD.gaussianWeight ell) y j ∂μ) ≤ 1)
    (hid : ∀ᵐ q ∂ξ,
      Integrable (fun y : EuclideanSpace ℝ ι ↦ y)
        (RD.backwardCloudMeasure μ ξ (RD.gaussianWeight ell) q)) :
    letI := RD.isMarkovKernel_gaussianCloud ξ hell
    let J := (μ ⊗ₘ RD.cloudKernel ξ (RD.gaussianWeight ell)).map MeasurableEquiv.prodComm
    ∀ᵐ q ∂ξ, (∫ y, y ∂J.condKernel q) = q := by
  letI := RD.isMarkovKernel_gaussianCloud ξ hell
  let J := (μ ⊗ₘ RD.cloudKernel ξ (RD.gaussianWeight ell)).map MeasurableEquiv.prodComm
  change ∀ᵐ q ∂ξ, (∫ y, y ∂J.condKernel q) = q
  have hk := backwardCloudKernel_eq_condKernel_swap_ae μ ξ hell hself h_all
  have hm := backwardCloud_mean_ae_of_self_and_all_actions μ ξ hell hself h_all hid
  filter_upwards [hk, hm] with q hkq hmq
  rw [← hkq]
  simpa only [backwardCloudKernel_apply] using hmq


/-- Late-cloud residual for a self-consistent forward Gaussian cloud whose
input is an actual standard-AWGN output.  All finite-information and
output-reference guards are derived; only the physical smoothing model,
variational inputs and raw moments remain. -/
theorem lateCloud_residual_of_self_allActions_and_raw_moments {n : ℕ}
    (μ ξ ρ : Measure (GaussianZ.BlockGaussian.Block n))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ] [IsProbabilityMeasure ρ]
    (f : GaussianZ.BlockGaussian.Block n → GaussianZ.BlockGaussian.Block n)
    (hf : Measurable f)
    (hμsmooth : μ = (additiveJoint ρ (stdGaussian (GaussianZ.BlockGaussian.Block n)) f hf).snd)
    (hmoment : Integrable (fun x ↦ ‖f x‖ ^ 2 / 2) ρ)
    {ell w : ℝ} (hell : 0 < ell) (hw : 0 < w)
    (hμ : Integrable (fun y : GaussianZ.BlockGaussian.Block n ↦ ‖y‖ ^ 2) μ)
    (hξ : Integrable (fun q : GaussianZ.BlockGaussian.Block n ↦ ‖q‖ ^ 2) ξ)
    (hself : RD.cloudOutput μ ξ (RD.gaussianWeight ell) = ξ)
    (h_all : ∀ j : GaussianZ.BlockGaussian.Block n,
      (∫⁻ y, RD.normalizedCloudDensity ξ (RD.gaussianWeight ell) y j ∂μ) ≤ 1)
    (hdist : Integrable (fun p : GaussianZ.BlockGaussian.Block n ×
      GaussianZ.BlockGaussian.Block n ↦ dist p.1 p.2 ^ 2)
      (μ ⊗ₘ RD.cloudKernel ξ (RD.gaussianWeight ell))) :
    letI := RD.isMarkovKernel_gaussianCloud ξ hell
    let J := (μ ⊗ₘ RD.cloudKernel ξ (RD.gaussianWeight ell)).map MeasurableEquiv.prodComm
    let κ := J.condKernel
    ((klDiv (ξ ⊗ₘ κ) (ξ.prod (ξ ⊗ₘ κ).snd)).toReal -
        ∫ q, (klDiv (κ q) (LateCloudMixture.gaussianLaw w q)).toReal ∂ξ) =
      (∫ p : GaussianZ.BlockGaussian.Block n × GaussianZ.BlockGaussian.Block n,
        LateCloud.cloudValue ξ w p.1 p.2 ∂(ξ ⊗ₘ κ)) -
        (klDiv (ξ ⊗ₘ κ).snd (LateCloudMixture.mixtureLaw ξ w)).toReal ∧
    0 ≤ cloudInformation ξ w -
      ((klDiv (ξ ⊗ₘ κ) (ξ.prod (ξ ⊗ₘ κ).snd)).toReal -
        ∫ q, (klDiv (κ q) (LateCloudMixture.gaussianLaw w q)).toReal ∂ξ) := by
  letI := RD.isMarkovKernel_gaussianCloud ξ hell
  let F := μ ⊗ₘ RD.cloudKernel ξ (RD.gaussianWeight ell)
  let J := F.map MeasurableEquiv.prodComm
  let κ := J.condKernel
  change ((klDiv (ξ ⊗ₘ κ) (ξ.prod (ξ ⊗ₘ κ).snd)).toReal -
        ∫ q, (klDiv (κ q) (LateCloudMixture.gaussianLaw w q)).toReal ∂ξ) = _ ∧ _
  have hfst : J.fst = ξ := by
    change (F.map Prod.swap).fst = ξ
    rw [Measure.fst_map_swap]
    exact hself
  have hdis : ξ ⊗ₘ κ = J := by
    simpa only [hfst] using J.disintegrate κ
  have hdiff : Integrable (fun p : GaussianZ.BlockGaussian.Block n ×
      GaussianZ.BlockGaussian.Block n ↦ ‖p.2 - p.1‖ ^ 2) (ξ ⊗ₘ κ) := by
    rw [hdis]
    have hdist' : Integrable (fun p : GaussianZ.BlockGaussian.Block n ×
        GaussianZ.BlockGaussian.Block n ↦ ‖p.1 - p.2‖ ^ 2) F := by
      simpa only [dist_eq_norm] using hdist
    have hiff := integrable_map_measure (μ := F) (f := Prod.swap)
      (g := fun p : GaussianZ.BlockGaussian.Block n × GaussianZ.BlockGaussian.Block n ↦
        ‖p.2 - p.1‖ ^ 2) (by fun_prop) measurable_swap.aemeasurable
    apply hiff.mpr
    simpa only [Function.comp_def, Prod.swap, norm_sub_rev] using hdist'
  have hinfo : klDiv (ξ ⊗ₘ κ) (ξ.prod (ξ ⊗ₘ κ).snd) ≠ ∞ := by
    have hmi := (RD.Forward.gaussianCloud_information_ne_top_of_secondMoment
      μ ξ hell hμ hξ).1
    have hmi' : klDiv F (F.fst.prod F.snd) ≠∞ := by
      simpa only [F, Measure.fst_compProd, RD.cloudOutput] using hmi
    have hg := klDiv_swap_compProd_condKernel_ne_top (P := F) hmi'
    change klDiv (J.fst ⊗ₘ κ) (J.fst.prod (J.fst ⊗ₘ κ).snd) ≠ ∞ at hg
    rw [hfst] at hg
    exact hg
  have hout : (ξ ⊗ₘ κ).snd = μ := by
    rw [hdis]
    change J.snd = μ
    change (F.map Prod.swap).snd = μ
    rw [Measure.snd_map_swap]
    exact Measure.fst_compProd _ _
  have hmarginal : klDiv (ξ ⊗ₘ κ).snd (LateCloudMixture.mixtureLaw ξ w) ≠ ∞ := by
    rw [hout, hμsmooth]
    exact klDiv_additiveJoint_stdGaussian_snd_mixtureLaw_ne_top ρ ξ f hf hmoment hξ hw
  have hk := backwardCloudKernel_eq_condKernel_swap_ae μ ξ hell hself h_all
  have hid : ∀ᵐ q ∂ξ,
      Integrable (fun y : GaussianZ.BlockGaussian.Block n ↦ y)
        (RD.backwardCloudMeasure μ ξ (RD.gaussianWeight ell) q) := by
    have hreg := ae_integrable_id_of_joint_centered_secondMoment ξ κ hdiff
    filter_upwards [hk, hreg] with q hkq hq
    rw [← backwardCloudKernel_apply, hkq]
    exact hq
  have hmean : ∀ᵐ q ∂ξ, (∫ y, y ∂κ q) = q :=
    condKernel_swap_mean_ae_of_self_and_all_actions μ ξ hell hself h_all hid
  exact LateCloudMixture.lateCloud_residual_of_raw_moments
    ξ κ hw hξ hdiff hmean hinfo hmarginal

#print axioms GaussianZ.PhysicalBridge.lateCloud_residual_of_self_allActions_and_raw_moments

#print axioms GaussianZ.PhysicalBridge.condKernel_swap_mean_ae_of_self_and_all_actions

#print axioms GaussianZ.PhysicalBridge.backwardCloud_mean_ae_of_self_and_all_actions
#print axioms GaussianZ.PhysicalBridge.cloudOutput_gaussian_eq_withDensity
#print axioms GaussianZ.PhysicalBridge.isProbabilityMeasure_backwardCloudMeasure_ae_of_cloudOutput_self
#print axioms GaussianZ.PhysicalBridge.integral_eq_center_of_centered_mgf
#print axioms GaussianZ.PhysicalBridge.integral_eq_zero_of_hasSubgaussianMGF
#print axioms GaussianZ.PhysicalBridge.klDiv_swap_compProd_condKernel_ne_top
#print axioms GaussianZ.PhysicalBridge.llr_stdGaussian_mixtureLaw_ae
#print axioms GaussianZ.PhysicalBridge.klDiv_additiveJoint_stdGaussian_snd_mixtureLaw_ne_top
#print axioms GaussianZ.PhysicalBridge.gaussianNoise_eq_vectorGaussianMeasure
#print axioms GaussianZ.PhysicalBridge.conv_gaussianNoise_isotropicGaussianNoise
#print axioms GaussianZ.PhysicalBridge.noisedUncenteredJoint_const_eq_translationJoint_conv
#print axioms GaussianZ.PhysicalBridge.klDiv_gaussianNoise_variance_ne_top
#print axioms GaussianZ.PhysicalBridge.klDiv_translationJoint_gaussianNoise_ne_top
#print axioms GaussianZ.PhysicalBridge.noisedInformation_ne_top_of_secondMoment
#print axioms GaussianZ.PhysicalBridge.noisedReference_and_output_ne_top
#print axioms GaussianZ.PhysicalBridge.gaussianZ_weighted_sourceWidth_cloudInformation_le_actualGaussianInformation_of_rawMoments

end
end GaussianZ.PhysicalBridge
