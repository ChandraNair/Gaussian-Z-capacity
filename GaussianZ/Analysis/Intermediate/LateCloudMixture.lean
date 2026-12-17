import GaussianZ.RD.Attainment
import GaussianZ.Legacy.RDChainRules
import GaussianZ.RD.GaussianNormalization
import GaussianZ.RD.ForwardGibbs
import GaussianZ.Analysis.Intermediate.LateCloud

/-!
# Gaussian-mixture output densities and the late-cloud likelihood ratio

Finite-dimensional isotropic Gaussian references are constructed from their
proved normalized volume densities.  The source measure is arbitrary (atoms
are allowed).  No RD optimality or self-consistency hypothesis is used.
-/

namespace GaussianZ.Analysis.Intermediate.LateCloudMixture

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open InformationTheory
open GaussianZ
open scoped ENNReal NNReal InnerProductSpace MeasureTheory

variable {ι : Type*} [Fintype ι]

/-- The normalized isotropic Gaussian law on a finite-dimensional Euclidean
space, with arbitrary positive variance `w` and arbitrary center `q`. -/
def gaussianLaw (w : ℝ) (q : EuclideanSpace ℝ ι) : Measure (EuclideanSpace ℝ ι) :=
  volume.withDensity (fun y => RD.gaussianWeight w q y)

/-- The actual Gaussian-mixture output law `ν * γ_{0,w}`. -/
def mixtureLaw (ν : Measure (EuclideanSpace ℝ ι)) (w : ℝ) :
    Measure (EuclideanSpace ℝ ι) := ν ∗ gaussianLaw w 0

/-- The normalized density of the Gaussian law, with no hypothesis on `w`. -/
lemma gaussianLaw_eq_withDensity (w : ℝ) (q : EuclideanSpace ℝ ι) :
    gaussianLaw w q = volume.withDensity (fun y => RD.gaussianWeight w q y) := rfl

lemma isProbabilityMeasure_gaussianLaw {w : ℝ} (hw : 0 < w)
    (q : EuclideanSpace ℝ ι) : IsProbabilityMeasure (gaussianLaw w q) := by
  constructor
  rw [gaussianLaw, withDensity_apply _ MeasurableSet.univ]
  simpa only [Measure.restrict_univ] using RD.lintegral_gaussianWeight_volume hw q

lemma gaussianLaw_absolutelyContinuous_volume (w : ℝ) (q : EuclideanSpace ℝ ι) :
    gaussianLaw w q ≪ (volume : Measure (EuclideanSpace ℝ ι)) := by
  exact withDensity_absolutelyContinuous _ _

lemma volume_absolutelyContinuous_gaussianLaw (w : ℝ) (q : EuclideanSpace ℝ ι) :
    (volume : Measure (EuclideanSpace ℝ ι)) ≪ gaussianLaw w q := by
  rw [gaussianLaw]
  exact withDensity_absolutelyContinuous' ((RD.measurable_gaussianWeight w).of_uncurry_left.aemeasurable)
    (ae_of_all _ fun y => (RD.gaussianWeight_pos w q y).ne')

lemma rnDeriv_gaussianLaw (w : ℝ) (q : EuclideanSpace ℝ ι) :
    (gaussianLaw w q).rnDeriv volume =ᵐ[volume]
      fun y => RD.gaussianWeight w q y := by
  rw [gaussianLaw]
  exact Measure.rnDeriv_withDensity _ (RD.measurable_gaussianWeight w).of_uncurry_left

/-- The exact late-cloud value is the unnormalized cloud logarithm minus the
conditional Gaussian quadratic. -/
lemma cloudValue_eq_cloudLog_sub (ν : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure ν] {w : ℝ} (hw : 0 < w) (q y : EuclideanSpace ℝ ι) :
    LateCloud.cloudValue ν w q y = cloudLog ν w y - ‖y - q‖ ^ 2 / (2 * w) := by
  have hZ : (∫ j, Real.exp (LateCloud.cloudExponent w q y j) ∂ν) =
      Real.exp (‖y - q‖ ^ 2 / (2 * w)) * cloudIntegral ν w y := by
    rw [cloudIntegral, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with j
    unfold gaussianKernel
    rw [← Real.exp_add]
    congr 1
    rw [LateCloud.cloudExponent_eq_completed]
    have hvec : q - j + (y - q) = y - j := by abel
    rw [hvec]
    ring
  unfold LateCloud.cloudValue LateCloud.negLogPartition
  rw [LateCloud.partitionIntegral, hZ,
    Real.log_mul (Real.exp_ne_zero _) (cloudIntegral_pos ν hw y).ne',
    Real.log_exp]
  unfold cloudLog
  ring

lemma log_gaussianWeight (w : ℝ) (q y : EuclideanSpace ℝ ι) :
    Real.log (RD.gaussianWeight w q y).toReal = RD.gaussianLogDensity w (q - y) := by
  rw [RD.gaussianWeight, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]

/-- Pointwise form of the manuscript's `log (φ_{q,w}/m_w)` identity. -/
lemma cloudValue_eq_log_density_sub (ν : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure ν] {w : ℝ} (hw : 0 < w) (q y : EuclideanSpace ℝ ι) :
    LateCloud.cloudValue ν w q y =
      Real.log (RD.gaussianWeight w q y).toReal -
        Real.log (RD.cloudMass ν (RD.gaussianWeight w) y).toReal := by
  rw [log_gaussianWeight, cloudValue_eq_cloudLog_sub ν hw]
  change _ = RD.gaussianLogDensity w (q - y) - Real.log (RD.gaussianCloud ν w y)
  rw [RD.Forward.log_gaussianCloud_eq ν hw]
  have hn : ‖q - y‖ = ‖y - q‖ := norm_sub_rev _ _
  unfold RD.gaussianLogDensity
  rw [hn]
  ring

lemma gaussianWeight_zero_add_center (w : ℝ) (q z : EuclideanSpace ℝ ι) :
    RD.gaussianWeight w 0 z = RD.gaussianWeight w (q + z) q := by
  unfold RD.gaussianWeight RD.gaussianLogDensity
  have hn : ‖(0 : EuclideanSpace ℝ ι) - z‖ = ‖q + z - q‖ := by
    simp
  rw [hn]

set_option maxHeartbeats 800000 in
/-- The convolution with the centered Gaussian has exactly the normalized
mixture density obtained by integrating the Gaussian weight over the source. -/
theorem mixtureLaw_eq_withDensity (ν : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure ν] {w : ℝ} (hw : 0 < w) :
    mixtureLaw ν w = volume.withDensity (RD.cloudMass ν (RD.gaussianWeight w)) := by
  letI := isProbabilityMeasure_gaussianLaw hw (0 : EuclideanSpace ℝ ι)
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  calc
    (∫⁻ y, φ y ∂mixtureLaw ν w) =
        ∫⁻ q, ∫⁻ z, φ (q + z) ∂gaussianLaw w 0 ∂ν := by
      rw [mixtureLaw, Measure.lintegral_conv hφ]
    _ = ∫⁻ q, ∫⁻ z, RD.gaussianWeight w 0 z * φ (q + z) ∂volume ∂ν := by
      apply lintegral_congr
      intro q
      rw [gaussianLaw, lintegral_withDensity_eq_lintegral_mul _
        (RD.measurable_gaussianWeight w).of_uncurry_left]
      · rfl
      · exact hφ.comp (by fun_prop)
    _ = ∫⁻ q, ∫⁻ y, RD.gaussianWeight w y q * φ y ∂volume ∂ν := by
      apply lintegral_congr
      intro q
      calc
        (∫⁻ z, RD.gaussianWeight w 0 z * φ (q + z) ∂volume) =
            ∫⁻ z, RD.gaussianWeight w (q + z) q * φ (q + z) ∂volume := by
          apply lintegral_congr
          intro z
          rw [gaussianWeight_zero_add_center]
        _ = ∫⁻ y, RD.gaussianWeight w y q * φ y ∂volume :=
          lintegral_add_left_eq_self
            (μ := (volume : Measure (EuclideanSpace ℝ ι)))
            (fun y => RD.gaussianWeight w y q * φ y) q
    _ = ∫⁻ y, ∫⁻ q, RD.gaussianWeight w y q * φ y ∂ν ∂volume := by
      apply lintegral_lintegral_swap
        (μ := ν) (ν := (volume : Measure (EuclideanSpace ℝ ι)))
        (f := fun q y => RD.gaussianWeight w y q * φ y)
      exact (((RD.measurable_gaussianWeight w).comp measurable_swap).mul
        (hφ.comp measurable_snd)).aemeasurable
    _ = ∫⁻ y, RD.cloudMass ν (RD.gaussianWeight w) y * φ y ∂volume := by
      apply lintegral_congr
      intro y
      calc
        (∫⁻ q, RD.gaussianWeight w y q * φ y ∂ν) =
            ∫⁻ q, φ y * RD.gaussianWeight w y q ∂ν := by
          apply lintegral_congr
          intro q
          exact mul_comm _ _
        _ = φ y * ∫⁻ q, RD.gaussianWeight w y q ∂ν :=
          lintegral_const_mul'' _
            (RD.measurable_gaussianWeight w).of_uncurry_left.aemeasurable
        _ = RD.cloudMass ν (RD.gaussianWeight w) y * φ y := by
          rw [RD.cloudMass, mul_comm]
    _ = ∫⁻ y, φ y ∂volume.withDensity (RD.cloudMass ν (RD.gaussianWeight w)) := by
      rw [lintegral_withDensity_eq_lintegral_mul _
        (RD.measurable_cloudMass ν (RD.measurable_gaussianWeight w)) hφ]
      rfl

lemma mixtureLaw_absolutelyContinuous_volume (ν : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure ν] {w : ℝ} (hw : 0 < w) :
    mixtureLaw ν w ≪ (volume : Measure (EuclideanSpace ℝ ι)) := by
  rw [mixtureLaw_eq_withDensity ν hw]
  exact withDensity_absolutelyContinuous _ _

lemma volume_absolutelyContinuous_mixtureLaw (ν : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure ν] {w : ℝ} (hw : 0 < w) :
    (volume : Measure (EuclideanSpace ℝ ι)) ≪ mixtureLaw ν w := by
  rw [mixtureLaw_eq_withDensity ν hw]
  exact withDensity_absolutelyContinuous'
    (RD.measurable_cloudMass ν (RD.measurable_gaussianWeight w)).aemeasurable
    (ae_of_all _ fun y => (RD.gaussianCloudMass_pos ν w y).ne')

lemma isProbabilityMeasure_mixtureLaw (ν : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure ν] {w : ℝ} (hw : 0 < w) :
    IsProbabilityMeasure (mixtureLaw ν w) := by
  letI := isProbabilityMeasure_gaussianLaw hw (0 : EuclideanSpace ℝ ι)
  unfold mixtureLaw
  infer_instance

lemma rnDeriv_mixtureLaw (ν : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure ν] {w : ℝ} (hw : 0 < w) :
    (mixtureLaw ν w).rnDeriv volume =ᵐ[volume]
      RD.cloudMass ν (RD.gaussianWeight w) := by
  rw [mixtureLaw_eq_withDensity ν hw]
  exact Measure.rnDeriv_withDensity _
    (RD.measurable_cloudMass ν (RD.measurable_gaussianWeight w))

/-- Under fiberwise absolute continuity, the conditional KL to a fixed law is
measurable through the kernel RN derivative.  This is the measurability fact
needed to pass from finite averaged KL to a.e. finite fiber KL. -/
lemma measurable_klDiv_kernel_const_of_ac
    (κ : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)) [IsMarkovKernel κ]
    (M : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure M]
    (hac : ∀ q, κ q ≪ M) : Measurable (fun q => klDiv (κ q) M) := by
  have hpoint (q : EuclideanSpace ℝ ι) : klDiv (κ q) M =
      ∫⁻ y, ENNReal.ofReal (klFun ((κ.rnDeriv (Kernel.const _ M) q y).toReal)) ∂M := by
    rw [klDiv_eq_lintegral_klFun_of_ac (hac q)]
    apply lintegral_congr_ae
    filter_upwards [κ.rnDeriv_eq_rnDeriv_measure (η := Kernel.const _ M) (a := q)] with y hy
    rw [hy, Kernel.const_apply]
  simp_rw [hpoint]
  apply Measurable.lintegral_kernel_prod_right (κ := Kernel.const _ M)
  fun_prop

/-- A.e. version of conditional-KL measurability.  The set of AC fibers is
measurable; on it the KL is the measurable `klFun` integral and off it we use
`∞`, so finite averaged KL still gives a.e. fiber finiteness. -/
lemma aemeasurable_klDiv_kernel_const_of_ae_ac
    (ν : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ν]
    (κ : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)) [IsMarkovKernel κ]
    (M : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure M]
    (hac : ∀ᵐ q ∂ν, κ q ≪ M) : AEMeasurable (fun q => klDiv (κ q) M) ν := by
  classical
  let s : Set (EuclideanSpace ℝ ι) := {q | κ q ≪ M}
  let F : EuclideanSpace ℝ ι → ℝ≥0∞ := fun q => if q ∈ s then
    ∫⁻ y, ENNReal.ofReal (klFun ((κ.rnDeriv (Kernel.const _ M) q y).toReal)) ∂M else ∞
  have hs : MeasurableSet s :=
    Kernel.measurableSet_absolutelyContinuous κ (Kernel.const _ M)
  have hInt : Measurable (Function.uncurry (fun q y =>
      ENNReal.ofReal (klFun ((κ.rnDeriv (Kernel.const _ M) q y).toReal)))) := by
    fun_prop
  have hIntq : Measurable (fun q =>
      ∫⁻ y, ENNReal.ofReal (klFun ((κ.rnDeriv (Kernel.const _ M) q y).toReal)) ∂M) :=
    hInt.lintegral_kernel_prod_right (κ := Kernel.const _ M)
  have hF : Measurable F := Measurable.ite hs hIntq measurable_const
  apply AEMeasurable.congr hF.aemeasurable
  filter_upwards [hac] with q hq
  have hpoint : klDiv (κ q) M =
      ∫⁻ y, ENNReal.ofReal (klFun ((κ.rnDeriv (Kernel.const _ M) q y).toReal)) ∂M := by
    rw [klDiv_eq_lintegral_klFun_of_ac hq]
    apply lintegral_congr_ae
    filter_upwards [κ.rnDeriv_eq_rnDeriv_measure (η := Kernel.const _ M) (a := q)] with y hy
    rw [hy, Kernel.const_apply]
  change (if q ∈ s then
    (∫⁻ y, ENNReal.ofReal (klFun ((κ.rnDeriv (Kernel.const _ M) q y).toReal)) ∂M)
      else ∞) = klDiv (κ q) M
  have hqS : q ∈ s := hq
  rw [if_pos hqS]
  exact hpoint.symm

/-- Log-likelihood against an explicitly represented density, expressed using
the log-likelihood against its base measure.  Every logarithm is justified by
a.e. positivity and finiteness of the RN factors. -/
lemma llr_withDensity_right_ae {Ω : Type*} [MeasurableSpace Ω]
    (P base : Measure Ω) [IsProbabilityMeasure P] [SigmaFinite base]
    (f : Ω → ℝ≥0∞) (hf : Measurable f)
    [IsProbabilityMeasure (base.withDensity f)] (hP : P ≪ base.withDensity f) :
    llr P (base.withDensity f) =ᵐ[P]
      fun x => llr P base x - Real.log (f x).toReal := by
  have hDb : base.withDensity f ≪ base := withDensity_absolutelyContinuous _ _
  have hPb : P ≪ base := hP.trans hDb
  filter_upwards [
    hP (Measure.rnDeriv_mul_rnDeriv'
      (μ := P) (ν := base.withDensity f) (κ := base) hDb),
    hPb (Measure.rnDeriv_withDensity base hf),
    Measure.rnDeriv_pos hP,
    hP (Measure.rnDeriv_ne_top P (base.withDensity f)),
    hP (Measure.rnDeriv_pos hDb),
    hPb (Measure.rnDeriv_ne_top (base.withDensity f) base)] with x
      hchain hfd hposD htopD hposF htopF
  simp only [Pi.mul_apply] at hchain
  rw [hfd] at hchain hposF htopF
  have ha : (P.rnDeriv (base.withDensity f) x).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨hposD.ne', htopD⟩
  have hc : (f x).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨hposF.ne', htopF⟩
  change Real.log (P.rnDeriv (base.withDensity f) x).toReal =
    Real.log (P.rnDeriv base x).toReal - Real.log (f x).toReal
  rw [← hchain, ENNReal.toReal_mul, Real.log_mul ha hc]
  ring

/-- The actual conditional/mixture log-likelihood ratio is the Gaussian
reference LLR plus the manuscript's late-cloud value. -/
theorem llr_mixture_eq_gaussian_add_cloudValue
    (ν P : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure P] {w : ℝ} (hw : 0 < w) (q : EuclideanSpace ℝ ι)
    (hP : P ≪ mixtureLaw ν w) :
    llr P (mixtureLaw ν w) =ᵐ[P]
      fun y => llr P (gaussianLaw w q) y + LateCloud.cloudValue ν w q y := by
  letI := isProbabilityMeasure_gaussianLaw hw q
  letI := isProbabilityMeasure_mixtureLaw ν hw
  have hPv : P ≪ (volume : Measure (EuclideanSpace ℝ ι)) :=
    hP.trans (mixtureLaw_absolutelyContinuous_volume ν hw)
  have hPg : P ≪ gaussianLaw w q :=
    hPv.trans (volume_absolutelyContinuous_gaussianLaw w q)
  have hPm : P ≪ volume.withDensity (RD.cloudMass ν (RD.gaussianWeight w)) := by
    rwa [← mixtureLaw_eq_withDensity ν hw]
  have hM : llr P (mixtureLaw ν w) =ᵐ[P]
      fun y => llr P volume y -
        Real.log (RD.cloudMass ν (RD.gaussianWeight w) y).toReal := by
    letI : IsProbabilityMeasure
        (volume.withDensity (RD.cloudMass ν (RD.gaussianWeight w))) := by
      rw [← mixtureLaw_eq_withDensity ν hw]
      infer_instance
    rw [mixtureLaw_eq_withDensity ν hw]
    exact llr_withDensity_right_ae P volume _
      (RD.measurable_cloudMass ν (RD.measurable_gaussianWeight w)) hPm
  have hG : llr P (gaussianLaw w q) =ᵐ[P]
      fun y => llr P volume y - Real.log (RD.gaussianWeight w q y).toReal := by
    letI : IsProbabilityMeasure
        (volume.withDensity (fun y => RD.gaussianWeight w q y)) := by
      rw [← gaussianLaw_eq_withDensity]
      infer_instance
    rw [gaussianLaw]
    exact llr_withDensity_right_ae P volume _
      (RD.measurable_gaussianWeight w).of_uncurry_left hPg
  filter_upwards [hM, hG] with y hyM hyG
  rw [hyM, hyG, cloudValue_eq_log_density_sub ν hw]
  ring

lemma integrable_llr_gaussianLaw_of_mixture
    (ν P : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure P] {w : ℝ} (hw : 0 < w) (q : EuclideanSpace ℝ ι)
    (hP : P ≪ mixtureLaw ν w)
    (hM : Integrable (llr P (mixtureLaw ν w)) P)
    (hf : Integrable (LateCloud.cloudValue ν w q) P) :
    Integrable (llr P (gaussianLaw w q)) P := by
  have hllr := llr_mixture_eq_gaussian_add_cloudValue ν P hw q hP
  apply Integrable.congr (hM.sub hf)
  filter_upwards [hllr] with y hy
  dsimp only [Pi.sub_apply]
  rw [hy]
  ring

lemma integrable_llr_mixture_of_gaussianLaw
    (ν P : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure P] {w : ℝ} (hw : 0 < w) (q : EuclideanSpace ℝ ι)
    (hP : P ≪ mixtureLaw ν w)
    (hG : Integrable (llr P (gaussianLaw w q)) P)
    (hf : Integrable (LateCloud.cloudValue ν w q) P) :
    Integrable (llr P (mixtureLaw ν w)) P := by
  apply Integrable.congr (hG.add hf)
  exact (llr_mixture_eq_gaussian_add_cloudValue ν P hw q hP).symm

/-- **Signed KL identity from the frozen late-cloud proof.**  Both sides are
real values of the actual KL divergences.  Finite LLR and cloud expectation
are explicit, so no convention for `∞.toReal` is doing work. -/
theorem toReal_klDiv_gaussianLaw_eq_mixture_sub_cloudValue
    (ν P : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure P] {w : ℝ} (hw : 0 < w) (q : EuclideanSpace ℝ ι)
    (hP : P ≪ mixtureLaw ν w)
    (hM : Integrable (llr P (mixtureLaw ν w)) P)
    (hf : Integrable (LateCloud.cloudValue ν w q) P) :
    (klDiv P (gaussianLaw w q)).toReal =
      (klDiv P (mixtureLaw ν w)).toReal - ∫ y, LateCloud.cloudValue ν w q y ∂P := by
  letI := isProbabilityMeasure_gaussianLaw hw q
  letI := isProbabilityMeasure_mixtureLaw ν hw
  have hPv : P ≪ (volume : Measure (EuclideanSpace ℝ ι)) :=
    hP.trans (mixtureLaw_absolutelyContinuous_volume ν hw)
  have hPg : P ≪ gaussianLaw w q :=
    hPv.trans (volume_absolutelyContinuous_gaussianLaw w q)
  have hG := integrable_llr_gaussianLaw_of_mixture ν P hw q hP hM hf
  have hllr := llr_mixture_eq_gaussian_add_cloudValue ν P hw q hP
  calc
    (klDiv P (gaussianLaw w q)).toReal = ∫ y, llr P (gaussianLaw w q) y ∂P := by
      rw [InformationTheory.toReal_klDiv hPg hG]
      simp
    _ = ∫ y, (llr P (mixtureLaw ν w) y - LateCloud.cloudValue ν w q y) ∂P := by
      apply integral_congr_ae
      filter_upwards [hllr] with y hy
      rw [hy]
      ring
    _ = (∫ y, llr P (mixtureLaw ν w) y ∂P) -
        ∫ y, LateCloud.cloudValue ν w q y ∂P := integral_sub hM hf
    _ = (klDiv P (mixtureLaw ν w)).toReal -
        ∫ y, LateCloud.cloudValue ν w q y ∂P := by
      rw [InformationTheory.toReal_klDiv hP hM]
      simp

lemma klDiv_mixture_ne_top_of_integrable
    (ν P : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure P] {w : ℝ} (hw : 0 < w)
    (hP : P ≪ mixtureLaw ν w) (hM : Integrable (llr P (mixtureLaw ν w)) P) :
    klDiv P (mixtureLaw ν w) ≠ ∞ := InformationTheory.klDiv_ne_top hP hM

lemma klDiv_gaussianLaw_ne_top_of_integrable
    (ν P : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure P] {w : ℝ} (hw : 0 < w) (q : EuclideanSpace ℝ ι)
    (hP : P ≪ mixtureLaw ν w)
    (hM : Integrable (llr P (mixtureLaw ν w)) P)
    (hf : Integrable (LateCloud.cloudValue ν w q) P) :
    klDiv P (gaussianLaw w q) ≠ ∞ := by
  have hPv : P ≪ (volume : Measure (EuclideanSpace ℝ ι)) :=
    hP.trans (mixtureLaw_absolutelyContinuous_volume ν hw)
  exact InformationTheory.klDiv_ne_top
    (hPv.trans (volume_absolutelyContinuous_gaussianLaw w q))
    (integrable_llr_gaussianLaw_of_mixture ν P hw q hP hM hf)

/-- **Averaged late-cloud identity and residual.**  The two finite KL inputs
are the actual mutual information and output-marginal/reference divergence.
They imply the a.e. fiber AC and KL/LLR integrability through the measurable
`klFun` representation; neither is repeated as a premise.  Raw second moments
and the conditional mean supply the existing centered Jensen theorem.  No
`M = ν` or other source self-consistency assumption occurs. -/
theorem lateCloud_residual_of_raw_moments
    (ν : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ν]
    (κ : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)) [IsMarkovKernel κ]
    {w : ℝ} (hw : 0 < w)
    (hsecond : Integrable (fun q : EuclideanSpace ℝ ι => ‖q‖ ^ 2) ν)
    (hdiff : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
      ‖p.2 - p.1‖ ^ 2) (ν ⊗ₘ κ))
    (hmean : ∀ᵐ q ∂ν, (∫ y, y ∂κ q) = q)
    (h_info : klDiv (ν ⊗ₘ κ) (ν.prod (ν ⊗ₘ κ).snd) ≠ ∞)
    (h_marginal : klDiv (ν ⊗ₘ κ).snd (mixtureLaw ν w) ≠ ∞) :
    ((klDiv (ν ⊗ₘ κ) (ν.prod (ν ⊗ₘ κ).snd)).toReal -
        ∫ q, (klDiv (κ q) (gaussianLaw w q)).toReal ∂ν) =
      (∫ p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
        LateCloud.cloudValue ν w p.1 p.2 ∂(ν ⊗ₘ κ)) -
        (klDiv (ν ⊗ₘ κ).snd (mixtureLaw ν w)).toReal ∧
    0 ≤ cloudInformation ν w -
      ((klDiv (ν ⊗ₘ κ) (ν.prod (ν ⊗ₘ κ).snd)).toReal -
        ∫ q, (klDiv (κ q) (gaussianLaw w q)).toReal ∂ν) := by
  letI := isProbabilityMeasure_mixtureLaw ν hw
  have hjoint : klDiv (ν ⊗ₘ κ) (ν.prod (mixtureLaw ν w)) ≠ ∞ :=
    GaussianZ.RDAudit.klDiv_compProd_const_ne_top ν κ (mixtureLaw ν w) h_info h_marginal
  have hacProd : ν ⊗ₘ κ ≪ ν ⊗ₘ Kernel.const _ (mixtureLaw ν w) := by
    have h := (InformationTheory.klDiv_ne_top_iff.mp hjoint).1
    simpa only [Measure.compProd_const] using h
  have hAvg : (∫⁻ q, klDiv (κ q) (mixtureLaw ν w) ∂ν) =
      klDiv (ν ⊗ₘ κ) (ν.prod (mixtureLaw ν w)) := by
    have h := GaussianZ.RDAudit.klDiv_compProd_right_eq_lintegral ν κ
      (Kernel.const _ (mixtureLaw ν w)) hacProd
    simpa only [Measure.compProd_const, Kernel.const_apply] using h.symm
  have hAvg_ne : (∫⁻ q, klDiv (κ q) (mixtureLaw ν w) ∂ν) ≠ ∞ := by
    rw [hAvg]
    exact hjoint
  have hκMae : ∀ᵐ q ∂ν, κ q ≪ mixtureLaw ν w :=
    Measure.absolutelyContinuous_compProd_right_iff.mp hacProd
  have hDmeas := aemeasurable_klDiv_kernel_const_of_ae_ac ν κ (mixtureLaw ν w) hκMae
  have hDlt : ∀ᵐ q ∂ν, klDiv (κ q) (mixtureLaw ν w) < ∞ :=
    ae_lt_top' hDmeas hAvg_ne
  have hFiber : ∀ᵐ q ∂ν, κ q ≪ mixtureLaw ν w ∧
      Integrable (llr (κ q) (mixtureLaw ν w)) (κ q) := by
    filter_upwards [hDlt] with q hq
    exact InformationTheory.klDiv_ne_top_iff.mp hq.ne
  have hcint := integrable_cloudValue_joint_of_secondMoment ν κ hw hsecond hdiff
  have hcfiber : ∀ᵐ q ∂ν, Integrable (LateCloud.cloudValue ν w q) (κ q) :=
    ((Measure.integrable_compProd_iff
      (measurable_cloudValue_joint ν w).aestronglyMeasurable).mp hcint).1
  have hnormouter := ((Measure.integrable_compProd_iff
    (measurable_cloudValue_joint ν w).aestronglyMeasurable).mp hcint).2
  have hmeasouter : AEStronglyMeasurable
      (fun q => ∫ y, LateCloud.cloudValue ν w q y ∂κ q) ν :=
    (measurable_cloudValue_joint ν w).stronglyMeasurable.integral_kernel_prod_right'.aestronglyMeasurable
  have hFint : Integrable (fun q => ∫ y, LateCloud.cloudValue ν w q y ∂κ q) ν := by
    apply Integrable.mono hnormouter hmeasouter
    filter_upwards [] with q
    calc
      ‖∫ y, LateCloud.cloudValue ν w q y ∂κ q‖ ≤
          ∫ y, ‖LateCloud.cloudValue ν w q y‖ ∂κ q :=
        norm_integral_le_integral_norm _
      _ = ‖∫ y, ‖LateCloud.cloudValue ν w q y‖ ∂κ q‖ := by
        rw [Real.norm_of_nonneg (integral_nonneg fun y => norm_nonneg _)]
  have hpoint : ∀ᵐ q ∂ν,
      (klDiv (κ q) (gaussianLaw w q)).toReal =
        (klDiv (κ q) (mixtureLaw ν w)).toReal -
          ∫ y, LateCloud.cloudValue ν w q y ∂κ q := by
    filter_upwards [hFiber, hcfiber] with q hq hqf
    exact toReal_klDiv_gaussianLaw_eq_mixture_sub_cloudValue
      ν (κ q) hw q hq.1 hq.2 hqf
  have hDMint : Integrable (fun q => (klDiv (κ q) (mixtureLaw ν w)).toReal) ν :=
    integrable_toReal_of_lintegral_ne_top hDmeas hAvg_ne
  have hDGint : Integrable (fun q => (klDiv (κ q) (gaussianLaw w q)).toReal) ν := by
    apply Integrable.congr (hDMint.sub hFint)
    filter_upwards [hpoint] with q hq
    exact hq.symm
  have hAvgReal : (∫ q, (klDiv (κ q) (mixtureLaw ν w)).toReal ∂ν) =
      (klDiv (ν ⊗ₘ κ) (ν.prod (ν ⊗ₘ κ).snd)).toReal +
        (klDiv (ν ⊗ₘ κ).snd (mixtureLaw ν w)).toReal := by
    calc
      (∫ q, (klDiv (κ q) (mixtureLaw ν w)).toReal ∂ν) =
          (∫⁻ q, klDiv (κ q) (mixtureLaw ν w) ∂ν).toReal :=
        integral_toReal hDmeas hDlt
      _ = (klDiv (ν ⊗ₘ κ) (ν.prod (mixtureLaw ν w))).toReal := by rw [hAvg]
      _ = (klDiv (ν ⊗ₘ κ) (ν.prod (ν ⊗ₘ κ).snd)).toReal +
          (klDiv (ν ⊗ₘ κ).snd (mixtureLaw ν w)).toReal :=
        GaussianZ.RDAudit.toReal_klDiv_compProd_eq_add_output
          ν κ (mixtureLaw ν w) h_info h_marginal
  have hAvgPoint : (∫ q, (klDiv (κ q) (gaussianLaw w q)).toReal ∂ν) =
      (∫ q, (klDiv (κ q) (mixtureLaw ν w)).toReal ∂ν) -
        ∫ q, (∫ y, LateCloud.cloudValue ν w q y ∂κ q) ∂ν := by
    calc
      _ = ∫ q, ((klDiv (κ q) (mixtureLaw ν w)).toReal -
          ∫ y, LateCloud.cloudValue ν w q y ∂κ q) ∂ν := integral_congr_ae hpoint
      _ = _ := integral_sub hDMint hFint
  have hFubini : (∫ p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
      LateCloud.cloudValue ν w p.1 p.2 ∂(ν ⊗ₘ κ)) =
      ∫ q, (∫ y, LateCloud.cloudValue ν w q y ∂κ q) ∂ν :=
    Measure.integral_compProd hcint
  have hJ := integral_cloudValue_le_cloudInformation_of_raw_moments
    ν κ hw hsecond hdiff hmean
  constructor
  · rw [hFubini]
    linarith
  · have hK : 0 ≤ (klDiv (ν ⊗ₘ κ).snd (mixtureLaw ν w)).toReal := ENNReal.toReal_nonneg
    linarith

#print axioms GaussianZ.Analysis.Intermediate.LateCloudMixture.isProbabilityMeasure_gaussianLaw
#print axioms GaussianZ.Analysis.Intermediate.LateCloudMixture.mixtureLaw_eq_withDensity
#print axioms GaussianZ.Analysis.Intermediate.LateCloudMixture.isProbabilityMeasure_mixtureLaw
#print axioms GaussianZ.Analysis.Intermediate.LateCloudMixture.cloudValue_eq_log_density_sub
#print axioms GaussianZ.Analysis.Intermediate.LateCloudMixture.measurable_klDiv_kernel_const_of_ac
#print axioms GaussianZ.Analysis.Intermediate.LateCloudMixture.aemeasurable_klDiv_kernel_const_of_ae_ac
#print axioms GaussianZ.Analysis.Intermediate.LateCloudMixture.llr_mixture_eq_gaussian_add_cloudValue
#print axioms GaussianZ.Analysis.Intermediate.LateCloudMixture.integrable_llr_gaussianLaw_of_mixture
#print axioms GaussianZ.Analysis.Intermediate.LateCloudMixture.toReal_klDiv_gaussianLaw_eq_mixture_sub_cloudValue
#print axioms GaussianZ.Analysis.Intermediate.LateCloudMixture.klDiv_gaussianLaw_ne_top_of_integrable
#print axioms GaussianZ.Analysis.Intermediate.LateCloudMixture.lateCloud_residual_of_raw_moments

end
end GaussianZ.Analysis.Intermediate.LateCloudMixture
