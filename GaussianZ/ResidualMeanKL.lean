import GaussianZ.PhysicalBridge.Bridge
import GaussianZ.Analysis.OUReassembly

/-!
# Exact Gaussian mean shifts for the physical residual

The identities in this file use the actual finite-dimensional Gaussian laws and
conditional kernels. A finite KL against the zero-mean Gaussian, together with
a genuine integrable conditional mean, gives the signed mean-shift identity;
no finiteness of the shifted KL is separately postulated.
-/

namespace GaussianZ.PhysicalResidual

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open InformationTheory GaussianZ
open scoped ENNReal NNReal InnerProductSpace MeasureTheory

open GaussianZ.Analysis.Intermediate
open GaussianZ.Analysis.Intermediate.LateCloudMixture

variable {ι : Type*} [Fintype ι]

/-- Frozen `eq:posteriorKL`, with the shifted Gaussian KL proved finite from
its zero-mean counterpart. The sign is `D(centered 0) = D(centered q) +
‖q‖²/(2w)`, not its reverse. -/
theorem klDiv_gaussianLaw_zero_eq_center_add_sq
    (P : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure P]
    {w : ℝ} (hw : 0 < w) (q : EuclideanSpace ℝ ι)
    (hzero : klDiv P (gaussianLaw w 0) ≠ ∞)
    (hYi : Integrable (fun y : EuclideanSpace ℝ ι => y) P)
    (hmean : (∫ y, y ∂P) = q) :
    klDiv P (gaussianLaw w q) ≠ ∞ ∧
      (klDiv P (gaussianLaw w 0)).toReal =
        (klDiv P (gaussianLaw w q)).toReal + ‖q‖ ^ 2 / (2 * w) := by
  letI := isProbabilityMeasure_gaussianLaw hw (0 : EuclideanSpace ℝ ι)
  letI := isProbabilityMeasure_gaussianLaw hw q
  have hP0 : P ≪ gaussianLaw w 0 := (klDiv_ne_top_iff.mp hzero).1
  have hL0 : Integrable (llr P (gaussianLaw w 0)) P :=
    (klDiv_ne_top_iff.mp hzero).2
  have hPq : P ≪ gaussianLaw w q :=
    (hP0.trans (gaussianLaw_absolutelyContinuous_volume w 0)).trans
      (volume_absolutelyContinuous_gaussianLaw w q)
  have hlog0 : llr P (gaussianLaw w 0) =ᵐ[P]
      fun y => llr P volume y - Real.log (RD.gaussianWeight w 0 y).toReal := by
    letI : IsProbabilityMeasure
        ((volume : Measure (EuclideanSpace ℝ ι)).withDensity
          (fun y : EuclideanSpace ℝ ι => RD.gaussianWeight w 0 y)) := by
      change IsProbabilityMeasure (gaussianLaw w 0)
      infer_instance
    rw [gaussianLaw]
    exact llr_withDensity_right_ae P volume _
      (RD.measurable_gaussianWeight w).of_uncurry_left hP0
  have hlogq : llr P (gaussianLaw w q) =ᵐ[P]
      fun y => llr P volume y - Real.log (RD.gaussianWeight w q y).toReal := by
    letI : IsProbabilityMeasure
        ((volume : Measure (EuclideanSpace ℝ ι)).withDensity
          (fun y : EuclideanSpace ℝ ι => RD.gaussianWeight w q y)) := by
      change IsProbabilityMeasure (gaussianLaw w q)
      infer_instance
    rw [gaussianLaw]
    exact llr_withDensity_right_ae P volume _
      (RD.measurable_gaussianWeight w).of_uncurry_left hPq
  have hinner : Integrable (fun y : EuclideanSpace ℝ ι => inner ℝ q y) P :=
    (innerSL ℝ q).integrable_comp hYi
  let s : EuclideanSpace ℝ ι → ℝ := fun y =>
    (‖q‖ ^ 2 - 2 * inner ℝ q y) / (2 * w)
  have hs : Integrable s P :=
    ((integrable_const (‖q‖ ^ 2)).sub (hinner.const_mul 2)).div_const (2 * w)
  have hshift : llr P (gaussianLaw w q) =ᵐ[P]
      fun y => llr P (gaussianLaw w 0) y + s y := by
    filter_upwards [hlog0, hlogq] with y hy0 hyq
    rw [hy0, hyq, log_gaussianWeight, log_gaussianWeight]
    unfold s RD.gaussianLogDensity
    have hnorm : ‖q - y‖ ^ 2 = ‖q‖ ^ 2 - 2 * inner ℝ q y + ‖y‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_comm]
    have hnorm0 : ‖(0 : EuclideanSpace ℝ ι) - y‖ = ‖y‖ := by simp
    rw [hnorm, hnorm0]
    ring
  have hLq : Integrable (llr P (gaussianLaw w q)) P := by
    apply Integrable.congr (hL0.add hs)
    exact hshift.symm
  refine ⟨klDiv_ne_top hPq hLq, ?_⟩
  have hsint : (∫ y, s y ∂P) = -(‖q‖ ^ 2 / (2 * w)) := by
    have hi : (∫ y, inner ℝ q y ∂P) = ‖q‖ ^ 2 := by
      rw [integral_inner hYi, hmean, real_inner_self_eq_norm_sq]
    dsimp only [s]
    rw [integral_div, integral_sub (integrable_const _) (hinner.const_mul 2),
      integral_const_mul, integral_const, hi]
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    ring
  calc
    (klDiv P (gaussianLaw w 0)).toReal = ∫ y, llr P (gaussianLaw w 0) y ∂P := by
      rw [InformationTheory.toReal_klDiv hP0 hL0]
      simp
    _ = (∫ y, llr P (gaussianLaw w q) y ∂P) + ‖q‖ ^ 2 / (2 * w) := by
      have heq : (∫ y, llr P (gaussianLaw w q) y ∂P) =
          (∫ y, llr P (gaussianLaw w 0) y ∂P) + ∫ y, s y ∂P := by
        calc
          _ = ∫ y, (llr P (gaussianLaw w 0) y + s y) ∂P := integral_congr_ae hshift
          _ = _ := integral_add hL0 hs
      rw [hsint] at heq
      linarith
    _ = (klDiv P (gaussianLaw w q)).toReal + ‖q‖ ^ 2 / (2 * w) := by
      rw [InformationTheory.toReal_klDiv hPq hLq]
      simp

/-- Frozen `eq:meanKL` on an arbitrary genuine composition product.  The
finite joint information and output/reference KL imply the conditional-KL
average and all a.e. fiber finiteness.  Centered joint second moments supply
conditional first moments, so no all-representatives assumption is made. -/
theorem gaussianLaw_meanKL_of_raw_moments
    (ν : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ν]
    (κ : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)) [IsMarkovKernel κ]
    {w : ℝ} (hw : 0 < w)
    (hsecond : Integrable (fun q : EuclideanSpace ℝ ι => ‖q‖ ^ 2) ν)
    (hdiff : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
      ‖p.2 - p.1‖ ^ 2) (ν ⊗ₘ κ))
    (hmean : ∀ᵐ q ∂ν, (∫ y, y ∂κ q) = q)
    (hinfo : klDiv (ν ⊗ₘ κ) (ν.prod (ν ⊗ₘ κ).snd) ≠ ∞)
    (hmarginal : klDiv (ν ⊗ₘ κ).snd (gaussianLaw w 0) ≠ ∞) :
    (∀ᵐ q ∂ν, klDiv (κ q) (gaussianLaw w q) ≠ ∞) ∧
    Integrable (fun q => (klDiv (κ q) (gaussianLaw w q)).toReal) ν ∧
      (klDiv (ν ⊗ₘ κ).snd (gaussianLaw w 0)).toReal =
        (∫ q, (klDiv (κ q) (gaussianLaw w q)).toReal ∂ν) +
          (∫ q, ‖q‖ ^ 2 ∂ν) / (2 * w) -
          (klDiv (ν ⊗ₘ κ) (ν.prod (ν ⊗ₘ κ).snd)).toReal := by
  letI := isProbabilityMeasure_gaussianLaw hw (0 : EuclideanSpace ℝ ι)
  have hjoint : klDiv (ν ⊗ₘ κ) (ν.prod (gaussianLaw w 0)) ≠ ∞ :=
    GaussianZ.RD.klDiv_compProd_const_ne_top ν κ (gaussianLaw w 0) hinfo hmarginal
  have href : klDiv (ν ⊗ₘ κ)
      (ν ⊗ₘ Kernel.const _ (gaussianLaw w 0)) ≠ ∞ := by
    simpa only [Measure.compProd_const] using hjoint
  have hreg := GaussianZ.RD.Forward.kernel_kl_regular_of_compProd_ne_top
    ν κ (Kernel.const _ (gaussianLaw w 0)) href
  have hD0meas : AEMeasurable (fun q => klDiv (κ q) (gaussianLaw w 0)) ν := by
    simpa only [Kernel.const_apply] using hreg.1
  have hD0fin : ∀ᵐ q ∂ν, klDiv (κ q) (gaussianLaw w 0) ≠ ∞ := by
    simpa only [Kernel.const_apply] using hreg.2.1
  have hD0int : Integrable (fun q => (klDiv (κ q) (gaussianLaw w 0)).toReal) ν := by
    simpa only [Kernel.const_apply] using hreg.2.2
  have hYi : ∀ᵐ q ∂ν, Integrable (fun y : EuclideanSpace ℝ ι => y) (κ q) :=
    GaussianZ.Analysis.Intermediate.ae_integrable_id_of_joint_centered_secondMoment ν κ hdiff
  have hpoint : ∀ᵐ q ∂ν,
      klDiv (κ q) (gaussianLaw w q) ≠ ∞ ∧
        (klDiv (κ q) (gaussianLaw w 0)).toReal =
          (klDiv (κ q) (gaussianLaw w q)).toReal + ‖q‖ ^ 2 / (2 * w) := by
    filter_upwards [hD0fin, hYi, hmean] with q hD0 hY hq
    exact klDiv_gaussianLaw_zero_eq_center_add_sq (κ q) hw q hD0 hY hq
  have hquad : Integrable (fun q : EuclideanSpace ℝ ι => ‖q‖ ^ 2 / (2 * w)) ν :=
    hsecond.div_const (2 * w)
  have hDqint : Integrable (fun q => (klDiv (κ q) (gaussianLaw w q)).toReal) ν := by
    apply Integrable.congr (hD0int.sub hquad)
    filter_upwards [hpoint] with q hq
    dsimp only [Pi.sub_apply]
    rw [hq.2]
    ring
  have hacProd : ν ⊗ₘ κ ≪ ν ⊗ₘ Kernel.const _ (gaussianLaw w 0) :=
    (klDiv_ne_top_iff.mp href).1
  have hAvg : (∫⁻ q, klDiv (κ q) (gaussianLaw w 0) ∂ν) =
      klDiv (ν ⊗ₘ κ) (ν.prod (gaussianLaw w 0)) := by
    have h := GaussianZ.RD.klDiv_compProd_right_eq_lintegral ν κ
      (Kernel.const _ (gaussianLaw w 0)) hacProd
    simpa only [Measure.compProd_const, Kernel.const_apply] using h.symm
  have hAvgReal : (∫ q, (klDiv (κ q) (gaussianLaw w 0)).toReal ∂ν) =
      (klDiv (ν ⊗ₘ κ) (ν.prod (gaussianLaw w 0))).toReal := by
    calc
      _ = (∫⁻ q, klDiv (κ q) (gaussianLaw w 0) ∂ν).toReal :=
        integral_toReal hD0meas (hD0fin.mono fun _ hq => hq.lt_top)
      _ = _ := by rw [hAvg]
  have hchain := GaussianZ.RD.toReal_klDiv_compProd_eq_add_output
    ν κ (gaussianLaw w 0) hinfo hmarginal
  refine ⟨hpoint.mono fun _ hq => hq.1, hDqint, ?_⟩
  have hint : (∫ q, (klDiv (κ q) (gaussianLaw w 0)).toReal ∂ν) =
      (∫ q, (klDiv (κ q) (gaussianLaw w q)).toReal ∂ν) +
        (∫ q, ‖q‖ ^ 2 ∂ν) / (2 * w) := by
    calc
      _ = ∫ q, ((klDiv (κ q) (gaussianLaw w q)).toReal + ‖q‖ ^ 2 / (2 * w)) ∂ν :=
        integral_congr_ae (hpoint.mono fun _ hq => hq.2)
      _ = (∫ q, (klDiv (κ q) (gaussianLaw w q)).toReal ∂ν) +
          ∫ q, ‖q‖ ^ 2 / (2 * w) ∂ν := integral_add hDqint hquad
      _ = _ := by rw [integral_div]
  rw [hAvgReal, hchain] at hint
  linarith

/-- The post-noise residual sign on an actual centered joint law.  Unlike the
public Gaussian-only specialization, this theorem keeps the source A-term
identity separate, so `Intermediate/BackwardA.lean` can supply it for the
genuine backward RD law.  The noised joint, its product information, and all
three finite-reference obligations remain explicit. -/
theorem noised_post_sign_of_aTerm
    (ν : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ν]
    (κ : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)) [IsMarkovKernel κ]
    (η : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure η]
    {θ N ℓ w r : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hN : 0 ≤ N) (hℓ : 0 < ℓ) (hw : 0 < w)
    (hr : r = rStar θ (N / ℓ))
    (h : 4 * (N / ℓ) * (ℓ * (1 - θ)^2 + w * θ) ≤ (1 - θ) * (w - 4 * ℓ))
    (hsecond : Integrable (fun q : EuclideanSpace ℝ ι => ‖q‖ ^ 2) ν)
    (hN2 : Integrable (fun n : EuclideanSpace ℝ ι => ‖n‖ ^ 2) η)
    (hmgf : ∀ t : EuclideanSpace ℝ ι,
      Integrable (fun n : EuclideanSpace ℝ ι => Real.exp (inner ℝ t n)) η ∧
        (∫ n, Real.exp (inner ℝ t n) ∂η) = Real.exp (N * ‖t‖ ^ 2 / 2))
    (hZ20 : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
      ‖p.2‖ ^ 2) (ν ⊗ₘ κ))
    (hZ22 : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
      ‖p.2‖ ^ 2) (additiveNoiseJoint (ν ⊗ₘ κ) η))
    (hMGF : ∀ᵐ q ∂ν, OUModel.HasSubgaussianMGF (κ q) ℓ)
    (hA : (klDiv (ν ⊗ₘ κ) (ν.prod (ν ⊗ₘ κ).snd)).toReal =
      ∫ p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
        tiltedLog ν ℓ 1 1 p.1 p.2 ∂(ν ⊗ₘ κ))
    (hPSfin : klDiv (noisedUncenteredJoint ν κ η) (syntheticJoint ν ℓ r) ≠ ∞)
    (hIhatFin : klDiv (noisedUncenteredJoint ν κ η)
      ((noisedUncenteredJoint ν κ η).fst.prod
        (noisedUncenteredJoint ν κ η).snd) ≠ ∞)
    (hOutFin : klDiv (noisedUncenteredJoint ν κ η).snd
      (syntheticJoint ν ℓ r).snd ≠ ∞) :
    0 ≤ θ⁻¹ * (klDiv (noisedUncenteredJoint ν κ η)
        ((noisedUncenteredJoint ν κ η).fst.prod
          (noisedUncenteredJoint ν κ η).snd)).toReal -
      (klDiv (ν ⊗ₘ κ) (ν.prod (ν ⊗ₘ κ).snd)).toReal -
      (θ⁻¹ - 1) * cloudInformation ν w := by
  subst r
  have hcoef : rStar θ (N / ℓ) - N * (rStar θ (N / ℓ)) ^ 2 / ℓ =
      rStar θ (N / ℓ) - (N / ℓ) * (rStar θ (N / ℓ)) ^ 2 := by
    field_simp
  have hc0 := r_sub_alpha_r_sq_pos_of_source_hypothesis hθ0 hθ1
    (div_nonneg hN hℓ.le) hℓ hw h
  have hc : 0 < rStar θ (N / ℓ) - N * (rStar θ (N / ℓ)) ^ 2 / ℓ := by
    rwa [hcoef]
  have hbase := weighted_sourceWidth_cloudInformation_le_integral_postNoiseLog
    ν κ hθ0 hθ1 (div_nonneg hN hℓ.le) hℓ hw h hsecond hZ20 hMGF
  rw [← hA] at hbase
  have hpost := integral_postNoiseLog_le_integral_preNoiseLog
    ν κ η hN hℓ (rStar_pos hθ0 hθ1 (div_nonneg hN hℓ.le)) hc
      hsecond hN2 hmgf hZ20 hZ22
  have hpre := integral_preNoiseLog_le_toReal_noisedInformation
    ν κ η hℓ (rStar_pos hθ0 hθ1 (div_nonneg hN hℓ.le)) hsecond hZ22
      hPSfin hIhatFin hOutFin
  rw [hcoef] at hpost
  have hcomp := hbase.trans (hpost.trans hpre)
  have hsign := intermediate_kernel_reassembly ν hθ0 hθ1 hw (le_refl w)
    hsecond hcomp
  linarith

/-- Exact law-level residual reassembly.  The three outputs are genuine
composition products with a common reproduction law.  The late-cloud sign is
proved by `lateCloud_residual_of_raw_moments`; only the rotation and post
comparison inequalities remain inputs, and they are written using the actual
fiber KL integrals and actual joint information measures, not scalar aliases. -/
theorem residual_nonneg_of_joint_laws_of_rotation_and_post
    (ν : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ν]
    (κ1 κh κ2 : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι))
    [IsMarkovKernel κ1] [IsMarkovKernel κh] [IsMarkovKernel κ2]
    {β v1 vh v2 : ℝ} (hβ : 1 ≤ β)
    (hv1 : 0 < v1) (hvh : 0 < vh) (hv2 : 0 < v2)
    (hsecond : Integrable (fun q : EuclideanSpace ℝ ι => ‖q‖ ^ 2) ν)
    (hdiff1 : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
      ‖p.2 - p.1‖ ^ 2) (ν ⊗ₘ κ1))
    (hdiffh : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
      ‖p.2 - p.1‖ ^ 2) (ν ⊗ₘ κh))
    (hdiff2 : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
      ‖p.2 - p.1‖ ^ 2) (ν ⊗ₘ κ2))
    (hmean1 : ∀ᵐ q ∂ν, (∫ y, y ∂κ1 q) = q)
    (hmeanh : ∀ᵐ q ∂ν, (∫ y, y ∂κh q) = q)
    (hmean2 : ∀ᵐ q ∂ν, (∫ y, y ∂κ2 q) = q)
    (hinfo1 : klDiv (ν ⊗ₘ κ1) (ν.prod (ν ⊗ₘ κ1).snd) ≠ ∞)
    (hinfoh : klDiv (ν ⊗ₘ κh) (ν.prod (ν ⊗ₘ κh).snd) ≠ ∞)
    (hinfo2 : klDiv (ν ⊗ₘ κ2) (ν.prod (ν ⊗ₘ κ2).snd) ≠ ∞)
    (hout1 : klDiv (ν ⊗ₘ κ1).snd (gaussianLaw v1 0) ≠ ∞)
    (houth : klDiv (ν ⊗ₘ κh).snd (gaussianLaw vh 0) ≠ ∞)
    (hout2 : klDiv (ν ⊗ₘ κ2).snd (gaussianLaw v2 0) ≠ ∞)
    (hcloudout : klDiv (ν ⊗ₘ κ2).snd (mixtureLaw ν v2) ≠ ∞)
    (hcontact : (∫ q, ‖q‖ ^ 2 ∂ν) / (2 * v1) +
        (β - 1) * ((∫ q, ‖q‖ ^ 2 ∂ν) / (2 * v2)) -
        β * ((∫ q, ‖q‖ ^ 2 ∂ν) / (2 * vh)) = 0)
    (hrot : 0 ≤
      (∫ q, (klDiv (κ1 q) (gaussianLaw v1 q)).toReal ∂ν) -
        β * (∫ q, (klDiv (κh q) (gaussianLaw vh q)).toReal ∂ν))
    (hpost : 0 ≤
      β * (klDiv (ν ⊗ₘ κh) (ν.prod (ν ⊗ₘ κh).snd)).toReal -
        (klDiv (ν ⊗ₘ κ1) (ν.prod (ν ⊗ₘ κ1).snd)).toReal -
        (β - 1) * cloudInformation ν v2) :
    0 ≤ (klDiv (ν ⊗ₘ κ1).snd (gaussianLaw v1 0)).toReal +
      (β - 1) * (klDiv (ν ⊗ₘ κ2).snd (gaussianLaw v2 0)).toReal -
      β * (klDiv (ν ⊗ₘ κh).snd (gaussianLaw vh 0)).toReal := by
  have hm1 := gaussianLaw_meanKL_of_raw_moments ν κ1 hv1 hsecond hdiff1
    hmean1 hinfo1 hout1
  have hmh := gaussianLaw_meanKL_of_raw_moments ν κh hvh hsecond hdiffh
    hmeanh hinfoh houth
  have hm2 := gaussianLaw_meanKL_of_raw_moments ν κ2 hv2 hsecond hdiff2
    hmean2 hinfo2 hout2
  have hcloud := (lateCloud_residual_of_raw_moments ν κ2 hv2 hsecond hdiff2
    hmean2 hinfo2 hcloudout).2
  apply OU.residual_nonneg_of_reassembly
    (β := β)
    (D1 := (klDiv (ν ⊗ₘ κ1).snd (gaussianLaw v1 0)).toReal)
    (Dh := (klDiv (ν ⊗ₘ κh).snd (gaussianLaw vh 0)).toReal)
    (D2 := (klDiv (ν ⊗ₘ κ2).snd (gaussianLaw v2 0)).toReal)
    (E1 := ∫ q, (klDiv (κ1 q) (gaussianLaw v1 q)).toReal ∂ν)
    (Eh := ∫ q, (klDiv (κh q) (gaussianLaw vh q)).toReal ∂ν)
    (E2 := ∫ q, (klDiv (κ2 q) (gaussianLaw v2 q)).toReal ∂ν)
    (I1 := (klDiv (ν ⊗ₘ κ1) (ν.prod (ν ⊗ₘ κ1).snd)).toReal)
    (Ih := (klDiv (ν ⊗ₘ κh) (ν.prod (ν ⊗ₘ κh).snd)).toReal)
    (I2 := (klDiv (ν ⊗ₘ κ2) (ν.prod (ν ⊗ₘ κ2).snd)).toReal)
    (q2 := ∫ q, ‖q‖ ^ 2 ∂ν) (v1 := v1) (vh := vh) (v2 := v2)
    (B := cloudInformation ν v2)
    hβ hm1.2.2 hmh.2.2 hm2.2.2 hcontact hrot hpost
  linarith [hcloud]

end

#print axioms GaussianZ.PhysicalResidual.klDiv_gaussianLaw_zero_eq_center_add_sq
#print axioms GaussianZ.PhysicalResidual.gaussianLaw_meanKL_of_raw_moments
#print axioms GaussianZ.PhysicalResidual.noised_post_sign_of_aTerm
#print axioms GaussianZ.PhysicalResidual.residual_nonneg_of_joint_laws_of_rotation_and_post

end GaussianZ.PhysicalResidual
