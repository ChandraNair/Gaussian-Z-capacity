import GaussianZ.ConditionalPhysicalOU
import GaussianZ.ResidualMeanKL

/-!
# Averaging the physical OU rotation on backward-cloud fibers

This module proves only the rotation component of the residual. It keeps the
actual backward-cloud and Gaussian-noised measures in its conclusion; no
positivity of either residual component is assumed.
-/

namespace GaussianZ.PhysicalOU

noncomputable section

open Filter MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

open GaussianZ.Analysis.Intermediate
open GaussianZ.Analysis.Intermediate.LateCloudMixture
open GaussianZ.OUModel

/-- Integrate an a.e. OU comparison with a coefficient at most one. The two
integrability hypotheses are the ones separately supplied by conditional-KL
regularity; neither is inferred from an infinite `toReal` value. -/
theorem integral_rotation_sign_of_fiberwise
    {ι : Type*} [Fintype ι]
    (ν : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ν]
    (κ1 κh : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι))
    [IsMarkovKernel κ1] [IsMarkovKernel κh]
    {v1 vh z β : ℝ}
    (hcomp : ∀ᵐ q ∂ν,
      (klDiv (κh q) (gaussianLaw vh q)).toReal ≤
        z ^ (11 / 10 : ℝ) * (klDiv (κ1 q) (gaussianLaw v1 q)).toReal)
    (hD1int : Integrable
      (fun q ↦ (klDiv (κ1 q) (gaussianLaw v1 q)).toReal) ν)
    (hD_hint : Integrable
      (fun q ↦ (klDiv (κh q) (gaussianLaw vh q)).toReal) ν)
    (hβ : 0 ≤ β) (hcoef : β * z ^ (11 / 10 : ℝ) ≤ 1) :
    0 ≤ (∫ q, (klDiv (κ1 q) (gaussianLaw v1 q)).toReal ∂ν) -
      β * (∫ q, (klDiv (κh q) (gaussianLaw vh q)).toReal ∂ν) := by
  have hpoint : ∀ᵐ q ∂ν,
      β * (klDiv (κh q) (gaussianLaw vh q)).toReal ≤
        (klDiv (κ1 q) (gaussianLaw v1 q)).toReal := by
    filter_upwards [hcomp] with q hq
    have hmul := mul_le_mul_of_nonneg_left hq hβ
    have hD1nonneg : 0 ≤ (klDiv (κ1 q) (gaussianLaw v1 q)).toReal :=
      ENNReal.toReal_nonneg
    have hcoeff := mul_le_mul_of_nonneg_right hcoef hD1nonneg
    calc
      β * (klDiv (κh q) (gaussianLaw vh q)).toReal ≤
          β * (z ^ (11 / 10 : ℝ) *
            (klDiv (κ1 q) (gaussianLaw v1 q)).toReal) := hmul
      _ = (β * z ^ (11 / 10 : ℝ)) *
          (klDiv (κ1 q) (gaussianLaw v1 q)).toReal := by ring
      _ ≤ 1 * (klDiv (κ1 q) (gaussianLaw v1 q)).toReal := hcoeff
      _ = (klDiv (κ1 q) (gaussianLaw v1 q)).toReal := one_mul _
  have hint := integral_mono_ae (hD_hint.const_mul β) hD1int hpoint
  rw [integral_const_mul] at hint
  exact sub_nonneg.mpr hint

/-- The actual attained-RD backward cloud satisfies the rotation sign after
averaging, whenever its two genuine centered KL averages are integrable and
the frozen coefficient check is supplied. The noised measure is literally
the independent sum of the same fiber and `gaussianNoise N`. -/
theorem backwardCloud_integral_rotation_sign
    {ι : Type*} [Fintype ι]
    (μ ξ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ]
    {v N : ℝ≥0} (hv : v ≠ 0) (hN : N ≠ 0)
    (h_all : ∀ j : EuclideanSpace ℝ ι,
      (∫⁻ y, GaussianZ.RD.normalizedCloudDensity ξ
        (GaussianZ.RD.gaussianWeight (8 * (v : ℝ))) y j ∂μ) ≤ 1)
    (hself : GaussianZ.RD.cloudOutput μ ξ
      (GaussianZ.RD.gaussianWeight (8 * (v : ℝ))) = ξ)
    (hD : ∀ᵐ q ∂ξ, klDiv (GaussianZ.RD.backwardCloudMeasure μ ξ
      (GaussianZ.RD.gaussianWeight (8 * (v : ℝ))) q)
        (vectorGaussianMeasure v q) ≠ ∞)
    (hD1int : Integrable (fun q ↦
      (klDiv (GaussianZ.RD.backwardCloudMeasure μ ξ
        (GaussianZ.RD.gaussianWeight (8 * (v : ℝ))) q)
          (gaussianLaw (v : ℝ) q)).toReal) ξ)
    (hD_hint : Integrable (fun q ↦
      (klDiv (((GaussianZ.RD.backwardCloudMeasure μ ξ
        (GaussianZ.RD.gaussianWeight (8 * (v : ℝ))) q).prod
          (gaussianNoise (N : ℝ))).map (fun p ↦ p.1 + p.2))
          (gaussianLaw ((v + N : ℝ≥0) : ℝ) q)).toReal) ξ)
    {β : ℝ} (hβ : 0 ≤ β)
    (hcoef : β * ((v : ℝ) / ((v + N : ℝ≥0) : ℝ)) ^ (11 / 10 : ℝ) ≤ 1) :
    0 ≤ (∫ q, (klDiv (GaussianZ.RD.backwardCloudMeasure μ ξ
        (GaussianZ.RD.gaussianWeight (8 * (v : ℝ))) q)
          (gaussianLaw (v : ℝ) q)).toReal ∂ξ) -
      β * (∫ q, (klDiv (((GaussianZ.RD.backwardCloudMeasure μ ξ
        (GaussianZ.RD.gaussianWeight (8 * (v : ℝ))) q).prod
          (gaussianNoise (N : ℝ))).map (fun p ↦ p.1 + p.2))
          (gaussianLaw ((v + N : ℝ≥0) : ℝ) q)).toReal ∂ξ) := by
  have hcomp := backwardCloud_component_rotation_ae μ ξ hv hN h_all hself hD
  have hpoint : ∀ᵐ q ∂ξ,
      (klDiv (((GaussianZ.RD.backwardCloudMeasure μ ξ
        (GaussianZ.RD.gaussianWeight (8 * (v : ℝ))) q).prod
          (gaussianNoise (N : ℝ))).map (fun p ↦ p.1 + p.2))
          (gaussianLaw ((v + N : ℝ≥0) : ℝ) q)).toReal ≤
        ((v : ℝ) / ((v + N : ℝ≥0) : ℝ)) ^ (11 / 10 : ℝ) *
          (klDiv (GaussianZ.RD.backwardCloudMeasure μ ξ
            (GaussianZ.RD.gaussianWeight (8 * (v : ℝ))) q)
              (gaussianLaw (v : ℝ) q)).toReal := by
    filter_upwards [hcomp] with q hq
    dsimp only at hq
    rw [gaussianLaw_eq_vectorGaussianMeasure hv q,
      gaussianLaw_eq_vectorGaussianMeasure
        (add_ne_zero.mpr (Or.inl hv)) q]
    exact hq
  have hpoint' : ∀ᵐ q ∂ξ,
      β * (klDiv (((GaussianZ.RD.backwardCloudMeasure μ ξ
        (GaussianZ.RD.gaussianWeight (8 * (v : ℝ))) q).prod
          (gaussianNoise (N : ℝ))).map (fun p ↦ p.1 + p.2))
          (gaussianLaw ((v + N : ℝ≥0) : ℝ) q)).toReal ≤
        (klDiv (GaussianZ.RD.backwardCloudMeasure μ ξ
          (GaussianZ.RD.gaussianWeight (8 * (v : ℝ))) q)
            (gaussianLaw (v : ℝ) q)).toReal := by
    filter_upwards [hpoint] with q hq
    have hmul := mul_le_mul_of_nonneg_left hq hβ
    have hD1nonneg : 0 ≤ (klDiv (GaussianZ.RD.backwardCloudMeasure μ ξ
      (GaussianZ.RD.gaussianWeight (8 * (v : ℝ))) q)
        (gaussianLaw (v : ℝ) q)).toReal := ENNReal.toReal_nonneg
    have hc := mul_le_mul_of_nonneg_right hcoef hD1nonneg
    calc
      β * (klDiv (((GaussianZ.RD.backwardCloudMeasure μ ξ
        (GaussianZ.RD.gaussianWeight (8 * (v : ℝ))) q).prod
          (gaussianNoise (N : ℝ))).map (fun p ↦ p.1 + p.2))
          (gaussianLaw ((v + N : ℝ≥0) : ℝ) q)).toReal ≤
          β * (((v : ℝ) / ((v + N : ℝ≥0) : ℝ)) ^ (11 / 10 : ℝ) *
            (klDiv (GaussianZ.RD.backwardCloudMeasure μ ξ
              (GaussianZ.RD.gaussianWeight (8 * (v : ℝ))) q)
                (gaussianLaw (v : ℝ) q)).toReal) := hmul
      _ = (β * ((v : ℝ) / ((v + N : ℝ≥0) : ℝ)) ^ (11 / 10 : ℝ)) *
          (klDiv (GaussianZ.RD.backwardCloudMeasure μ ξ
            (GaussianZ.RD.gaussianWeight (8 * (v : ℝ))) q)
              (gaussianLaw (v : ℝ) q)).toReal := by ring
      _ ≤ 1 * (klDiv (GaussianZ.RD.backwardCloudMeasure μ ξ
          (GaussianZ.RD.gaussianWeight (8 * (v : ℝ))) q)
            (gaussianLaw (v : ℝ) q)).toReal := hc
      _ = (klDiv (GaussianZ.RD.backwardCloudMeasure μ ξ
          (GaussianZ.RD.gaussianWeight (8 * (v : ℝ))) q)
            (gaussianLaw (v : ℝ) q)).toReal := one_mul _
  have hint := integral_mono_ae (hD_hint.const_mul β) hD1int hpoint'
  rw [integral_const_mul] at hint
  exact sub_nonneg.mpr hint

end
end GaussianZ.PhysicalOU

#print axioms GaussianZ.PhysicalOU.integral_rotation_sign_of_fiberwise
#print axioms GaussianZ.PhysicalOU.backwardCloud_integral_rotation_sign

namespace GaussianZ.PhysicalOU

noncomputable section

open Filter MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology
open GaussianZ.Analysis.Intermediate
open GaussianZ.Analysis.Intermediate.LateCloudMixture
open GaussianZ.OUModel

/-- The exact `hrot` input to the residual theorem, with both conditional-KL
integrability facts obtained from the same raw finite-information and
finite-output-KL hypotheses used by `gaussianLaw_meanKL_of_raw_moments`. -/
theorem rotation_sign_of_raw_moments
    {ι : Type*} [Fintype ι]
    (ν : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ν]
    (κ1 κh : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι))
    [IsMarkovKernel κ1] [IsMarkovKernel κh]
    {v1 vh z β : ℝ} (hv1 : 0 < v1) (hvh : 0 < vh)
    (hsecond : Integrable (fun q : EuclideanSpace ℝ ι ↦ ‖q‖ ^ 2) ν)
    (hdiff1 : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      ‖p.2 - p.1‖ ^ 2) (ν ⊗ₘ κ1))
    (hdiffh : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      ‖p.2 - p.1‖ ^ 2) (ν ⊗ₘ κh))
    (hmean1 : ∀ᵐ q ∂ν, (∫ y, y ∂κ1 q) = q)
    (hmeanh : ∀ᵐ q ∂ν, (∫ y, y ∂κh q) = q)
    (hinfo1 : klDiv (ν ⊗ₘ κ1) (ν.prod (ν ⊗ₘ κ1).snd) ≠ ∞)
    (hinfoh : klDiv (ν ⊗ₘ κh) (ν.prod (ν ⊗ₘ κh).snd) ≠ ∞)
    (hout1 : klDiv (ν ⊗ₘ κ1).snd (gaussianLaw v1 0) ≠ ∞)
    (houth : klDiv (ν ⊗ₘ κh).snd (gaussianLaw vh 0) ≠ ∞)
    (hcomp : ∀ᵐ q ∂ν,
      (klDiv (κh q) (gaussianLaw vh q)).toReal ≤
        z ^ (11 / 10 : ℝ) * (klDiv (κ1 q) (gaussianLaw v1 q)).toReal)
    (hβ : 0 ≤ β) (hcoef : β * z ^ (11 / 10 : ℝ) ≤ 1) :
    0 ≤ (∫ q, (klDiv (κ1 q) (gaussianLaw v1 q)).toReal ∂ν) -
      β * (∫ q, (klDiv (κh q) (gaussianLaw vh q)).toReal ∂ν) := by
  have hm1 := GaussianZ.PhysicalResidual.gaussianLaw_meanKL_of_raw_moments
    ν κ1 hv1 hsecond hdiff1 hmean1 hinfo1 hout1
  have hmh := GaussianZ.PhysicalResidual.gaussianLaw_meanKL_of_raw_moments
    ν κh hvh hsecond hdiffh hmeanh hinfoh houth
  exact integral_rotation_sign_of_fiberwise ν κ1 κh hcomp hm1.2.1 hmh.2.1 hβ hcoef

/-- At the physical contact, the traditional frozen threshold supplies the
coefficient condition needed by both averaged rotation wrappers. -/
theorem contactWeight_z_le_one_of_threshold
    {a P₁ P₂ V : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hP₂ : 0 < P₂)
    (hV : 0 ≤ V) (hVP : V ≤ P₁)
    (hthreshold : GaussianZ.Contact.traditionalThreshold a P₁ P₂) :
    GaussianZ.Contact.weight a P₂ V *
      ((1 + V) / (1 + V + GaussianZ.Contact.extraNoise a)) ^ (11 / 10 : ℝ) ≤ 1 := by
  have hA : 0 < 1 + V := by linarith
  have h := GaussianZ.OU.physical_frozen_coefficient_le_one_of_threshold
    ha ha1 hP₂ hV hVP hthreshold
  rw [GaussianZ.OU.coefficient, GaussianZ.OU.signalFraction,
    ← GaussianZ.OU.weight_eq_contactWeight ha.ne' hP₂.ne' hA.ne'] at h
  convert h using 1 <;> norm_num

end
end GaussianZ.PhysicalOU

#print axioms GaussianZ.PhysicalOU.rotation_sign_of_raw_moments
#print axioms GaussianZ.PhysicalOU.contactWeight_z_le_one_of_threshold

namespace GaussianZ.PhysicalOU

noncomputable section

open Filter MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology
open GaussianZ.Analysis.Intermediate
open GaussianZ.Analysis.Intermediate.LateCloudMixture
open GaussianZ.OUModel

/-- Transport the actual backward-cloud OU comparison to regular conditional
kernels which agree with the source and independently noised fibers a.e. -/
theorem backwardCloud_component_rotation_ae_of_kernel_eq
    {ι : Type*} [Fintype ι]
    (μ ξ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ]
    (κ1 κh : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι))
    {v N : ℝ≥0} (hv : v ≠ 0) (hN : N ≠ 0)
    (h_all : ∀ j : EuclideanSpace ℝ ι,
      (∫⁻ y, GaussianZ.RD.normalizedCloudDensity ξ
        (GaussianZ.RD.gaussianWeight (8 * (v : ℝ))) y j ∂μ) ≤ 1)
    (hself : GaussianZ.RD.cloudOutput μ ξ
      (GaussianZ.RD.gaussianWeight (8 * (v : ℝ))) = ξ)
    (hκ1 : ∀ᵐ q ∂ξ, κ1 q = GaussianZ.RD.backwardCloudMeasure μ ξ
      (GaussianZ.RD.gaussianWeight (8 * (v : ℝ))) q)
    (hκh : ∀ᵐ q ∂ξ, κh q = ((GaussianZ.RD.backwardCloudMeasure μ ξ
      (GaussianZ.RD.gaussianWeight (8 * (v : ℝ))) q).prod
        (gaussianNoise (N : ℝ))).map (fun p ↦ p.1 + p.2))
    (hD1fin : ∀ᵐ q ∂ξ, klDiv (κ1 q) (gaussianLaw (v : ℝ) q) ≠ ∞) :
    ∀ᵐ q ∂ξ,
      (klDiv (κh q) (gaussianLaw ((v + N : ℝ≥0) : ℝ) q)).toReal ≤
        ((v : ℝ) / ((v + N : ℝ≥0) : ℝ)) ^ (11 / 10 : ℝ) *
          (klDiv (κ1 q) (gaussianLaw (v : ℝ) q)).toReal := by
  have hD : ∀ᵐ q ∂ξ, klDiv (GaussianZ.RD.backwardCloudMeasure μ ξ
      (GaussianZ.RD.gaussianWeight (8 * (v : ℝ))) q)
        (vectorGaussianMeasure v q) ≠ ∞ := by
    filter_upwards [hκ1, hD1fin] with q hq hDq
    rw [← gaussianLaw_eq_vectorGaussianMeasure hv q, ← hq]
    exact hDq
  have hcomp := backwardCloud_component_rotation_ae μ ξ hv hN h_all hself hD
  filter_upwards [hcomp, hκ1, hκh] with q hq h1 hh
  dsimp only at hq
  rw [h1, hh, gaussianLaw_eq_vectorGaussianMeasure hv q,
    gaussianLaw_eq_vectorGaussianMeasure (add_ne_zero.mpr (Or.inl hv)) q]
  exact hq

/-- Full raw-moment rotation crossing for the actual attained-RD backward
cloud. The only law-identification inputs are the two a.e. equalities to the
regular conditional kernels; all finite-KL and integrability obligations are
derived from the raw compProd hypotheses. -/
theorem backwardCloud_rotation_sign_of_raw_moments
    {ι : Type*} [Fintype ι]
    (μ ξ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ]
    (κ1 κh : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι))
    [IsMarkovKernel κ1] [IsMarkovKernel κh]
    {v N : ℝ≥0} (hv : v ≠ 0) (hN : N ≠ 0)
    (h_all : ∀ j : EuclideanSpace ℝ ι,
      (∫⁻ y, GaussianZ.RD.normalizedCloudDensity ξ
        (GaussianZ.RD.gaussianWeight (8 * (v : ℝ))) y j ∂μ) ≤ 1)
    (hself : GaussianZ.RD.cloudOutput μ ξ
      (GaussianZ.RD.gaussianWeight (8 * (v : ℝ))) = ξ)
    (hκ1 : ∀ᵐ q ∂ξ, κ1 q = GaussianZ.RD.backwardCloudMeasure μ ξ
      (GaussianZ.RD.gaussianWeight (8 * (v : ℝ))) q)
    (hκh : ∀ᵐ q ∂ξ, κh q = ((GaussianZ.RD.backwardCloudMeasure μ ξ
      (GaussianZ.RD.gaussianWeight (8 * (v : ℝ))) q).prod
        (gaussianNoise (N : ℝ))).map (fun p ↦ p.1 + p.2))
    (hsecond : Integrable (fun q : EuclideanSpace ℝ ι ↦ ‖q‖ ^ 2) ξ)
    (hdiff1 : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      ‖p.2 - p.1‖ ^ 2) (ξ ⊗ₘ κ1))
    (hdiffh : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      ‖p.2 - p.1‖ ^ 2) (ξ ⊗ₘ κh))
    (hmean1 : ∀ᵐ q ∂ξ, (∫ y, y ∂κ1 q) = q)
    (hmeanh : ∀ᵐ q ∂ξ, (∫ y, y ∂κh q) = q)
    (hinfo1 : klDiv (ξ ⊗ₘ κ1) (ξ.prod (ξ ⊗ₘ κ1).snd) ≠ ∞)
    (hinfoh : klDiv (ξ ⊗ₘ κh) (ξ.prod (ξ ⊗ₘ κh).snd) ≠ ∞)
    (hout1 : klDiv (ξ ⊗ₘ κ1).snd (gaussianLaw (v : ℝ) 0) ≠ ∞)
    (houth : klDiv (ξ ⊗ₘ κh).snd (gaussianLaw ((v + N : ℝ≥0) : ℝ) 0) ≠ ∞)
    {β : ℝ} (hβ : 0 ≤ β)
    (hcoef : β * ((v : ℝ) / ((v + N : ℝ≥0) : ℝ)) ^ (11 / 10 : ℝ) ≤ 1) :
    0 ≤ (∫ q, (klDiv (κ1 q) (gaussianLaw (v : ℝ) q)).toReal ∂ξ) -
      β * (∫ q, (klDiv (κh q) (gaussianLaw ((v + N : ℝ≥0) : ℝ) q)).toReal ∂ξ) := by
  have hvpos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hvh : 0 < ((v + N : ℝ≥0) : ℝ) := by positivity
  have hm1 := GaussianZ.PhysicalResidual.gaussianLaw_meanKL_of_raw_moments
    ξ κ1 hvpos hsecond hdiff1 hmean1 hinfo1 hout1
  have hcomp := backwardCloud_component_rotation_ae_of_kernel_eq
    μ ξ κ1 κh hv hN h_all hself hκ1 hκh hm1.1
  exact rotation_sign_of_raw_moments ξ κ1 κh hvpos hvh hsecond hdiff1 hdiffh
    hmean1 hmeanh hinfo1 hinfoh hout1 houth hcomp hβ hcoef

end
end GaussianZ.PhysicalOU

#print axioms GaussianZ.PhysicalOU.backwardCloud_component_rotation_ae_of_kernel_eq
#print axioms GaussianZ.PhysicalOU.backwardCloud_rotation_sign_of_raw_moments

namespace GaussianZ.PhysicalOU

noncomputable section

open Filter MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology
open GaussianZ.Analysis.Intermediate
open GaussianZ.Analysis.Intermediate.LateCloudMixture
open GaussianZ.OUModel

/-- The actual regular Markov kernel obtained by adding an independent noise
law after a conditional kernel. -/
noncomputable def additiveNoiseKernel {ι : Type*} [Fintype ι]
    (κ : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι))
    (η : Measure (EuclideanSpace ℝ ι)) [SFinite η] :
    Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) :=
  GaussianZ.translationKernel η ∘ₖ κ

instance additiveNoiseKernel_isMarkov {ι : Type*} [Fintype ι]
    (κ : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)) [IsMarkovKernel κ]
    (η : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure η] :
    IsMarkovKernel (additiveNoiseKernel κ η) := by
  unfold additiveNoiseKernel
  infer_instance

/-- Fiberwise, the composed translation kernel is the independent-sum law,
with no replacement by a product or by its marginal moments. -/
theorem additiveNoiseKernel_apply {ι : Type*} [Fintype ι]
    (κ : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)) [IsMarkovKernel κ]
    (η : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure η]
    (q : EuclideanSpace ℝ ι) :
    additiveNoiseKernel κ η q = ((κ q).prod η).map (fun p ↦ p.1 + p.2) := by
  rw [additiveNoiseKernel, Kernel.comp_apply, ← Measure.snd_compProd,
    GaussianZ.compProd_translationKernel]
  unfold GaussianZ.translationJoint Measure.snd
  rw [Measure.map_map measurable_snd (MeasurableEquiv.shearAddRight _).measurable]
  rfl

end
end GaussianZ.PhysicalOU

#print axioms GaussianZ.PhysicalOU.additiveNoiseKernel_apply

namespace GaussianZ.PhysicalOU

noncomputable section

open Filter MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology
open GaussianZ.Analysis.Intermediate
open GaussianZ.Analysis.Intermediate.LateCloudMixture
open GaussianZ.OUModel

/-- Fully instantiated rotation sign on the attained cloud's genuine regular
backward conditional kernel and its independent-Gaussian-noise composition.
No a.e. law-identification premise remains: both are proved here. -/
theorem backwardCloud_condKernel_rotation_sign_of_raw_moments
    {ι : Type*} [Fintype ι]
    (μ ξ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ]
    {v N : ℝ≥0} (hv : v ≠ 0) (hN : N ≠ 0)
    (h_all : ∀ j : EuclideanSpace ℝ ι,
      (∫⁻ y, GaussianZ.RD.normalizedCloudDensity ξ
        (GaussianZ.RD.gaussianWeight (8 * (v : ℝ))) y j ∂μ) ≤ 1)
    (hself : GaussianZ.RD.cloudOutput μ ξ
      (GaussianZ.RD.gaussianWeight (8 * (v : ℝ))) = ξ)
    (hsecond : Integrable (fun q : EuclideanSpace ℝ ι ↦ ‖q‖ ^ 2) ξ) :
    letI := GaussianZ.RD.isMarkovKernel_gaussianCloud ξ
      (show 0 < 8 * (v : ℝ) by
        have : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
        positivity)
    letI : IsProbabilityMeasure (gaussianNoise (ι := ι) (N : ℝ)) :=
      GaussianZ.Analysis.Intermediate.isProbabilityMeasure_gaussianNoise
        (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hN))
    let J := (μ ⊗ₘ GaussianZ.RD.cloudKernel ξ
      (GaussianZ.RD.gaussianWeight (8 * (v : ℝ)))).map MeasurableEquiv.prodComm
    let κh := additiveNoiseKernel J.condKernel (gaussianNoise (N : ℝ))
    (hdiff1 : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      ‖p.2 - p.1‖ ^ 2) (ξ ⊗ₘ J.condKernel)) →
    (hdiffh : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      ‖p.2 - p.1‖ ^ 2) (ξ ⊗ₘ κh)) →
    (hmean1 : ∀ᵐ q ∂ξ, (∫ y, y ∂J.condKernel q) = q) →
    (hmeanh : ∀ᵐ q ∂ξ, (∫ y, y ∂κh q) = q) →
    (hinfo1 : klDiv (ξ ⊗ₘ J.condKernel) (ξ.prod (ξ ⊗ₘ J.condKernel).snd) ≠ ∞) →
    (hinfoh : klDiv (ξ ⊗ₘ κh) (ξ.prod (ξ ⊗ₘ κh).snd) ≠ ∞) →
    (hout1 : klDiv (ξ ⊗ₘ J.condKernel).snd (gaussianLaw (v : ℝ) 0) ≠ ∞) →
    (houth : klDiv (ξ ⊗ₘ κh).snd (gaussianLaw ((v + N : ℝ≥0) : ℝ) 0) ≠ ∞) →
    {β : ℝ} → 0 ≤ β →
    β * ((v : ℝ) / ((v + N : ℝ≥0) : ℝ)) ^ (11 / 10 : ℝ) ≤ 1 →
    0 ≤ (∫ q, (klDiv (J.condKernel q) (gaussianLaw (v : ℝ) q)).toReal ∂ξ) -
      β * (∫ q, (klDiv (κh q) (gaussianLaw ((v + N : ℝ≥0) : ℝ) q)).toReal ∂ξ) := by
  dsimp only
  intro hdiff1 hdiffh hmean1 hmeanh hinfo1 hinfoh hout1 houth β hβ hcoef
  have hvpos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hell : 0 < 8 * (v : ℝ) := by positivity
  have hNpos : 0 < (N : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hN)
  letI := GaussianZ.RD.isMarkovKernel_gaussianCloud ξ hell
  letI := GaussianZ.Analysis.Intermediate.isProbabilityMeasure_gaussianNoise
    (ι := ι) hNpos
  let J := (μ ⊗ₘ GaussianZ.RD.cloudKernel ξ
    (GaussianZ.RD.gaussianWeight (8 * (v : ℝ)))).map MeasurableEquiv.prodComm
  letI : IsProbabilityMeasure J := by
    dsimp only [J]
    infer_instance
  let κh := additiveNoiseKernel J.condKernel (gaussianNoise (N : ℝ))
  change Integrable _ (ξ ⊗ₘ J.condKernel) at hdiff1
  change Integrable _ (ξ ⊗ₘ κh) at hdiffh
  change (∀ᵐ q ∂ξ, (∫ y, y ∂J.condKernel q) = q) at hmean1
  change (∀ᵐ q ∂ξ, (∫ y, y ∂κh q) = q) at hmeanh
  change klDiv (ξ ⊗ₘ J.condKernel) (ξ.prod (ξ ⊗ₘ J.condKernel).snd) ≠ ∞ at hinfo1
  change klDiv (ξ ⊗ₘ κh) (ξ.prod (ξ ⊗ₘ κh).snd) ≠ ∞ at hinfoh
  change klDiv (ξ ⊗ₘ J.condKernel).snd (gaussianLaw (v : ℝ) 0) ≠ ∞ at hout1
  change klDiv (ξ ⊗ₘ κh).snd (gaussianLaw ((v + N : ℝ≥0) : ℝ) 0) ≠ ∞ at houth
  change 0 ≤ (∫ q, (klDiv (J.condKernel q) (gaussianLaw (v : ℝ) q)).toReal ∂ξ) -
    β * (∫ q, (klDiv (κh q) (gaussianLaw ((v + N : ℝ≥0) : ℝ) q)).toReal ∂ξ)
  have hk := GaussianZ.PhysicalBridge.backwardCloudKernel_eq_condKernel_swap_ae
    μ ξ hell hself h_all
  change ∀ᵐ q ∂ξ, GaussianZ.PhysicalBridge.backwardCloudKernel μ ξ (8 * (v : ℝ)) q =
    J.condKernel q at hk
  have hκ1 : ∀ᵐ q ∂ξ, J.condKernel q = GaussianZ.RD.backwardCloudMeasure μ ξ
      (GaussianZ.RD.gaussianWeight (8 * (v : ℝ))) q := by
    filter_upwards [hk] with q hq
    rw [← hq]
    exact GaussianZ.PhysicalBridge.backwardCloudKernel_apply μ ξ (8 * (v : ℝ)) q
  have hκh : ∀ᵐ q ∂ξ, κh q = ((GaussianZ.RD.backwardCloudMeasure μ ξ
      (GaussianZ.RD.gaussianWeight (8 * (v : ℝ))) q).prod
        (gaussianNoise (N : ℝ))).map (fun p ↦ p.1 + p.2) := by
    filter_upwards [hκ1] with q hq
    dsimp only [κh]
    rw [additiveNoiseKernel_apply, hq]
  exact backwardCloud_rotation_sign_of_raw_moments μ ξ J.condKernel κh hv hN
    h_all hself hκ1 hκh hsecond hdiff1 hdiffh hmean1 hmeanh hinfo1 hinfoh
    hout1 houth hβ hcoef

end
end GaussianZ.PhysicalOU

#print axioms GaussianZ.PhysicalOU.backwardCloud_condKernel_rotation_sign_of_raw_moments

namespace GaussianZ.PhysicalOU

noncomputable section

open Filter MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology
open GaussianZ.Analysis.Intermediate
open GaussianZ.Analysis.Intermediate.LateCloudMixture
open GaussianZ.OUModel

/-- The frozen coefficient theorem in the exact nonnegative-real parameter
form consumed by `backwardCloud_condKernel_rotation_sign_of_raw_moments`. -/
theorem contactWeight_nncoe_z_le_one_of_threshold
    {a P₁ P₂ V : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hP₂ : 0 < P₂)
    (hV : 0 ≤ V) (hVP : V ≤ P₁)
    (hthreshold : GaussianZ.Contact.traditionalThreshold a P₁ P₂) :
    let v : ℝ≥0 := ⟨1 + V, by linarith⟩
    let N : ℝ≥0 := ⟨GaussianZ.Contact.extraNoise a,
      (GaussianZ.Contact.extraNoise_pos ha ha1).le⟩
    GaussianZ.Contact.weight a P₂ V *
      ((v : ℝ) / ((v + N : ℝ≥0) : ℝ)) ^ (11 / 10 : ℝ) ≤ 1 := by
  dsimp only
  change GaussianZ.Contact.weight a P₂ V *
    ((1 + V) / (1 + V + GaussianZ.Contact.extraNoise a)) ^ (11 / 10 : ℝ) ≤ 1
  exact contactWeight_z_le_one_of_threshold ha ha1 hP₂ hV hVP hthreshold

theorem contactWeight_nonneg
    {a P₂ V : ℝ} (ha : 0 < a) (ha1 : a < 1) (hP₂ : 0 < P₂) (hV : 0 ≤ V) :
    0 ≤ GaussianZ.Contact.weight a P₂ V :=
  le_trans zero_le_one (GaussianZ.Contact.one_lt_weight ha ha1 hP₂ hV).le

end
end GaussianZ.PhysicalOU

#print axioms GaussianZ.PhysicalOU.contactWeight_nncoe_z_le_one_of_threshold
#print axioms GaussianZ.PhysicalOU.contactWeight_nonneg
