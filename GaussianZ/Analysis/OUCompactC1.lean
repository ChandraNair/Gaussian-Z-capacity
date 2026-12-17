import GaussianZ.Analysis.OUNoncompact
import GaussianZ.Analysis.OUDissipation

namespace GaussianZ.OUModel.DeBruijn
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set
open scoped ENNReal NNReal RealInnerProductSpace Topology ContDiff BigOperators
open GaussianZ.OUModel GaussianZ.OUModel.Dissipation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma hasFDerivAt_residual_inner_c1 (m w y : E) :
    HasFDerivAt (fun x : E ↦ inner ℝ w (x - m)) (innerSL ℝ w) y := by
  have h := (innerSL ℝ w).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const m)
  convert h using 1 <;> ext z <;> simp [real_inner_comm]

/-- Second Gaussian Stein identity against an arbitrary smooth compact test.
Compactness is imposed only on the test, never on the source or mixture. -/
lemma integral_gaussian_residual_sq_mul_compact_c1
    {v : ℝ≥0} (hv : v ≠ 0) (m : E) (f : E → ℝ)
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) :
    (∫ y : E, vectorGaussianDensity v m y * ‖y - m‖ ^ 2 * f y ∂volume) =
      (v : ℝ) * ((Module.finrank ℝ E : ℝ) *
        (∫ y : E, vectorGaussianDensity v m y * f y ∂volume) +
        ∫ y : E, vectorGaussianDensity v m y *
          inner ℝ (y - m) (gradient f y) ∂volume) := by
  let K : E → ℝ := vectorGaussianDensity v m
  let b := stdOrthonormalBasis ℝ E
  have hK : ContDiff ℝ ∞ K := contDiff_vectorGaussianDensity v m
  have hcoordinate (i : Fin (Module.finrank ℝ E)) :
      (∫ y : E, K y * (inner ℝ (b i) (y - m)) ^ 2 * f y ∂volume) =
        (v : ℝ) * ((∫ y : E, K y * f y ∂volume) +
          ∫ y : E, K y * inner ℝ (b i) (y - m) *
            fderiv ℝ f y (b i) ∂volume) := by
    let F : E → ℝ := fun y ↦ inner ℝ (b i) (y - m) * f y
    have hF : ContDiff ℝ 1 F :=
      (contDiff_const.inner ℝ (contDiff_id.sub contDiff_const)).mul hf
    have hFc : HasCompactSupport F := hfc.mul_left
    have hFder (y : E) : fderiv ℝ F y (b i) =
        f y + inner ℝ (b i) (y - m) * fderiv ℝ f y (b i) := by
      have h := (hasFDerivAt_residual_inner_c1 m (b i) y).mul
        (hf.differentiable (by simp) y).hasFDerivAt
      change fderiv ℝ ((fun x : E ↦ inner ℝ (b i) (x - m)) * f) y (b i) = _
      rw [h.fderiv]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        innerSL_apply_apply, smul_eq_mul]
      rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i]
      ring
    have hKder (y : E) : fderiv ℝ K y (b i) =
        -(v : ℝ)⁻¹ * inner ℝ (b i) (y - m) * K y := by
      rw [(hasFDerivAt_vectorGaussianDensity hv m y).fderiv]
      simp only [ContinuousLinearMap.smul_apply, innerSL_apply_apply,
        real_inner_smul_right, smul_eq_mul, K, inner_sub_left,
        real_inner_smul_left]
      simp only [real_inner_comm, inner_sub_left]
      ring
    have hint (g : E → ℝ) (hg : Continuous g) (hgc : HasCompactSupport g) :
        Integrable (fun y ↦ g y * K y) volume :=
      integrable_continuous_compact_mul_density hK hg hgc
    have hi0 : Integrable (fun y : E ↦ K y * f y) volume := by
      have h := hint f hf.continuous hfc
      exact h.congr (ae_of_all _ fun y ↦ by ring)
    have hiother : Integrable (fun y : E ↦ K y * inner ℝ (b i) (y - m) *
        fderiv ℝ f y (b i)) volume := by
      have hcont : Continuous (fun y : E ↦ inner ℝ (b i) (y - m) *
          fderiv ℝ f y (b i)) :=
        ((innerSL ℝ (b i)).continuous.comp
          (continuous_id.sub continuous_const)).mul
          ((hf.continuous_fderiv (by simp)).clm_apply continuous_const)
      have hc : HasCompactSupport (fun y : E ↦ inner ℝ (b i) (y - m) *
          fderiv ℝ f y (b i)) := (hfc.fderiv_apply ℝ (b i)).mul_left
      have h := hint _ hcont hc
      exact h.congr (ae_of_all _ fun y ↦ by ring)
    have hFK : Integrable (fun y : E ↦ F y * fderiv ℝ K y (b i)) volume :=
      (hF.continuous.mul
        ((hK.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
        hFc.mul_right
    have hF'K : Integrable (fun y : E ↦ fderiv ℝ F y (b i) * K y) volume :=
      hint _ (((hF.continuous_fderiv (by simp)).clm_apply continuous_const))
        (hFc.fderiv_apply ℝ (b i))
    have hFK0 : Integrable (fun y : E ↦ F y * K y) volume :=
      hint F hF.continuous hFc
    have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      hF'K hFK hFK0
      (fun y _ ↦ hF.differentiable (by simp) y)
      (fun y _ ↦ (hasFDerivAt_vectorGaussianDensity hv m y).differentiableAt)
    have hleft : (fun y : E ↦ F y * fderiv ℝ K y (b i)) =
        fun y ↦ -(v : ℝ)⁻¹ * (K y * (inner ℝ (b i) (y - m)) ^ 2 * f y) := by
      funext y
      dsimp [F]
      rw [hKder]
      ring
    have hright : (fun y : E ↦ fderiv ℝ F y (b i) * K y) =
        fun y ↦ K y * f y + K y * inner ℝ (b i) (y - m) * fderiv ℝ f y (b i) := by
      funext y
      rw [hFder]
      ring
    rw [hleft, hright, integral_const_mul, integral_add hi0 hiother] at hibp
    have hmain : -(v : ℝ)⁻¹ * (∫ y : E, K y * (inner ℝ (b i) (y - m)) ^ 2 * f y) =
        -((∫ y : E, K y * f y) + ∫ y : E, K y * inner ℝ (b i) (y - m) *
          fderiv ℝ f y (b i)) := hibp
    have hvreal : (v : ℝ) ≠ 0 := by exact_mod_cast hv
    have hmain' : (v : ℝ)⁻¹ * (∫ y : E, K y * (inner ℝ (b i) (y - m)) ^ 2 * f y) =
        (∫ y : E, K y * f y) + ∫ y : E, K y * inner ℝ (b i) (y - m) *
          fderiv ℝ f y (b i) := by linear_combination -hmain
    calc
      (∫ y : E, K y * (inner ℝ (b i) (y - m)) ^ 2 * f y) =
          (v : ℝ) * ((v : ℝ)⁻¹ * ∫ y : E, K y * (inner ℝ (b i) (y - m)) ^ 2 * f y) := by
        field_simp [hvreal]
      _ = _ := by rw [hmain']
  have hi (i : Fin (Module.finrank ℝ E)) : Integrable (fun y : E ↦
      K y * (inner ℝ (b i) (y - m)) ^ 2 * f y) volume := by
    have hc : HasCompactSupport (fun y : E ↦
        (inner ℝ (b i) (y - m)) ^ 2 * f y) := hfc.mul_left
    have hcont : Continuous (fun y : E ↦
        (inner ℝ (b i) (y - m)) ^ 2 * f y) :=
      ((((innerSL ℝ (b i)).continuous.comp
        (continuous_id.sub continuous_const)).pow 2).mul hf.continuous)
    have h := integrable_continuous_compact_mul_density hK hcont hc
    exact h.congr (ae_of_all _ fun y ↦ by ring)
  have hi0 : Integrable (fun y : E ↦ K y * f y) volume := by
    have h := integrable_continuous_compact_mul_density hK hf.continuous hfc
    exact h.congr (ae_of_all _ fun y ↦ by ring)
  have hiother (i : Fin (Module.finrank ℝ E)) : Integrable (fun y : E ↦
      K y * inner ℝ (b i) (y - m) * fderiv ℝ f y (b i)) volume := by
    have hc : HasCompactSupport (fun y : E ↦ inner ℝ (b i) (y - m) *
        fderiv ℝ f y (b i)) := (hfc.fderiv_apply ℝ (b i)).mul_left
    have hcont : Continuous (fun y : E ↦ inner ℝ (b i) (y - m) *
        fderiv ℝ f y (b i)) := ((innerSL ℝ (b i)).continuous.comp
      (continuous_id.sub continuous_const)).mul
      ((hf.continuous_fderiv (by simp)).clm_apply continuous_const)
    have h := integrable_continuous_compact_mul_density hK hcont hc
    exact h.congr (ae_of_all _ fun y ↦ by ring)
  calc
    (∫ y : E, vectorGaussianDensity v m y * ‖y - m‖ ^ 2 * f y) =
        ∫ y : E, ∑ i, K y * (inner ℝ (b i) (y - m)) ^ 2 * f y := by
      apply integral_congr_ae
      filter_upwards with y
      change K y * ‖y - m‖ ^ 2 * f y = _
      rw [← b.sum_sq_inner_right (y - m), Finset.mul_sum, Finset.sum_mul]
    _ = ∑ i, ∫ y : E, K y * (inner ℝ (b i) (y - m)) ^ 2 * f y :=
      integral_finsetSum _ (fun i _ ↦ hi i)
    _ = ∑ i, (v : ℝ) * ((∫ y : E, K y * f y) +
          ∫ y : E, K y * inner ℝ (b i) (y - m) * fderiv ℝ f y (b i)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact hcoordinate i
    _ = (v : ℝ) * ((Module.finrank ℝ E : ℝ) * (∫ y : E, K y * f y) +
        ∫ y : E, K y * inner ℝ (y - m) (gradient f y)) := by
      have hsum : (∑ i, ∫ y : E, K y * inner ℝ (b i) (y - m) *
          fderiv ℝ f y (b i)) = ∫ y : E, K y * inner ℝ (y - m) (gradient f y) := by
        rw [← integral_finsetSum _ (fun i _ ↦ hiother i)]
        apply integral_congr_ae
        filter_upwards with y
        simp_rw [← inner_gradient]
        calc
          (∑ i, K y * inner ℝ (b i) (y - m) * inner ℝ (gradient f y) (b i)) =
              K y * ∑ i, inner ℝ (gradient f y) (b i) * inner ℝ (b i) (y - m) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            ring
          _ = K y * inner ℝ (gradient f y) (y - m) := by
            rw [b.sum_inner_mul_inner]
          _ = _ := by rw [real_inner_comm]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, hsum]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]


private lemma first_gaussian_stein_compact_c1
    {v : ℝ≥0} (hv : v ≠ 0) (m w : E) (f : E → ℝ)
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) :
    (∫ y : E, vectorGaussianDensity v m y * inner ℝ (y - m) w * f y ∂volume) =
      (v : ℝ) * ∫ y : E, vectorGaussianDensity v m y *
        inner ℝ w (gradient f y) ∂volume := by
  let K : E → ℝ := vectorGaussianDensity v m
  have hK : ContDiff ℝ ∞ K := contDiff_vectorGaussianDensity v m
  have hvreal : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  have hKder (y : E) : fderiv ℝ K y w =
      -(v : ℝ)⁻¹ * inner ℝ (y - m) w * K y := by
    rw [(hasFDerivAt_vectorGaussianDensity hv m y).fderiv]
    simp only [ContinuousLinearMap.smul_apply, innerSL_apply_apply,
      real_inner_smul_right, smul_eq_mul, K]
    simp only [real_inner_comm, inner_sub_left]
    rw [real_inner_smul_right, inner_sub_right, real_inner_comm w m]
    ring
  have hcontf' : Continuous (fun y : E ↦ fderiv ℝ f y w) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcontK' : Continuous (fun y : E ↦ fderiv ℝ K y w) :=
    (hK.continuous_fderiv (by simp)).clm_apply continuous_const
  have hfg : Integrable (fun y : E ↦ f y * K y) volume := by
    have h := integrable_continuous_compact_mul_density hK hf.continuous hfc
    exact h.congr (ae_of_all _ fun y ↦ by ring)
  have hfg' : Integrable (fun y : E ↦ f y * fderiv ℝ K y w) volume :=
    (hf.continuous.mul hcontK').integrable_of_hasCompactSupport hfc.mul_right
  have hf'g : Integrable (fun y : E ↦ fderiv ℝ f y w * K y) volume := by
    have h := integrable_continuous_compact_mul_density hK hcontf'
      (hfc.fderiv_apply ℝ w)
    exact h.congr (ae_of_all _ fun y ↦ by ring)
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    hf'g hfg' hfg (fun y _ ↦ hf.differentiable (by simp) y)
    (fun y _ ↦ (hasFDerivAt_vectorGaussianDensity hv m y).differentiableAt)
  have hleft : (∫ y : E, K y * inner ℝ (y - m) w * f y) =
      -(v : ℝ) * ∫ y : E, f y * fderiv ℝ K y w := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    rw [hKder]
    field_simp [hvreal]
  rw [hleft, hibp]
  rw [neg_mul_neg]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  rw [← real_inner_comm w, inner_gradient]
  ring

/-- Weak form of the OU Fokker--Planck identity for one kernel.  The proof
uses the explicit time derivative and two first-order Gaussian IBP steps; it
does not postulate a Laplacian or a global PDE. -/
lemma integral_ouDensityTimeDeriv_mul_compact_c1
    {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (h : E) (f : E → ℝ)
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) :
    (2 * z) * (∫ y : E, ouDensityTimeDeriv z h y * f y ∂volume) =
      ∫ y : E, vectorGaussianDensity (ouNoiseVariance z) (Real.sqrt z • h) y *
        inner ℝ (ouKernelRelativeScore z h y) (gradient f y) ∂volume := by
  let a : ℝ := Real.sqrt z
  let v : ℝ≥0 := ouNoiseVariance z
  let K : E → ℝ := vectorGaussianDensity v (a • h)
  let r : E → E := fun y ↦ y - a • h
  have ha : 0 < a := Real.sqrt_pos.mpr hz0
  have hv : v ≠ 0 := ouNoiseVariance_ne_zero hz1
  have hvreal : (v : ℝ) = 1 - z := ouNoiseVariance_coe hz1.le
  have hv0 : (0 : ℝ) < v := by rw [hvreal]; exact sub_pos.mpr hz1
  have hza : a ^ 2 = z := Real.sq_sqrt hz0.le
  let F0 : ℝ := ∫ y : E, K y * f y ∂volume
  let A : ℝ := ∫ y : E, K y * inner ℝ (r y) h * f y ∂volume
  let B : ℝ := ∫ y : E, K y * ‖r y‖ ^ 2 * f y ∂volume
  let G : ℝ := ∫ y : E, K y * inner ℝ (r y) (gradient f y) ∂volume
  let H : ℝ := ∫ y : E, K y * inner ℝ h (gradient f y) ∂volume
  have hint (g : E → ℝ) (hg : Continuous g) (hgc : HasCompactSupport g) :
      Integrable (fun y : E ↦ K y * g y) volume :=
    (integrable_continuous_compact_mul_density (p := K) (f := g)
      (contDiff_vectorGaussianDensity v (a • h)) hg hgc).congr
      (ae_of_all _ fun y ↦ by ring)
  have hfcont : Continuous (fun y : E ↦ inner ℝ (r y) h * f y) :=
    ((continuous_id.sub continuous_const).inner continuous_const).mul hf.continuous
  have hfcont2 : Continuous (fun y : E ↦ ‖r y‖ ^ 2 * f y) :=
    (((continuous_id.sub continuous_const).norm.pow 2)).mul hf.continuous
  have hgcont : Continuous (fun y : E ↦ inner ℝ (r y) (gradient f y)) := by
    apply Continuous.inner
    · exact continuous_id.sub continuous_const
    · exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp
        ((hf.continuous_fderiv (by simp)))
  have hi0 : Integrable (fun y : E ↦ K y * f y) volume := hint f hf.continuous hfc
  have hiA : Integrable (fun y : E ↦ K y * (inner ℝ (r y) h * f y)) volume :=
    hint _ hfcont hfc.mul_left
  have hiB : Integrable (fun y : E ↦ K y * (‖r y‖ ^ 2 * f y)) volume :=
    hint _ hfcont2 hfc.mul_left
  have hB : B = (v : ℝ) * ((Module.finrank ℝ E : ℝ) * F0 + G) := by
    exact integral_gaussian_residual_sq_mul_compact_c1 hv (a • h) f hf hfc
  have hA : A = (v : ℝ) * H := by
    exact first_gaussian_stein_compact_c1 hv (a • h) h f hf hfc
  have hdot : (∫ y : E, ouDensityTimeDeriv z h y * f y ∂volume) =
      (Module.finrank ℝ E : ℝ) / (2 * (v : ℝ)) * F0 +
        (2 * a * (v : ℝ))⁻¹ * A - (2 * (v : ℝ) ^ 2)⁻¹ * B := by
    have heq : (fun y : E ↦ ouDensityTimeDeriv z h y * f y) = fun y ↦
        (Module.finrank ℝ E : ℝ) / (2 * (v : ℝ)) * (K y * f y) +
        (2 * a * (v : ℝ))⁻¹ * (K y * (inner ℝ (r y) h * f y)) -
        (2 * (v : ℝ) ^ 2)⁻¹ * (K y * (‖r y‖ ^ 2 * f y)) := by
      funext y
      rw [ouDensityTimeDeriv, GaussianZ.OUModel.ouGaussianDensityDeriv,
        GaussianZ.OUModel.ouGaussianDensity, hvreal]
      dsimp [K, r, a, v]
      ring
    rw [heq]
    calc
      _ = (∫ y : E, (Module.finrank ℝ E : ℝ) / (2 * (v : ℝ)) * (K y * f y) +
          (2 * a * (v : ℝ))⁻¹ * (K y * (inner ℝ (r y) h * f y))) -
          ∫ y : E, (2 * (v : ℝ) ^ 2)⁻¹ * (K y * (‖r y‖ ^ 2 * f y)) :=
        integral_sub ((hi0.const_mul _).add (hiA.const_mul _)) (hiB.const_mul _)
      _ = _ := by
        rw [integral_add (hi0.const_mul _) (hiA.const_mul _),
          integral_const_mul, integral_const_mul, integral_const_mul]
        have hAeq : (∫ y : E, K y * (inner ℝ (r y) h * f y)) = A := by
          dsimp [A]
          apply integral_congr_ae
          filter_upwards with y
          ring
        have hBeq : (∫ y : E, K y * (‖r y‖ ^ 2 * f y)) = B := by
          dsimp [B]
          apply integral_congr_ae
          filter_upwards with y
          ring
        rw [hAeq, hBeq]
  have hweak : (2 * z) * (∫ y : E, ouDensityTimeDeriv z h y * f y ∂volume) =
      (z / a) * H - (z / (v : ℝ)) * G := by
    rw [hdot, hA, hB]
    dsimp [F0, A, B, G, H]
    field_simp [ha.ne', hv0.ne']
    ring_nf
  have hvec (y : E) : (a • h - (z / (v : ℝ)) • r y) = ouKernelRelativeScore z h y := by
    have hcoef : z / (v : ℝ) = (v : ℝ)⁻¹ - 1 := by
      rw [hvreal]
      field_simp [hv0.ne']
      nlinarith
    rw [hcoef]
    have har : a • h = y - r y := by dsimp [r]; abel
    rw [har, ouKernelRelativeScore, ← hvreal]
    module
  have hhcont : Continuous (fun y : E ↦ inner ℝ h (gradient f y)) := by
    apply Continuous.inner continuous_const
    exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp
      (hf.continuous_fderiv (by simp))
  have hiH : Integrable (fun y : E ↦ K y * inner ℝ h (gradient f y)) volume :=
    hint _ hhcont (by
      have heq : (fun y : E ↦ inner ℝ h (gradient f y)) =
          (fun y : E ↦ fderiv ℝ f y h) := by
        funext y
        rw [← real_inner_comm h, inner_gradient]
      rw [heq]
      exact hfc.fderiv_apply ℝ h)
  have hgradc : HasCompactSupport (gradient f) := by
    change HasCompactSupport
      (fun y : E ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f y))
    exact (hfc.fderiv ℝ).comp_left
      (g := fun L : E →L[ℝ] ℝ ↦ (InnerProductSpace.toDual ℝ E).symm L) (map_zero _)
  have hcG : HasCompactSupport (fun y : E ↦ inner ℝ (r y) (gradient f y)) := by
    apply hgradc.of_isClosed_subset isClosed_closure
    apply closure_minimal _ isClosed_closure
    intro y hy
    apply subset_closure
    intro hg
    apply hy
    simp [hg]
  have hiG : Integrable (fun y : E ↦ K y * inner ℝ (r y) (gradient f y)) volume :=
    hint _ hgcont hcG
  calc
    (2 * z) * (∫ y : E, ouDensityTimeDeriv z h y * f y ∂volume) =
        (z / a) * H - (z / (v : ℝ)) * G := hweak
    _ = ∫ y : E, (z / a) * (K y * inner ℝ h (gradient f y)) -
        (z / (v : ℝ)) * (K y * inner ℝ (r y) (gradient f y)) := by
      rw [integral_sub (hiH.const_mul _) (hiG.const_mul _),
        integral_const_mul, integral_const_mul]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with y
      rw [← hvec y]
      simp only [inner_sub_left, real_inner_smul_left, real_inner_smul_right]
      change (z / a) * (K y * inner ℝ h (gradient f y)) -
        (z / (v : ℝ)) * (K y * inner ℝ (r y) (gradient f y)) =
        K y * (a * inner ℝ h (gradient f y) -
          (z / (v : ℝ)) * inner ℝ (r y) (gradient f y))
      have hza' : z / a = a := by
        rw [← hza]
        field_simp [ha.ne']
      rw [hza']
      ring


/-- Product integrability permitting the source/output swap in the compact
weak de Bruijn identity. -/
theorem integrable_prod_ouDensityTimeDeriv_mul_compact_c1
    (μ : Measure E) [IsProbabilityMeasure μ]
    (hsecond : Integrable (fun h : E ↦ ‖h‖ ^ 2) μ) {z : ℝ}
    (hz0 : 0 < z) (hz1 : z < 1) (f : E → ℝ)
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) :
    Integrable (Function.uncurry (fun h y : E ↦ ouDensityTimeDeriv z h y * f y))
      (μ.prod volume) := by
  let a : ℝ := z / 2
  let b : ℝ := (z + 1) / 2
  let C : ℝ := vectorGaussianNormalizer (E := E) (ouNoiseVariance b) *
    ((Module.finrank ℝ E : ℝ) / (2 * (1 - b)) +
      1 / (2 * Real.sqrt a * (1 - b)) + 1 / (2 * (1 - b) ^ 2))
  let H : E → ℝ := fun h ↦ 1 + ‖h‖ ^ 2
  let G : E → ℝ := fun y ↦ (1 + ‖y‖) ^ 2 * |f y|
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : b < 1 := by dsimp [b]; linarith
  have hz : z ∈ Set.Icc a b := ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  have hH : Integrable H μ := (integrable_const 1).add hsecond
  have hGc : HasCompactSupport G := by
    exact hfc.norm.mul_left
  have hGcont : Continuous G := by
    exact (continuous_const.add continuous_id.norm).pow 2 |>.mul hf.continuous.abs
  have hG : Integrable G volume := hGcont.integrable_of_hasCompactSupport hGc
  have hprod : Integrable (fun p : E × E ↦ C * (H p.1 * G p.2))
      (μ.prod volume) := (hH.mul_prod hG).const_mul C
  apply hprod.mono'
  · apply AEStronglyMeasurable.mul
    · apply Continuous.aestronglyMeasurable
      unfold ouDensityTimeDeriv GaussianZ.OUModel.ouGaussianDensityDeriv
        GaussianZ.OUModel.ouGaussianDensity vectorGaussianDensity
      fun_prop
    · exact (hf.continuous.comp continuous_snd).aestronglyMeasurable
  filter_upwards with p
  have hbound := norm_ouGaussianDensityDeriv_le ha hb hz p.1 p.2
  change ‖ouDensityTimeDeriv z p.1 p.2 * f p.2‖ ≤ C * (H p.1 * G p.2)
  rw [norm_mul, Real.norm_eq_abs]
  change |ouGaussianDensityDeriv z p.1 p.2| * |f p.2| ≤ _
  have hfabs : 0 ≤ |f p.2| := abs_nonneg _
  calc
    _ ≤ ouLocalDerivativeBound a b p.2 p.1 * |f p.2| :=
      mul_le_mul_of_nonneg_right hbound hfabs
    _ = C * (H p.1 * G p.2) := by
      rw [ouLocalDerivativeBound]
      dsimp [C, H, G]
      ring

/-- Output-first product integrability for the score side of the same weak
identity, again with only a second source moment. -/
theorem integrable_prod_ouKernelScore_mul_gradient_compact_c1
    (μ : Measure E) [IsProbabilityMeasure μ]
    (hsecond : Integrable (fun h : E ↦ ‖h‖ ^ 2) μ) {z : ℝ}
    (hz0 : 0 < z) (hz1 : z < 1) (f : E → ℝ)
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) :
    Integrable (Function.uncurry (fun h y : E ↦
      vectorGaussianDensity (ouNoiseVariance z) (Real.sqrt z • h) y *
        inner ℝ (ouKernelRelativeScore z h y) (gradient f y))) (μ.prod volume) := by
  let v : ℝ≥0 := ouNoiseVariance z
  let N : ℝ := vectorGaussianNormalizer (E := E) v
  let C : ℝ := N * (1 + (v : ℝ)⁻¹ + (v : ℝ)⁻¹ * Real.sqrt z)
  let H : E → ℝ := fun h ↦ 1 + ‖h‖
  let G : E → ℝ := fun y ↦ (1 + ‖y‖) * ‖gradient f y‖
  have hv : v ≠ 0 := ouNoiseVariance_ne_zero hz1
  have hvpos : (0 : ℝ) < v := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  have hvreal : (v : ℝ) = 1 - z := ouNoiseVariance_coe hz1.le
  have hH : Integrable H μ := by
    apply ((integrable_const (2 : ℝ)).add hsecond).mono' (by fun_prop)
    filter_upwards with h
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ (1 : ℝ) + ‖h‖)]
    have hs : ‖h‖ ≤ 1 + ‖h‖ ^ 2 := by nlinarith [sq_nonneg (‖h‖ - 1)]
    dsimp [H]
    linarith
  have hgradcont : Continuous (gradient f) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hf.continuous_fderiv (by simp))
  have hgradc : HasCompactSupport (gradient f) := by
    change HasCompactSupport
      (fun y ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f y))
    exact (hfc.fderiv ℝ).comp_left
      (g := fun L : E →L[ℝ] ℝ ↦ (InnerProductSpace.toDual ℝ E).symm L) (map_zero _)
  have hGcont : Continuous G :=
    (continuous_const.add continuous_id.norm).mul hgradcont.norm
  have hGc : HasCompactSupport G := hgradc.norm.mul_left
  have hG : Integrable G volume := hGcont.integrable_of_hasCompactSupport hGc
  have hprod : Integrable (fun p : E × E ↦ C * (H p.1 * G p.2))
      (μ.prod volume) := (hH.mul_prod hG).const_mul C
  apply hprod.mono'
  · apply AEStronglyMeasurable.mul
    · apply Continuous.aestronglyMeasurable
      unfold vectorGaussianDensity
      fun_prop
    · apply Continuous.aestronglyMeasurable
      unfold ouKernelRelativeScore
      exact Continuous.inner (by fun_prop) (hgradcont.comp continuous_snd)
  filter_upwards with p
  have hscore : ‖ouKernelRelativeScore z p.1 p.2‖ ≤
      (1 + (v : ℝ)⁻¹ + (v : ℝ)⁻¹ * Real.sqrt z) * H p.1 * (1 + ‖p.2‖) := by
    have hnorm : ‖ouKernelRelativeScore z p.1 p.2‖ ≤
        ‖p.2‖ + (v : ℝ)⁻¹ * (‖p.2‖ + Real.sqrt z * ‖p.1‖) := by
      rw [ouKernelRelativeScore, ← hvreal]
      calc
        _ ≤ ‖p.2‖ + ‖((v : ℝ)⁻¹ : ℝ) • (p.2 - Real.sqrt z • p.1)‖ := norm_sub_le _ _
        _ = ‖p.2‖ + (v : ℝ)⁻¹ * ‖p.2 - Real.sqrt z • p.1‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvpos.le)]
        _ ≤ _ := by
          gcongr
          exact (norm_sub_le p.2 (Real.sqrt z • p.1)).trans_eq (by
            rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)])
    have hvi : 0 ≤ (v : ℝ)⁻¹ := inv_nonneg.mpr hvpos.le
    have hH1 : 1 ≤ H p.1 := by dsimp [H]; linarith [norm_nonneg p.1]
    have hY1 : 1 ≤ 1 + ‖p.2‖ := by linarith [norm_nonneg p.2]
    calc
      _ ≤ ‖p.2‖ + (v : ℝ)⁻¹ * (‖p.2‖ + Real.sqrt z * ‖p.1‖) := hnorm
      _ ≤ (1 + (v : ℝ)⁻¹) * (1 + ‖p.2‖) +
          ((v : ℝ)⁻¹ * Real.sqrt z) * H p.1 := by
        dsimp [H]
        have hs : 0 ≤ (v : ℝ)⁻¹ * Real.sqrt z := mul_nonneg hvi (Real.sqrt_nonneg _)
        nlinarith
      _ ≤ (1 + (v : ℝ)⁻¹) * H p.1 * (1 + ‖p.2‖) +
          ((v : ℝ)⁻¹ * Real.sqrt z) * H p.1 * (1 + ‖p.2‖) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right
            (le_mul_of_one_le_right (by positivity) hH1) (by positivity)
        · exact le_mul_of_one_le_right (by positivity) hY1
      _ = _ := by ring
  change ‖vectorGaussianDensity v (Real.sqrt z • p.1) p.2 *
    inner ℝ (ouKernelRelativeScore z p.1 p.2) (gradient f p.2)‖ ≤ C * (H p.1 * G p.2)
  rw [norm_mul, Real.norm_of_nonneg (vectorGaussianDensity_nonneg _ _ _),
    Real.norm_eq_abs]
  calc
    _ ≤ vectorGaussianDensity v (Real.sqrt z • p.1) p.2 *
        (‖ouKernelRelativeScore z p.1 p.2‖ * ‖gradient f p.2‖) :=
      mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _)
        (vectorGaussianDensity_nonneg _ _ _)
    _ ≤ N * (((1 + (v : ℝ)⁻¹ + (v : ℝ)⁻¹ * Real.sqrt z) * H p.1 *
        (1 + ‖p.2‖)) * ‖gradient f p.2‖) := by
      apply mul_le_mul
      · exact vectorGaussianDensity_le_normalizer hv _ _
      · exact mul_le_mul_of_nonneg_right hscore (norm_nonneg _)
      · positivity
      · exact (vectorGaussianNormalizer_pos hv).le
    _ = C * (H p.1 * G p.2) := by dsimp [C, G]; ring

/-- The compact weak OU de Bruijn identity after integration against the
actual source law. -/
theorem integral_ouDensityTimeDeriv_mul_compact_mixture_c1
    (μ : Measure E) [IsProbabilityMeasure μ]
    (hsecond : Integrable (fun h : E ↦ ‖h‖ ^ 2) μ) {z : ℝ}
    (hz0 : 0 < z) (hz1 : z < 1) (f : E → ℝ)
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) :
    (2 * z) * (∫ y : E, (∫ h : E, ouDensityTimeDeriv z h y ∂μ) * f y ∂volume) =
      ∫ y : E, vectorMixtureDensity μ (Real.sqrt z) (ouNoiseVariance z) y *
        inner ℝ (vectorMixtureRelativeScore μ (Real.sqrt z) (ouNoiseVariance z) y)
          (gradient f y) ∂volume := by
  let L : E → E → ℝ := fun h y ↦ ouDensityTimeDeriv z h y * f y
  let R : E → E → ℝ := fun h y ↦
    vectorGaussianDensity (ouNoiseVariance z) (Real.sqrt z • h) y *
      inner ℝ (ouKernelRelativeScore z h y) (gradient f y)
  have hL : Integrable (Function.uncurry L) (μ.prod volume) :=
    integrable_prod_ouDensityTimeDeriv_mul_compact_c1 μ hsecond hz0 hz1 f hf hfc
  have hR : Integrable (Function.uncurry R) (μ.prod volume) :=
    integrable_prod_ouKernelScore_mul_gradient_compact_c1 μ hsecond hz0 hz1 f hf hfc
  have hswapL : (∫ h : E, ∫ y : E, L h y ∂volume ∂μ) =
      ∫ y : E, ∫ h : E, L h y ∂μ ∂volume := by
    have hs := integral_integral_symm hL
    have ht := integral_integral (f := fun y h : E ↦ L h y) hL.swap
    simpa [Function.uncurry, Function.comp_def] using hs.trans ht.symm
  have hswapR : (∫ h : E, ∫ y : E, R h y ∂volume ∂μ) =
      ∫ y : E, ∫ h : E, R h y ∂μ ∂volume := by
    have hs := integral_integral_symm hR
    have ht := integral_integral (f := fun y h : E ↦ R h y) hR.swap
    simpa [Function.uncurry, Function.comp_def] using hs.trans ht.symm
  have hi : (2 * z) * (∫ h : E, ∫ y : E, L h y ∂volume ∂μ) =
      ∫ h : E, ∫ y : E, R h y ∂volume ∂μ := by
    have heq : (fun h : E ↦ (2 * z) * (∫ y : E, L h y ∂volume)) =
        (fun h : E ↦ ∫ y : E, R h y ∂volume) := by
      funext h
      exact integral_ouDensityTimeDeriv_mul_compact_c1 hz0 hz1 h f hf hfc
    have hi := congrArg (fun g : E → ℝ ↦ ∫ h : E, g h ∂μ) heq
    simpa only [integral_const_mul] using hi
  have hmix (y : E) : (∫ h : E, R h y ∂μ) =
      vectorMixtureDensity μ (Real.sqrt z) (ouNoiseVariance z) y *
        inner ℝ (vectorMixtureRelativeScore μ (Real.sqrt z) (ouNoiseVariance z) y)
          (gradient f y) := by
    let a : ℝ := Real.sqrt z
    let v : ℝ≥0 := ouNoiseVariance z
    let K : E → ℝ := fun h ↦ vectorGaussianDensity v (a • h) y
    have ha : a ≠ 0 := (Real.sqrt_pos.mpr hz0).ne'
    have hv : v ≠ 0 := ouNoiseVariance_ne_zero hz1
    have hvreal : (v : ℝ) = 1 - z := ouNoiseVariance_coe hz1.le
    have hKint : Integrable K μ := integrable_vectorMixture_integrand μ a hv y
    have hHint : Integrable (fun h : E ↦ K h • h) μ :=
      integrable_gaussianDensity_input_smul_id μ hv ha y
    have heq : (fun h : E ↦ K h • ouKernelRelativeScore z h y) = fun h ↦
        (1 - (v : ℝ)⁻¹) • (K h • y) + ((v : ℝ)⁻¹ * a) • (K h • h) := by
      funext h
      rw [ouKernelRelativeScore, ← hvreal]
      dsimp [K, a, v]
      module
    have hi1 : Integrable (fun h : E ↦ (1 - (v : ℝ)⁻¹) • (K h • y)) μ :=
      (hKint.smul_const y).smul _
    have hi2 : Integrable (fun h : E ↦ ((v : ℝ)⁻¹ * a) • (K h • h)) μ := hHint.smul _
    have hvec : Integrable (fun h : E ↦ K h • ouKernelRelativeScore z h y) μ := by
      rw [heq]
      exact hi1.add hi2
    calc
      (∫ h : E, R h y ∂μ) = ∫ h : E, inner ℝ (gradient f y)
          (K h • ouKernelRelativeScore z h y) ∂μ := by
        apply integral_congr_ae
        filter_upwards with h
        dsimp [R, K, a, v]
        rw [real_inner_smul_right, real_inner_comm (gradient f y)]
      _ = inner ℝ (gradient f y) (∫ h : E, K h • ouKernelRelativeScore z h y ∂μ) :=
        integral_inner hvec _
      _ = _ := by
        rw [integral_ouKernelRelativeScore μ hz0 hz1]
        rw [real_inner_smul_right, real_inner_comm (gradient f y)]
  rw [hswapL, hswapR] at hi
  have hleft : (∫ y : E, ∫ h : E, L h y ∂μ ∂volume) =
      ∫ y : E, (∫ h : E, ouDensityTimeDeriv z h y ∂μ) * f y ∂volume := by
    apply integral_congr_ae
    filter_upwards with y
    exact integral_mul_const _ _
  have hright : (∫ y : E, ∫ h : E, R h y ∂μ ∂volume) =
      ∫ y : E, vectorMixtureDensity μ (Real.sqrt z) (ouNoiseVariance z) y *
        inner ℝ (vectorMixtureRelativeScore μ (Real.sqrt z) (ouNoiseVariance z) y)
          (gradient f y) ∂volume := by
    apply integral_congr_ae
    filter_upwards with y
    exact hmix y
  rw [hleft, hright] at hi
  exact hi


end
end GaussianZ.OUModel.DeBruijn

#print axioms GaussianZ.OUModel.DeBruijn.integral_ouDensityTimeDeriv_mul_compact_c1
#print axioms GaussianZ.OUModel.DeBruijn.integral_ouDensityTimeDeriv_mul_compact_mixture_c1
