import GaussianZ.Analysis.OULocalInterior

/-! Weak de Bruijn identities for the actual Gaussian OU mixture. -/
namespace GaussianZ.OUModel.DeBruijn
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Real Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology ContDiff BigOperators
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Euclidean gradient through Fréchet--Riesz duality. -/
def gradient (f : E → ℝ) (x : E) : E :=
  (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x)

lemma inner_gradient (f : E → ℝ) (x w : E) :
    inner ℝ (gradient f x) w = fderiv ℝ f x w :=
  InnerProductSpace.toDual_symm_apply

private lemma hasFDerivAt_residual_inner (m w y : E) :
    HasFDerivAt (fun x : E ↦ inner ℝ w (x - m)) (innerSL ℝ w) y := by
  have h := (innerSL ℝ w).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const m)
  convert h using 1 <;> ext z <;> simp [real_inner_comm]

/-- Second Gaussian Stein identity against an arbitrary smooth compact test.
Compactness is imposed only on the test, never on the source or mixture. -/
lemma integral_gaussian_residual_sq_mul_compact
    {v : ℝ≥0} (hv : v ≠ 0) (m : E) (f : E → ℝ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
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
    have hF : ContDiff ℝ ∞ F :=
      (contDiff_const.inner ℝ (contDiff_id.sub contDiff_const)).mul hf
    have hFc : HasCompactSupport F := hfc.mul_left
    have hFder (y : E) : fderiv ℝ F y (b i) =
        f y + inner ℝ (b i) (y - m) * fderiv ℝ f y (b i) := by
      have h := (hasFDerivAt_residual_inner m (b i) y).mul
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


/-- Explicit interior `z`-derivative of one Gaussian OU convolution kernel. -/
def ouDensityTimeDeriv (z : ℝ) (h y : E) : ℝ :=
  GaussianZ.OUModel.ouGaussianDensityDeriv z h y

/-- Relative score of one Gaussian kernel in the OU mixture. -/
def ouKernelRelativeScore (z : ℝ) (h y : E) : E :=
  y - (1 - z)⁻¹ • (y - Real.sqrt z • h)

private lemma first_gaussian_stein_compact
    {v : ℝ≥0} (hv : v ≠ 0) (m w : E) (f : E → ℝ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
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
lemma integral_ouDensityTimeDeriv_mul_compact
    {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (h : E) (f : E → ℝ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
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
    exact integral_gaussian_residual_sq_mul_compact hv (a • h) f hf hfc
  have hA : A = (v : ℝ) * H := by
    exact first_gaussian_stein_compact hv (a • h) h f hf hfc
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


/-- Mixing the one-kernel relative scores gives the unnormalized genuine
mixture score.  This uses the same positive-noise decay as OriginalOUScore and
adds no first-moment premise on the source. -/
lemma integral_ouKernelRelativeScore (μ : Measure E) [IsProbabilityMeasure μ]
    {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (y : E) :
    (∫ h : E, vectorGaussianDensity (ouNoiseVariance z) (Real.sqrt z • h) y •
      ouKernelRelativeScore z h y ∂μ) =
    vectorMixtureDensity μ (Real.sqrt z) (ouNoiseVariance z) y •
      vectorMixtureRelativeScore μ (Real.sqrt z) (ouNoiseVariance z) y := by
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
  rw [show (fun h : E ↦ vectorGaussianDensity (ouNoiseVariance z) (Real.sqrt z • h) y •
      ouKernelRelativeScore z h y) = _ from heq]
  rw [integral_add hi1 hi2, integral_smul, integral_smul, integral_smul_const]
  have hscore := vectorMixtureRelativeScore_eq_of_decay μ a hv ha y
  rw [hscore]
  unfold vectorMixtureRelativeScore at *
  unfold vectorMixturePosteriorMean vectorMixtureNumerator vectorMixtureDensity
  have hQ : (∫ h : E, vectorGaussianDensity v (a • h) y ∂μ) ≠ 0 :=
    (vectorMixtureDensity_pos μ a hv y).ne'
  simp only [smul_add, smul_smul]
  let q : ℝ := ∫ h : E, K h ∂μ
  let N : E := ∫ h : E, K h • h ∂μ
  have hq : q ≠ 0 := by
    dsimp [q, K]
    exact hQ
  change ((1 - (v : ℝ)⁻¹) * q) • y + ((v : ℝ)⁻¹ * a) • N =
    (q * ((a * (v : ℝ)⁻¹) * q⁻¹)) • N + (q * (1 - (v : ℝ)⁻¹)) • y
  have hcancel : q * ((a * (v : ℝ)⁻¹) * q⁻¹) = (v : ℝ)⁻¹ * a := by
    calc
      q * ((a * (v : ℝ)⁻¹) * q⁻¹) = (a * (v : ℝ)⁻¹) * (q * q⁻¹) := by ring
      _ = (v : ℝ)⁻¹ * a := by rw [mul_inv_cancel₀ hq]; ring
  rw [hcancel]
  module


/-- Logarithm of the actual OU mixture relative to the standard Gaussian. -/
def ouLogRatio (μ : Measure E) [IsProbabilityMeasure μ] (z : ℝ) (y : E) : ℝ :=
  Real.log (vectorMixtureDensity μ (Real.sqrt z) (ouNoiseVariance z) y) -
    Real.log (vectorGaussianDensity 1 0 y)

/-- The gradient of the genuine OU log-likelihood ratio is exactly the
previously used relative score. -/
lemma gradient_ouLogRatio (μ : Measure E) [IsProbabilityMeasure μ]
    {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (y : E) :
    gradient (ouLogRatio μ z) y =
      vectorMixtureRelativeScore μ (Real.sqrt z) (ouNoiseVariance z) y := by
  let a : ℝ := Real.sqrt z
  let v : ℝ≥0 := ouNoiseVariance z
  let q : E → ℝ := vectorMixtureDensity μ a v
  let g : E → ℝ := vectorGaussianDensity 1 0
  have hv : v ≠ 0 := ouNoiseVariance_ne_zero hz1
  have hq : HasFDerivAt (fun x ↦ Real.log (q x)) (fderiv ℝ (fun x ↦ Real.log (q x)) y) y :=
    ((hasFDerivAt_vectorMixtureDensity_of_decay μ a hv y).log
      (vectorMixtureDensity_pos μ a hv y).ne').differentiableAt.hasFDerivAt
  have hg' := (hasFDerivAt_vectorGaussianDensity (E := E) (v := (1 : ℝ≥0))
    one_ne_zero 0 y).log (vectorGaussianDensity_pos one_ne_zero 0 y).ne'
  have hg : HasFDerivAt (fun x ↦ Real.log (g x)) (fderiv ℝ (fun x ↦ Real.log (g x)) y) y :=
    hg'.differentiableAt.hasFDerivAt
  have hsub := hq.sub hg
  have hzero : gradient (fun x ↦ Real.log (g x)) y = -y := by
    have ht := densityRelativeScore_vectorGaussian_unit (E := E) 0 y
    change (InnerProductSpace.toDual ℝ E).symm
      (fderiv ℝ (fun x ↦ Real.log (g x)) y) + y = 0 at ht
    change (InnerProductSpace.toDual ℝ E).symm
      (fderiv ℝ (fun x ↦ Real.log (g x)) y) = -y
    exact eq_neg_of_add_eq_zero_left ht
  change (InnerProductSpace.toDual ℝ E).symm
      (fderiv ℝ ((fun x ↦ Real.log (q x)) - (fun x ↦ Real.log (g x))) y) =
    (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun x ↦ Real.log (q x)) y) + y
  rw [hsub.fderiv, map_sub]
  change gradient (fun x ↦ Real.log (q x)) y - gradient (fun x ↦ Real.log (g x)) y = _
  rw [hzero]
  change gradient (fun x ↦ Real.log (q x)) y - -y =
    gradient (fun x ↦ Real.log (q x)) y + y
  abel

/-- The volume form of the actual OU relative Fisher information, with its
integrability guard. -/
lemma integrable_volume_ouScore_sq (μ : Measure E) [IsProbabilityMeasure μ]
    (s : SmoothFiniteRelativeFisherSetting μ) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    Integrable (fun y : E ↦ vectorMixtureDensity μ (Real.sqrt z) (ouNoiseVariance z) y *
      ‖vectorMixtureRelativeScore μ (Real.sqrt z) (ouNoiseVariance z) y‖ ^ 2) volume := by
  letI : NeZero (ouNoiseVariance z) := ⟨ouNoiseVariance_ne_zero hz1⟩
  have h := (ouConditionalSourceScoreSq_integrable_and_vectorOURelativeFisher
    μ s hz0 hz1).2.1
  rw [← vectorMixtureLaw_sqrt_eq_ouLaw μ hz1.le] at h
  rw [vectorMixtureLaw_eq_withDensity] at h
  have hm := (measurable_vectorMixtureDensity μ (Real.sqrt z)
    (ouNoiseVariance z)).ennreal_ofReal
  have hfin : ∀ᵐ y ∂(volume : Measure E), ENNReal.ofReal
      (vectorMixtureDensity μ (Real.sqrt z) (ouNoiseVariance z) y) < (∞ : ℝ≥0∞) :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [integrable_withDensity_iff hm hfin] at h
  apply h.congr
  filter_upwards with y
  rw [ENNReal.toReal_ofReal (vectorMixtureDensity_pos μ _ (ouNoiseVariance_ne_zero hz1) y).le]
  ring

/-- The volume integral paired with the log-ratio gradient is exactly `z*M(z)`. -/
lemma integral_volume_ouScore_sq_eq_zMulConditional (μ : Measure E)
    [IsProbabilityMeasure μ] (s : SmoothFiniteRelativeFisherSetting μ)
    {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    (∫ y : E, vectorMixtureDensity μ (Real.sqrt z) (ouNoiseVariance z) y *
      ‖vectorMixtureRelativeScore μ (Real.sqrt z) (ouNoiseVariance z) y‖ ^ 2 ∂volume) =
      z * ouConditionalSourceScoreSq μ s z := by
  letI : NeZero (ouNoiseVariance z) := ⟨ouNoiseVariance_ne_zero hz1⟩
  rw [← (ouConditionalSourceScoreSq_integrable_and_vectorOURelativeFisher
    μ s hz0 hz1).2.2.1]
  unfold vectorOURelativeFisher
  rw [← vectorMixtureLaw_sqrt_eq_ouLaw μ hz1.le, vectorMixtureLaw_eq_withDensity]
  have hm := (measurable_vectorMixtureDensity μ (Real.sqrt z)
    (ouNoiseVariance z)).ennreal_ofReal
  have hfin : ∀ᵐ y ∂(volume : Measure E), ENNReal.ofReal
      (vectorMixtureDensity μ (Real.sqrt z) (ouNoiseVariance z) y) < (∞ : ℝ≥0∞) :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hm hfin]
  apply integral_congr_ae
  filter_upwards with y
  rw [ENNReal.toReal_ofReal (vectorMixtureDensity_pos μ _ (ouNoiseVariance_ne_zero hz1) y).le]
  simp only [smul_eq_mul]

end
end GaussianZ.OUModel.DeBruijn

#print axioms GaussianZ.OUModel.DeBruijn.integral_gaussian_residual_sq_mul_compact

#print axioms GaussianZ.OUModel.DeBruijn.first_gaussian_stein_compact
#print axioms GaussianZ.OUModel.DeBruijn.integral_ouDensityTimeDeriv_mul_compact
#print axioms GaussianZ.OUModel.DeBruijn.integral_ouKernelRelativeScore
#print axioms GaussianZ.OUModel.DeBruijn.gradient_ouLogRatio
#print axioms GaussianZ.OUModel.DeBruijn.integrable_volume_ouScore_sq
#print axioms GaussianZ.OUModel.DeBruijn.integral_volume_ouScore_sq_eq_zMulConditional
