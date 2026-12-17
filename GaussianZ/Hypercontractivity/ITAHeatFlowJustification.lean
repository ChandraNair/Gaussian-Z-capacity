/-
# The prose justifications of the heat-flow section

This file collects, as Lean declarations in the Hypercontractivity series, the
statements that Section 4.4 uses in prose around the heat-flow identities:

* directional subgaussianity supplies every finite polynomial norm moment;
* at positive heat time the output has a smooth, strictly positive Gaussian-mixture
  density (`heatDensity`), continuous and `C^∞`;
* the relative score is square-integrable at every positive heat time, so the
  relative Fisher information is finite, and the density directional Fisher
  integrands required by integration by parts are Lebesgue integrable;
* the heat-flow law converges weakly to the input at `t = 0`, and KL lower
  semicontinuity gives the zero-time lower bound;
* for an isotropic Gaussian input, the relative score at `z = 1/2` is the scalar
  `(K-1)/(K+1) y`, so `rho_+(y) = ((K-1)/(K+1)) y`, and at `K = 1` the two rotated
  halves are independent.
-/

import GaussianZ.Hypercontractivity.ITAGaussianRatio
import GaussianZ.Analysis.SubGaussianMoments
import GaussianZ.Analysis.OUGaussianMixtureSmooth
import GaussianZ.V11.SmoothedScore
import GaussianZ.RD.KLAttainment
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology
open scoped ENNReal RealInnerProductSpace NNReal ContDiff

namespace GaussianZ.ITAHeatFlowJustification

open GaussianZ.V11 GaussianZ.ITALogSobolev GaussianZ.ITAScore GaussianZ.ITARotation

variable {d : ℕ}

/-! ## Polynomial moments from directional subgaussianity -/

/-- Directional subgaussianity gives membership of the identity in every finite `L^p`. -/
lemma memLp_id_of_directionalSubgaussian (P : Measure (Block d)) [IsProbabilityMeasure P]
    (K : ℝ) (hK : 0 ≤ K) (hSub : DirectionalSubgaussian K P) (p : ℝ≥0) :
    MemLp (id : Block d → Block d) p P :=
  GaussianZ.OUModel.memLp_id_of_vector_hasSubgaussianMGF hK hSub p

/-- Every finite polynomial norm moment is integrable under directional subgaussianity. -/
lemma integrable_norm_pow_of_directionalSubgaussian (P : Measure (Block d))
    [IsProbabilityMeasure P] (K : ℝ) (hK : 0 ≤ K) (hSub : DirectionalSubgaussian K P)
    (n : ℕ) :
    Integrable (fun x : Block d => ‖x‖ ^ n) P :=
  GaussianZ.OUModel.integrable_norm_pow_of_vector_hasSubgaussianMGF hK hSub n

/-- The heat-flow output at every time also has all finite polynomial moments. -/
lemma integrable_norm_pow_heatLaw (P : Measure (Block d)) [IsProbabilityMeasure P]
    (K : ℝ) (hK : 0 ≤ K) (hSub : DirectionalSubgaussian K P) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (n : ℕ) :
    Integrable (fun x : Block d => ‖x‖ ^ n) (heatLaw P t) := by
  rw [heatLaw_eq_ouSmoothing]
  have hSub' : DirectionalSubgaussian (K * (1 - t) + t) (ouSmoothing P (1 - t)) := by
    have h := GaussianZ.V11.RotationPrerequisites.ouSmoothing_subgaussian_exact P K (1 - t)
      (by linarith) (by linarith) hSub
    simp only [sub_sub_cancel] at h
    exact h
  exact integrable_norm_pow_of_directionalSubgaussian _ (K * (1 - t) + t)
    (by positivity) hSub' n

/-! ## Smooth positive Gaussian-mixture density -/

/-- The Gaussian-mixture density of `heatLaw P t` at positive heat time. -/
noncomputable def heatDensity (P : Measure (Block d)) (t : ℝ) (y : Block d) : ℝ :=
  Score.ouDensity P (1 - t) y

lemma gaussianNormalizer_eq_normFactor (v : ℝ) (hv : 0 < v) :
    GaussianZ.OUModel.vectorGaussianNormalizer (E := Block d) (v.toNNReal) =
      Score.gaussianNormFactor d v := by
  unfold GaussianZ.OUModel.vectorGaussianNormalizer Score.gaussianNormFactor
  have hvnn : (v.toNNReal : ℝ) = v := Real.coe_toNNReal v hv.le
  rw [hvnn]
  have hfin : Module.finrank ℝ (Block d) = d := by simp [Block]
  rw [hfin]
  have hpos : 0 < 2 * Real.pi * v := by positivity
  rw [Real.sqrt_eq_rpow]
  have h1 : ((2 * Real.pi * v) ^ (1 / 2 : ℝ)) ^ d = (2 * Real.pi * v) ^ ((d : ℝ) / 2) := by
    rw [← Real.rpow_natCast ((2 * Real.pi * v) ^ (1 / 2 : ℝ)) d]
    rw [← Real.rpow_mul hpos.le]
    congr 1
    ring
  rw [h1, ← Real.rpow_neg hpos.le, Real.rpow_def_of_pos hpos]
  congr 1
  ring

lemma ouDensity_eq_vectorMixtureDensity (P : Measure (Block d)) [IsProbabilityMeasure P]
    (z : ℝ) (hz : z < 1) :
    Score.ouDensity P z =
      GaussianZ.OUModel.vectorMixtureDensity P (Real.sqrt z)
        (GaussianZ.OUModel.ouNoiseVariance z) := by
  have hpos : 0 < 1 - z := by linarith
  have hv : (GaussianZ.OUModel.ouNoiseVariance z : ℝ) = 1 - z :=
    GaussianZ.OUModel.ouNoiseVariance_coe hz.le
  have hnorm : GaussianZ.OUModel.vectorGaussianNormalizer (E := Block d)
      (GaussianZ.OUModel.ouNoiseVariance z) = Score.gaussianNormFactor d (1 - z) := by
    rw [show GaussianZ.OUModel.ouNoiseVariance z = (1 - z).toNNReal from rfl]
    exact gaussianNormalizer_eq_normFactor (1 - z) hpos
  funext y
  unfold Score.ouDensity Score.partition Score.weight
  unfold GaussianZ.OUModel.vectorMixtureDensity GaussianZ.OUModel.vectorGaussianDensity
  rw [hnorm]
  simp only [hv, ← integral_const_mul]

/-- At positive heat time, the output law has its Lebesgue density `heatDensity P t`. -/
lemma heatLaw_eq_withDensity (P : Measure (Block d)) [IsProbabilityMeasure P]
    (hP : HasFiniteSecondMoment P) {t : ℝ} (ht0 : 0 < t) :
    heatLaw P t = volume.withDensity (fun y : Block d =>
      ENNReal.ofReal (heatDensity P t y)) := by
  rw [heatLaw_eq_ouSmoothing]
  unfold heatDensity
  exact Score.ouSmoothing_eq_density P (1 - t) (by linarith)
    (integrable_id_of_finiteMoment P hP)

lemma heatDensity_pos (P : Measure (Block d)) [IsProbabilityMeasure P]
    {t : ℝ} (ht0 : 0 < t) (y : Block d) :
    0 < heatDensity P t y := by
  unfold heatDensity
  exact Score.ouDensity_pos P (1 - t) (by linarith) y

/-- Every positive-time heat-flow Gaussian mixture is `C^∞`. -/
lemma heatDensity_contDiff (P : Measure (Block d)) [IsProbabilityMeasure P]
    {t : ℝ} (ht0 : 0 < t) :
    ContDiff ℝ ∞ (heatDensity P t) := by
  have hz : 1 - t < 1 := by linarith
  have heq : heatDensity P t =
      GaussianZ.OUModel.vectorMixtureDensity P (Real.sqrt (1 - t))
        (GaussianZ.OUModel.ouNoiseVariance (1 - t)) := by
    funext y
    exact congrFun (ouDensity_eq_vectorMixtureDensity P (1 - t) hz) y
  rw [heq]
  exact GaussianZ.OUModel.contDiff_vectorMixtureDensity_ou (μ := P) (z := 1 - t) hz

lemma heatDensity_continuous (P : Measure (Block d)) [IsProbabilityMeasure P]
    {t : ℝ} (ht0 : 0 < t) :
    Continuous (heatDensity P t) :=
  (heatDensity_contDiff P ht0).continuous

/-- The logarithmic derivative of the heat-flow density is the relative score. -/
lemma heatDensity_log_hasFDerivAt (P : Measure (Block d)) [IsProbabilityMeasure P]
    (hP : HasFiniteSecondMoment P) {t : ℝ} (ht0 : 0 < t) (y : Block d) :
    HasFDerivAt (fun y' : Block d => Real.log (heatDensity P t y'))
      ((-1 / t) • innerSL ℝ (y -
        Real.sqrt (1 - t) • Score.posteriorMean P t (Real.sqrt (1 - t)) y)) y := by
  unfold heatDensity
  have h := Score.hasFDerivAt_log_ouDensity P (1 - t) (by linarith)
    (integrable_id_of_finiteMoment P hP) y
  have h' : (-1 / (1 - (1 - t))) = (-1 / t) := by ring
  have hpos : 1 - (1 - t) = t := by ring
  simpa [h', hpos] using h

/-! ## Relative Fisher information and integration-by-parts integrability -/

lemma heatFisher_eq_integral (P : Measure (Block d)) [IsProbabilityMeasure P] (t : ℝ) :
    heatFisher P t =
      ∫ y, ‖heatRelativeScore P t y‖ ^ 2 ∂(heatLaw P t) := by
  simp [heatFisher, GaussianZ.ITAFisher.relativeFisher, GaussianZ.V11.ouFisher,
    heatRelativeScore, heatLaw_eq_ouSmoothing]

lemma heatFisher_nonneg (P : Measure (Block d)) [IsProbabilityMeasure P] (t : ℝ) :
    0 ≤ heatFisher P t := by
  rw [heatFisher_eq_integral]
  exact integral_nonneg (fun _ => sq_nonneg _)

/-- Finite relative Fisher information at every positive heat time. -/
lemma heatRelativeScore_sq_integrable (P : Measure (Block d)) [IsProbabilityMeasure P]
    (hP : HasFiniteSecondMoment P) {t : ℝ} (ht0 : 0 < t) :
    Integrable (fun y : Block d => ‖heatRelativeScore P t y‖ ^ 2) (heatLaw P t) := by
  rw [heatLaw_eq_ouSmoothing]
  exact GaussianZ.V11.ouRelativeScore_sq_integrable P hP (1 - t) (by linarith)

/-- Dominated Gaussian-mixture derivative integrability for integration by parts. -/
lemma heatDensity_fderiv_integrable (P : Measure (Block d)) [IsProbabilityMeasure P]
    (hP : HasFiniteSecondMoment P) {t : ℝ} (ht0 : 0 < t) (e : Block d) :
    Integrable (fun y : Block d => fderiv ℝ (heatDensity P t) y e) volume := by
  unfold heatDensity
  exact GaussianZ.V11.ouDensity_fderiv_integrable P hP (1 - t) (by linarith) e

/-- The directional Fisher integrands required by the heat-flow integration by
parts are Lebesgue integrable. -/
lemma heatDensity_directionalFisher_integrable (P : Measure (Block d)) [IsProbabilityMeasure P]
    (hP : HasFiniteSecondMoment P) {t : ℝ} (ht0 : 0 < t) (c : ℝ) (e : Block d) :
    Integrable (fun y : Block d => heatDensity P t y *
      (GaussianZ.V11.Dissipation.relativeScore (heatDensity P t) c e y) ^ 2) volume := by
  unfold heatDensity
  exact GaussianZ.V11.ouDirectionalFisher_integrable P hP (1 - t) (by linarith) c e

/-! ## The zero-time endpoint: weak convergence and KL lower semicontinuity -/

/-- The heat-flow law as a probability-measure-valued curve. -/
noncomputable def heatProbability (P : Measure (Block d)) [IsProbabilityMeasure P]
    (t : ℝ) : ProbabilityMeasure (Block d) :=
  Measure.toProbabilityMeasure (heatLaw P t)

/-- The heat-flow law converges weakly to the input as `t ↓ 0`. -/
lemma heatLaw_tendsto_zero (P : Measure (Block d)) [IsProbabilityMeasure P] :
    Tendsto (heatProbability P) (𝓝[≥] (0 : ℝ))
      (𝓝 (Measure.toProbabilityMeasure P)) := by
  have hbase : Tendsto (GaussianZ.V11.OUEndpoints.ouProbability P) (𝓝 (1 : ℝ))
      (𝓝 (Measure.toProbabilityMeasure P)) :=
    GaussianZ.V11.OUEndpoints.ouProbability_tendsto_one P
  have hlin : Tendsto (fun t : ℝ => (1 : ℝ) - t) (𝓝[≥] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
    have h : Tendsto (fun t : ℝ => (1 : ℝ) - t) (𝓝 (0 : ℝ)) (𝓝 (1 : ℝ)) := by
      have h' : Tendsto (fun t : ℝ => (1 : ℝ) - t) (𝓝 (0 : ℝ)) (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub tendsto_id
      simpa using h'
    exact h.mono_left nhdsWithin_le_nhds
  have hcomp := hbase.comp hlin
  simp only [Function.comp_def] at hcomp
  have hfun : (fun t : ℝ => GaussianZ.V11.OUEndpoints.ouProbability P (1 - t)) =
      fun t : ℝ => Measure.toProbabilityMeasure (heatLaw P t) := by
    funext t
    apply Subtype.ext
    simp [GaussianZ.V11.OUEndpoints.ouProbability, Measure.toProbabilityMeasure,
      heatLaw_eq_ouSmoothing]
  rw [hfun] at hcomp
  change Tendsto (fun t : ℝ => Measure.toProbabilityMeasure (heatLaw P t))
    (𝓝[≥] (0 : ℝ)) (𝓝 (Measure.toProbabilityMeasure P))
  exact hcomp

/-- KL lower semicontinuity at the zero-time endpoint. -/
lemma klDiv_heatLaw_le_liminf (P : Measure (Block d)) [IsProbabilityMeasure P] :
    klDiv P (stdGaussian (Block d)) ≤
      liminf (fun t : ℝ => klDiv (heatLaw P t) (stdGaussian (Block d))) (𝓝[≥] (0 : ℝ)) := by
  let Pprob : ProbabilityMeasure (Block d) := Measure.toProbabilityMeasure P
  let γ : ProbabilityMeasure (Block d) := Measure.toProbabilityMeasure (stdGaussian (Block d))
  have hμ : Tendsto (fun t : ℝ => Measure.toProbabilityMeasure (heatLaw P t))
      (𝓝[≥] (0 : ℝ)) (𝓝 Pprob) := by
    change Tendsto (heatProbability P) (𝓝[≥] (0 : ℝ)) (𝓝 Pprob)
    simpa [Pprob] using heatLaw_tendsto_zero P
  have hν : Tendsto (fun _ : ℝ => γ) (𝓝[≥] (0 : ℝ)) (𝓝 γ) := tendsto_const_nhds
  have h := GaussianZ.RD.Attainment.klDiv_le_liminf_klDiv_of_tendsto_filter hμ hν
  simpa [Pprob, γ, Measure.toProbabilityMeasure] using h

/-- If `D_h(0) = 0`, data processing makes the whole heat-flow profile vanish. -/
lemma heatProfile_eq_zero_of_klDiv_eq_zero (P : Measure (Block d)) [IsProbabilityMeasure P]
    (h0 : klDiv P (stdGaussian (Block d)) = 0) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    heatProfile P t = 0 := by
  have hle := GaussianZ.V11.OUEndpoints.ouSmoothing_KL_le P (1 - t)
    (by linarith) (by linarith)
  have hkl : klDiv (heatLaw P t) (stdGaussian (Block d)) = 0 := by
    rw [heatLaw_eq_ouSmoothing]
    exact le_antisymm (hle.trans_eq h0) (by simp)
  unfold heatProfile GaussianZ.ITAFisher.entropyProfile GaussianZ.V11.ouD
    GaussianZ.V11.KLReal GaussianZ.V11.KL
  rw [← heatLaw_eq_ouSmoothing, hkl]
  simp

/-- Continuity of the profile at the zero-time endpoint, as used in the two-branch proof. -/
lemma heatProfile_continuousWithinAt_zero (P : Measure (Block d)) [IsProbabilityMeasure P]
    (K : ℝ) (hK : 0 ≤ K) (hSub : DirectionalSubgaussian K P)
    (hKL : klDiv P (stdGaussian (Block d)) ≠ ⊤) :
    Tendsto (heatProfile P) (𝓝[Set.Icc (0 : ℝ) 1] 0) (𝓝 (heatProfile P 0)) :=
  (continuousOn_heatProfile_unit P K hK hSub hKL) 0 ⟨le_rfl, zero_le_one⟩

/-! ## The isotropic Gaussian relative score and independence at `K = 1` -/

lemma ouDensity_isotropicGaussian (K z : ℝ) (hK : 0 ≤ K) (hz0 : 0 ≤ z) (hz1 : z < 1) :
    Score.ouDensity (isotropicGaussian (0 : Block d) K) z =
      fun y : Block d => Real.exp (-(d : ℝ) * Real.log (2 * Real.pi * (z * K + (1 - z))) / 2
        - ‖y‖ ^ 2 / (2 * (z * K + (1 - z)))) := by
  let P := isotropicGaussian (0 : Block d) K
  let v := z * K + (1 - z)
  have hv : 0 < v := by
    dsimp [v]
    have h1 : 0 < 1 - z := by linarith
    nlinarith [mul_nonneg hK hz0]
  have hP : HasFiniteSecondMoment P := isotropicGaussian_finiteSecondMoment 0 K
  have hMoment : Integrable (id : Block d → Block d) P := integrable_id_of_finiteMoment P hP
  have hPdens : ouSmoothing P z = volume.withDensity
      (fun y => ENNReal.ofReal (Score.ouDensity P z y)) :=
    Score.ouSmoothing_eq_density P z hz1 hMoment
  have hSmooth : ouSmoothing P z = isotropicGaussian (0 : Block d) v := by
    dsimp [P, v]
    exact GaussianZ.ITAGaussianRatio.ouSmoothing_isotropicGaussian d K z hK hz0 hz1.le
  let g : Block d → ℝ := fun y => Real.exp (-(d : ℝ) * Real.log (2 * Real.pi * v) / 2 - ‖y‖ ^ 2 / (2 * v))
  have hIso : isotropicGaussian (0 : Block d) v = volume.withDensity (fun y => ENNReal.ofReal (g y)) := by
    simpa [g, sub_zero] using GaussianZ.V11.isotropicGaussian_eq_withDensity (0 : Block d) hv
  have heq : volume.withDensity (fun y => ENNReal.ofReal (Score.ouDensity P z y)) =
      volume.withDensity (fun y => ENNReal.ofReal (g y)) := by
    rw [← hPdens, hSmooth, hIso]
  have hPc : Continuous (Score.ouDensity P z) := by
    unfold Score.ouDensity
    exact continuous_const.mul (Score.partition_continuous P (1 - z) (Real.sqrt z)
      (sub_pos.mpr hz1) hMoment)
  have hgc : Continuous g := by
    dsimp [g]
    fun_prop
  have hfunEq : Score.ouDensity P z =ᵐ[volume] g := by
    have hmeas1 : Measurable (fun y : Block d => ENNReal.ofReal (Score.ouDensity P z y)) :=
      ENNReal.measurable_ofReal.comp hPc.measurable
    have hmeas2 : Measurable (fun y : Block d => ENNReal.ofReal (g y)) :=
      ENNReal.measurable_ofReal.comp hgc.measurable
    have h1 := Measure.rnDeriv_withDensity (volume : Measure (Block d)) hmeas1
    have h2 := Measure.rnDeriv_withDensity (volume : Measure (Block d)) hmeas2
    rw [← heq] at h2
    have hae := h1.symm.trans h2
    filter_upwards [hae] with y hy
    change ENNReal.ofReal (Score.ouDensity P z y) = ENNReal.ofReal (g y) at hy
    exact (ENNReal.ofReal_eq_ofReal_iff (Score.ouDensity_pos P z hz1 y).le (Real.exp_pos _).le).1 hy
  have := Measure.eq_of_ae_eq hfunEq hPc hgc
  simpa [P, g, v] using this

lemma ouRelativeScore_isotropicGaussian (K z : ℝ) (hK : 0 ≤ K) (hz0 : 0 < z) (hz1 : z < 1)
    (y : Block d) :
    Score.ouRelativeScore (isotropicGaussian (0 : Block d) K) z y =
      ((z * (K - 1)) / (z * K + (1 - z))) • y := by
  let P := isotropicGaussian (0 : Block d) K
  let v := z * K + (1 - z)
  have hv : 0 < v := by
    dsimp [v]
    have h1 : 0 < 1 - z := by linarith
    nlinarith [mul_nonneg hK hz0.le]
  have hP : HasFiniteSecondMoment P := isotropicGaussian_finiteSecondMoment 0 K
  have hMoment : Integrable (id : Block d → Block d) P := integrable_id_of_finiteMoment P hP
  let c : ℝ := -(d : ℝ) * Real.log (2 * Real.pi * v) / 2
  let f : Block d → ℝ := fun y => c - ‖y‖ ^ 2 / (2 * v)
  have hdens : ∀ y' : Block d, Score.ouDensity P z y' = Real.exp (f y') := by
    intro y'
    have h := congrFun (ouDensity_isotropicGaussian (d := d) K z hK hz0.le hz1) y'
    simpa [P, v, f, c] using h
  have hlog : (fun y' : Block d => Real.log (Score.ouDensity P z y')) = f := by
    funext y'
    rw [hdens y', Real.log_exp]
  let w : Block d := y - Real.sqrt z • Score.posteriorMean P (1 - z) (Real.sqrt z) y
  have hderiv1 : HasFDerivAt (fun y' : Block d => Real.log (Score.ouDensity P z y'))
      ((-1 / (1 - z)) • innerSL ℝ w) y :=
    Score.hasFDerivAt_log_ouDensity P z hz1 hMoment y
  have hsq : HasFDerivAt (fun y' : Block d => ‖y'‖ ^ 2)
      (2 • innerSL ℝ y) y := (hasStrictFDerivAt_norm_sq y).hasFDerivAt
  have hsqdiv : HasFDerivAt (fun y' : Block d => ‖y'‖ ^ 2 / (2 * v))
      ((2 * v)⁻¹ • (2 • innerSL ℝ y)) y := by
    simpa [div_eq_mul_inv] using hsq.mul_const (2 * v)⁻¹
  have hfc : HasFDerivAt (fun y' : Block d => c - ‖y'‖ ^ 2 / (2 * v))
      (-((2 * v)⁻¹ • (2 • innerSL ℝ y))) y := by
    have hconst : HasFDerivAt (fun _ : Block d => c) (0 : Block d →L[ℝ] ℝ) y :=
      hasFDerivAt_const c y
    simpa [Pi.sub_def, zero_sub] using hconst.sub hsqdiv
  have hderiv2 : HasFDerivAt (fun y' : Block d => Real.log (Score.ouDensity P z y'))
      (-((2 * v)⁻¹ • (2 • innerSL ℝ y))) y := by
    rw [hlog]
    exact hfc
  have huniq := hderiv1.unique hderiv2
  have hRHS : -((2 * v)⁻¹ • (2 • innerSL ℝ y)) = -(1 / v) • innerSL ℝ y := by
    ext e
    simp only [smul_apply, neg_apply, innerSL_apply_apply, smul_eq_mul]
    field_simp [hv.ne']
    ring
  have huniq' : (-1 / (1 - z)) • innerSL ℝ w = -(1 / v) • innerSL ℝ y := by
    rw [← hRHS]
    exact huniq
  have huniq2 : innerSL ℝ w = ((1 - z) / v) • innerSL ℝ y := by
    have hz1' : 1 - z ≠ 0 := by linarith
    have hcoef1 : (-(1 - z)) * (-1 / (1 - z)) = 1 := by field_simp [hz1']
    have hcoef2 : (-(1 - z)) * (-(1 / v)) = (1 - z) / v := by field_simp [hv.ne']
    have hscaled := congrArg (fun L : Block d →L[ℝ] ℝ => (-(1 - z)) • L) huniq'
    rw [smul_smul, smul_smul, hcoef1, hcoef2, one_smul] at hscaled
    exact hscaled
  have h1 : innerSL ℝ ((1 / (1 - z)) • w) = innerSL ℝ ((1 / v) • y) := by
    rw [map_smul, map_smul, huniq2, smul_smul]
    congr 1
    field_simp [hv.ne']
  have hvec : (1 / (1 - z)) • w = (1 / v) • y := by
    apply ext_inner_right ℝ
    intro e
    have h := congrArg (fun L : Block d →L[ℝ] ℝ => L e) h1
    simpa [smul_apply, innerSL_apply_apply, real_inner_smul_left] using h
  unfold Score.ouRelativeScore
  change y - (1 / (1 - z)) • w = ((z * (K - 1)) / (z * K + (1 - z))) • y
  rw [hvec]
  have hcoef : (1 - 1 / v) = (z * (K - 1)) / (z * K + (1 - z)) := by
    dsimp [v]
    field_simp [hv.ne']
    ring
  calc y - (1 / v) • y = (1 : ℝ) • y - (1 / v) • y := by rw [one_smul]
    _ = (1 - 1 / v) • y := by rw [sub_smul]
    _ = _ := by rw [hcoef]

/-- The Gaussian relative score at half time: `rho_+(y) = ((K-1)/(K+1)) y`. -/
lemma rhoPlus_isotropicGaussian (K : ℝ) (hK : 0 ≤ K) (y : Block d) :
    rhoPlus (isotropicGaussian (0 : Block d) K) y =
      ((K - 1) / (K + 1)) • y := by
  let P := isotropicGaussian (0 : Block d) K
  have hP : HasFiniteSecondMoment P := isotropicGaussian_finiteSecondMoment 0 K
  have hMom : Integrable (id : Block d → Block d) P := integrable_id_of_finiteMoment P hP
  rw [rhoPlus_eq_ouRelativeScore P hMom y]
  have h := ouRelativeScore_isotropicGaussian K (1 / 2) hK (by norm_num) (by norm_num) y
  convert h using 2
  field_simp
  ring

lemma rhoPlus_stdGaussian (y : Block d) :
    rhoPlus (stdGaussian (Block d)) y = 0 := by
  have h := rhoPlus_isotropicGaussian (d := d) 1 (by norm_num) y
  simpa [GaussianZ.V11.OUEndpoints.isotropicGaussian_zero_one] using h

lemma rotatedPairLaw_stdGaussian :
    rotatedPairLaw (stdGaussian (Block d)) =
      (stdGaussian (Block d)).prod (stdGaussian (Block d)) := by
  unfold rotatedPairLaw
  exact stdGaussian_prod_rotate

lemma mutualInformation_rotatedPairLaw_stdGaussian :
    GaussianZ.ITAKLChain.mutualInformation
      (rotatedPairLaw (stdGaussian (Block d))) = 0 := by
  rw [rotatedPairLaw_stdGaussian]
  unfold GaussianZ.ITAKLChain.mutualInformation
  simp [Measure.fst_prod, Measure.snd_prod]

/-- The derivative `-F_h(t)/(2(1-t))` of the heat-flow profile is nondecreasing
on `(0,1)`, equivalently `F_h(t)/(1-t)` is nonincreasing. -/
lemma heatProfile_deriv_monotone (P : Measure (Block d)) [IsProbabilityMeasure P]
    (K : ℝ) (hK : 0 ≤ K) (hSub : DirectionalSubgaussian K P) :
    MonotoneOn (deriv (heatProfile P)) (Set.Ioo (0 : ℝ) 1) := by
  intro s hs t ht hst
  rw [(hasDerivAt_heatProfile P K hK hSub hs.1 hs.2).deriv,
    (hasDerivAt_heatProfile P K hK hSub ht.1 ht.2).deriv]
  have hP := directionalSubgaussian_finiteMoment P K hK hSub
  have h := heatFisher_ratio_antitone P hP hs.1 hst ht.2
  have e1 : -(heatFisher P s) / (2 * (1 - s)) =
      -(heatFisher P s / (1 - s)) / 2 := by
    field_simp [ne_of_gt (show (0 : ℝ) < 1 - s by linarith [hs.2])]
  have e2 : -(heatFisher P t) / (2 * (1 - t)) =
      -(heatFisher P t / (1 - t)) / 2 := by
    field_simp [ne_of_gt (show (0 : ℝ) < 1 - t by linarith [ht.2])]
  rw [e1, e2]
  linarith

end GaussianZ.ITAHeatFlowJustification
