import GaussianZ.Hypercontractivity.ITARotation
import GaussianZ.V11.HalfFisher

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped ENNReal RealInnerProductSpace
open GaussianZ.V11 GaussianZ.V11.Score GaussianZ.V11.HalfFisher

namespace GaussianZ.ITAScore

variable {d : ℕ}

/-- The density of `H_+ = (H + G)/sqrt 2`, the half-noise Gaussian mixture. -/
def mixtureDensity (P : Measure (Block d)) (y : Block d) : ℝ :=
  Score.ouDensity P (1/2) y

/-- The actual conditional kernel of `H` given `H_+ = y`. -/
def sourcePosteriorKernel (P : Measure (Block d)) [IsProbabilityMeasure P] :
    Kernel (Block d) (Block d) :=
  Score.posteriorKernel P (1/2) (Real.sqrt (1/2))

/-- The actual conditional kernel of `H_- = (H-G)/sqrt 2` given `H_+ = y`. -/
def minusConditionalKernel (P : Measure (Block d)) [IsProbabilityMeasure P] :
    Kernel (Block d) (Block d) :=
  HalfFisher.minusPosteriorKernel P

/-- The relative score `rho_+ = E[H_- | H_+ = ·] + · - ·` of the manuscript, written as the
conditional mean of `H_-` given `H_+`. -/
def rhoPlus (P : Measure (Block d)) [IsProbabilityMeasure P] (y : Block d) : Block d :=
  mean (minusConditionalKernel P y)

lemma halfSmoothing_eq_ouSmoothing (P : Measure (Block d)) :
    GaussianZ.ITARotation.halfSmoothing P = ouSmoothing P (1/2) := by
  unfold GaussianZ.ITARotation.halfSmoothing ouSmoothing
  congr 1
  funext p
  rw [show (1 - 1/2 : ℝ) = 1/2 by norm_num, smul_add]

lemma mixtureDensity_pos (P : Measure (Block d)) [IsProbabilityMeasure P] (y : Block d) :
    0 < mixtureDensity P y :=
  Score.ouDensity_pos P (1/2) (by norm_num) y

lemma halfSmoothing_eq_density (P : Measure (Block d)) [IsProbabilityMeasure P]
    (hMoment : Integrable (id : Block d → Block d) P) :
    GaussianZ.ITARotation.halfSmoothing P =
      volume.withDensity (fun y => ENNReal.ofReal (mixtureDensity P y)) := by
  rw [halfSmoothing_eq_ouSmoothing]
  exact Score.ouSmoothing_eq_density P (1/2) (by norm_num) hMoment

lemma compProd_minusConditionalKernel (P : Measure (Block d)) [IsProbabilityMeasure P]
    (hMoment : Integrable (id : Block d → Block d) P) :
    (GaussianZ.ITARotation.halfSmoothing P).compProd (minusConditionalKernel P) =
      GaussianZ.ITARotation.rotatedPairLaw P := by
  have h := HalfFisher.compProd_minusPosteriorKernel P hMoment
  change (GaussianZ.ITARotation.halfSmoothing P).compProd
      (HalfFisher.minusPosteriorKernel P) = GaussianZ.ITARotation.rotatedPairLaw P
  rw [halfSmoothing_eq_ouSmoothing, h]
  rfl

lemma mean_minusConditionalKernel (P : Measure (Block d)) [IsProbabilityMeasure P]
    (hMoment : Integrable (id : Block d → Block d) P) (y : Block d) :
    mean (minusConditionalKernel P y) =
      Real.sqrt 2 • Score.posteriorMean P (1/2) (Real.sqrt (1/2)) y - y := by
  rw [minusConditionalKernel]
  rw [HalfFisher.mean_minusPosteriorKernel P hMoment y]
  exact Score.ouRelativeScore_half P y

lemma rhoPlus_eq_ouRelativeScore (P : Measure (Block d)) [IsProbabilityMeasure P]
    (hMoment : Integrable (id : Block d → Block d) P) (y : Block d) :
    rhoPlus P y = Score.ouRelativeScore P (1/2) y := by
  rw [rhoPlus, mean_minusConditionalKernel P hMoment y, Score.ouRelativeScore_half]

private lemma two_mul_sqrt_half : (2 : ℝ) * Real.sqrt (1 / 2) = Real.sqrt 2 := by
  have h1 := Real.sq_sqrt (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  nlinarith

lemma hasFDerivAt_mixtureDensity_log
    (P : Measure (Block d)) [IsProbabilityMeasure P]
    (hMoment : Integrable (id : Block d → Block d) P) (y : Block d) :
    HasFDerivAt (fun x => Real.log (mixtureDensity P x))
      (innerSL ℝ (mean (minusConditionalKernel P y) - y)) y := by
  have hd := Score.hasFDerivAt_log_ouDensity P (1/2) (by norm_num) hMoment y
  have hd' : HasFDerivAt (fun y' => Real.log (mixtureDensity P y'))
      ((-(1 : ℝ) / (1 / 2 : ℝ)) • innerSL ℝ
        (y - Real.sqrt (1 / 2) • Score.posteriorMean P (1 / 2) (Real.sqrt (1 / 2)) y)) y := by
    simpa only [mixtureDensity, show (1 - (1 / 2) : ℝ) = 1 / 2 by norm_num] using hd
  have hmean := mean_minusConditionalKernel P hMoment y
  convert hd' using 1
  ext t
  rw [hmean]
  rw [show (-(1 : ℝ) / (1 / 2 : ℝ)) = -2 by norm_num]
  simp only [innerSL_apply_apply, inner_sub_left, real_inner_smul_left, smul_apply, smul_eq_mul]
  have htwo : Real.sqrt 2 = 2 * Real.sqrt (1 / 2) := two_mul_sqrt_half.symm
  rw [htwo]
  ring

lemma hasFDerivAt_score_identity
    (P : Measure (Block d)) [IsProbabilityMeasure P]
    (hMoment : Integrable (id : Block d → Block d) P) (y : Block d) :
    HasFDerivAt (fun x => Real.log (mixtureDensity P x) + ‖x‖ ^ 2 / 2)
      (innerSL ℝ (mean (minusConditionalKernel P y))) y := by
  have hd := hasFDerivAt_mixtureDensity_log P hMoment y
  have hsq : HasFDerivAt (fun x : Block d => (1/2 : ℝ) * ‖x‖ ^ 2)
      (innerSL ℝ y) y := by
    have h := ((hasStrictFDerivAt_norm_sq (x := y)).hasFDerivAt.const_mul (1/2 : ℝ))
    convert h using 1
    ext t
    simp only [innerSL_apply_apply, smul_apply, smul_eq_mul]
    ring
  have h := hd.add hsq
  have hsum : innerSL ℝ (mean (minusConditionalKernel P y) - y) + innerSL ℝ y =
      innerSL ℝ (mean (minusConditionalKernel P y)) := by
    ext t
    simp [innerSL_apply_apply]
  rw [hsum] at h
  have hfun : ((fun x : Block d => Real.log (mixtureDensity P x)) +
      fun x : Block d => (1/2 : ℝ) * ‖x‖ ^ 2) =
      (fun x : Block d => Real.log (mixtureDensity P x) + ‖x‖ ^ 2 / 2) := by
    funext x
    rw [Pi.add_apply]
    ring
  rw [hfun] at h
  exact h


/-- General attenuation form of the Tweedie score identity: for `z < 1`, the relative
score of the OU-smoothed density is the derivative of `log p_z + ‖·‖²/2`. -/
lemma hasFDerivAt_score_identity_general
    (P : Measure (Block d)) [IsProbabilityMeasure P]
    (hMoment : Integrable (id : Block d → Block d) P)
    (z : ℝ) (hz : z < 1) (y : Block d) :
    HasFDerivAt (fun x => Real.log (Score.ouDensity P z x) + ‖x‖ ^ 2 / 2)
      (innerSL ℝ (Score.ouRelativeScore P z y)) y := by
  have hd := Score.hasFDerivAt_log_ouDensity P z hz hMoment y
  have hsq : HasFDerivAt (fun x : Block d => (1/2 : ℝ) * ‖x‖ ^ 2)
      (innerSL ℝ y) y := by
    have h := ((hasStrictFDerivAt_norm_sq (x := y)).hasFDerivAt.const_mul (1/2 : ℝ))
    convert h using 1
    ext t
    simp only [innerSL_apply_apply, smul_apply, smul_eq_mul]
    ring
  have h := hd.add hsq
  have hsum : (-1 / (1 - z)) • innerSL ℝ
        (y - Real.sqrt z • Score.posteriorMean P (1 - z) (Real.sqrt z) y) + innerSL ℝ y =
      innerSL ℝ (Score.ouRelativeScore P z y) := by
    ext t
    unfold Score.ouRelativeScore
    simp only [add_apply, smul_apply, innerSL_apply_apply,
      inner_sub_left, real_inner_smul_left, smul_eq_mul]
    ring
  rw [hsum] at h
  have hfun : ((fun x : Block d => Real.log (Score.ouDensity P z x)) +
      fun x : Block d => (1/2 : ℝ) * ‖x‖ ^ 2) =
      (fun x : Block d => Real.log (Score.ouDensity P z x) + ‖x‖ ^ 2 / 2) := by
    funext x
    rw [Pi.add_apply]
    ring
  rw [hfun] at h
  exact h

/-- **Tweedie's score identity for the half-noise Gaussian mixture (`eq:rho-plus`).**
The derivative of `log p_+ + ‖·‖²/2` is the conditional mean of `H_-` given `H_+`. -/
theorem tweedie_score_identity
    (P : Measure (Block d)) [IsProbabilityMeasure P]
    (hMoment : Integrable (id : Block d → Block d) P) (y : Block d) :
    HasFDerivAt (fun x => Real.log (mixtureDensity P x) + ‖x‖ ^ 2 / 2)
      (innerSL ℝ (rhoPlus P y)) y :=
  hasFDerivAt_score_identity P hMoment y

/-- The same identity as an equality of the Fréchet derivative. -/
theorem fderiv_mixtureDensity_add_norm (P : Measure (Block d)) [IsProbabilityMeasure P]
    (hMoment : Integrable (id : Block d → Block d) P) (y : Block d) :
    fderiv ℝ (fun x => Real.log (mixtureDensity P x) + ‖x‖ ^ 2 / 2) y =
      innerSL ℝ (rhoPlus P y) :=
  (hasFDerivAt_score_identity P hMoment y).fderiv

lemma mixtureDensity_eq_explicit (P : Measure (Block d)) (y : Block d) :
    mixtureDensity P y =
      Real.pi ^ (-(d : ℝ) / 2) *
        ∫ x, Real.exp (-‖y - Real.sqrt (1 / 2) • x‖ ^ 2) ∂P := by
  unfold mixtureDensity Score.ouDensity Score.partition Score.weight gaussianNormFactor
  rw [show (1 - 1/2 : ℝ) = 1/2 by norm_num]
  congr 1
  · rw [Real.rpow_def_of_pos Real.pi_pos]
    congr 1
    rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring]
    ring
  · apply integral_congr_ae
    filter_upwards with x
    congr 1
    have h2 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
    rw [h2, div_one]

end GaussianZ.ITAScore
