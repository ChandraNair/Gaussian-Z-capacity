import GaussianZ.V11.ScoreChannel
import GaussianZ.V11.RotationIdentity
import GaussianZ.V11.RotationMGF
import GaussianZ.V11.ReproductionBridge
import Mathlib.Tactic

/-!
# Half-time score and rotation information

This module proves the measure-theoretic information bound for the relative
Fisher information of the half-smoothed distribution. The conditional mean
is that of the genuine second rotated output, not an abstract score variable.
-/

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory
open GaussianZ.V11.RotationIdentity
open scoped ENNReal NNReal RealInnerProductSpace

namespace GaussianZ.V11.HalfFisher
variable {n : ℕ}

/-- The actual relative Fisher information at attenuation z. At positive
smoothing time, the score has the vector representative of ScoreChannel. -/
def relativeFisherOU (P : Measure (Block n)) (z : ℝ) : ℝ :=
  ∫ y, ‖Score.ouRelativeScore P z y‖^2 ∂ouSmoothing P z

/-- The pair of rotated outputs is the image of the Gaussian channel
(observation, source) by the transformation recovering the second rotation. -/
theorem Ppm_eq_gaussianJoint_map (P : Measure (Block n)) [IsProbabilityMeasure P] :
    Ppm P =
      (Score.gaussianJoint P (1/2) (Real.sqrt (1/2))).map
        (fun p => (p.1, Real.sqrt 2 • p.2 - p.1)) := by
  unfold Ppm Score.gaussianJoint
  have hMap := Measure.map_prod_map (f := id) (g := fun x => Real.sqrt (1/2 : ℝ) • x)
    P (stdGaussian (Block n)) measurable_id (by fun_prop)
  rw [Measure.map_id] at hMap
  rw [← Score.stdGaussian_sqrt_smul (1/2) (by norm_num), hMap,
    Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext p
  rw [rotate_apply]
  have hc : Real.sqrt 2 / 2 = Real.sqrt (1/2) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    nlinarith [Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num),
      Real.sq_sqrt (show 0 ≤ (1/2 : ℝ) by norm_num)]
  change ((Real.sqrt 2 / 2) • (p.1+p.2), (Real.sqrt 2 / 2) • (p.1-p.2)) =
    (Real.sqrt (1/2) • p.1 + Real.sqrt (1/2) • p.2,
     Real.sqrt 2 • p.1 - (Real.sqrt (1/2) • p.1 + Real.sqrt (1/2) • p.2))
  rw [← hc]
  congr 1 <;> module

/-- The conditional distribution of the second rotated output given the
first, constructed using the explicit Gaussian posterior of the source. -/
def minusPosteriorKernel (P : Measure (Block n)) [IsProbabilityMeasure P] :
    Kernel (Block n) (Block n) :=
  (Kernel.id.prod (Score.posteriorKernel P (1/2) (Real.sqrt (1/2)))).map
    (fun p => Real.sqrt 2 • p.2-p.1)

lemma minusPosteriorKernel_markov (P : Measure (Block n)) [IsProbabilityMeasure P]
    (hMoment : Integrable (id : Block n → Block n) P) :
    IsMarkovKernel (minusPosteriorKernel P) := by
  let _ := Score.isMarkovKernel_posterior P (1/2) (Real.sqrt (1/2)) (by norm_num) hMoment
  unfold minusPosteriorKernel
  exact Kernel.IsMarkovKernel.map _ (by fun_prop)

lemma minusPosteriorKernel_apply (P : Measure (Block n)) [IsProbabilityMeasure P]
    (hMoment : Integrable (id : Block n → Block n) P) (y : Block n) :
    minusPosteriorKernel P y =
      (Score.posteriorKernel P (1/2) (Real.sqrt (1/2)) y).map
        (fun x => Real.sqrt 2 • x-y) := by
  let _ := Score.isMarkovKernel_posterior P (1/2) (Real.sqrt (1/2)) (by norm_num) hMoment
  unfold minusPosteriorKernel
  rw [Kernel.map_apply _ (by fun_prop), Kernel.prod_apply, Kernel.id_apply,
    Measure.dirac_prod, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- The actual disintegration identity of the rotated pair. -/
theorem compProd_minusPosteriorKernel (P : Measure (Block n)) [IsProbabilityMeasure P]
    (hMoment : Integrable (id : Block n → Block n) P) :
    (ouSmoothing P (1/2)).compProd (minusPosteriorKernel P) = Ppm P := by
  let _ := Score.isMarkovKernel_posterior P (1/2) (Real.sqrt (1/2)) (by norm_num) hMoment
  let _ := minusPosteriorKernel_markov P hMoment
  let _ : IsProbabilityMeasure (ouSmoothing P (1/2)) := Measure.isProbabilityMeasure_map (by fun_prop)
  have hD := Score.gaussianJoint_eq_posterior P (1/2) (Real.sqrt (1/2))
    (by norm_num) hMoment
  have hM := Score.ouSmoothing_eq_density P (1/2) (by norm_num) hMoment
  rw [show (1 - 1/2 : ℝ) = 1/2 by norm_num] at hM
  rw [← hM] at hD
  rw [Ppm_eq_gaussianJoint_map, hD]
  ext s hs
  rw [Measure.compProd_apply hs, Measure.map_apply (by fun_prop) hs,
    Measure.compProd_apply ((by fun_prop : Measurable
      (fun p : Block n × Block n => (p.1,Real.sqrt 2 • p.2-p.1))) hs)]
  apply lintegral_congr
  intro y
  rw [minusPosteriorKernel_apply P hMoment,
    Measure.map_apply (by fun_prop) (measurable_prodMk_left hs)]
  rfl

/-- The source posterior has finite first moment at every observation, by
the bounded Gaussian likelihood at fixed observation and positive variance. -/
theorem posteriorKernel_integrable_id (P : Measure (Block n)) [IsProbabilityMeasure P]
    (v s : ℝ) (hv : 0 < v) (hMoment : Integrable (id : Block n → Block n) P)
    (y : Block n) : Integrable (id : Block n → Block n) (Score.posteriorKernel P v s y) := by
  rw [Score.posteriorKernel_apply P v s hv hMoment y]
  apply (integrable_withDensity_iff_integrable_smul'
    (by unfold Score.weight; fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).2
  have hW := Score.integrable_weighted_input P v s hv hMoment y
  have hZ := Score.partition_pos P v s hv y
  exact (hW.smul (Score.partition P v s y)⁻¹).congr (ae_of_all _ fun x => by
    change (Score.partition P v s y)⁻¹ • (Score.weight v s y x • x) =
      (ENNReal.ofReal (Score.weight v s y x / Score.partition P v s y)).toReal • x
    rw [ENNReal.toReal_ofReal (div_nonneg (Score.weight_pos _ _ _ _).le hZ.le),
      smul_smul, div_eq_mul_inv, mul_comm])

/-- The second rotated output also has an integrable conditional mean at
every observation. -/
theorem minusPosteriorKernel_integrable_id (P : Measure (Block n)) [IsProbabilityMeasure P]
    (hMoment : Integrable (id : Block n → Block n) P) (y : Block n) :
    Integrable (id : Block n → Block n) (minusPosteriorKernel P y) := by
  let _ := Score.isMarkovKernel_posterior P (1/2) (Real.sqrt (1/2)) (by norm_num) hMoment
  rw [minusPosteriorKernel_apply P hMoment]
  apply (integrable_map_measure aestronglyMeasurable_id (by fun_prop)).2
  exact ((posteriorKernel_integrable_id P (1/2) (Real.sqrt (1/2))
    (by norm_num) hMoment y).smul (Real.sqrt 2)).sub (integrable_const y)

/-- Equation (16) as an exact equality between the genuine conditional
mean of H₋ given H₊ and the smoothed relative score. -/
theorem mean_minusPosteriorKernel (P : Measure (Block n)) [IsProbabilityMeasure P]
    (hMoment : Integrable (id : Block n → Block n) P) (y : Block n) :
    mean (minusPosteriorKernel P y) = Score.ouRelativeScore P (1/2) y := by
  let _ := Score.isMarkovKernel_posterior P (1/2) (Real.sqrt (1/2)) (by norm_num) hMoment
  unfold mean
  rw [minusPosteriorKernel_apply P hMoment]
  change (∫ x, id x ∂((Score.posteriorKernel P (1/2) (Real.sqrt (1/2)) y).map
    (fun x => Real.sqrt 2 • x-y))) = _
  rw [integral_map (by fun_prop) aestronglyMeasurable_id]
  change (∫ x, Real.sqrt 2 • x-y ∂Score.posteriorKernel P (1/2) (Real.sqrt (1/2)) y) = _
  have hInt := posteriorKernel_integrable_id P (1/2) (Real.sqrt (1/2))
    (by norm_num) hMoment y
  have hSub := integral_sub (hInt.smul (Real.sqrt 2)) (integrable_const y)
  change (∫ x, Real.sqrt 2 • x-y ∂Score.posteriorKernel P (1/2) (Real.sqrt (1/2)) y) = _ at hSub
  rw [hSub]
  change (∫ x, Real.sqrt 2 • x ∂Score.posteriorKernel P (1/2) (Real.sqrt (1/2)) y) -
    (∫ _ : Block n, y ∂Score.posteriorKernel P (1/2) (Real.sqrt (1/2)) y) = _
  rw [integral_smul]
  simp only [integral_const, probReal_univ, one_smul]
  rw [Score.posteriorMean_eq_integral P (1/2) (Real.sqrt (1/2)) (by norm_num) hMoment y,
    Score.ouRelativeScore_half]


/-- The minus marginal of the rotated pair is directionally (K+1)/2-
subgaussian. This follows from independence with the Gaussian and equality
of the two rotated marginals. -/
theorem minusMarginal_subgaussian (P : Measure (Block n)) [IsProbabilityMeasure P]
    (K : ℝ) (hK : 0 ≤ K) (hP : DirectionalSubgaussian K P) :
    DirectionalSubgaussian ((K+1)/2) (Ppm P).snd := by
  let J := P.prod (stdGaussian (Block n))
  have hH := Rotation.HasDirectionalSubgaussianMGF.of_exp_bound
    (H := (id : Block n → Block n)) (K := K.toNNReal) (μ := P)
    (fun t => (hP t).1)
    (fun t => by simpa [Real.coe_toNNReal _ hK] using (hP t).2)
  have hmap1 : J.map Prod.fst = P := measurePreserving_fst.map_eq
  have hmap2 : J.map Prod.snd = stdGaussian (Block n) := measurePreserving_snd.map_eq
  have hX : Rotation.HasDirectionalSubgaussianMGF Prod.fst K.toNNReal J := by
    intro t
    apply HasSubgaussianMGF.of_map measurable_fst.aemeasurable
    rw [hmap1]
    exact hH t
  have hG := Rotation.HasDirectionalSubgaussianMGF.of_stdGaussian
    (G := Prod.snd) measurable_snd.aemeasurable hmap2
  have hindep : Prod.fst ⟂ᵢ[J] Prod.snd :=
    indepFun_prod (X := id) (Y := id) measurable_id measurable_id
  have hs : (Real.sqrt (1/2 : ℝ))^2 = 1/2 := Real.sq_sqrt (by norm_num)
  let F : Block n × Block n → Block n :=
    fun p => Real.sqrt (1/2) • p.1 + Real.sqrt (1/2) • p.2
  have hR : Rotation.HasDirectionalSubgaussianMGF F ((K.toNNReal+1)/2) J :=
    hX.rotated hG hindep _ _ hs hs
  have hF : Measurable F := by unfold F; fun_prop
  have hEq : (Ppm P).snd = J.map F := by
    rw [← Ppm_fst_eq_snd P, Ppm_fst_eq_halfSmoothing P]
    unfold ouSmoothing
    rw [show (1-1/2 : ℝ) = 1/2 by norm_num]
  rw [hEq]
  intro t
  have hExpMeas : Measurable (fun x : Block n => Real.exp ⟪t,x⟫) := by fun_prop
  refine ⟨?_, ?_⟩
  · apply (integrable_map_measure hExpMeas.aestronglyMeasurable hF.aemeasurable).2
    simpa [Function.comp_def] using (hR t).integrable_exp_mul 1
  · rw [integral_map hF.aemeasurable hExpMeas.aestronglyMeasurable]
    simpa only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_one,
      NNReal.coe_ofNat, Real.coe_toNNReal _ hK] using hR.exp_bound t

/-- Genuine information-theoretic upper bound on the half-time Fisher
information: I(P_{1/2}) ≤ (K+1) I(H₊;H₋). -/
theorem halfFisher_le_information (P : Measure (Block n)) [IsProbabilityMeasure P]
    (K : ℝ) (hK : 0 ≤ K) (hSub : DirectionalSubgaussian K P)
    (hMoment : Integrable (id : Block n → Block n) P)
    (hKL : KL P (stdGaussian (Block n)) ≠ ⊤) :
    relativeFisherOU P (1/2) ≤
      (K+1) * (mutualInformation (Ppm P)).toReal := by
  let M := ouSmoothing P (1/2)
  let κ := minusPosteriorKernel P
  let _ := minusPosteriorKernel_markov P hMoment
  have hM : IsProbabilityMeasure M :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  let _ : IsProbabilityMeasure (Ppm P) := Measure.isProbabilityMeasure_map (rotate.measurable.aemeasurable)
  have hJ : M.compProd κ = Ppm P := compProd_minusPosteriorKernel P hMoment
  have hMI : mutualInformation (Ppm P) ≠ ⊤ := by
    rw [rotation_kl_identity_halfSmoothing P, ENNReal.add_ne_top] at hKL
    exact hKL.2
  have hMIeq : klDiv (M.compProd κ) (M.prod (Ppm P).snd) =
      mutualInformation (Ppm P) := by
    rw [hJ, show M = (Ppm P).fst from (Ppm_fst_eq_halfSmoothing P).symm]
    rfl
  have hFin : KL (M.compProd κ) (M.prod (Ppm P).snd) ≠ ⊤ := by
    change klDiv (M.compProd κ) (M.prod (Ppm P).snd) ≠ ⊤
    rwa [hMIeq]
  have hMeanInt : ∀ᵐ y ∂M, Integrable (fun x => x) (κ y) :=
    ae_of_all _ (minusPosteriorKernel_integrable_id P hMoment)
  have h := conditionalMean_sq_le_klDiv ((K+1)/2) M κ (Ppm P).snd
    (by positivity) (minusMarginal_subgaussian P K hK hSub) hMeanInt hFin
  simp_rw [show ∀ y, mean (κ y) = Score.ouRelativeScore P (1/2) y from
    mean_minusPosteriorKernel P hMoment] at h
  unfold KLReal at h
  change (∫ y, ‖Score.ouRelativeScore P (1/2) y‖^2 ∂M) ≤
    2*((K+1)/2) * (klDiv (M.compProd κ) (M.prod (Ppm P).snd)).toReal at h
  rw [hMIeq, show (2:ℝ)*((K+1)/2) = K+1 by ring] at h
  exact h



/-- The Fisher expression defined by the true Gaussian density and its
directional derivatives agrees with the probabilistic score expectation. -/
theorem relativeFisherOU_eq_density_fisher (P : Measure (Block n))
    [IsProbabilityMeasure P] (z c : ℝ) (hz : z < 1)
    (hMoment : Integrable (id : Block n → Block n) P) :
    relativeFisherOU P z =
      ∫ y, Dissipation.fisherIntegrand (Score.ouDensity P z) c y ∂volume := by
  unfold relativeFisherOU
  rw [Score.ouSmoothing_eq_density P z hz hMoment]
  have hMeas : Measurable (fun y => ENNReal.ofReal (Score.ouDensity P z y)) := by
    unfold Score.ouDensity
    refine ENNReal.measurable_ofReal.comp (measurable_const.mul ?_)
    exact (Score.partition_continuous P (1-z) (Real.sqrt z) (sub_pos.mpr hz) hMoment).measurable
  change (∫ y, ‖Score.ouRelativeScore P z y‖^2 ∂(volume.withDensity
    (fun y => ENNReal.ofReal (Score.ouDensity P z y)))) = _
  rw [integral_withDensity_eq_integral_toReal_smul hMeas
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  change (ENNReal.ofReal (Score.ouDensity P z y)).toReal • ‖Score.ouRelativeScore P z y‖^2 =
    Dissipation.fisherIntegrand (Score.ouDensity P z) c y
  rw [ENNReal.toReal_ofReal (Score.ouDensity_pos P z hz y).le, smul_eq_mul]
  unfold Dissipation.fisherIntegrand
  congr 1
  simp_rw [Score.relativeScore_ouDensity P z hz hMoment c]
  calc
    _ = ∑ i, ⟪(stdOrthonormalBasis ℝ (Block n)) i, Score.ouRelativeScore P z y⟫ ^ 2 :=
      ((stdOrthonormalBasis ℝ (Block n)).sum_sq_inner_right (Score.ouRelativeScore P z y)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      congr 1
      exact real_inner_comm _ _

/-- The half-smoothed score actually has finite squared norm whenever the
initial KL and directional subgaussian assumptions of the rotation proof hold. -/
theorem halfFisher_integrable (P : Measure (Block n)) [IsProbabilityMeasure P]
    (K : ℝ) (hK : 0 ≤ K) (hSub : DirectionalSubgaussian K P)
    (hMoment : Integrable (id : Block n → Block n) P)
    (hKL : KL P (stdGaussian (Block n)) ≠ ⊤) :
    Integrable (fun y => ‖Score.ouRelativeScore P (1/2) y‖^2) (ouSmoothing P (1/2)) := by
  let M := ouSmoothing P (1/2)
  let κ := minusPosteriorKernel P
  let _ := minusPosteriorKernel_markov P hMoment
  let _ : IsProbabilityMeasure M := Measure.isProbabilityMeasure_map (by fun_prop)
  let _ : IsProbabilityMeasure (Ppm P) := Measure.isProbabilityMeasure_map rotate.measurable.aemeasurable
  let η : Kernel (Block n) (Block n) := Kernel.const _ (Ppm P).snd
  have hJ : M.compProd κ = Ppm P := compProd_minusPosteriorKernel P hMoment
  have hMI : mutualInformation (Ppm P) ≠ ⊤ := by
    rw [rotation_kl_identity_halfSmoothing P, ENNReal.add_ne_top] at hKL
    exact hKL.2
  have hFin : klDiv (M.compProd κ) (M.compProd η) ≠ ⊤ := by
    rw [hJ, show η = Kernel.const _ (Ppm P).snd by rfl, Measure.compProd_const,
      show M = (Ppm P).fst from (Ppm_fst_eq_halfSmoothing P).symm]
    exact hMI
  have hFinCond : (∫⁻ y, klDiv (κ y) (η y) ∂M) ≠ ⊤ := by
    rwa [← RelativeEntropy.klDiv_compProd_same_left_eq_lintegral κ η M]
  have hAE := ae_lt_top (RelativeEntropy.measurable_klDiv_kernel κ η) hFinCond
  have hDInt := RelativeEntropy.integrable_klDiv_kernel_real κ η M hFin
  have hSG := minusMarginal_subgaussian P K hK hSub
  have hCoeff : 0 < 2*((K+1)/2) := by positivity
  have hPoint : ∀ᵐ y ∂M, ‖mean (κ y)‖^2 ≤ (K+1) * (klDiv (κ y) (η y)).toReal := by
    filter_upwards [hAE] with y hy
    have h := klDiv_mean_lower_of_subgaussian ((K+1)/2) (κ y) (Ppm P).snd
      (by positivity) hSG (minusPosteriorKernel_integrable_id P hMoment y)
      (show KL (κ y) (Ppm P).snd ≠ ⊤ from hy.ne)
    have h' := (div_le_iff₀ hCoeff).1 h
    change ‖mean (κ y)‖^2 ≤ (klDiv (κ y) (η y)).toReal * (2*((K+1)/2)) at h'
    rw [show (2:ℝ)*((K+1)/2)=K+1 by ring, mul_comm] at h'
    exact h'
  have hMeas : StronglyMeasurable (fun y => mean (κ y)) := by
    unfold mean
    exact StronglyMeasurable.integral_kernel (κ := κ)
      (show StronglyMeasurable (fun x : Block n => x) from by fun_prop)
  have hInt : Integrable (fun y => ‖mean (κ y)‖^2) M :=
    (hDInt.const_mul (K+1)).mono_nonneg (hMeas.norm.pow 2).aestronglyMeasurable
      (ae_of_all _ fun _ => by positivity) hPoint
  simpa only [show ∀ y, mean (κ y) = Score.ouRelativeScore P (1/2) y from
    mean_minusPosteriorKernel P hMoment] using hInt


end GaussianZ.V11.HalfFisher
