import GaussianZ.V11.Reproduction
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace GaussianZ.V11.Reproduction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- Squared distortion scaled by the rate–distortion Lagrange parameter. -/
def distortion (ℓ : ℝ) (p : E × E) : ℝ := ‖p.1-p.2‖^2/(2*ℓ)

/-- Logarithm of the normalized Gibbs density relative to the product measure. -/
def gibbsScore (ν : Measure E) (ℓ : ℝ) (p : E × E) : ℝ :=
  -distortion ℓ p - Real.log (Mixture.kernel ν ℓ p.1)

variable {ν μ : Measure E} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]

theorem gibbsScore_exp {ℓ : ℝ} (hℓ : 0 < ℓ) (p : E × E) :
    Real.exp (gibbsScore ν ℓ p) = gibbsRatio ν ℓ p.1 p.2 := by
  unfold gibbsScore gibbsRatio distortion
  rw [Real.exp_sub, Real.exp_log (Mixture.kernel_pos hℓ _), neg_div]

theorem measurable_exp_gibbsScore {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Measurable (fun p : E × E => Real.exp (gibbsScore ν ℓ p)) := by
  simp_rw [gibbsScore_exp hℓ]
  exact gibbsRatio_measurable ℓ

theorem lintegral_exp_gibbsScore {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (∫⁻ p, ENNReal.ofReal (Real.exp (gibbsScore ν ℓ p)) ∂μ.prod ν) = 1 := by
  have hm : Measurable (fun p : E × E => ENNReal.ofReal (Real.exp (gibbsScore ν ℓ p))) :=
    ENNReal.measurable_ofReal.comp (measurable_exp_gibbsScore hℓ)
  rw [lintegral_prod _ hm.aemeasurable]
  simp_rw [gibbsScore_exp hℓ]
  change (∫⁻ x, ∫⁻ q, gibbsDensity ν ℓ x q ∂ν ∂μ) = 1
  simp_rw [lintegral_gibbsDensity hℓ]
  simp

theorem integrable_exp_gibbsScore {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Integrable (fun p : E × E => Real.exp (gibbsScore ν ℓ p)) (μ.prod ν) := by
  refine ⟨(measurable_exp_gibbsScore hℓ).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun _ => (Real.exp_pos _).le))).2 ?_⟩
  rw [lintegral_exp_gibbsScore hℓ]
  simp

theorem integral_exp_gibbsScore {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (∫ p, Real.exp (gibbsScore ν ℓ p) ∂μ.prod ν) = 1 := by
  have h := lintegral_exp_gibbsScore (μ:=μ) (ν:=ν) hℓ
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_gibbsScore hℓ)
    (ae_of_all _ fun _ => (Real.exp_pos _).le)] at h
  have hh := congrArg ENNReal.toReal h
  rwa [ENNReal.toReal_ofReal (integral_nonneg (fun _ => (Real.exp_pos _).le)), ENNReal.toReal_one] at hh

theorem gibbsJoint_eq_tilted {ℓ : ℝ} (hℓ : 0 < ℓ) :
    gibbsJoint μ ν ℓ = (μ.prod ν).tilted (gibbsScore ν ℓ) := by
  rw [gibbsJoint_eq_withDensity hℓ, Measure.tilted, integral_exp_gibbsScore hℓ]
  congr 1
  funext p
  rw [div_one, gibbsScore_exp hℓ]
  rfl

/-- An exact variational identity for the rate-distortion objective with
fixed trial reference ν. The residual is a nonnegative KL divergence to
its Gibbs joint, and all expectations are genuine integrable quantities. -/
theorem gibbs_comparison {ℓ : ℝ} (hℓ : 0 < ℓ) (P : Measure (E × E))
    [IsProbabilityMeasure P] (hfst : P.fst = μ)
    (hμ : Integrable (fun x : E => ‖x‖^2) μ)
    (hD : Integrable (distortion ℓ) P) (hKL : klDiv P (μ.prod ν) ≠ ⊤) :
    (klDiv P (gibbsJoint μ ν ℓ)).toReal =
      (klDiv P (μ.prod ν)).toReal + (∫ p, distortion ℓ p ∂P) - normalizationObjective μ ν ℓ := by
  have hLog := integrable_negLog_kernel (ν:=ν) hℓ hμ
  have hLog' : Integrable (fun x => -Real.log (Mixture.kernel ν ℓ x)) P.fst := by rwa [hfst]
  have hLogP : Integrable (fun p : E × E => -Real.log (Mixture.kernel ν ℓ p.1)) P :=
    (integrable_map_measure hLog'.aestronglyMeasurable measurable_fst.aemeasurable).1 hLog'
  have hf : Integrable (gibbsScore ν ℓ) P := by
    have h := hD.neg.add hLogP
    exact h.congr (ae_of_all _ fun p => by simp [gibbsScore, sub_eq_add_neg])
  have hScoreInt : (∫ p, gibbsScore ν ℓ p ∂P) = -(∫ p, distortion ℓ p ∂P) + normalizationObjective μ ν ℓ := by
    unfold gibbsScore
    have hadd := integral_add hD.neg hLogP
    simp only [Pi.neg_apply] at hadd
    rw [show (fun p : E × E => -distortion ℓ p - Real.log (Mixture.kernel ν ℓ p.1)) =
        (fun p => -distortion ℓ p + (-Real.log (Mixture.kernel ν ℓ p.1))) by rfl,
      hadd, integral_neg]
    have hh := integral_map (μ:=P) measurable_fst.aemeasurable hLog'.aestronglyMeasurable
    change (∫ x, -Real.log (Mixture.kernel ν ℓ x) ∂P.fst) = _ at hh
    unfold normalizationObjective
    rw [← hh, hfst]
  rw [gibbsJoint_eq_tilted hℓ, RelativeEntropy.klDiv_tilted_right_real P (μ.prod ν)
    (gibbsScore ν ℓ) hKL hf (integrable_exp_gibbsScore hℓ), hScoreInt,
    integral_exp_gibbsScore hℓ, Real.log_one]
  ring

/-- The true mutual-information-plus-distortion cost is bounded below by
its own marginal's normalization objective. This is the positive-KL side
of the rate–distortion minimization argument. -/
theorem cost_ge_normalization {ℓ : ℝ} (hℓ : 0<ℓ) (P : Measure (E × E))
    [IsProbabilityMeasure P] (hfst : P.fst = μ)
    (hμ : Integrable (fun x : E => ‖x‖^2) μ)
    (hD : Integrable (distortion ℓ) P)
    (hKL : klDiv P (P.fst.prod P.snd) ≠ ⊤) :
    normalizationObjective μ P.snd ℓ ≤ (klDiv P (P.fst.prod P.snd)).toReal +
      ∫ p, distortion ℓ p ∂P := by
  have hKL' : klDiv P (μ.prod P.snd) ≠ ⊤ := by rwa [← hfst]
  have h := gibbs_comparison (ν:=P.snd) hℓ P hfst hμ hD hKL'
  rw [← hfst] at h ⊢
  linarith [ENNReal.toReal_nonneg (a:=klDiv P (gibbsJoint P.fst P.snd ℓ))]

/-- Finite source and reproduction second moments imply finite distortion
for any coupling, in particular for the self-consistent Gibbs joint. -/
theorem integrable_distortion_of_marginal_moments {ℓ : ℝ} (hℓ : 0 < ℓ)
    (P : Measure (E × E)) (hfst : P.fst = μ) (hsnd : P.snd = ν)
    (hμ : Integrable (fun x : E => ‖x‖^2) μ)
    (hν : Integrable (fun q : E => ‖q‖^2) ν) : Integrable (distortion ℓ) P := by
  have hX : Integrable (fun p : E × E => ‖p.1‖^2) P := by
    have hμ' : Integrable (fun x : E => ‖x‖^2) P.fst := by rwa [hfst]
    exact (integrable_map_measure hμ'.aestronglyMeasurable measurable_fst.aemeasurable).1 hμ'
  have hQ : Integrable (fun p : E × E => ‖p.2‖^2) P := by
    have hν' : Integrable (fun q : E => ‖q‖^2) P.snd := by rwa [hsnd]
    exact (integrable_map_measure hν'.aestronglyMeasurable measurable_snd.aemeasurable).1 hν'
  apply ((hX.const_mul 2).add (hQ.const_mul 2)).div_const (2*ℓ) |>.mono'
  · unfold distortion
    exact (by fun_prop : Continuous (fun p : E × E => ‖p.1-p.2‖^2/(2*ℓ))).aestronglyMeasurable
  · refine ae_of_all _ fun p => ?_
    unfold distortion
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0≤‖p.1-p.2‖^2/(2*ℓ))]
    change ‖p.1-p.2‖^2/(2*ℓ) ≤ (2*‖p.1‖^2+2*‖p.2‖^2)/(2*ℓ)
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hsub := norm_sub_le p.1 p.2
    nlinarith [norm_nonneg (p.1-p.2), norm_nonneg p.1, norm_nonneg p.2,
      sq_nonneg (‖p.1‖-‖p.2‖), mul_nonneg (sub_nonneg.mpr hsub)
        (show 0≤‖p.1‖+‖p.2‖+‖p.1-p.2‖ by positivity)]

/-- The Gibbs log-density is precisely the information density relative
to the product of the fixed source and reproduction marginals. It is
a.e. true under the joint, not merely an algebraic identity of scores. -/
theorem llr_gibbsJoint {ℓ : ℝ} (hℓ : 0 < ℓ) :
    llr (gibbsJoint μ ν ℓ) (μ.prod ν) =ᵐ[gibbsJoint μ ν ℓ] gibbsScore ν ℓ := by
  letI := gibbsJoint_prob (μ:=μ) (ν:=ν) hℓ
  have hAC : gibbsJoint μ ν ℓ ≪ μ.prod ν := by
    rw [gibbsJoint_eq_withDensity hℓ]
    exact withDensity_absolutelyContinuous _ _
  have hr : (gibbsJoint μ ν ℓ).rnDeriv (μ.prod ν) =ᵐ[μ.prod ν]
      Function.uncurry (gibbsDensity ν ℓ) := by
    rw [gibbsJoint_eq_withDensity hℓ]
    exact Measure.rnDeriv_withDensity _ (gibbsDensity_measurable ℓ)
  filter_upwards [hAC.ae_le hr] with p hp
  unfold llr
  rw [hp]
  change Real.log (ENNReal.ofReal (gibbsRatio ν ℓ p.1 p.2)).toReal = gibbsScore ν ℓ p
  rw [ENNReal.toReal_ofReal (gibbsRatio_nonneg hℓ p.1 p.2), ← gibbsScore_exp hℓ p, Real.log_exp]

/-- Finite MI of the self-consistent Gibbs joint and the exact finite-real
score representation. This needs the two marginal second moments, which
are proved separately from the posterior subgaussian bound. -/
theorem finiteMI_gibbsJoint {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hsnd : (gibbsJoint μ ν ℓ).snd = ν)
    (hμ : Integrable (fun x : E => ‖x‖^2) μ)
    (hν : Integrable (fun q : E => ‖q‖^2) ν) :
    klDiv (gibbsJoint μ ν ℓ) (μ.prod ν) ≠ ⊤ ∧
    (klDiv (gibbsJoint μ ν ℓ) (μ.prod ν)).toReal =
      ∫ p, gibbsScore ν ℓ p ∂gibbsJoint μ ν ℓ := by
  let P := gibbsJoint μ ν ℓ
  letI : IsProbabilityMeasure P := gibbsJoint_prob hℓ
  have hfst : P.fst = μ := gibbsJoint_fst hℓ
  have hD : Integrable (distortion ℓ) P :=
    integrable_distortion_of_marginal_moments hℓ P hfst hsnd hμ hν
  have hLog' : Integrable (fun x => -Real.log (Mixture.kernel ν ℓ x)) P.fst := by
    rw [hfst]; exact integrable_negLog_kernel hℓ hμ
  have hLog : Integrable (fun p : E × E => -Real.log (Mixture.kernel ν ℓ p.1)) P :=
    (integrable_map_measure hLog'.aestronglyMeasurable measurable_fst.aemeasurable).1 hLog'
  have hScore : Integrable (gibbsScore ν ℓ) P :=
    (hD.neg.add hLog).congr (ae_of_all _ fun p => by simp [gibbsScore, sub_eq_add_neg])
  have hLLR := llr_gibbsJoint (μ:=μ) (ν:=ν) hℓ
  have hint : Integrable (llr P (μ.prod ν)) P := hScore.congr hLLR.symm
  have hAC : P ≪ μ.prod ν := by
    change gibbsJoint μ ν ℓ ≪ μ.prod ν
    rw [gibbsJoint_eq_withDensity hℓ]
    exact withDensity_absolutelyContinuous _ _
  refine ⟨klDiv_ne_top_iff.mpr ⟨hAC,hint⟩, ?_⟩
  change (klDiv P (μ.prod ν)).toReal = ∫ p, gibbsScore ν ℓ p ∂P
  rw [toReal_klDiv hAC hint]
  simp only [probReal_univ, add_sub_cancel_right]
  exact integral_congr_ae hLLR

/-- Extended-real rate-distortion objective, including infinite-cost
competitors. Its finite values agree with (3). -/
def rateDistortionCost (ℓ : ℝ) (P : Measure (E × E)) : ℝ≥0∞ :=
  klDiv P (P.fst.prod P.snd) + ∫⁻ p, ENNReal.ofReal (distortion ℓ p) ∂P

theorem distortion_nonneg {ℓ : ℝ} (hℓ : 0 < ℓ) (p : E × E) : 0 ≤ distortion ℓ p := by
  unfold distortion
  positivity

theorem distortion_measurable (ℓ : ℝ) : Measurable (distortion (E:=E) ℓ) := by
  unfold distortion
  fun_prop

theorem rateDistortionCost_toReal {ℓ : ℝ} (hℓ : 0<ℓ) (P : Measure (E × E))
    (h : rateDistortionCost ℓ P ≠ ⊤) :
    (rateDistortionCost ℓ P).toReal = (klDiv P (P.fst.prod P.snd)).toReal +
      ∫ p, distortion ℓ p ∂P := by
  unfold rateDistortionCost at h ⊢
  rw [ENNReal.add_ne_top] at h
  have hD : Integrable (distortion ℓ) P := by
    refine ⟨(distortion_measurable ℓ).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ (distortion_nonneg hℓ))).2 ?_⟩
    exact lt_top_iff_ne_top.mpr h.2
  rw [ENNReal.toReal_add h.1 h.2,
    ← ofReal_integral_eq_lintegral_ofReal hD (ae_of_all _ (distortion_nonneg hℓ)),
    ENNReal.toReal_ofReal (integral_nonneg (distortion_nonneg hℓ))]

/-- For a self-consistent Gibbs reproducer with finite marginal moments,
the actual cost is finite and equals its normalization objective. -/
theorem rateDistortionCost_gibbsJoint {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hsnd : (gibbsJoint μ ν ℓ).snd = ν)
    (hμ : Integrable (fun x : E => ‖x‖^2) μ)
    (hν : Integrable (fun q : E => ‖q‖^2) ν) :
    rateDistortionCost ℓ (gibbsJoint μ ν ℓ) ≠ ⊤ ∧
    (rateDistortionCost ℓ (gibbsJoint μ ν ℓ)).toReal = normalizationObjective μ ν ℓ := by
  let P := gibbsJoint μ ν ℓ
  letI : IsProbabilityMeasure P := gibbsJoint_prob hℓ
  have hfst : P.fst = μ := gibbsJoint_fst hℓ
  have hD : Integrable (distortion ℓ) P :=
    integrable_distortion_of_marginal_moments hℓ P hfst hsnd hμ hν
  have hKL := (finiteMI_gibbsJoint hℓ hsnd hμ hν).1
  have hfinite : rateDistortionCost ℓ P ≠ ⊤ := by
    unfold rateDistortionCost
    rw [hfst,hsnd, ← ofReal_integral_eq_lintegral_ofReal hD (ae_of_all _ (distortion_nonneg hℓ))]
    exact ENNReal.add_ne_top.mpr ⟨hKL,ENNReal.ofReal_ne_top⟩
  refine ⟨hfinite,?_⟩
  rw [rateDistortionCost_toReal hℓ P hfinite,hfst,hsnd]
  have hh := gibbs_comparison hℓ P hfst hμ hD hKL
  change (klDiv P P).toReal = _ at hh
  rw [klDiv_self, ENNReal.toReal_zero] at hh
  linarith

/-- Full characterization of the minimizing joint in (3): a minimizing
normalization distribution's self-consistent Gibbs joint minimizes the
extended-real objective over every joint with the prescribed first
marginal, including infinite-cost competitors. -/
theorem gibbsJoint_minimizes_rateDistortion {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hsnd : (gibbsJoint μ ν ℓ).snd = ν)
    (hμ : Integrable (fun x : E => ‖x‖^2) μ)
    (hν : Integrable (fun q : E => ‖q‖^2) ν)
    (hmin : ∀ ξ : Measure E, IsProbabilityMeasure ξ →
      normalizationObjective μ ν ℓ ≤ normalizationObjective μ ξ ℓ) :
    ∀ (P : Measure (E × E)), IsProbabilityMeasure P → P.fst = μ →
      rateDistortionCost ℓ (gibbsJoint μ ν ℓ) ≤ rateDistortionCost ℓ P := by
  intro P hP hfst
  letI : IsProbabilityMeasure P := hP
  by_cases htop : rateDistortionCost ℓ P = ⊤
  · simp [htop]
  have hG := rateDistortionCost_gibbsJoint hℓ hsnd hμ hν
  apply (ENNReal.toReal_le_toReal hG.1 htop).1
  rw [hG.2,rateDistortionCost_toReal hℓ P htop]
  have hfinite := ENNReal.add_ne_top.mp (show
    klDiv P (P.fst.prod P.snd) + (∫⁻ p, ENNReal.ofReal (distortion ℓ p) ∂P) ≠ ⊤ from htop)
  have hD : Integrable (distortion ℓ) P :=
    ⟨(distortion_measurable ℓ).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ (distortion_nonneg hℓ))).2
        (lt_top_iff_ne_top.mpr hfinite.2)⟩
  exact (hmin P.snd inferInstance).trans (cost_ge_normalization hℓ P hfst hμ hD hfinite.1)

end GaussianZ.V11.Reproduction
