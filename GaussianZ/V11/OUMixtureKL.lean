import GaussianZ.V11.OUMixture
import GaussianZ.V11.Entropy
import GaussianZ.V11.VectorEntropy
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.Tactic

/-! Identifying the entropy/Fisher integrals in the analytic OU dissipation
theorem with the genuine KL divergence and score expectation of the channel
distribution. -/

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory GaussianZ.V11.Score GaussianZ.V11.OUKernelTime
open scoped ENNReal RealInnerProductSpace
namespace GaussianZ.V11.Dissipation

/-- The log-density normalizing term of the standard n-dimensional Gaussian. -/
def gaussianReferenceConstant (n : ℕ) : ℝ := (n : ℝ) * Real.log (2 * Real.pi) / 2

/-- At positive time, the smoothing parameter lies below one. -/
lemma gain_sq_lt_one (t : ℝ) (ht : 0 < t) : gain t ^ 2 < 1 := by
  have hp := gain_pos t
  have hlt := gain_lt_one ht
  nlinarith

theorem ouSmoothing_eq_timeDensity {n : ℕ} (P : Measure (Block n))
    [IsProbabilityMeasure P] (t : ℝ) (ht : 0 < t)
    (hMoment : Integrable (id : Block n → Block n) P) :
    ouSmoothing P (gain t ^ 2) = volume.withDensity
      (fun y => ENNReal.ofReal (timeDensity P t y)) := by
  rw [ouSmoothing_eq_density P _ (gain_sq_lt_one t ht) hMoment,
    timeDensity_eq_ouDensity]
  rfl

lemma continuous_timeDensity {n : ℕ} (P : Measure (Block n))
    [IsProbabilityMeasure P] (t : ℝ) (ht : 0 < t)
    (hMoment : Integrable (id : Block n → Block n) P) :
    Continuous (timeDensity P t) := by
  have h : Differentiable ℝ (timeDensity P t) :=
    fun y => (hasFDerivAt_mixtureDensity P (variance t) (gain t)
      (variance_pos ht) hMoment y).differentiableAt
  exact h.continuous

/-- Genuine real KL divergence equals the relative-entropy density
integral used in the dissipation argument. The assumption concerns the
integrability of that density integrand; finiteness of the KL is a
conclusion, not an additional assumption. -/
theorem klReal_timeDensity_eq_entropyIntegral {n : ℕ} (P : Measure (Block n))
    [IsProbabilityMeasure P] (t : ℝ) (ht : 0 < t)
    (hMoment : Integrable (id : Block n → Block n) P)
    (hEntInt : Integrable (entropyIntegrand (timeDensity P t) (gaussianReferenceConstant n))
      (volume : Measure (Block n))) :
    KL (ouSmoothing P (gain t ^ 2)) (stdGaussian (Block n)) ≠ ⊤ ∧
    KLReal (ouSmoothing P (gain t ^ 2)) (stdGaussian (Block n)) =
      ∫ y, entropyIntegrand (timeDensity P t) (gaussianReferenceConstant n) y := by
  let U := ouSmoothing P (gain t ^ 2)
  let G := stdGaussian (Block n)
  let p := timeDensity P t
  let c := gaussianReferenceConstant n
  have hU : IsProbabilityMeasure U :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  have hG : IsProbabilityMeasure G := by dsimp [G]; infer_instance
  have hDens : U = volume.withDensity (fun y => ENNReal.ofReal (p y)) :=
    ouSmoothing_eq_timeDensity P t ht hMoment
  have hpos (y : Block n) : 0 < p y :=
    mixtureDensity_pos P _ _ (variance_pos ht) y
  have hpMeas : Measurable (fun y => ENNReal.ofReal (p y)) :=
    ENNReal.measurable_ofReal.comp (continuous_timeDensity P t ht hMoment).measurable
  have hUac : U ≪ volume := by
    rw [hDens]
    exact withDensity_absolutelyContinuous _ _
  have hGiso : G = isotropicGaussian (0 : Block n) 1 := by
    simp [G, isotropicGaussian]
  have hGac : G ≪ volume := hGiso ▸ isotropicGaussian_ac_volume 0 (by norm_num)
  have hVac : (volume : Measure (Block n)) ≪ G := hGiso ▸ volume_ac_isotropicGaussian 0 (by norm_num)
  have hAc := hUac.trans hVac
  have hllU : llr U volume =ᵐ[volume] fun y => Real.log (p y) := by
    rw [hDens]
    filter_upwards [Measure.rnDeriv_withDensity (volume : Measure (Block n)) hpMeas] with y hy
    unfold llr
    rw [hy, ENNReal.toReal_ofReal (hpos y).le]
  have hllG : llr G volume =ᵐ[volume] fun y => -c - ‖y‖^2/2 := by
    rw [hGiso]
    filter_upwards [isotropicGaussian_llr_ae (0 : Block n) (v := 1) (by norm_num)] with y hy
    rw [hy]
    simp [c, gaussianReferenceConstant]
    ring
  have hll : llr U G =ᵐ[U] logRelative p c := by
    filter_upwards [GaussianZ.V11.Entropy.llr_chain U G volume hAc hGac,
      hUac.ae_le hllU, hUac.ae_le hllG] with y hChain hU' hG'
    unfold logRelative
    change llr U volume y = llr U G y + llr G volume y at hChain
    rw [hU',hG'] at hChain
    linarith
  have hLogInt : Integrable (logRelative p c) U := by
    rw [hDens, integrable_withDensity_iff_integrable_smul' hpMeas
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    apply hEntInt.congr
    filter_upwards [] with y
    rw [ENNReal.toReal_ofReal (hpos y).le, smul_eq_mul]
    rfl
  have hInt : Integrable (llr U G) U := hLogInt.congr hll.symm
  change klDiv U G ≠ ⊤ ∧ (klDiv U G).toReal = _
  refine ⟨klDiv_ne_top hAc hInt, ?_⟩
  rw [toReal_klDiv_of_measure_eq hAc (by simp), integral_congr_ae hll, hDens,
    integral_withDensity_eq_integral_toReal_smul hpMeas
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [ENNReal.toReal_ofReal (hpos y).le, smul_eq_mul]
  rfl

/-- The actual Fisher-information integrand of dissipation is the squared
relative-score vector integrated under the OU-smoothed probability
distribution. -/
theorem fisherIntegral_eq_scoreNorm {n : ℕ} (P : Measure (Block n))
    [IsProbabilityMeasure P] (t : ℝ) (ht : 0 < t)
    (hMoment : Integrable (id : Block n → Block n) P) :
    (∫ y, fisherIntegrand (timeDensity P t) (gaussianReferenceConstant n) y) =
      ∫ y, ‖ouRelativeScore P (gain t ^ 2) y‖^2 ∂ouSmoothing P (gain t ^ 2) := by
  have hDens := ouSmoothing_eq_timeDensity P t ht hMoment
  have hpMeas : Measurable (fun y => ENNReal.ofReal (timeDensity P t y)) :=
    ENNReal.measurable_ofReal.comp (continuous_timeDensity P t ht hMoment).measurable
  rw [hDens, integral_withDensity_eq_integral_toReal_smul hpMeas
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [] with y
  have hpos : 0 < timeDensity P t y := mixtureDensity_pos P (variance t) (gain t) (variance_pos ht) y
  rw [ENNReal.toReal_ofReal hpos.le, smul_eq_mul]
  unfold fisherIntegrand
  congr 1
  simp_rw [timeDensity_eq_ouDensity,
    relativeScore_ouDensity P (gain t ^ 2) (gain_sq_lt_one t ht) hMoment]
  exact (stdOrthonormalBasis ℝ (Block n)).sum_sq_inner_left _

end GaussianZ.V11.Dissipation
