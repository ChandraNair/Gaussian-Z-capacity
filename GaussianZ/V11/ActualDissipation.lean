import GaussianZ.V11.OUConcretePDE
import GaussianZ.V11.OUMixtureKL
import GaussianZ.V11.OUFisherBridge
import GaussianZ.V11.OUOuterBounds
import Mathlib.Tactic

/-! Entropy dissipation for the genuine OU probability distributions, using
the derived Fokker–Planck equation and the integration-by-parts theorem.
The remaining outer-variable integrability bounds are explicit in the first
theorem and can be discharged by Gaussian-tail estimates. -/

noncomputable section
open MeasureTheory Filter Set GaussianZ.V11.OUKernelTime GaussianZ.V11.Score
open scoped RealInnerProductSpace Topology NNReal
namespace GaussianZ.V11.Dissipation

/-- Measurable time-derivative representative, obtained by integration of
the pointwise Gaussian kernel derivative. -/
lemma actual_timeDensityDeriv_measurable {n : ℕ} (P : Measure (Block n))
    [IsProbabilityMeasure P] (t : ℝ) :
    Measurable (OUDomination.timeDensityDeriv P t) := by
  unfold OUDomination.timeDensityDeriv
  have h : Continuous (fun z : Block n × Block n =>
      kernelDensity t z.1 z.2 * timeDerivativeCoeff t z.1 z.2) := by
    unfold kernelDensity weight timeDerivativeCoeff
    fun_prop
  exact h.measurable.stronglyMeasurable.integral_prod_right'.measurable

/-- Time derivative of the actual real KL, with the remaining hypotheses
precisely the integrability and local domination conditions for the
entropy integral and the three flux integration-by-parts integrands. -/
theorem actual_ou_dissipation_of_outer_bounds {n : ℕ}
    (P : Measure (Block n)) [IsProbabilityMeasure P]
    (hMoment : Integrable (id : Block n → Block n) P)
    (hP : Integrable (fun x : Block n => ‖x‖^2) P)
    (t : ℝ) (ht : 0 < t) (J : Set ℝ) (hJ : J ∈ 𝓝 t)
    (hJpos : ∀ r ∈ J, 0 < r)
    (hEntropyInt : ∀ r ∈ J, Integrable
      (entropyIntegrand (timeDensity P r) (gaussianReferenceConstant n)) volume)
    (bound : Block n → ℝ) (hb : Integrable bound volume)
    (hDom : ∀ᵐ y ∂(volume : Measure (Block n)), ∀ r ∈ J,
      ‖OUDomination.timeDensityDeriv P r y *
        (logRelative (timeDensity P r) (gaussianReferenceConstant n) y + 1)‖ ≤ bound y)
    (hIntProduct : ∀ i : Fin (Module.finrank ℝ (Block n)),
      Integrable (fun y => (logRelative (timeDensity P t) (gaussianReferenceConstant n) y + 1) *
        flux (timeDensity P t) (gaussianReferenceConstant n)
          (stdOrthonormalBasis ℝ (Block n) i) y) volume)
    (hIntDerivative : ∀ i : Fin (Module.finrank ℝ (Block n)),
      Integrable (fun y => (logRelative (timeDensity P t) (gaussianReferenceConstant n) y + 1) *
        fderiv ℝ (flux (timeDensity P t) (gaussianReferenceConstant n)
          (stdOrthonormalBasis ℝ (Block n) i)) y (stdOrthonormalBasis ℝ (Block n) i)) volume)
    (hIntFisher : ∀ i : Fin (Module.finrank ℝ (Block n)),
      Integrable (fun y => timeDensity P t y *
        (relativeScore (timeDensity P t) (gaussianReferenceConstant n)
          (stdOrthonormalBasis ℝ (Block n) i) y)^2) volume) :
    HasDerivAt (fun r => KLReal (ouSmoothing P (gain r ^ 2)) (ProbabilityTheory.stdGaussian (Block n)))
      (-ouFisher P (gain t ^ 2)) t := by
  let c := gaussianReferenceConstant n
  have htJ : t ∈ J := mem_of_mem_nhds hJ
  have hPos (r : ℝ) (hr : 0 < r) (y : Block n) : 0 < timeDensity P r y :=
    mixtureDensity_pos P (variance r) (gain r) (variance_pos hr) y
  have hDTime (r : ℝ) (hr : 0 < r) (y : Block n) :
      HasDerivAt (fun w => timeDensity P w y) (OUDomination.timeDensityDeriv P r y) r :=
    (OUDomination.hasDerivAt_timeDensity P hP r hr y).2
  have hMeasLog (r : ℝ) (hr : 0 < r) : Measurable (logRelative (timeDensity P r) c) := by
    have hm := (continuous_timeDensity P r hr hMoment).measurable
    unfold logRelative
    fun_prop
  have hMeasEnt (r : ℝ) (hr : 0 < r) : Measurable (entropyIntegrand (timeDensity P r) c) :=
    (continuous_timeDensity P r hr hMoment).measurable.mul (hMeasLog r hr)
  have hMeas : ∀ᶠ r in 𝓝 t, AEStronglyMeasurable
      (entropyIntegrand (timeDensity P r) c) (volume : Measure (Block n)) := by
    filter_upwards [hJ] with r hr
    exact (hMeasEnt r (hJpos r hr)).aestronglyMeasurable
  have hDerivMeas : AEStronglyMeasurable
      (fun y => OUDomination.timeDensityDeriv P t y * (logRelative (timeDensity P t) c y + 1))
      (volume : Measure (Block n)) :=
    ((actual_timeDensityDeriv_measurable P t).mul ((hMeasLog t ht).add_const 1)).aestronglyMeasurable
  have hPDE (y : Block n) : OUDomination.timeDensityDeriv P t y =
      divFlux (timeDensity P t) c y :=
    (hDTime t ht y).unique (hasDerivAt_timeDensity_PDE P hMoment hP t ht y c)
  have hpDiff : Differentiable ℝ (timeDensity P t) :=
    fun y => (hasFDerivAt_mixtureDensity P (variance t) (gain t)
      (variance_pos ht) hMoment y).differentiableAt
  have hFlux (i : Fin (Module.finrank ℝ (Block n))) :
      Differentiable ℝ (flux (timeDensity P t) c (stdOrthonormalBasis ℝ (Block n) i)) :=
    fun y => (hasFDerivAt_timeDensityFlux P hMoment hP t ht c y
      (stdOrthonormalBasis ℝ (Block n) i)).differentiableAt
  have hd := entropy_dissipation_of_ou_pde (μ := volume)
    (timeDensity P) (OUDomination.timeDensityDeriv P) c t J hJ
    bound hb hMeas (hEntropyInt t htJ) hDerivMeas hDom
    (ae_of_all _ fun y r hr => ⟨hPos r (hJpos r hr) y, hDTime r (hJpos r hr) y⟩)
    hPDE hpDiff (hPos t ht) hFlux hIntProduct hIntDerivative hIntFisher
  have hEq : (fun r => KLReal (ouSmoothing P (gain r ^ 2)) (ProbabilityTheory.stdGaussian (Block n)))
      =ᶠ[𝓝 t] (fun r => ∫ y, entropyIntegrand (timeDensity P r) c y) := by
    filter_upwards [hJ] with r hr
    exact (klReal_timeDensity_eq_entropyIntegral P r (hJpos r hr)
      hMoment (hEntropyInt r hr)).2
  have hFisher := fisherIntegral_eq_scoreNorm P t ht hMoment
  change (∫ y, fisherIntegrand (timeDensity P t) c y) = ouFisher P (gain t ^ 2) at hFisher
  rw [hFisher] at hd
  exact hd.congr_of_eventuallyEq hEq


/-- Unconditional entropy dissipation at positive OU times for a
directionally subgaussian input distribution. The Gaussian output-tail
bounds discharge all analytic interchange and integration-by-parts
premises, and the entropy and Fisher integrals are identified with the
actual output distributions. -/
theorem actual_ou_dissipation {n : ℕ} (P : Measure (Block n))
    [IsProbabilityMeasure P] (K : ℝ≥0)
    (hP : Rotation.HasDirectionalSubgaussianMGF (id : Block n → Block n) K P)
    (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun r => KLReal (ouSmoothing P (gain r ^ 2))
      (ProbabilityTheory.stdGaussian (Block n))) (-ouFisher P (gain t ^ 2)) t := by
  let c := gaussianReferenceConstant n
  have hd := OUOuterBounds.entropy_dissipation_time P K hP t ht c
  have hFisher := fisherIntegral_eq_scoreNorm P t ht hP.integrable
  change (∫ y, fisherIntegrand (timeDensity P t) c y) = ouFisher P (gain t ^ 2) at hFisher
  rw [hFisher] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds ht] with r hr
  exact (klReal_timeDensity_eq_entropyIntegral P r hr hP.integrable
    (OUOuterBounds.integrable_entropy_timeDensity P K hP r hr c)).2

end GaussianZ.V11.Dissipation
