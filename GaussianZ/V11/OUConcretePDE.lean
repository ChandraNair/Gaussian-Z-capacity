import GaussianZ.V11.OUMixture
import GaussianZ.V11.OUDomination

/-! Actual Gaussian mixture equation at every positive time. The generic
local domination hypotheses of OUMixture are discharged by polynomial
Gaussian-kernel bounds, with only a first and second input moment. -/

noncomputable section
open MeasureTheory Filter Set Metric GaussianZ.V11.OUKernelTime GaussianZ.V11.Score
open scoped RealInnerProductSpace Topology
namespace GaussianZ.V11.Dissipation

/-- The spatial flux derivative is obtained by differentiating the Gaussian
mixture, with no analytic interchange assumed. -/
theorem hasFDerivAt_timeDensityFlux {n : ℕ} (P : Measure (Block n))
    [IsProbabilityMeasure P]
    (hMoment : Integrable (id : Block n → Block n) P)
    (hP : Integrable (fun x : Block n => ‖x‖^2) P)
    (t : ℝ) (ht : 0 < t) (c : ℝ) (y e : Block n) :
    HasFDerivAt (flux (timeDensity P t) c e)
      (∫ x, transitionFluxDeriv (variance t) (gain t) e y x ∂P) y := by
  let bound : Block n → ℝ := fun x =>
    (gaussianNormFactor n (variance t) * ‖e‖ *
      OUDomination.fluxDerivBound (variance t) * 3) * OUDomination.poly x y
  have hb : Integrable bound P := (OUDomination.integrable_poly P hP y).const_mul _
  have hDom : ∀ᵐ x ∂P, ∀ u ∈ ball y 1,
      ‖transitionFluxDeriv (variance t) (gain t) e u x‖ ≤ bound x :=
    ae_of_all P fun x u hu => OUDomination.transitionFluxDeriv_nearby_le
      (variance t) (gain t) (variance_pos ht) (gain_pos t).le
      (gain_lt_one ht).le e y u x hu
  exact hasFDerivAt_mixtureFlux P (variance t) (gain t) c (variance_pos ht)
    hMoment e y bound hb hDom

theorem integrable_timeDensityFluxDeriv {n : ℕ} (P : Measure (Block n))
    [IsProbabilityMeasure P]
    (hP : Integrable (fun x : Block n => ‖x‖^2) P)
    (t : ℝ) (ht : 0 < t) (y e : Block n) :
    Integrable (fun x => transitionFluxDeriv (variance t) (gain t) e y x) P := by
  let bound : Block n → ℝ := fun x =>
    (gaussianNormFactor n (variance t) * ‖e‖ *
      OUDomination.fluxDerivBound (variance t) * 3) * OUDomination.poly x y
  exact integrable_transitionFluxDeriv P (variance t) (gain t) e y bound
    ((OUDomination.integrable_poly P hP y).const_mul _)
    (ae_of_all P fun x u hu => OUDomination.transitionFluxDeriv_nearby_le
      (variance t) (gain t) (variance_pos ht) (gain_pos t).le
      (gain_lt_one ht).le e y u x hu)

/-- The Fokker–Planck equation of the actual OU mixture density at every
positive time. Both kernel differentiation and interchange estimates have
been proved. -/
theorem hasDerivAt_timeDensity_PDE {n : ℕ} (P : Measure (Block n))
    [IsProbabilityMeasure P]
    (hMoment : Integrable (id : Block n → Block n) P)
    (hP : Integrable (fun x : Block n => ‖x‖^2) P)
    (t : ℝ) (ht : 0 < t) (y : Block n) (c : ℝ) :
    HasDerivAt (fun r => timeDensity P r y)
      (divFlux (timeDensity P t) c y) t := by
  let δ := variance (t/2)
  have hδ : 0 < δ := variance_pos (by linarith)
  let J := Ioi (t/2)
  have hJ : J ∈ 𝓝 t := Ioi_mem_nhds (by linarith)
  let timeBound : Block n → ℝ := fun x =>
    (gaussianNormFactor n δ * OUDomination.timeCoeffBound δ n) * OUDomination.poly x y
  have hTimeBound : Integrable timeBound P := (OUDomination.integrable_poly P hP y).const_mul _
  have hTimeDom : ∀ᵐ x ∂P, ∀ r ∈ J,
      ‖kernelDensity r y x * timeDerivativeCoeff r y x‖ ≤ timeBound x := by
    refine ae_of_all P fun x r hr => ?_
    have hr' : t/2 < r := hr
    exact OUDomination.time_kernel_derivative_le δ r hδ (by linarith)
      (OUDomination.variance_mono hr'.le) y x
  let b := stdOrthonormalBasis ℝ (Block n)
  let spaceBound : Fin (Module.finrank ℝ (Block n)) → Block n → ℝ := fun i x =>
    (gaussianNormFactor n (variance t) * ‖b i‖ *
      OUDomination.fluxDerivBound (variance t) * 3) * OUDomination.poly x y
  have hSpaceBound (i : Fin (Module.finrank ℝ (Block n))) : Integrable (spaceBound i) P :=
    (OUDomination.integrable_poly P hP y).const_mul _
  have hSpaceDom (i : Fin (Module.finrank ℝ (Block n))) : ∀ᵐ x ∂P, ∀ u ∈ ball y 1,
      ‖transitionFluxDeriv (variance t) (gain t) (b i) u x‖ ≤ spaceBound i x :=
    ae_of_all P fun x u hu => OUDomination.transitionFluxDeriv_nearby_le
      (variance t) (gain t) (variance_pos ht) (gain_pos t).le
      (gain_lt_one ht).le (b i) y u x hu
  exact hasDerivAt_timeDensity_divFlux P t ht y c hMoment J hJ
    (fun r hr => by have hr' : t/2 < r := hr; linarith)
    timeBound hTimeBound hTimeDom spaceBound hSpaceBound hSpaceDom

end GaussianZ.V11.Dissipation
