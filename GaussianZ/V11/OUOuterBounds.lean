import GaussianZ.V11.OUDomination
import GaussianZ.V11.OUConcretePDE
import GaussianZ.V11.OUMixtureKL
import GaussianZ.V11.OUTailLog
import GaussianZ.V11.SmoothedScore
import GaussianZ.V11.OUTailBounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Output-variable domination in the OU entropy dissipation calculation

The pointwise polynomial-weight estimates for the Gaussian kernel and the
subgaussian input tail bound combine to provide one Gaussian envelope in
the output variable, uniformly on every time interval bounded away from
zero. This is the domination needed when differentiating the entropy
integral itself and integrating the flux by parts.
-/

noncomputable section
open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal RealInnerProductSpace Topology
namespace GaussianZ.V11.OUOuterBounds

open OUDomination OUKernelTime Score
variable {n : ℕ}

/-- A weighted input-integrand bound transfers directly to its output
integral, including vector-valued (operator-valued) integrands. -/
theorem integral_norm_le_weighted_tail
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (P : Measure (Block n)) (F : Block n → G)
    (v s A C b : ℝ) (y : Block n) (hA : 0 ≤ A)
    (hF : AEStronglyMeasurable F P)
    (hInt : Integrable (fun x => poly x y * weight v s y x) P)
    (hTail : (∫ x, poly x y * weight v s y x ∂P) ≤ C * Real.exp (-b*‖y‖^2))
    (hDom : ∀ x, ‖F x‖ ≤ A * poly x y * weight v s y x) :
    Integrable F P ∧ ‖∫ x, F x ∂P‖ ≤ A*C*Real.exp (-b*‖y‖^2) := by
  have hbound : Integrable (fun x => A * (poly x y * weight v s y x)) P :=
    hInt.const_mul A
  have hFi : Integrable F P := hbound.mono' hF
    (ae_of_all _ fun x => by simpa only [mul_assoc] using hDom x)
  refine ⟨hFi, ?_⟩
  calc
    _ ≤ ∫ x, ‖F x‖ ∂P := norm_integral_le_integral_norm _
    _ ≤ ∫ x, A*(poly x y*weight v s y x) ∂P :=
      integral_mono hFi.norm hbound (fun x => by simpa only [mul_assoc] using hDom x)
    _ = A * (∫ x, poly x y*weight v s y x ∂P) := by rw [integral_const_mul]
    _ ≤ A * (C*Real.exp (-b*‖y‖^2)) := mul_le_mul_of_nonneg_left hTail hA
    _ = _ := by ring

/-- Plain normalized kernel bound, in the same format as the flux and
derivative estimates. -/
theorem kernel_weighted (δ t : ℝ) (hδ : 0 < δ) (_ht : 0 < t)
    (hv : δ ≤ variance t) (y x : Block n) :
    ‖kernelDensity t y x‖ ≤ gaussianNormFactor n δ * poly x y * weight (variance t) (gain t) y x := by
  rw [kernelDensity, Real.norm_eq_abs,
    abs_of_pos (mul_pos (gaussianNormFactor_pos n _) (weight_pos _ _ _ _))]
  apply mul_le_mul_of_nonneg_right _ (weight_pos _ _ _ _).le
  exact (normalizer_le n hδ hv).trans
    (le_mul_of_one_le_right (gaussianNormFactor_pos n δ).le (poly_ge_one x y))

/-- Uniform Gaussian output envelope for the density, its time derivative,
and both the spatial flux and its full Fréchet derivative. The factor C
comes from the subgaussian input and is independent of t and y. -/
theorem uniform_output_tail (P : Measure (Block n)) [IsProbabilityMeasure P]
    (K : ℝ≥0) (hP : Rotation.HasDirectionalSubgaussianMGF id K P)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ b C : ℝ, 0 < b ∧ 0 < C ∧
      ∀ (t : ℝ) (_ht : 0 < t) (_hv : δ ≤ variance t) (y : Block n),
        ‖Dissipation.timeDensity P t y‖ ≤ gaussianNormFactor n δ * C * Real.exp (-b*‖y‖^2) ∧
        ‖timeDensityDeriv P t y‖ ≤
          (gaussianNormFactor n δ * timeCoeffBound δ n) * C * Real.exp (-b*‖y‖^2) ∧
        ∀ (c : ℝ) (e : Block n),
          ‖Dissipation.flux (Dissipation.timeDensity P t) c e y‖ ≤
            (gaussianNormFactor n δ * ‖e‖ * (1+2/δ)) * C * Real.exp (-b*‖y‖^2) ∧
          ‖fderiv ℝ (Dissipation.flux (Dissipation.timeDensity P t) c e) y‖ ≤
            (gaussianNormFactor n δ * ‖e‖ * fluxDerivBound δ) * C * Real.exp (-b*‖y‖^2) := by
  obtain ⟨b,hb,hTail⟩ := OUTailBounds.weighted_tail P K hP
  obtain ⟨C,hC,hCTail⟩ := hTail 1
  have hMoment : Integrable (id : Block n → Block n) P := hP.integrable
  have hMoment₂ : Integrable (fun x : Block n => ‖x‖^2) P := by simpa using hP.integrable_norm_sq
  refine ⟨b,C,hb,hC,?_⟩
  intro t ht hv y
  let v := variance t
  let s := gain t
  have hv₀ : 0 < v := variance_pos ht
  have hs₀ : 0 ≤ s := (gain_pos t).le
  have hs₁ : s ≤ 1 := (gain_lt_one ht).le
  have hvs : δ ≤ v := hv
  obtain ⟨hInt,hOut⟩ : Integrable (fun x => poly x y*weight v s y x) P ∧
      (∫ x, poly x y*weight v s y x ∂P) ≤ C*Real.exp (-b*‖y‖^2) := by
    simpa only [pow_one, OUTailBounds.poly, poly] using
      hCTail y v s hv₀ (variance_le_one t) (by rw [abs_of_nonneg hs₀]; exact hs₁)
  have hDens := (integral_norm_le_weighted_tail P (kernelDensity t y) v s
    (gaussianNormFactor n δ) C b y (gaussianNormFactor_pos n δ).le
    (kernelDensity_continuous_input t y).aestronglyMeasurable hInt hOut
    (kernel_weighted δ t hδ ht hv y)).2
  have hTime := (integral_norm_le_weighted_tail P
    (fun x => kernelDensity t y x * timeDerivativeCoeff t y x) v s
    (gaussianNormFactor n δ * timeCoeffBound δ n) C b y
    (mul_nonneg (gaussianNormFactor_pos n δ).le (timeCoeffBound_nonneg δ hδ n))
    (timeKernelDerivative_continuous_input t y).aestronglyMeasurable hInt hOut
    (time_kernel_derivative_weighted δ t hδ ht hv y)).2
  refine ⟨hDens,hTime,?_⟩
  intro c e
  have hFluxMeas : AEStronglyMeasurable
      (fun x => Dissipation.flux (fun y' => Dissipation.transitionDensity v s y' x) c e y) P := by
    simp_rw [Dissipation.transition_flux]
    unfold Dissipation.transitionDensity weight
    exact Continuous.aestronglyMeasurable (by fun_prop)
  have hFlux := (integral_norm_le_weighted_tail P
    (fun x => Dissipation.flux (fun y' => Dissipation.transitionDensity v s y' x) c e y)
    v s (gaussianNormFactor n δ * ‖e‖ * (1+2/δ)) C b y
    (by have := (gaussianNormFactor_pos n δ).le; positivity)
    hFluxMeas hInt hOut (transition_flux_weighted δ v s c hδ hvs hs₀ hs₁ e y)).2
  have hGradMeas : AEStronglyMeasurable (fun x => Dissipation.transitionFluxDeriv v s e y x) P := by
    unfold Dissipation.transitionFluxDeriv Dissipation.transitionDensity weight
    exact Continuous.aestronglyMeasurable (by fun_prop)
  have hGrad := (integral_norm_le_weighted_tail P
    (fun x => Dissipation.transitionFluxDeriv v s e y x) v s
    (gaussianNormFactor n δ * ‖e‖ * fluxDerivBound δ) C b y
    (mul_nonneg (mul_nonneg (gaussianNormFactor_pos n δ).le (norm_nonneg _))
      (fluxDerivBound_nonneg δ hδ))
    hGradMeas hInt hOut (transitionFluxDeriv_weighted δ v s hδ hvs hs₀ hs₁ e y)).2
  let bound : Block n → ℝ := fun x =>
    (gaussianNormFactor n v * ‖e‖ * fluxDerivBound v * 3) * poly x y
  have hB : Integrable bound P := (integrable_poly P hMoment₂ y).const_mul _
  have hDom : ∀ᵐ x ∂P, ∀ u ∈ ball y 1,
      ‖Dissipation.transitionFluxDeriv v s e u x‖ ≤ bound x :=
    ae_of_all _ fun x u hu => transitionFluxDeriv_nearby_le v s hv₀ hs₀ hs₁ e y u x hu
  have hDeriv := Dissipation.hasFDerivAt_mixtureFlux P v s c hv₀ hMoment e y bound hB hDom
  change ‖Dissipation.flux (Dissipation.mixtureDensity P v s) c e y‖ ≤ _ ∧
    ‖fderiv ℝ (Dissipation.flux (Dissipation.mixtureDensity P v s) c e) y‖ ≤ _
  rw [Dissipation.mixtureFlux_eq_integral P v s c hv₀ hMoment e y, hDeriv.fderiv]
  exact ⟨hFlux,hGrad⟩

/-- Measurability in the observation of the time-derivative mixture. -/
theorem timeDensityDeriv_measurable (P : Measure (Block n)) [IsFiniteMeasure P] (t : ℝ) :
    Measurable (timeDensityDeriv P t) := by
  unfold timeDensityDeriv
  have h : Continuous (fun z : Block n × Block n =>
      kernelDensity t z.1 z.2 * timeDerivativeCoeff t z.1 z.2) := by
    unfold kernelDensity weight timeDerivativeCoeff
    fun_prop
  exact h.measurable.stronglyMeasurable.integral_prod_right'.measurable

/-- Temporal kernel differentiation and the actual mixture PDE identify
the integral of the time-kernel derivative with the flux divergence. -/
theorem timeDensityDeriv_eq_divFlux (P : Measure (Block n)) [IsProbabilityMeasure P]
    (hMoment : Integrable (id : Block n → Block n) P)
    (hP : Integrable (fun x : Block n => ‖x‖^2) P)
    (t : ℝ) (ht : 0 < t) (c : ℝ) (y : Block n) :
    timeDensityDeriv P t y = Dissipation.divFlux (Dissipation.timeDensity P t) c y := by
  have h1 := (OUDomination.hasDerivAt_timeDensity P hP t ht y).2
  have h2 := Dissipation.hasDerivAt_timeDensity_PDE P hMoment hP t ht y c
  change HasDerivAt (fun r => Dissipation.timeDensity P r y) (timeDensityDeriv P t y) t at h1
  exact h1.unique h2

/-- The directional derivative of the OU flux is measurable, as an
integral of the jointly continuous differentiated Gaussian kernel. -/
theorem directionalFluxDeriv_measurable (P : Measure (Block n)) [IsProbabilityMeasure P]
    (hMoment : Integrable (id : Block n → Block n) P)
    (hP : Integrable (fun x : Block n => ‖x‖^2) P)
    (t : ℝ) (ht : 0 < t) (c : ℝ) (e : Block n) :
    Measurable (fun y => fderiv ℝ (Dissipation.flux (Dissipation.timeDensity P t) c e) y e) := by
  have heq : (fun y => fderiv ℝ (Dissipation.flux (Dissipation.timeDensity P t) c e) y e) =
      (fun y => ∫ x, Dissipation.transitionFluxDeriv (variance t) (gain t) e y x e ∂P) := by
    funext y
    rw [(Dissipation.hasFDerivAt_timeDensityFlux P hMoment hP t ht c y e).fderiv,
      ContinuousLinearMap.integral_apply (Dissipation.integrable_timeDensityFluxDeriv P hP t ht y e)]
  rw [heq]
  have h : Continuous (fun z : Block n × Block n =>
      Dissipation.transitionFluxDeriv (variance t) (gain t) e z.1 z.2 e) := by
    unfold Dissipation.transitionFluxDeriv Dissipation.transitionDensity weight
    fun_prop
  exact h.measurable.stronglyMeasurable.integral_prod_right'.measurable

/-- Continuity of the relative log density at every positive smoothing time. -/
theorem continuous_logRelative_timeDensity (P : Measure (Block n)) [IsProbabilityMeasure P]
    (hMoment : Integrable (id : Block n → Block n) P) (t : ℝ) (ht : 0 < t) (c : ℝ) :
    Continuous (Dissipation.logRelative (Dissipation.timeDensity P t) c) := by
  have hp := Dissipation.continuous_timeDensity P t ht hMoment
  have hpos (y : Block n) : 0 < Dissipation.timeDensity P t y :=
    Dissipation.mixtureDensity_pos P _ _ (variance_pos ht) y
  unfold Dissipation.logRelative
  exact ((hp.log (fun y => (hpos y).ne')).add (by fun_prop)).add continuous_const

/-- Main outer domination and integration-by-parts result for the actual
positive-time OU density: the entropy integral has derivative equal to
minus the actual relative-Fisher integral, with all local integrability
and kernel interchanges discharged. -/
theorem entropy_dissipation_time (P : Measure (Block n)) [IsProbabilityMeasure P]
    (K : ℝ≥0) (hP : Rotation.HasDirectionalSubgaussianMGF id K P)
    (t : ℝ) (ht : 0 < t) (c : ℝ) :
    HasDerivAt (fun r => ∫ y, Dissipation.entropyIntegrand (Dissipation.timeDensity P r) c y ∂volume)
      (-(∫ y, Dissipation.fisherIntegrand (Dissipation.timeDensity P t) c y ∂volume)) t := by
  have hMoment : Integrable (id : Block n → Block n) P := hP.integrable
  have hMoment₂ : Integrable (fun x : Block n => ‖x‖^2) P := by simpa using hP.integrable_norm_sq
  let δ := variance (t/2)
  have hδ : 0 < δ := variance_pos (by linarith)
  let J := Ioi (t/2)
  have hJ : J ∈ 𝓝 t := Ioi_mem_nhds (by linarith)
  have hJpos (r : ℝ) (hr : r ∈ J) : 0 < r := by
    have hr' : t/2 < r := hr
    linarith
  have hJvar (r : ℝ) (hr : r ∈ J) : δ ≤ variance r :=
    variance_mono (show t/2 ≤ r from (show t/2 < r from hr).le)
  have htJ : t ∈ J := by change t/2 < t; linarith
  obtain ⟨b,C,hb,hC,hTail⟩ := uniform_output_tail P K hP δ hδ
  obtain ⟨L,hL,hLog⟩ := OUTailBounds.logRelative_normalized_partition_bound P hMoment₂ δ hδ c
  have hLogJ (r : ℝ) (hr : r ∈ J) (y : Block n) :
      ‖Dissipation.logRelative (Dissipation.timeDensity P r) c y + 1‖ ≤ L*(1+‖y‖^2) := by
    have h := hLog y (variance r) (gain r) (hJvar r hr) (variance_le_one r)
      (by rw [abs_of_pos (gain_pos r)]; exact (gain_lt_one (hJpos r hr)).le)
    have heq : (fun y' => gaussianNormFactor n (variance r) * partition P (variance r) (gain r) y') =
        Dissipation.timeDensity P r := by
      funext y
      exact (Dissipation.mixtureDensity_eq_partition P _ _ y).symm
    rw [heq] at h
    simpa only [Real.norm_eq_abs] using h
  have hLog₀ (r : ℝ) (hr : r ∈ J) (y : Block n) :
      ‖Dissipation.logRelative (Dissipation.timeDensity P r) c y‖ ≤ (L+1)*(1+‖y‖^2) := by
    let A := Dissipation.logRelative (Dissipation.timeDensity P r) c y
    have h : ‖A‖ ≤ ‖A+1‖+1 := by
      simpa only [add_sub_cancel_right, norm_one] using norm_sub_le (A+1) (1:ℝ)
    have hh := hLogJ r hr y
    change ‖A+1‖ ≤ _ at hh
    change ‖A‖ ≤ _
    nlinarith [sq_nonneg ‖y‖]
  have hTailInt : Integrable (fun y : Block n => (1+‖y‖^2)*Real.exp (-b*‖y‖^2)) volume := by
    simpa only [pow_one] using OUTailBounds.integrable_poly_gaussian_tail (n:=n) hb 1
  let A := gaussianNormFactor n δ
  have hA : 0 < A := gaussianNormFactor_pos n δ
  let bound : Block n → ℝ := fun y =>
    (A * timeCoeffBound δ n * C * L) * ((1+‖y‖^2)*Real.exp (-b*‖y‖^2))
  have hBound : Integrable bound volume := hTailInt.const_mul _
  have hMeas (r : ℝ) (hr : 0 < r) :
      AEStronglyMeasurable (Dissipation.entropyIntegrand (Dissipation.timeDensity P r) c) volume :=
    ((Dissipation.continuous_timeDensity P r hr hMoment).mul
      (continuous_logRelative_timeDensity P hMoment r hr c)).aestronglyMeasurable
  have hMeasEv : ∀ᶠ r in 𝓝 t,
      AEStronglyMeasurable (Dissipation.entropyIntegrand (Dissipation.timeDensity P r) c) volume :=
    by
      filter_upwards [hJ] with r hr
      exact hMeas r (hJpos r hr)
  have hEntInt : Integrable (Dissipation.entropyIntegrand (Dissipation.timeDensity P t) c) volume := by
    refine (hTailInt.const_mul (A*C*(L+1))).mono' (hMeas t ht) (ae_of_all _ fun y => ?_)
    unfold Dissipation.entropyIntegrand
    rw [norm_mul]
    calc
      _ ≤ (A*C*Real.exp (-b*‖y‖^2))*((L+1)*(1+‖y‖^2)) := by
        apply mul_le_mul (hTail t ht (hJvar t htJ) y).1 (hLog₀ t htJ y) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hDerivMeas : AEStronglyMeasurable (fun y =>
      timeDensityDeriv P t y * (Dissipation.logRelative (Dissipation.timeDensity P t) c y+1)) volume :=
    ((timeDensityDeriv_measurable P t).mul
      ((continuous_logRelative_timeDensity P hMoment t ht c).measurable.add_const 1)).aestronglyMeasurable
  have hDom : ∀ᵐ y ∂(volume : Measure (Block n)), ∀ r ∈ J,
      ‖timeDensityDeriv P r y * (Dissipation.logRelative (Dissipation.timeDensity P r) c y+1)‖ ≤ bound y := by
    refine ae_of_all _ fun y r hr => ?_
    rw [norm_mul]
    calc
      _ ≤ (A*timeCoeffBound δ n*C*Real.exp (-b*‖y‖^2))*(L*(1+‖y‖^2)) := by
        apply mul_le_mul (hTail r (hJpos r hr) (hJvar r hr) y).2.1 (hLogJ r hr y) (norm_nonneg _)
        exact mul_nonneg (mul_nonneg (mul_nonneg hA.le (timeCoeffBound_nonneg δ hδ n)) hC.le)
          (Real.exp_pos _).le
      _ = bound y := by unfold bound; ring
  have hPoint : ∀ᵐ y ∂(volume : Measure (Block n)), ∀ r ∈ J,
      0 < Dissipation.timeDensity P r y ∧
        HasDerivAt (fun s => Dissipation.timeDensity P s y) (timeDensityDeriv P r y) r := by
    refine ae_of_all _ fun y r hr => ⟨Dissipation.mixtureDensity_pos P _ _ (variance_pos (hJpos r hr)) y, ?_⟩
    exact (OUDomination.hasDerivAt_timeDensity P hMoment₂ r (hJpos r hr) y).2
  have hPDE (y : Block n) := timeDensityDeriv_eq_divFlux P hMoment hMoment₂ t ht c y
  have hp : Differentiable ℝ (Dissipation.timeDensity P t) :=
    fun y => (Dissipation.hasFDerivAt_mixtureDensity P _ _ (variance_pos ht) hMoment y).differentiableAt
  have hpos (y : Block n) : 0 < Dissipation.timeDensity P t y :=
    Dissipation.mixtureDensity_pos P _ _ (variance_pos ht) y
  have hFlux (e : Block n) : Differentiable ℝ (Dissipation.flux (Dissipation.timeDensity P t) c e) :=
    fun y => (Dissipation.hasFDerivAt_timeDensityFlux P hMoment hMoment₂ t ht c y e).differentiableAt
  have hIntProduct (e : Block n) : Integrable (fun y =>
      (Dissipation.logRelative (Dissipation.timeDensity P t) c y+1) *
        Dissipation.flux (Dissipation.timeDensity P t) c e y) volume := by
    refine (hTailInt.const_mul (L*A*‖e‖*(1+2/δ)*C)).mono' ?_ (ae_of_all _ fun y => ?_)
    · exact (((continuous_logRelative_timeDensity P hMoment t ht c).add continuous_const).mul
        (hFlux e).continuous).aestronglyMeasurable
    · rw [norm_mul]
      calc
        _ ≤ (L*(1+‖y‖^2))*((A*‖e‖*(1+2/δ))*C*Real.exp (-b*‖y‖^2)) := by
          exact mul_le_mul (hLogJ t htJ y) ((hTail t ht (hJvar t htJ) y).2.2 c e).1
            (norm_nonneg _) (by positivity)
        _ = _ := by ring
  have hIntDerivative (e : Block n) : Integrable (fun y =>
      (Dissipation.logRelative (Dissipation.timeDensity P t) c y+1) *
        fderiv ℝ (Dissipation.flux (Dissipation.timeDensity P t) c e) y e) volume := by
    refine (hTailInt.const_mul (L*A*‖e‖^2*fluxDerivBound δ*C)).mono' ?_ (ae_of_all _ fun y => ?_)
    · exact (((continuous_logRelative_timeDensity P hMoment t ht c).measurable.add_const 1).mul
        (directionalFluxDeriv_measurable P hMoment hMoment₂ t ht c e)).aestronglyMeasurable
    · rw [norm_mul]
      have hOp := ((hTail t ht (hJvar t htJ) y).2.2 c e).2
      have hDir : ‖fderiv ℝ (Dissipation.flux (Dissipation.timeDensity P t) c e) y e‖ ≤
          (A*‖e‖^2*fluxDerivBound δ)*C*Real.exp (-b*‖y‖^2) := by
        calc
          _ ≤ ‖fderiv ℝ (Dissipation.flux (Dissipation.timeDensity P t) c e) y‖ * ‖e‖ :=
            ContinuousLinearMap.le_opNorm _ _
          _ ≤ ((A*‖e‖*fluxDerivBound δ)*C*Real.exp (-b*‖y‖^2))*‖e‖ :=
            mul_le_mul_of_nonneg_right hOp (norm_nonneg e)
          _ = _ := by ring
      calc
        _ ≤ (L*(1+‖y‖^2))*((A*‖e‖^2*fluxDerivBound δ)*C*Real.exp (-b*‖y‖^2)) :=
          mul_le_mul (hLogJ t htJ y) hDir (norm_nonneg _) (by positivity)
        _ = _ := by ring
  have hIntFisher (e : Block n) : Integrable (fun y =>
      Dissipation.timeDensity P t y * (Dissipation.relativeScore (Dissipation.timeDensity P t) c e y)^2) volume := by
    rw [Dissipation.timeDensity_eq_ouDensity]
    exact ouDirectionalFisher_integrable P hMoment₂ (gain t^2) (Dissipation.gain_sq_lt_one t ht) c e
  exact Dissipation.entropy_dissipation_of_ou_pde (μ:=volume) (Dissipation.timeDensity P)
    (timeDensityDeriv P) c t J hJ bound hBound hMeasEv hEntInt hDerivMeas hDom hPoint hPDE
    hp hpos (fun i => hFlux _) (fun i => hIntProduct _) (fun i => hIntDerivative _) (fun i => hIntFisher _)

/-- The entropy-density integrand is integrable at every positive time,
not just at a selected differentiability point. This identifies real
relative entropy with the density integral on an entire neighborhood. -/
theorem integrable_entropy_timeDensity (P : Measure (Block n)) [IsProbabilityMeasure P]
    (K : ℝ≥0) (hP : Rotation.HasDirectionalSubgaussianMGF id K P)
    (t : ℝ) (ht : 0 < t) (c : ℝ) :
    Integrable (Dissipation.entropyIntegrand (Dissipation.timeDensity P t) c) volume := by
  have hMoment : Integrable (id : Block n → Block n) P := hP.integrable
  have hMoment₂ : Integrable (fun x : Block n => ‖x‖^2) P := by simpa using hP.integrable_norm_sq
  let δ := variance t
  have hδ : 0 < δ := variance_pos ht
  obtain ⟨b,C,hb,hC,hTail⟩ := uniform_output_tail P K hP δ hδ
  obtain ⟨L,hL,hLog⟩ := OUTailBounds.logRelative_normalized_partition_bound P hMoment₂ δ hδ c
  have hTailInt : Integrable (fun y : Block n => (1+‖y‖^2)*Real.exp (-b*‖y‖^2)) volume := by
    simpa only [pow_one] using OUTailBounds.integrable_poly_gaussian_tail (n:=n) hb 1
  let A := gaussianNormFactor n δ
  have hA : 0 < A := gaussianNormFactor_pos n δ
  refine (hTailInt.const_mul (A*C*(L+1))).mono' ?_ (ae_of_all _ fun y => ?_)
  · exact ((Dissipation.continuous_timeDensity P t ht hMoment).mul
        (continuous_logRelative_timeDensity P hMoment t ht c)).aestronglyMeasurable
  · have h := hLog y (variance t) (gain t) le_rfl (variance_le_one t)
      (by rw [abs_of_pos (gain_pos t)]; exact (gain_lt_one ht).le)
    have heq : (fun y' => gaussianNormFactor n (variance t)*partition P (variance t) (gain t) y') =
        Dissipation.timeDensity P t :=
      funext (fun y => (Dissipation.mixtureDensity_eq_partition P _ _ y).symm)
    rw [heq] at h
    let B := Dissipation.logRelative (Dissipation.timeDensity P t) c y
    have hB₁ : ‖B+1‖ ≤ L*(1+‖y‖^2) := by simpa only [Real.norm_eq_abs] using h
    have hB₂ : ‖B‖ ≤ ‖B+1‖+1 := by
      simpa only [add_sub_cancel_right, norm_one] using norm_sub_le (B+1) (1:ℝ)
    have hB : ‖B‖ ≤ (L+1)*(1+‖y‖^2) := by nlinarith [sq_nonneg ‖y‖]
    change ‖Dissipation.timeDensity P t y * B‖ ≤ _
    rw [norm_mul]
    calc
      _ ≤ (A*C*Real.exp (-b*‖y‖^2))*((L+1)*(1+‖y‖^2)) := by
        exact mul_le_mul (hTail t ht le_rfl y).1 hB (norm_nonneg _) (by positivity)
      _ = _ := by ring

end GaussianZ.V11.OUOuterBounds
