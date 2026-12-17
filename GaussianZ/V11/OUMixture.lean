import GaussianZ.V11.OUKernelSpace
import GaussianZ.V11.OUKernelTime
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic

/-! # Gaussian mixture Fokker–Planck equation

The Gaussian transition kernel has already been differentiated in time and
space. Here both derivatives are passed through the actual input
expectation, assuming explicit local derivative domination, to establish
the Fokker–Planck equation for the arbitrary-input Gaussian mixture.
-/

noncomputable section
open MeasureTheory Filter Set Metric GaussianZ.V11.Score GaussianZ.V11.OUKernelTime
open scoped RealInnerProductSpace Topology
namespace GaussianZ.V11.Dissipation

/-- Density of the Gaussian mixture with noise variance v and input gain s. -/
def mixtureDensity {n : ℕ} (P : Measure (Block n)) (v s : ℝ) (y : Block n) : ℝ :=
  ∫ x, transitionDensity v s y x ∂P

theorem mixtureDensity_eq_partition {n : ℕ} (P : Measure (Block n))
    (v s : ℝ) (y : Block n) :
    mixtureDensity P v s y = gaussianNormFactor n v * partition P v s y := by
  unfold mixtureDensity transitionDensity partition
  rw [integral_const_mul]

lemma mixtureDensity_pos {n : ℕ} (P : Measure (Block n)) [IsProbabilityMeasure P]
    (v s : ℝ) (hv : 0 < v) (y : Block n) :
    0 < mixtureDensity P v s y := by
  rw [mixtureDensity_eq_partition]
  exact mul_pos (gaussianNormFactor_pos n v) (partition_pos P v s hv y)

/-- Derivative of a normalized transition density as a linear map. -/
def transitionGrad {n : ℕ} (v s : ℝ) (y x : Block n) : Block n →L[ℝ] ℝ :=
  (-transitionDensity v s y x/v) • innerSL ℝ (y-s • x)

lemma transitionGrad_eq {n : ℕ} (v s : ℝ) (y x : Block n) :
    transitionGrad v s y x = gaussianNormFactor n v • weightDeriv v s y x := by
  unfold transitionGrad transitionDensity weightDeriv
  rw [smul_smul]
  congr 1
  ring

lemma integrable_transitionGrad {n : ℕ} (P : Measure (Block n)) [IsFiniteMeasure P]
    (v s : ℝ) (hv : 0 < v) (hMoment : Integrable (id : Block n → Block n) P)
    (y : Block n) : Integrable (transitionGrad v s y) P := by
  have h : Integrable (fun x => gaussianNormFactor n v • weightDeriv v s y x) P :=
    (integrable_weightDeriv P v s hv hMoment y).fun_smul (gaussianNormFactor n v)
  exact h.congr (ae_of_all _ fun x => (transitionGrad_eq v s y x).symm)

lemma integrable_transitionDensity {n : ℕ} (P : Measure (Block n)) [IsFiniteMeasure P]
    (v s : ℝ) (hv : 0 < v) (y : Block n) :
    Integrable (transitionDensity v s y) P :=
  (integrable_weight P v s hv y).const_mul _

/-- Spatial differentiation of the mixture density using the already
proved Gaussian convolution derivative. -/
theorem hasFDerivAt_mixtureDensity {n : ℕ} (P : Measure (Block n)) [IsFiniteMeasure P]
    (v s : ℝ) (hv : 0 < v) (hMoment : Integrable (id : Block n → Block n) P)
    (y : Block n) :
    HasFDerivAt (mixtureDensity P v s)
      (∫ x, transitionGrad v s y x ∂P) y := by
  have h := (hasFDerivAt_partition P v s hv hMoment y).const_mul (gaussianNormFactor n v)
  have hf : (fun x => gaussianNormFactor n v * partition P v s x) =
      mixtureDensity P v s := funext (fun x => (mixtureDensity_eq_partition P v s x).symm)
  rw [hf, ← integral_smul] at h
  have hd : (fun x => gaussianNormFactor n v • weightDeriv v s y x) =
      transitionGrad v s y := funext (fun x => (transitionGrad_eq v s y x).symm)
  rw [hd] at h
  exact h

/-- For a fixed direction, the mixture flux is exactly the mixture of the
kernel fluxes. -/
theorem mixtureFlux_eq_integral {n : ℕ} (P : Measure (Block n)) [IsProbabilityMeasure P]
    (v s c : ℝ) (hv : 0 < v) (hMoment : Integrable (id : Block n → Block n) P)
    (e y : Block n) :
    flux (mixtureDensity P v s) c e y =
      ∫ x, flux (fun y' => transitionDensity v s y' x) c e y ∂P := by
  have hdp := hasFDerivAt_mixtureDensity P v s hv hMoment y
  have hp := mixtureDensity_pos P v s hv y
  have hGrad := integrable_transitionGrad P v s hv hMoment y
  have hi : Integrable (fun x => transitionGrad v s y x e) P :=
    (ContinuousLinearMap.apply ℝ ℝ e).integrable_comp hGrad
  unfold flux at ⊢
  rw [relativeScore_apply _ _ _ _ hdp.differentiableAt hp, hdp.fderiv,
    ContinuousLinearMap.integral_apply hGrad e]
  have heq (x : Block n) : transitionDensity v s y x *
      relativeScore (fun y' => transitionDensity v s y' x) c e y =
      transitionGrad v s y x e + transitionDensity v s y x * ⟪y,e⟫ := by
    have h := transition_flux v s c e y x
    unfold flux at h
    rw [h, transitionGrad]
    simp [inner_sub_left, real_inner_smul_left]
    ring
  simp_rw [heq]
  rw [integral_add hi ((integrable_transitionDensity P v s hv y).mul_const _),
    integral_mul_const]
  change mixtureDensity P v s y * ((∫ x, transitionGrad v s y x e ∂P) /
      mixtureDensity P v s y + ⟪y,e⟫) =
      (∫ x, transitionGrad v s y x e ∂P) + mixtureDensity P v s y * ⟪y,e⟫
  field_simp [hp.ne']

lemma integrable_transitionFlux {n : ℕ} (P : Measure (Block n)) [IsFiniteMeasure P]
    (v s c : ℝ) (hv : 0 < v) (hMoment : Integrable (id : Block n → Block n) P)
    (e y : Block n) :
    Integrable (fun x => flux (fun y' => transitionDensity v s y' x) c e y) P := by
  have hi : Integrable (fun x => transitionGrad v s y x e) P :=
    (ContinuousLinearMap.apply ℝ ℝ e).integrable_comp
      (integrable_transitionGrad P v s hv hMoment y)
  apply (hi.add ((integrable_transitionDensity P v s hv y).mul_const ⟪y,e⟫)).congr
  filter_upwards [] with x
  change transitionGrad v s y x e + transitionDensity v s y x * ⟪y,e⟫ =
    flux (fun y' => transitionDensity v s y' x) c e y
  rw [transition_flux, transitionGrad]
  simp [inner_sub_left, real_inner_smul_left]
  ring

/-- Pass the spatial derivative of the Gaussian kernel flux through the
input expectation. This is the spatial part of the OU mixture PDE. -/
theorem hasFDerivAt_mixtureFlux {n : ℕ} (P : Measure (Block n)) [IsProbabilityMeasure P]
    (v s c : ℝ) (hv : 0 < v) (hMoment : Integrable (id : Block n → Block n) P)
    (e y : Block n) (bound : Block n → ℝ) (hBound : Integrable bound P)
    (hDom : ∀ᵐ x ∂P, ∀ u ∈ ball y 1, ‖transitionFluxDeriv v s e u x‖ ≤ bound x) :
    HasFDerivAt (flux (mixtureDensity P v s) c e)
      (∫ x, transitionFluxDeriv v s e y x ∂P) y := by
  have hf : flux (mixtureDensity P v s) c e =
      fun y => ∫ x, flux (fun y' => transitionDensity v s y' x) c e y ∂P :=
    funext (mixtureFlux_eq_integral P v s c hv hMoment e)
  rw [hf]
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds y one_pos)
  · exact Eventually.of_forall fun u =>
      (integrable_transitionFlux P v s c hv hMoment e u).aestronglyMeasurable
  · exact integrable_transitionFlux P v s c hv hMoment e y
  · unfold transitionFluxDeriv transitionDensity weight
    exact Continuous.aestronglyMeasurable (by fun_prop)
  · exact hDom
  · exact hBound
  · exact ae_of_all P fun x u _ => hasFDerivAt_transition_flux v s c e u x

lemma integrable_transitionFluxDeriv {n : ℕ} (P : Measure (Block n))
    (v s : ℝ) (e y : Block n) (bound : Block n → ℝ) (hBound : Integrable bound P)
    (hDom : ∀ᵐ x ∂P, ∀ u ∈ ball y 1, ‖transitionFluxDeriv v s e u x‖ ≤ bound x) :
    Integrable (fun x => transitionFluxDeriv v s e y x) P := by
  refine hBound.mono' ?_ (hDom.mono (fun x hx => hx y (mem_ball_self one_pos)))
  unfold transitionFluxDeriv transitionDensity weight
  exact Continuous.aestronglyMeasurable (by fun_prop)

/-- OU mixture density as a function of time, rather than attenuation. -/
def timeDensity {n : ℕ} (P : Measure (Block n)) (t : ℝ) : Block n → ℝ :=
  mixtureDensity P (variance t) (gain t)

theorem timeDensity_eq_ouDensity {n : ℕ} (P : Measure (Block n)) (t : ℝ) :
    timeDensity P t = ouDensity P (gain t ^ 2) := by
  funext y
  unfold timeDensity ouDensity variance
  rw [mixtureDensity_eq_partition, Real.sqrt_sq_eq_abs, abs_of_pos (gain_pos t)]

/-- Pass the temporal derivative of the OU kernel through the input
expectation under a local domination assumption. -/
theorem hasDerivAt_timeDensity {n : ℕ} (P : Measure (Block n)) [IsProbabilityMeasure P]
    (t : ℝ) (ht : 0 < t) (y : Block n) (J : Set ℝ) (hJ : J ∈ 𝓝 t)
    (hJpos : ∀ r ∈ J, 0 < r)
    (bound : Block n → ℝ) (hBound : Integrable bound P)
    (hDom : ∀ᵐ x ∂P, ∀ r ∈ J,
      ‖kernelDensity r y x * timeDerivativeCoeff r y x‖ ≤ bound x) :
    HasDerivAt (fun r => timeDensity P r y)
      (∫ x, kernelDensity t y x * timeDerivativeCoeff t y x ∂P) t := by
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r x => kernelDensity r y x)
    (F' := fun r x => kernelDensity r y x * timeDerivativeCoeff r y x)
    hJ
    (Eventually.of_forall fun r =>
      (show Continuous (fun x => kernelDensity r y x) from by
        unfold kernelDensity weight; fun_prop).aestronglyMeasurable)
    (integrable_transitionDensity P (variance t) (gain t) (variance_pos ht) y)
    (Continuous.aestronglyMeasurable (by unfold kernelDensity weight timeDerivativeCoeff; fun_prop))
    hDom hBound
    (ae_of_all P fun x r hr => hasDerivAt_kernelDensity r (hJpos r hr) y x)
  exact h.2

/-- Gaussian Fokker–Planck identity for the actual arbitrary-input OU
mixture. The local domination premises concern only derivatives of the
individual Gaussian kernel, not derivatives of the mixture itself. -/
theorem hasDerivAt_timeDensity_divFlux {n : ℕ} (P : Measure (Block n))
    [IsProbabilityMeasure P] (t : ℝ) (ht : 0 < t) (y : Block n) (c : ℝ)
    (hMoment : Integrable (id : Block n → Block n) P)
    (J : Set ℝ) (hJ : J ∈ 𝓝 t) (hJpos : ∀ r ∈ J, 0 < r)
    (timeBound : Block n → ℝ) (hTimeBound : Integrable timeBound P)
    (hTimeDom : ∀ᵐ x ∂P, ∀ r ∈ J,
       ‖kernelDensity r y x * timeDerivativeCoeff r y x‖ ≤ timeBound x)
    (spaceBound : Fin (Module.finrank ℝ (Block n)) → Block n → ℝ)
    (hSpaceBound : ∀ i, Integrable (spaceBound i) P)
    (hSpaceDom : ∀ i, ∀ᵐ x ∂P, ∀ u ∈ ball y 1,
      ‖transitionFluxDeriv (variance t) (gain t)
        (stdOrthonormalBasis ℝ (Block n) i) u x‖ ≤ spaceBound i x) :
    HasDerivAt (fun r => timeDensity P r y)
      (divFlux (timeDensity P t) c y) t := by
  have htD := hasDerivAt_timeDensity P t ht y J hJ hJpos timeBound hTimeBound hTimeDom
  let b := stdOrthonormalBasis ℝ (Block n)
  have hf (i : Fin (Module.finrank ℝ (Block n))) :=
    hasFDerivAt_mixtureFlux P (variance t) (gain t) c (variance_pos ht)
      hMoment (b i) y (spaceBound i) (hSpaceBound i) (hSpaceDom i)
  have hi (i : Fin (Module.finrank ℝ (Block n))) :=
    integrable_transitionFluxDeriv P (variance t) (gain t) (b i) y
      (spaceBound i) (hSpaceBound i) (hSpaceDom i)
  have hdir (i : Fin (Module.finrank ℝ (Block n))) :
      Integrable (fun x => transitionFluxDeriv (variance t) (gain t) (b i) y x (b i)) P :=
    (ContinuousLinearMap.apply ℝ ℝ (b i)).integrable_comp (hi i)
  have hEq : divFlux (timeDensity P t) c y =
      ∫ x, kernelDensity t y x * timeDerivativeCoeff t y x ∂P := by
    change (∑ i, fderiv ℝ (flux (mixtureDensity P (variance t) (gain t)) c (b i)) y (b i)) = _
    simp_rw [(hf _).fderiv, ContinuousLinearMap.integral_apply (hi _) _]
    rw [← integral_finsetSum _ (fun i _ => hdir i)]
    apply integral_congr_ae
    filter_upwards [] with x
    have hk := transition_divFlux_ou (variance t) (gain t) c (variance_pos ht)
      (by unfold variance; ring) y x
    unfold divFlux at hk
    change (∑ i, fderiv ℝ (flux (fun y' => transitionDensity (variance t) (gain t) y' x)
      c (b i)) y (b i)) = _ at hk
    simp_rw [(hasFDerivAt_transition_flux (variance t) (gain t) c _ y x).fderiv] at hk
    exact hk
  rw [hEq]
  exact htD

end GaussianZ.V11.Dissipation
