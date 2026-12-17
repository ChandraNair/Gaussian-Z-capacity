import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Multivariate entropy dissipation from the OU equation

This is the analytic integration-by-parts step used in the improved Gaussian
log-Sobolev proof. No scalar-to-vector extrapolation is made: the
Fréchet-derivative integration-by-parts theorem is used in each orthonormal
direction. For an actual density curve, the remaining hypotheses are the
OU Fokker–Planck equation and explicit integrability/differentiation-under-
the-integral domination conditions.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace Topology
namespace GaussianZ.V11.Dissipation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- Log density relative to the standard Gaussian, up to the constant
`c = (n/2) log(2π)`. -/
def logRelative (p : E → ℝ) (c : ℝ) (x : E) : ℝ :=
  Real.log (p x) + ‖x‖ ^ 2 / 2 + c

/-- The density of the relative entropy with respect to Lebesgue measure. -/
def entropyIntegrand (p : E → ℝ) (c : ℝ) (x : E) : ℝ :=
  p x * logRelative p c x

/-- Directional component of the relative score. -/
def relativeScore (p : E → ℝ) (c : ℝ) (e x : E) : ℝ :=
  fderiv ℝ (logRelative p c) x e

/-- The OU flux in direction `e`: the density times the relative score. -/
def flux (p : E → ℝ) (c : ℝ) (e x : E) : ℝ :=
  p x * relativeScore p c e x

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- The log relative density is differentiable whenever the density is
positive and differentiable. -/
theorem differentiableAt_logRelative (p : E → ℝ) (c : ℝ) (x : E)
    (hp : DifferentiableAt ℝ p x) (hpos : 0 < p x) :
    DifferentiableAt ℝ (logRelative p c) x := by
  unfold logRelative
  have hlog := hp.hasFDerivAt.log hpos.ne'
  have hsq := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (1 / 2 : ℝ)).differentiableAt
  have heq : (fun y : E => (1 / 2 : ℝ) * ‖y‖ ^ 2) = (fun y => ‖y‖ ^ 2 / 2) := by
    funext y; ring
  rw [heq] at hsq
  exact (hlog.differentiableAt.add hsq).add_const c

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- The actual score is the density derivative divided by the density, plus
the position term from the standard Gaussian reference. -/
theorem relativeScore_apply (p : E → ℝ) (c : ℝ) (e x : E)
    (hp : DifferentiableAt ℝ p x) (hpos : 0 < p x) :
    relativeScore p c e x = (fderiv ℝ p x e) / p x + ⟪x,e⟫ := by
  unfold relativeScore logRelative
  have hd := hp.hasFDerivAt.log hpos.ne'
  have hsq := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (1 / 2 : ℝ))
  have htot := (hd.add hsq).add_const c
  have hfun : (fun x => Real.log (p x) + (1 / 2 : ℝ) * ‖x‖ ^ 2 + c) =
      (fun x => Real.log (p x) + ‖x‖ ^ 2 / 2 + c) := by
    funext x
    ring
  change HasFDerivAt (fun x => Real.log (p x) + (1 / 2 : ℝ) * ‖x‖ ^ 2 + c) _ x at htot
  rw [hfun] at htot
  rw [htot.fderiv]
  simp [div_eq_mul_inv, two_smul]
  ring

variable {μ : Measure E} [μ.IsAddHaarMeasure]

/-- One direction of the multivariate integration-by-parts calculation:
`∫ (1+log(p/γ)) ∂_e(pS_e) = -∫ p S_e²`.

The three integrability assumptions are exactly those required by the
Mathlib improper-integral theorem, so no unstated boundary term is discarded. -/
theorem entropy_flux_integration_by_parts
    (p : E → ℝ) (c : ℝ) (e : E)
    (hp : Differentiable ℝ p) (hpos : ∀ x, 0 < p x)
    (hFlux : Differentiable ℝ (flux p c e))
    (hIntProduct : Integrable (fun x => (logRelative p c x + 1) * flux p c e x) μ)
    (hIntDerivative : Integrable (fun x => (logRelative p c x + 1) *
        fderiv ℝ (flux p c e) x e) μ)
    (hIntFisher : Integrable (fun x => p x * (relativeScore p c e x)^2) μ) :
    (∫ x, (logRelative p c x + 1) * fderiv ℝ (flux p c e) x e ∂μ) =
      -(∫ x, p x * (relativeScore p c e x)^2 ∂μ) := by
  let f : E → ℝ := fun x => logRelative p c x + 1
  let g : E → ℝ := flux p c e
  have hf (x : E) : DifferentiableAt ℝ f x :=
    (differentiableAt_logRelative p c x (hp x) (hpos x)).add_const 1
  have hderiv (x : E) : fderiv ℝ f x =
      fderiv ℝ (logRelative p c) x := by
    exact ((differentiableAt_logRelative p c x (hp x) (hpos x)).hasFDerivAt.add_const 1).fderiv
  have heq (x : E) : fderiv ℝ f x e * g x =
      p x * (relativeScore p c e x)^2 := by
    rw [hderiv]
    unfold g flux relativeScore
    ring
  have hInt : Integrable (fun x => fderiv ℝ f x e * g x) μ :=
    hIntFisher.congr (ae_of_all _ fun x => (heq x).symm)
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := f) (g := g) (v := e) hInt hIntDerivative hIntProduct
    (fun x _ => hf x) (fun x _ => hFlux x)
  rw [integral_congr_ae (ae_of_all μ heq)] at hibp
  exact hibp

/-- Divergence of the OU flux, expressed in a full finite orthonormal basis. -/
def divFlux (p : E → ℝ) (c : ℝ) (x : E) : ℝ :=
  ∑ i, fderiv ℝ (flux p c (stdOrthonormalBasis ℝ E i)) x
    (stdOrthonormalBasis ℝ E i)

/-- Density of the relative Fisher information; summing squared directional
components in an orthonormal basis is the squared Euclidean norm. -/
def fisherIntegrand (p : E → ℝ) (c : ℝ) (x : E) : ℝ :=
  p x * ∑ i, (relativeScore p c (stdOrthonormalBasis ℝ E i) x)^2

/-- All-dimensional integration-by-parts identity for the divergence of
the OU flux. -/
theorem entropy_divFlux_integration_by_parts
    (p : E → ℝ) (c : ℝ)
    (hp : Differentiable ℝ p) (hpos : ∀ x, 0 < p x)
    (hFlux : ∀ i : Fin (Module.finrank ℝ E),
      Differentiable ℝ (flux p c (stdOrthonormalBasis ℝ E i)))
    (hIntProduct : ∀ i : Fin (Module.finrank ℝ E),
      Integrable (fun x => (logRelative p c x + 1) *
        flux p c (stdOrthonormalBasis ℝ E i) x) μ)
    (hIntDerivative : ∀ i : Fin (Module.finrank ℝ E),
      Integrable (fun x => (logRelative p c x + 1) *
        fderiv ℝ (flux p c (stdOrthonormalBasis ℝ E i)) x
          (stdOrthonormalBasis ℝ E i)) μ)
    (hIntFisher : ∀ i : Fin (Module.finrank ℝ E),
      Integrable (fun x => p x *
        (relativeScore p c (stdOrthonormalBasis ℝ E i) x)^2) μ) :
    (∫ x, (logRelative p c x + 1) * divFlux p c x ∂μ) =
      -(∫ x, fisherIntegrand p c x ∂μ) := by
  unfold divFlux fisherIntegrand
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => hIntDerivative i),
    integral_finsetSum _ (fun i _ => hIntFisher i), ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact entropy_flux_integration_by_parts p c (stdOrthonormalBasis ℝ E i)
    hp hpos (hFlux i) (hIntProduct i) (hIntDerivative i) (hIntFisher i)

omit [μ.IsAddHaarMeasure] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- The entropy-integrand derivative in time, by the scalar product/log
rule; the Gaussian reference term is independent of time. -/
theorem hasDerivAt_entropyIntegrand
    (p pdot : ℝ → E → ℝ) (c t : ℝ) (x : E)
    (hpos : 0 < p t x) (hp : HasDerivAt (fun s => p s x) (pdot t x) t) :
    HasDerivAt (fun s => entropyIntegrand (p s) c x)
      (pdot t x * (logRelative (p t) c x + 1)) t := by
  have hlog := (hp.log hpos.ne').add_const (‖x‖ ^ 2 / 2)
  have h := hp.mul (hlog.add_const c)
  have heq : pdot t x * (Real.log (p t x) + ‖x‖ ^ 2 / 2 + c) +
      p t x * (pdot t x / p t x) =
      pdot t x * (logRelative (p t) c x + 1) := by
    unfold logRelative
    field_simp [hpos.ne']
  rw [heq] at h
  exact h

omit [μ.IsAddHaarMeasure] [InnerProductSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- Differentiate the genuine integral of the relative entropy density in
time. The domination condition is local in time and integrable in space. -/
theorem hasDerivAt_entropyIntegral
    (p pdot : ℝ → E → ℝ) (c t : ℝ) (J : Set ℝ) (hJ : J ∈ 𝓝 t)
    (bound : E → ℝ) (hb : Integrable bound μ)
    (hMeas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (entropyIntegrand (p s) c) μ)
    (hInt : Integrable (entropyIntegrand (p t) c) μ)
    (hDerivMeas : AEStronglyMeasurable
      (fun x => pdot t x * (logRelative (p t) c x + 1)) μ)
    (hDom : ∀ᵐ x ∂μ, ∀ s ∈ J, ‖pdot s x * (logRelative (p s) c x + 1)‖ ≤ bound x)
    (hP : ∀ᵐ x ∂μ, ∀ s ∈ J,
      0 < p s x ∧ HasDerivAt (fun r => p r x) (pdot s x) s) :
    HasDerivAt (fun s => ∫ x, entropyIntegrand (p s) c x ∂μ)
      (∫ x, pdot t x * (logRelative (p t) c x + 1) ∂μ) t := by
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hJ hMeas hInt
    hDerivMeas hDom hb
    (hP.mono fun x hx s hs => hasDerivAt_entropyIntegrand p pdot c s x
      (hx s hs).1 (hx s hs).2)).2

/-- Full multidimensional entropy dissipation at a positive time of an OU
density curve, assuming the indicated PDE and local domination/integrability.
In this form the spatial integration by parts, the relative-score
calculation, and the differentiation of entropy are all Lean-checked. -/
theorem entropy_dissipation_of_ou_pde
    (p pdot : ℝ → E → ℝ) (c t : ℝ) (J : Set ℝ) (hJ : J ∈ 𝓝 t)
    (bound : E → ℝ) (hb : Integrable bound μ)
    (hMeas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (entropyIntegrand (p s) c) μ)
    (hInt : Integrable (entropyIntegrand (p t) c) μ)
    (hDerivMeas : AEStronglyMeasurable
      (fun x => pdot t x * (logRelative (p t) c x + 1)) μ)
    (hDom : ∀ᵐ x ∂μ, ∀ s ∈ J, ‖pdot s x * (logRelative (p s) c x + 1)‖ ≤ bound x)
    (hP : ∀ᵐ x ∂μ, ∀ s ∈ J,
      0 < p s x ∧ HasDerivAt (fun r => p r x) (pdot s x) s)
    (hPDE : ∀ x, pdot t x = divFlux (p t) c x)
    (hp : Differentiable ℝ (p t)) (hpos : ∀ x, 0 < p t x)
    (hFlux : ∀ i : Fin (Module.finrank ℝ E),
      Differentiable ℝ (flux (p t) c (stdOrthonormalBasis ℝ E i)))
    (hIntProduct : ∀ i : Fin (Module.finrank ℝ E),
      Integrable (fun x => (logRelative (p t) c x + 1) *
        flux (p t) c (stdOrthonormalBasis ℝ E i) x) μ)
    (hIntDerivative : ∀ i : Fin (Module.finrank ℝ E),
      Integrable (fun x => (logRelative (p t) c x + 1) *
        fderiv ℝ (flux (p t) c (stdOrthonormalBasis ℝ E i)) x
          (stdOrthonormalBasis ℝ E i)) μ)
    (hIntFisher : ∀ i : Fin (Module.finrank ℝ E),
      Integrable (fun x => p t x *
        (relativeScore (p t) c (stdOrthonormalBasis ℝ E i) x)^2) μ) :
    HasDerivAt (fun s => ∫ x, entropyIntegrand (p s) c x ∂μ)
      (-(∫ x, fisherIntegrand (p t) c x ∂μ)) t := by
  have hd := hasDerivAt_entropyIntegral p pdot c t J hJ bound hb hMeas hInt hDerivMeas hDom hP
  have heq :
      (∫ x, pdot t x * (logRelative (p t) c x + 1) ∂μ) =
      -(∫ x, fisherIntegrand (p t) c x ∂μ) := by
    calc
      _ = ∫ x, (logRelative (p t) c x + 1) * divFlux (p t) c x ∂μ :=
        integral_congr_ae (ae_of_all μ fun x => by rw [hPDE x, mul_comm])
      _ = _ := entropy_divFlux_integration_by_parts (p t) c hp hpos hFlux
        hIntProduct hIntDerivative hIntFisher
  rw [heq] at hd
  exact hd

end GaussianZ.V11.Dissipation
