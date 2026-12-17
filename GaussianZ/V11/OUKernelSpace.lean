import GaussianZ.V11.ScoreChannel
import GaussianZ.V11.Dissipation
import Mathlib.Tactic

/-! The spatial divergence in the OU equation for a single Gaussian
transition density. Together with the time derivative this supplies the
actual Gaussian Fokker–Planck equation before mixing. -/

noncomputable section
open MeasureTheory GaussianZ.V11.Score
open scoped RealInnerProductSpace
namespace GaussianZ.V11.Dissipation

/-- The normalized Gaussian transition density. -/
def transitionDensity {n : ℕ} (v s : ℝ) (y x : Block n) : ℝ :=
  gaussianNormFactor n v * weight v s y x

lemma transitionDensity_pos {n : ℕ} (v s : ℝ) (y x : Block n) :
    0 < transitionDensity v s y x :=
  mul_pos (gaussianNormFactor_pos n v) (weight_pos v s y x)

theorem hasFDerivAt_transitionDensity {n : ℕ} (v s : ℝ) (y x : Block n) :
    HasFDerivAt (fun y' => transitionDensity v s y' x)
      ((-transitionDensity v s y x / v) • innerSL ℝ (y - s • x)) y := by
  have h := (hasFDerivAt_weight v s y x).const_mul (gaussianNormFactor n v)
  have heq : gaussianNormFactor n v • weightDeriv v s y x =
      (-transitionDensity v s y x / v) • innerSL ℝ (y-s • x) := by
    unfold weightDeriv transitionDensity
    rw [smul_smul]
    congr 1
    ring
  rw [heq] at h
  exact h

/-- The relative score times the density, for one Gaussian kernel. -/
theorem transition_flux {n : ℕ} (v s c : ℝ) (e y x : Block n) :
    flux (fun y' => transitionDensity v s y' x) c e y =
      transitionDensity v s y x * (⟪y,e⟫ - ⟪y-s • x,e⟫ / v) := by
  unfold flux
  rw [relativeScore_apply _ _ _ _
    (hasFDerivAt_transitionDensity v s y x).differentiableAt
    (transitionDensity_pos v s y x)]
  rw [(hasFDerivAt_transitionDensity v s y x).fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  have h := (transitionDensity_pos v s y x).ne'
  field_simp [h]; ring

/-- Fréchet derivative of a normalized transition-density flux. -/
def transitionFluxDeriv {n : ℕ} (v s : ℝ) (e y x : Block n) : Block n →L[ℝ] ℝ :=
  transitionDensity v s y x • (innerSL ℝ e - (1/v : ℝ) • innerSL ℝ e) +
    (⟪y,e⟫ - ⟪y-s • x,e⟫ / v) •
      (-transitionDensity v s y x/v) • innerSL ℝ (y-s • x)

/-- Differentiate the Gaussian flux in space. -/
theorem hasFDerivAt_transition_flux {n : ℕ} (v s c : ℝ) (e y x : Block n) :
    HasFDerivAt (flux (fun y' => transitionDensity v s y' x) c e)
      (transitionFluxDeriv v s e y x) y := by
  have h := hasFDerivAt_transitionDensity v s y x
  have hi : HasFDerivAt (fun z : Block n => ⟪z,e⟫) (innerSL ℝ e) y := by
    have h' := (innerSL ℝ e).hasFDerivAt (x := y)
    have heq : (fun z : Block n => ⟪z,e⟫) = (innerSL ℝ e) := by
      funext z
      exact real_inner_comm e z
    rw [heq]
    exact h'
  have hi' := hi.sub_const (⟪s • x,e⟫)
  have hshift : (fun z : Block n => ⟪z,e⟫ - ⟪s • x,e⟫) =
      (fun z => ⟪z-s • x,e⟫) := by
    funext z
    rw [inner_sub_left]
  rw [hshift] at hi'
  have hg' := hi.sub (hi'.const_mul (1/v : ℝ))
  have hgEq : (fun z : Block n => ⟪z,e⟫ - (1/v) * ⟪z-s • x,e⟫) =
      (fun z => ⟪z,e⟫ - ⟪z-s • x,e⟫ / v) := by
    funext z
    ring
  change HasFDerivAt (fun z : Block n => ⟪z,e⟫ - (1/v) * ⟪z-s • x,e⟫) _ y at hg'
  rw [hgEq] at hg'
  have hf := h.mul hg'
  have hfEq : (fun z => transitionDensity v s z x *
      (⟪z,e⟫ - ⟪z-s • x,e⟫ / v)) = flux (fun z => transitionDensity v s z x) c e := by
    funext z
    exact (transition_flux v s c e z x).symm
  change HasFDerivAt (fun z => transitionDensity v s z x *
      (⟪z,e⟫ - ⟪z-s • x,e⟫ / v)) _ y at hf
  rw [hfEq] at hf
  exact hf

/-- Evaluate the Gaussian flux derivative in the selected direction. -/
theorem transition_flux_derivative {n : ℕ} (v s c : ℝ) (e y x : Block n) :
    fderiv ℝ (flux (fun y' => transitionDensity v s y' x) c e) y e =
      transitionDensity v s y x * (⟪y-s • x,e⟫^2 / v^2 -
        (⟪y-s • x,e⟫ * ⟪y,e⟫) / v + (1-1/v)*‖e‖^2) := by
  rw [(hasFDerivAt_transition_flux v s c e y x).fderiv]
  simp [transitionFluxDeriv, inner_sub_left, real_inner_smul_left]
  ring

/-- The divergence is the sum of those directional derivatives in a full
orthonormal basis, calculated explicitly. -/
theorem transition_divFlux {n : ℕ} (v s c : ℝ) (y x : Block n) :
    divFlux (fun y' => transitionDensity v s y' x) c y =
      transitionDensity v s y x * (‖y-s • x‖^2 / v^2 -
        ⟪y-s • x,y⟫ / v + (1-1/v)*(n : ℝ)) := by
  let b := stdOrthonormalBasis ℝ (Block n)
  have h1 := b.sum_sq_inner_left (y-s • x)
  have h2 := b.sum_inner_mul_inner (y-s • x) y
  have h2' : ∑ i, ⟪y-s • x,b i⟫ * ⟪y,b i⟫ = ⟪y-s • x,y⟫ := by
    simpa only [real_inner_comm y] using h2
  have h3 : ∑ i, ‖b i‖ ^ 2 = (n : ℝ) := by
    simp [b]
  unfold divFlux
  change (∑ i, fderiv ℝ (flux (fun y' => transitionDensity v s y' x) c (b i)) y
      (b i)) = _
  simp_rw [transition_flux_derivative]
  rw [← Finset.mul_sum]
  congr 1
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
    ← Finset.mul_sum]
  rw [h1,h2',h3]

/-- The divergence coefficient in the preceding result agrees with the
temporal derivative coefficient when \`s²+v=1\`, as in the OU channel. -/
theorem transition_divFlux_ou {n : ℕ} (v s c : ℝ) (hv : 0 < v)
    (hsv : s^2 + v = 1) (y x : Block n) :
    divFlux (fun y' => transitionDensity v s y' x) c y =
      transitionDensity v s y x *
        (-(n:ℝ)*s^2/v - (s/v)*⟪y-s • x,x⟫ + s^2*‖y-s • x‖^2/v^2) := by
  rw [transition_divFlux]
  congr 1
  have heq : ⟪y-s • x,y⟫ = ‖y-s • x‖^2 + s*⟪y-s • x,x⟫ := by
    calc
      _ = ⟪y-s • x,(y-s • x)+s • x⟫ := by rw [sub_add_cancel]
      _ = _ := by rw [inner_add_right, real_inner_self_eq_norm_sq, real_inner_smul_right]
  rw [heq, show s^2 = 1-v by linarith]
  field_simp [hv.ne']
  ring

end GaussianZ.V11.Dissipation
