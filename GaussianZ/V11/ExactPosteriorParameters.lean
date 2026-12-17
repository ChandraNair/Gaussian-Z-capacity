import GaussianZ.V11.Parameters

/-!
# Exact generalized intermediate-receiver comparison

The original posterior interpolation used the sufficient estimate
`ℓ/(v-u²) ≤ 8ℓ+8N`. The extension keeps the optimized coefficient exactly:
the quadratic intermediate condition itself makes the interpolating mixture
width no larger than the reference width.

This module proves the exact parameter assertion; it has no probabilistic
assumptions and does not depend on the physical reference structure.
-/
noncomputable section

namespace GaussianZ.V11.ExactPosterior

/-- The generalized intermediate condition stated in the extension. The
parameter `α` equals `N/ℓ` in the Gaussian channel. -/
def IntermediateCondition (ℓ W θ α : ℝ) : Prop :=
  4 * α * (ℓ * (1-θ)^2 + W*θ) ≤ (1-θ) * (W-4*ℓ)

/-- The exact optimized interpolation coefficient is positive and gives a
mixture width at most W. The proof uses *only* the generalized intermediate
condition, not the older sufficient threshold. -/
theorem exact_width_of_intermediate (ℓ W θ α r u v : ℝ)
    (hℓ : 0 < ℓ) (hW : 0 < W)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hα : 0 ≤ α)
    (hr : r = (1+θ)/(2*(1+α*(1-θ))))
    (hu : u = (r-θ)/(1-θ))
    (hv : v = u-α*r^2/(1-θ))
    (hcond : IntermediateCondition ℓ W θ α) :
    0 < v-u^2 ∧ ℓ/(v-u^2) ≤ W := by
  have hθden : 0 < 1-θ := sub_pos.mpr hθ1
  have hden : 0 < 4*(1+α*(1-θ)) := by positivity
  have hcross : 4*ℓ*(1-θ)*(1+α*(1-θ)) ≤ W*((1-θ)-4*α*θ) := by
    unfold IntermediateCondition at hcond
    nlinarith only [hcond]
  have hcancel :
      (1-4*α*θ/(1-θ))*W*(1-θ) = W*((1-θ)-4*α*θ) := by
    field_simp [hθden.ne']
  have hquot : ℓ/W ≤ (1-4*α*θ/(1-θ))/(4*(1+α*(1-θ))) := by
    apply (div_le_div_iff₀ hW hden).2
    apply (mul_le_mul_iff_right₀ hθden).1
    calc
      (1-θ)*(ℓ*(4*(1+α*(1-θ)))) =
          4*ℓ*(1-θ)*(1+α*(1-θ)) := by ring
      _ ≤ W*((1-θ)-4*α*θ) := hcross
      _ = (1-θ)*((1-4*α*θ/(1-θ))*W) := by
        rw [← hcancel]
        ring
  rw [← Parameters.posterior_optimal_coefficient θ α r u v hθ1 hα hr hu hv] at hquot
  have hres : 0 < v-u^2 := (div_pos hℓ hW).trans_le hquot
  refine ⟨hres, (div_le_iff₀ hres).2 ?_⟩
  have h := (div_le_iff₀ hW).1 hquot
  simpa only [mul_comm] using h

/-- The generalized condition is equivalent to positivity and admissibility
of the exact optimized mixture width. This is a parameter equivalence, not
a claim of necessity for the physical information inequality itself. -/
theorem intermediate_iff_exact_width (ℓ W θ α r u v : ℝ)
    (hℓ : 0 < ℓ) (hW : 0 < W)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hα : 0 ≤ α)
    (hr : r = (1+θ)/(2*(1+α*(1-θ))))
    (hu : u = (r-θ)/(1-θ))
    (hv : v = u-α*r^2/(1-θ)) :
    IntermediateCondition ℓ W θ α ↔ 0 < v-u^2 ∧ ℓ/(v-u^2) ≤ W := by
  refine ⟨exact_width_of_intermediate ℓ W θ α r u v hℓ hW hθ0 hθ1 hα hr hu hv, ?_⟩
  rintro ⟨hres,hWidth⟩
  have hθden : 0 < 1-θ := sub_pos.mpr hθ1
  have hden : 0 < 4*(1+α*(1-θ)) := by positivity
  have hquot : ℓ/W ≤ v-u^2 := by
    apply (div_le_iff₀ hW).2
    have h := (div_le_iff₀ hres).1 hWidth
    simpa only [mul_comm] using h
  rw [Parameters.posterior_optimal_coefficient θ α r u v hθ1 hα hr hu hv] at hquot
  have hmul := mul_le_mul_of_nonneg_right
    ((div_le_div_iff₀ hW hden).1 hquot) hθden.le
  have hcancel :
      (1-4*α*θ/(1-θ))*W*(1-θ) = W*((1-θ)-4*α*θ) := by
    field_simp [hθden.ne']
  rw [hcancel] at hmul
  unfold IntermediateCondition
  nlinarith only [hmul]

/-- The interpolation coefficient is maximized at the specified r. This
verifies the exact one-variable quadratic optimization, not merely that
the proposed r is feasible. -/
theorem coefficient_le_optimized (θ α r u v : ℝ)
    (hθ : θ < 1) (hα : 0 ≤ α)
    (hu : u = (r-θ)/(1-θ))
    (hv : v = u-α*r^2/(1-θ)) :
    v-u^2 ≤ (1-4*α*θ/(1-θ))/(4*(1+α*(1-θ))) := by
  have hθden : 0 < 1-θ := sub_pos.mpr hθ
  have hA : 0 < 1+α*(1-θ) := by positivity
  rw [Parameters.posterior_quadratic_identity θ α r u v hθ hu hv]
  apply (div_le_iff₀ (by positivity : 0 < (1-θ)^2)).2
  have heq :
      ((1-4*α*θ/(1-θ))/(4*(1+α*(1-θ))))*(1-θ)^2 -
        (-(1+α*(1-θ))*r^2+(1+θ)*r-θ) =
      (1+α*(1-θ))*(r-(1+θ)/(2*(1+α*(1-θ))))^2 := by
    field_simp [hθden.ne', hA.ne']; ring
  linarith only [heq, mul_nonneg hA.le
    (sq_nonneg (r-(1+θ)/(2*(1+α*(1-θ)))))]

/-- Existence of any feasible interpolation coefficients is equivalent
to the exact generalized intermediate condition. -/
theorem intermediate_iff_exists_width (ℓ W θ α : ℝ)
    (hℓ : 0 < ℓ) (hW : 0 < W)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hα : 0 ≤ α) :
    IntermediateCondition ℓ W θ α ↔
      ∃ r u v : ℝ, u = (r-θ)/(1-θ) ∧ v = u-α*r^2/(1-θ) ∧
        0 < v-u^2 ∧ ℓ/(v-u^2) ≤ W := by
  let r₀ : ℝ := (1+θ)/(2*(1+α*(1-θ)))
  let u₀ : ℝ := (r₀-θ)/(1-θ)
  let v₀ : ℝ := u₀-α*r₀^2/(1-θ)
  constructor
  · intro hc
    obtain ⟨hres,hWidth⟩ := exact_width_of_intermediate ℓ W θ α r₀ u₀ v₀
      hℓ hW hθ0 hθ1 hα rfl rfl rfl hc
    exact ⟨r₀,u₀,v₀,rfl,rfl,hres,hWidth⟩
  · rintro ⟨r,u,v,hu,hv,hres,hWidth⟩
    have hQ : ℓ/W ≤ v-u^2 := by
      have h := (div_le_iff₀ hres).1 hWidth
      exact (div_le_iff₀ hW).2 (by simpa only [mul_comm] using h)
    have ho := (hQ.trans (coefficient_le_optimized θ α r u v hθ1 hα hu hv))
    rw [← Parameters.posterior_optimal_coefficient θ α r₀ u₀ v₀ hθ1 hα rfl rfl rfl] at ho
    have hp : 0 < v₀-u₀^2 := (div_pos hℓ hW).trans_le ho
    have hw : ℓ/(v₀-u₀^2) ≤ W :=
      (div_le_iff₀ hp).2 (by
        have h := (div_le_iff₀ hW).1 ho
        simpa only [mul_comm] using h)
    exact (intermediate_iff_exact_width ℓ W θ α r₀ u₀ v₀
      hℓ hW hθ0 hθ1 hα rfl rfl rfl).2 ⟨hp,hw⟩

end GaussianZ.V11.ExactPosterior
