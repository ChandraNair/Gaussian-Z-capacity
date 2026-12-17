import GaussianZ.V11.Rotation
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.Basic

/-! # Contraction from the rotation Fisher estimate

The attenuation parameter z is used throughout. The score contraction says
I(z)/z is increasing. We only need entropy dissipation for 0<z<1,
continuity at zero, and ordinary data processing at z=1. No KL lower
semicontinuity as z→1 is necessary for the final bound. -/
noncomputable section
open Set Filter Topology
namespace GaussianZ.V11.Rotation

/-- The mean-value inequality for entropy as a function of attenuation. -/
theorem ou_slope_upper (D I : ℝ → ℝ)
    (hcont : ContinuousOn D (Ico (0:ℝ) 1))
    (hderiv : ∀ z ∈ Ioo (0:ℝ) 1, HasDerivAt D (I z/(2*z)) z)
    (hmono : ∀ z w, 0 < z → z ≤ w → w < 1 → I z/z ≤ I w/w)
    (l r : ℝ) (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r < 1) :
    D r-D l ≤ (r-l)*(I r/(2*r)) := by
  let c := I r/(2*r)
  let g := fun x => D x - c*x
  have hg : ContinuousOn g (Icc l r) :=
    (hcont.mono (fun x hx => ⟨hl.trans hx.1, hx.2.trans_lt hr⟩)).sub (continuous_const.mul continuous_id).continuousOn
  have hg' : ∀ x ∈ interior (Icc l r), HasDerivWithinAt g (I x/(2*x)-c) (interior (Icc l r)) x := by
    intro x hx
    rw [interior_Icc] at hx
    exact ((hderiv x ⟨hl.trans_lt hx.1,hx.2.trans hr⟩).sub
      ((hasDerivAt_id x).const_mul c)).hasDerivWithinAt.congr_deriv (by simp)
  have hneg : ∀ x ∈ interior (Icc l r), I x/(2*x)-c ≤ 0 := by
    intro x hx
    rw [interior_Icc] at hx
    have hh := hmono x r (hl.trans_lt hx.1) hx.2.le hr
    dsimp [c]
    rw [show I x/(2*x) = (I x/x)/2 by ring,
        show I r/(2*r) = (I r/r)/2 by ring]
    linarith
  have hh := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc l r) hg hg' hneg
  have h := hh (show l ∈ Icc l r from ⟨le_rfl,hlr⟩) (show r ∈ Icc l r from ⟨hlr,le_rfl⟩) hlr
  dsimp [g,c] at h
  linarith

/-- The strengthened LSI at every positive smoothed attenuation, using
rotation and the conditional subgaussian Fisher estimate. -/
theorem improved_lsi_at_attenuation (D I J : ℝ → ℝ)
    (hD0 : D 0 = 0) (hcont : ContinuousOn D (Ico (0:ℝ) 1))
    (hderiv : ∀ z ∈ Ioo (0:ℝ) 1, HasDerivAt D (I z/(2*z)) z)
    (hmono : ∀ z w, 0 < z → z ≤ w → w < 1 → I z/z ≤ I w/w)
    (hrot : ∀ z ∈ Ioo (0:ℝ) 1, D z = 2*D (z/2)+J z)
    (hinfo : ∀ z ∈ Ioo (0:ℝ) 1, I (z/2) ≤ 9*J z)
    (z : ℝ) (hz : z ∈ Ioo (0:ℝ) 1) : (22/10:ℝ)*D z ≤ I z := by
  have hzhalf : 0 < z/2 := by positivity [hz.1]
  have h₁ := ou_slope_upper D I hcont hderiv hmono 0 (z/2) le_rfl hzhalf.le (by linarith [hz.2])
  have h₂ := ou_slope_upper D I hcont hderiv hmono (z/2) z hzhalf.le (by linarith [hz.1]) hz.2
  rw [hD0,sub_zero] at h₁
  have he₁ : (z/2-0)*(I (z/2)/(2*(z/2))) = I (z/2)/2 := by
    field_simp [ne_of_gt hz.1]
    ring
  have he₂ : (z-z/2)*(I z/(2*z)) = I z/4 := by
    field_simp [ne_of_gt hz.1]
    ring
  rw [he₁] at h₁
  rw [he₂] at h₂
  have hdeficit : J z ≤ I z/2-D z := by linarith [hrot z hz]
  have h := improved_lsi_of_rotation 8 (D z) (D (z/2)) (J z) (I z) (I (z/2))
    (by norm_num) (hrot z hz) hdeficit (by linarith) (by norm_num; exact hinfo z hz)
  norm_num at h ⊢
  exact h

/-- Integrating the strengthened differential inequality is equivalent to
monotonicity of z^(-p) D(z). -/
theorem ou_scaled_monotone (D I : ℝ → ℝ) (p : ℝ)
    (hderiv : ∀ z ∈ Ioo (0:ℝ) 1, HasDerivAt D (I z/(2*z)) z)
    (hlsi : ∀ z ∈ Ioo (0:ℝ) 1, 2*p*D z ≤ I z)
    (z w : ℝ) (hz : 0 < z) (hzw : z ≤ w) (hw : w < 1) :
    z^(-p)*D z ≤ w^(-p)*D w := by
  let g := fun x => x^(-p)*D x
  have hg' (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
      HasDerivAt g (x^(-p-1)*(I x/2-p*D x)) x := by
    have hr := Real.hasDerivAt_rpow_const (x:=x) (p:= -p) (Or.inl hx.1.ne')
    have h := hr.mul (hderiv x hx)
    have hrpow : x^(-p) = x^(-p-1)*x := by
      calc
        _ = x^((-p-1)+1) := by congr 1; ring
        _ = _ := by rw [Real.rpow_add hx.1, Real.rpow_one]
    have he : -p*x^(-p-1)*D x + x^(-p)*(I x/(2*x)) = x^(-p-1)*(I x/2-p*D x) := by
      rw [hrpow]
      field_simp [hx.1.ne']
      ring
    rw [he] at h
    exact h
  have hcont : ContinuousOn g (Icc z w) := by
    intro x hx
    exact (hg' x ⟨hz.trans_le hx.1,hx.2.trans_lt hw⟩).continuousAt.continuousWithinAt
  have hnonneg : ∀ x ∈ interior (Icc z w), 0 ≤ x^(-p-1)*(I x/2-p*D x) := by
    intro x hx
    rw [interior_Icc] at hx
    apply mul_nonneg (Real.rpow_nonneg (lt_trans hz hx.1).le _)
    linarith [hlsi x ⟨lt_trans hz hx.1,hx.2.trans hw⟩]
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc z w) hcont
    (fun x hx => by
      have hx' : x ∈ Ioo z w := by simpa only [interior_Icc] using hx
      exact (hg' x ⟨lt_trans hz hx'.1,hx'.2.trans hw⟩).hasDerivWithinAt) hnonneg
  exact hmono ⟨le_rfl,hzw⟩ ⟨hzw,le_rfl⟩ hzw

/-- Use data processing at the endpoint, rather than requiring continuity of
relative entropy at z=1. -/
theorem ou_contraction_of_fisher_calculus (D I J : ℝ → ℝ) (D_H : ℝ)
    (hD0 : D 0 = 0) (hcont : ContinuousOn D (Ico (0:ℝ) 1))
    (hderiv : ∀ z ∈ Ioo (0:ℝ) 1, HasDerivAt D (I z/(2*z)) z)
    (hmono : ∀ z w, 0 < z → z ≤ w → w < 1 → I z/z ≤ I w/w)
    (hrot : ∀ z ∈ Ioo (0:ℝ) 1, D z = 2*D (z/2)+J z)
    (hinfo : ∀ z ∈ Ioo (0:ℝ) 1, I (z/2) ≤ 9*J z)
    (hD_le : ∀ z ∈ Ioo (0:ℝ) 1, D z ≤ D_H)
    (z : ℝ) (hz : z ∈ Ioo (0:ℝ) 1) :
    D z ≤ z^((11:ℝ)/10)*D_H := by
  let p : ℝ := 11/10
  have hlsi (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : 2*p*D x ≤ I x := by
    have h := improved_lsi_at_attenuation D I J hD0 hcont hderiv hmono hrot hinfo x hx
    dsimp [p]
    linarith
  have hBound (w : ℝ) (hw : w ∈ Ioo z 1) : z^(-p)*D z ≤ w^(-p)*D_H :=
    (ou_scaled_monotone D I p hderiv hlsi z w hz.1 hw.1.le hw.2).trans
      (mul_le_mul_of_nonneg_left (hD_le w ⟨hz.1.trans hw.1,hw.2⟩)
        (Real.rpow_nonneg (hz.1.trans hw.1).le _))
  have hfilter : NeBot (𝓝[Ioo z 1] (1:ℝ)) := by
    rw [← mem_closure_iff_nhdsWithin_neBot]
    rw [closure_Ioo hz.2.ne]
    exact ⟨hz.2.le,le_rfl⟩
  let _ := hfilter
  have hlim : Tendsto (fun w : ℝ => w^(-p)*D_H) (𝓝[Ioo z 1] (1:ℝ)) (𝓝 D_H) := by
    have hc : ContinuousAt (fun w : ℝ => w^(-p)*D_H) 1 :=
      (Real.continuousAt_rpow_const 1 (-p) (Or.inl one_ne_zero)).mul continuousAt_const
    have hh := hc.continuousWithinAt (s := Ioo z 1)
    simpa [ContinuousWithinAt] using hh
  have hle : z^(-p)*D z ≤ D_H :=
    ge_of_tendsto hlim (eventually_nhdsWithin_of_forall hBound)
  have hp : 0 < z^p := Real.rpow_pos_of_pos hz.1 _
  have h := mul_le_mul_of_nonneg_left hle hp.le
  rw [← mul_assoc, ← Real.rpow_add hz.1, add_neg_cancel, Real.rpow_zero, one_mul] at h
  exact h

end GaussianZ.V11.Rotation
