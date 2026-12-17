import Mathlib

-- Author's file, installed unchanged except for this linter switch: several proofs use
-- lemma names that Mathlib has since deprecated.  The mathematics is untouched.
set_option linter.deprecated false

namespace SharpDSBS

noncomputable section

open Set

theorem tanh_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x := by
  rw [Real.tanh_eq]
  apply div_nonneg _ (by positivity)
  have : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
  linarith

theorem hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have h : HasDerivAt (fun y => Real.sinh y / Real.cosh y)
      ((Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2) x :=
    (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  have hkey : (1 - Real.tanh x ^ 2)
      = (Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_pow]
    have hring : Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x
        = Real.cosh x ^ 2 - Real.sinh x ^ 2 := by ring
    rw [hring]
    field_simp
  rw [hkey, show Real.tanh = fun y => Real.sinh y / Real.cosh y from funext Real.tanh_eq_sinh_div_cosh]
  exact h

theorem tanh_sub_tanh (a b : ℝ) :
    Real.tanh b - Real.tanh a = Real.sinh (b - a) / (Real.cosh a * Real.cosh b) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_sub]
  field_simp

theorem tanh_lt_tanh {a b : ℝ} (h : a < b) : Real.tanh a < Real.tanh b := by
  have key := tanh_sub_tanh a b
  have hpos : 0 < Real.sinh (b - a) / (Real.cosh a * Real.cosh b) := by
    apply div_pos _ (by positivity)
    exact Real.sinh_pos_iff.mpr (by linarith)
  linarith

theorem tanh_le_tanh {a b : ℝ} (h : a ≤ b) : Real.tanh a ≤ Real.tanh b := by
  rcases lt_or_eq_of_le h with h' | h'
  · exact le_of_lt (tanh_lt_tanh h')
  · rw [h']

theorem tanh_add_tanh (a b : ℝ) :
    Real.tanh (a + b) = (Real.tanh a + Real.tanh b) / (1 + Real.tanh a * Real.tanh b) := by
  have hden : Real.cosh (a + b) ≠ 0 := (Real.cosh_pos _).ne'
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_add, Real.cosh_add, Real.tanh_eq_sinh_div_cosh,
    Real.tanh_eq_sinh_div_cosh]
  have hca := (Real.cosh_pos a).ne'
  have hcb := (Real.cosh_pos b).ne'
  field_simp

theorem tanh_div_antitone : AntitoneOn (fun y : ℝ => Real.tanh y / y) (Set.Ioi 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) ?_ ?_ ?_
  · rw [show Real.tanh = fun y => Real.sinh y / Real.cosh y from funext Real.tanh_eq_sinh_div_cosh]
    exact (Real.continuous_sinh.div Real.continuous_cosh (fun x => (Real.cosh_pos x).ne')).continuousOn
      |>.div continuousOn_id (fun x hx => ne_of_gt hx)
  · intro x hx
    exact ((hasDerivAt_tanh x).div (hasDerivAt_id x) (ne_of_gt (by simpa using hx))).differentiableAt
      |>.differentiableWithinAt
  · intro x hx
    have hx0 : 0 < x := by simpa using hx
    have hsq : Real.tanh x ^ 2 < 1 := Real.tanh_sq_lt_one x
    have h1 : 0 < 1 - Real.tanh x ^ 2 := by linarith
    have hderiv : deriv (fun y : ℝ => Real.tanh y / y) x =
        (((1 - Real.tanh x ^ 2) * x - Real.tanh x * 1) / x ^ 2) :=
      ((hasDerivAt_tanh x).div (hasDerivAt_id x) (ne_of_gt hx0)).deriv
    rw [hderiv]
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    have hprod : Real.tanh x / (1 - Real.tanh x ^ 2) = Real.sinh x * Real.cosh x := by
      rw [Real.tanh_eq_sinh_div_cosh]
      field_simp
      exact (Real.cosh_sq_sub_sinh_sq x).symm.trans (by ring)
    have hsinh : x ≤ Real.sinh (2 * x) / 2 := by
      have h2 : 2 * x ≤ Real.sinh (2 * x) := Real.self_le_sinh_iff.mpr (by linarith)
      linarith
    have hexp : Real.sinh (2 * x) / 2 = Real.sinh x * Real.cosh x := by
      rw [Real.sinh_two_mul]; ring
    have hxle : x ≤ Real.tanh x / (1 - Real.tanh x ^ 2) := by rw [hprod, ← hexp]; linarith
    have hstep := mul_le_mul_of_nonneg_right hxle (le_of_lt h1)
    rw [div_mul_cancel₀ _ h1.ne'] at hstep
    nlinarith

theorem tanh_mul_le_tanh (θ y : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hy : 0 ≤ y) :
    θ * Real.tanh y ≤ Real.tanh (θ * y) := by
  have hy' : 0 ≤ θ * y := mul_nonneg hθ0 hy
  rcases eq_or_lt_of_le hθ0 with h | h
  · rw [← h]; simp
  rcases eq_or_lt_of_le hy' with h0 | h0
  · have hy0 : y = 0 := by
      rcases mul_eq_zero.mp h0.symm with h' | h'
      · exact absurd h' (ne_of_gt h)
      · exact h'
    rw [hy0, Real.tanh_zero, mul_zero, Real.tanh_zero]
  have hy0 : y ≠ 0 := by rintro rfl; simp at h0
  have hmono : θ * y ≤ y := by nlinarith
  have key := tanh_div_antitone h0 (lt_of_lt_of_le h0 hmono : y ∈ Set.Ioi 0) hmono
  calc θ * Real.tanh y = (θ * y) * (Real.tanh y / y) := by field_simp
    _ ≤ (θ * y) * (Real.tanh (θ * y) / (θ * y)) := by
        exact mul_le_mul_of_nonneg_left key (le_of_lt h0)
    _ = Real.tanh (θ * y) := by
        rw [mul_div_cancel₀ _ (ne_of_gt h0)]

/-! ## artanh -/

theorem hasDerivAt_artanh {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    HasDerivAt Real.artanh (1 / (1 - x ^ 2)) x := by
  have htanh : HasDerivAt Real.tanh (1 - Real.tanh (Real.artanh x) ^ 2) (Real.artanh x) :=
    hasDerivAt_tanh _
  rw [Real.tanh_artanh hx] at htanh
  have hlt : x ^ 2 < 1 := by nlinarith [hx.1, hx.2]
  have hne : (1 - x ^ 2) ≠ 0 := by intro h; linarith
  have hev : ∀ᶠ (y : ℝ) in nhds x, Real.tanh (Real.artanh y) = y := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using Real.tanh_artanh hy
  have hcont : ContinuousAt Real.artanh x := by
    have heq : Real.artanh =ᶠ[nhds x] fun y => 1 / 2 * Real.log ((1 + y) / (1 - y)) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using
        Real.artanh_eq_half_log (Set.Ioo_subset_Icc_self hy)
    have hfrac : ContinuousAt (fun y : ℝ => (1 + y) / (1 - y)) x := by
      have h1 : ContinuousAt (fun y : ℝ => 1 + y) x :=
        continuous_const.continuousAt.add continuous_id.continuousAt
      have h2 : ContinuousAt (fun y : ℝ => 1 - y) x :=
        continuous_const.continuousAt.sub continuous_id.continuousAt
      exact h1.div h2 (by linarith [hx.2])
    have hne1 : (1 + x) / (1 - x) ≠ 0 := div_ne_zero (by linarith [hx.1]) (by linarith [hx.2])
    have hc : ContinuousAt (fun y : ℝ => 1 / 2 * Real.log ((1 + y) / (1 - y))) x :=
      ContinuousAt.const_mul (hfrac.log hne1) _
    exact hc.congr heq.symm
  have h := HasDerivAt.of_local_left_inverse hcont htanh hne hev
  simpa [one_div] using h

/-- `artanh (ρ t) ≤ ρ artanh t`: `artanh` is "sub-multiplicative" under scaling. -/
theorem artanh_mul_le (ρ t : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Real.artanh (ρ * t) ≤ ρ * Real.artanh t := by
  have hA : 0 ≤ Real.artanh t := Real.artanh_nonneg ht0
  have h1 : ρ * Real.tanh (Real.artanh t) ≤ Real.tanh (ρ * Real.artanh t) :=
    tanh_mul_le_tanh ρ (Real.artanh t) hρ0 hρ1 hA
  rw [Real.tanh_artanh ⟨by linarith, ht1⟩] at h1
  have h2 : Real.artanh (ρ * t) ≤ Real.artanh (Real.tanh (ρ * Real.artanh t)) := by
    apply Real.artanh_le_artanh (by nlinarith [mul_nonneg hρ0 ht0]) (Real.tanh_lt_one _) h1
  rwa [Real.artanh_tanh] at h2

/-! ## The hyperbolic substitution -/

/-- `ψ_r(t) = ((1+t)^r + (1-t)^r)/2`. -/
def psi (r t : ℝ) : ℝ := ((1 + t) ^ r + (1 - t) ^ r) / 2

/-- `Λ_r(s) = log(cosh (r s))/r - log(cosh s)`. -/
def Lam (r s : ℝ) : ℝ := Real.log (Real.cosh (r * s)) / r - Real.log (Real.cosh s)

theorem one_add_tanh (u : ℝ) : 1 + Real.tanh u = Real.exp u / Real.cosh u := by
  rw [Real.tanh_eq_sinh_div_cosh, ← Real.cosh_add_sinh]
  field_simp

theorem one_sub_tanh (u : ℝ) : 1 - Real.tanh u = Real.exp (-u) / Real.cosh u := by
  rw [Real.tanh_eq_sinh_div_cosh, ← Real.cosh_sub_sinh]
  field_simp

theorem psi_tanh {r : ℝ} (hr : 0 < r) (u : ℝ) :
    psi r (Real.tanh u) = Real.cosh (r * u) / Real.cosh u ^ r := by
  unfold psi
  rw [one_add_tanh, one_sub_tanh]
  have hcu : (0:ℝ) < Real.cosh u := Real.cosh_pos u
  have e1 : Real.exp u ^ r = Real.exp (u * r) := (Real.exp_mul u r).symm
  have e2 : Real.exp (-u) ^ r = Real.exp (-(u * r)) := by
    rw [← Real.exp_mul]; congr 1; ring
  rw [Real.div_rpow (Real.exp_pos u).le hcu.le, Real.div_rpow (Real.exp_pos (-u)).le hcu.le,
    e1, e2]
  have hru : Real.exp (u * r) = Real.exp (r * u) := by
    rw [show u * r = r * u from by ring]
  have hru2 : Real.exp (-(u * r)) = Real.exp (-(r * u)) := by
    rw [show u * r = r * u from by ring]
  rw [hru, hru2, Real.cosh_eq (r * u)]
  have hcr : (0:ℝ) < Real.cosh u ^ r := Real.rpow_pos_of_pos hcu r
  field_simp

theorem psi_tanh_rpow {r : ℝ} (hr : 0 < r) (u : ℝ) :
    psi r (Real.tanh u) ^ (1 / r) = Real.exp (Lam r u) := by
  have hcu : (0:ℝ) < Real.cosh u := Real.cosh_pos u
  have hcru : (0:ℝ) < Real.cosh (r * u) := Real.cosh_pos (r*u)
  rw [psi_tanh hr u, Lam, Real.rpow_def_of_pos (by positivity)]
  congr 1
  rw [Real.log_div hcru.ne' (by positivity), Real.log_rpow hcu]
  field_simp

theorem hasDerivAt_Lam {r : ℝ} (hr : 0 < r) (u : ℝ) :
    HasDerivAt (fun s => Lam r s) (Real.tanh (r * u) - Real.tanh u) u := by
  unfold Lam
  have hinner : HasDerivAt (fun s => Real.cosh (r * s)) (Real.sinh (r * u) * r) u := by
    have h1 : HasDerivAt (fun s : ℝ => r * s) r u := by
      simpa using (hasDerivAt_id u).const_mul r
    exact (Real.hasDerivAt_cosh (r * u)).comp u h1
  have h1 : HasDerivAt (fun s => Real.log (Real.cosh (r * s)))
      ((Real.sinh (r * u) * r) / Real.cosh (r * u)) u :=
    hinner.log (Real.cosh_pos _).ne'
  have h2 : HasDerivAt (fun s => Real.log (Real.cosh s))
      (Real.sinh u / Real.cosh u) u :=
    (Real.hasDerivAt_cosh u).log (Real.cosh_pos _).ne'
  have h3 := (h1.const_mul (1 / r)).sub h2
  have hval : 1 / r * ((Real.sinh (r * u) * r) / Real.cosh (r * u)) - Real.sinh u / Real.cosh u
      = Real.tanh (r * u) - Real.tanh u := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
    field_simp
  have hfun : (fun s => Real.log (Real.cosh (r * s)) / r - Real.log (Real.cosh s))
      = ((fun y => 1 / r * Real.log (Real.cosh (r * y))) - fun s => Real.log (Real.cosh s)) := by
    funext s
    simp [Pi.sub_apply, div_eq_mul_inv, mul_comm]
  rw [← hval, hfun]
  exact h3



/-! ## The noise parameter `η(s) = artanh (ρ tanh s)` -/

/-- `η(s) = artanh (ρ tanh s)`, the unique `η ≥ 0` with `tanh η = ρ tanh s`. -/
def eta (ρ s : ℝ) : ℝ := Real.artanh (ρ * Real.tanh s)

theorem eta_mem (ρ s : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ρ * Real.tanh s ∈ Set.Ioo (-1) 1 := by
  have ht := Real.tanh_lt_one s
  have ht' := Real.neg_one_lt_tanh s
  constructor
  · rcases lt_or_eq_of_le hρ1 with h | h
    · have := mul_le_mul_of_nonneg_left (le_of_lt ht') hρ0
      nlinarith
    · subst h; simpa using ht'
  · rcases lt_or_eq_of_le hρ1 with h | h
    · have := mul_le_mul_of_nonneg_left (le_of_lt ht) hρ0
      nlinarith
    · subst h; simpa using ht

theorem eta_tanh (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (s : ℝ) :
    Real.tanh (eta ρ s) = ρ * Real.tanh s :=
  Real.tanh_artanh (eta_mem ρ s hρ0 hρ1)

theorem eta_nonneg (ρ : ℝ) (hρ0 : 0 ≤ ρ) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ eta ρ s := by
  apply Real.artanh_nonneg
  exact mul_nonneg hρ0 (tanh_nonneg hs)

/-- `η(s) ≤ ρ s`: the key comparison behind the sign of the derivative. -/
theorem eta_le (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {s : ℝ} (hs : 0 ≤ s) :
    eta ρ s ≤ ρ * s := by
  have h := artanh_mul_le ρ (Real.tanh s) hρ0 hρ1 (tanh_nonneg hs) (Real.tanh_lt_one s)
  rwa [Real.artanh_tanh] at h

theorem rho_tanh_sq_lt_one (ρ s : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    (ρ * Real.tanh s) ^ 2 < 1 := by
  have h := Real.tanh_sq_lt_one s
  have h2 : ρ ^ 2 ≤ 1 := by nlinarith
  have h3 : 0 ≤ Real.tanh s ^ 2 := sq_nonneg _
  have h4 : ρ ^ 2 * Real.tanh s ^ 2 ≤ 1 * Real.tanh s ^ 2 :=
    mul_le_mul_of_nonneg_right h2 h3
  calc (ρ * Real.tanh s) ^ 2 = ρ ^ 2 * Real.tanh s ^ 2 := by ring
    _ ≤ 1 * Real.tanh s ^ 2 := h4
    _ < 1 := by linarith

theorem hasDerivAt_eta (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (s : ℝ) :
    HasDerivAt (eta ρ) (ρ * (1 - Real.tanh s ^ 2) / (1 - (ρ * Real.tanh s) ^ 2)) s := by
  have hin : HasDerivAt (fun u => ρ * Real.tanh u) (ρ * (1 - Real.tanh s ^ 2)) s := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using (hasDerivAt_tanh s).const_mul ρ
  have hout := (hasDerivAt_artanh (eta_mem ρ s hρ0 hρ1)).comp s hin
  have hval : 1 / (1 - (ρ * Real.tanh s) ^ 2) * (ρ * (1 - Real.tanh s ^ 2))
      = ρ * (1 - Real.tanh s ^ 2) / (1 - (ρ * Real.tanh s) ^ 2) := by
    field_simp
  unfold eta
  rw [← hval]
  exact hout

/-! ## The composite `F(s) = Λ_q(s) - Λ_p(η(s))` -/

/-- `F(s) = Λ_{1+β}(s) - Λ_{1+α}(η(s))` with `β = ρ²α`. -/
def F (ρ α s : ℝ) : ℝ := Lam (1 + ρ ^ 2 * α) s - Lam (1 + α) (eta ρ s)

theorem hasDerivAt_F (ρ α : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hα : 0 < α) (s : ℝ) :
    HasDerivAt (F ρ α) ((Real.tanh ((1 + ρ ^ 2 * α) * s) - Real.tanh s)
      - (ρ * (1 - Real.tanh s ^ 2) / (1 - (ρ * Real.tanh s) ^ 2))
        * (Real.tanh ((1 + α) * eta ρ s) - Real.tanh (eta ρ s))) s := by
  unfold F
  have hq1 : (0:ℝ) < 1 + ρ ^ 2 * α := by nlinarith [sq_nonneg ρ]
  have hp1 : (0:ℝ) < 1 + α := by linarith
  have h1 := hasDerivAt_Lam (r := 1 + ρ ^ 2 * α) hq1 s
  have h2 := hasDerivAt_Lam (r := 1 + α) hp1 (eta ρ s)
  have h3 := hasDerivAt_eta ρ hρ.le hρ1 s
  have h2' : HasDerivAt (fun s => Lam (1 + α) (eta ρ s))
      ((Real.tanh ((1 + α) * eta ρ s) - Real.tanh (eta ρ s))
        * (ρ * (1 - Real.tanh s ^ 2) / (1 - (ρ * Real.tanh s) ^ 2))) s := h2.comp s h3
  convert h1.sub h2' using 1
  ring

/-- The rational identity behind the key derivative formula. -/
theorem alg_core (T Tb V ρ : ℝ) (h1 : 1 + T * Tb ≠ 0) (h2 : 1 + ρ * T * V ≠ 0)
    (h3 : 1 - (ρ * T) ^ 2 ≠ 0) :
    ((T + Tb) / (1 + T * Tb) - T)
        - (ρ * (1 - T ^ 2) / (1 - (ρ * T) ^ 2)) * (((ρ * T) + V) / (1 + (ρ * T) * V) - ρ * T)
      = (1 - T ^ 2) * ((Tb - ρ * V) / ((1 + T * Tb) * (1 + (ρ * T) * V))) := by
  have h1'' : 1 + Tb * T ≠ 0 := by rw [mul_comm Tb T]; exact h1
  have h2'' : 1 + T * ρ * V ≠ 0 := by
    have e : ρ * T * V = T * ρ * V := by ring
    rwa [e] at h2
  have h3' : 1 - ρ ^ 2 * T ^ 2 ≠ 0 := by
    have e : ρ ^ 2 * T ^ 2 = (ρ * T) ^ 2 := by ring
    rw [e]; exact h3
  have key1 : (T + Tb) / (1 + T * Tb) - T = Tb * (1 - T ^ 2) / (1 + T * Tb) := by
    field_simp
    ring
  have key2 : ((ρ * T) + V) / (1 + (ρ * T) * V) - ρ * T
      = V * (1 - (ρ * T) ^ 2) / (1 + (ρ * T) * V) := by
    field_simp
    ring
  rw [key1, key2]
  have hc : (ρ * (1 - T ^ 2) / (1 - (ρ * T) ^ 2)) * (V * (1 - (ρ * T) ^ 2) / (1 + (ρ * T) * V))
      = ρ * V * (1 - T ^ 2) / (1 + (ρ * T) * V) := by
    field_simp
  rw [hc]
  have hc2 : Tb * (1 - T ^ 2) / (1 + T * Tb) - ρ * V * (1 - T ^ 2) / (1 + (ρ * T) * V)
      = (1 - T ^ 2) * (Tb / (1 + T * Tb) - ρ * V / (1 + (ρ * T) * V)) := by
    ring
  rw [hc2]
  have hc3 : Tb / (1 + T * Tb) - ρ * V / (1 + (ρ * T) * V)
      = (Tb - ρ * V) / ((1 + T * Tb) * (1 + (ρ * T) * V)) := by
    field_simp
    ring
  rw [hc3]

theorem tanh_nonneg' {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x := tanh_nonneg hx

/-- **The key derivative identity.** -/
theorem key_identity (ρ α s : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hα : 0 < α) (hs : 0 ≤ s) :
    deriv (F ρ α) s = (1 - Real.tanh s ^ 2)
      * ((Real.tanh (ρ ^ 2 * α * s) - ρ * Real.tanh (α * eta ρ s))
        / ((1 + Real.tanh s * Real.tanh (ρ ^ 2 * α * s))
          * (1 + Real.tanh (eta ρ s) * Real.tanh (α * eta ρ s)))) := by
  rw [(hasDerivAt_F ρ α hρ hρ1 hα s).deriv]
  have hT : Real.tanh (eta ρ s) = ρ * Real.tanh s := eta_tanh ρ hρ.le hρ1 s
  have hq : Real.tanh ((1 + ρ ^ 2 * α) * s)
      = (Real.tanh s + Real.tanh (ρ ^ 2 * α * s)) / (1 + Real.tanh s * Real.tanh (ρ ^ 2 * α * s)) := by
    rw [show (1 + ρ ^ 2 * α) * s = s + ρ ^ 2 * α * s from by ring, tanh_add_tanh]
  have hp : Real.tanh ((1 + α) * eta ρ s)
      = (Real.tanh (eta ρ s) + Real.tanh (α * eta ρ s))
        / (1 + Real.tanh (eta ρ s) * Real.tanh (α * eta ρ s)) := by
    rw [show (1 + α) * eta ρ s = eta ρ s + α * eta ρ s from by ring, tanh_add_tanh]
  rw [hq, hp, hT]
  have hT0 : 0 ≤ Real.tanh s := tanh_nonneg hs
  have hTb0 : 0 ≤ Real.tanh (ρ ^ 2 * α * s) := tanh_nonneg (by positivity)
  have hV0 : 0 ≤ Real.tanh (α * eta ρ s) := tanh_nonneg (by
    have := eta_nonneg ρ hρ.le hs
    positivity)
  have hρT0 : 0 ≤ ρ * Real.tanh s := mul_nonneg hρ.le hT0
  have e1 : 1 + Real.tanh s * Real.tanh (ρ ^ 2 * α * s) ≠ 0 := by nlinarith
  have e2 : 1 + (ρ * Real.tanh s) * Real.tanh (α * eta ρ s) ≠ 0 := by nlinarith
  have e3 : 1 - (ρ * Real.tanh s) ^ 2 ≠ 0 := by
    have := rho_tanh_sq_lt_one ρ s hρ.le hρ1
    intro h; linarith
  exact alg_core _ _ _ _ e1 e2 e3

/-- `tanh (ρ² α s) ≥ ρ tanh (α η(s))`: the numerator of the derivative is nonnegative,
by two applications of the concavity of `tanh` (`tanh (θ y) ≥ θ tanh y`). -/
theorem num_nonneg (ρ α s : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hα : 0 < α) (hs : 0 ≤ s) :
    ρ * Real.tanh (α * eta ρ s) ≤ Real.tanh (ρ ^ 2 * α * s) := by
  have hpos : 0 ≤ ρ * α * s := mul_nonneg (mul_nonneg hρ.le hα.le) hs
  have h1 : ρ * Real.tanh (ρ * α * s) ≤ Real.tanh (ρ * (ρ * α * s)) :=
    tanh_mul_le_tanh ρ (ρ * α * s) hρ.le hρ1 hpos
  have hη : eta ρ s ≤ ρ * s := eta_le ρ hρ.le hρ1 hs
  have h2 : α * eta ρ s ≤ α * (ρ * s) := by nlinarith
  have h3 : Real.tanh (α * eta ρ s) ≤ Real.tanh (α * (ρ * s)) := tanh_le_tanh h2
  have h4 : ρ * Real.tanh (α * eta ρ s) ≤ ρ * Real.tanh (α * (ρ * s)) :=
    mul_le_mul_of_nonneg_left h3 hρ.le
  have h5 : ρ * Real.tanh (α * (ρ * s)) = ρ * Real.tanh (ρ * α * s) := by
    rw [show α * (ρ * s) = ρ * α * s from by ring]
  have h6 : Real.tanh (ρ * (ρ * α * s)) = Real.tanh (ρ ^ 2 * α * s) := by
    rw [show ρ * (ρ * α * s) = ρ ^ 2 * α * s from by ring]
  linarith [h1, h4, h5, h6]

theorem deriv_F_nonneg (ρ α s : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hα : 0 < α) (hs : 0 ≤ s) :
    0 ≤ deriv (F ρ α) s := by
  rw [key_identity ρ α s hρ hρ1 hα hs]
  have h1m : 0 ≤ 1 - Real.tanh s ^ 2 := by linarith [Real.tanh_sq_lt_one s]
  have hnum : 0 ≤ Real.tanh (ρ ^ 2 * α * s) - ρ * Real.tanh (α * eta ρ s) := by
    have := num_nonneg ρ α s hρ hρ1 hα hs
    linarith
  have hA0 : 0 ≤ Real.tanh s := tanh_nonneg hs
  have hB0 : 0 ≤ Real.tanh (ρ ^ 2 * α * s) := tanh_nonneg (by positivity)
  have hC0 : 0 ≤ Real.tanh (eta ρ s) := by
    rw [eta_tanh ρ hρ.le hρ1 s]; exact mul_nonneg hρ.le hA0
  have hD0 : 0 ≤ Real.tanh (α * eta ρ s) := tanh_nonneg (by
    have := eta_nonneg ρ hρ.le hs
    positivity)
  have hden : 0 ≤ (1 + Real.tanh s * Real.tanh (ρ ^ 2 * α * s))
      * (1 + Real.tanh (eta ρ s) * Real.tanh (α * eta ρ s)) := by
    apply mul_nonneg <;> nlinarith
  exact mul_nonneg h1m (div_nonneg hnum hden)

theorem F_monotone (ρ α : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hα : 0 < α) :
    MonotoneOn (F ρ α) (Set.Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
  · intro s _
    exact (hasDerivAt_F ρ α hρ hρ1 hα s).continuousAt.continuousWithinAt
  · intro s _
    exact (hasDerivAt_F ρ α hρ hρ1 hα s).differentiableAt.differentiableWithinAt
  · intro s hs
    exact deriv_F_nonneg ρ α s hρ hρ1 hα (le_of_lt (by simpa using hs))

/-- **The sharp case, in `Λ` form.** -/
theorem sharp_Lam (ρ α s : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hα : 0 < α) (hs : 0 ≤ s) :
    Lam (1 + α) (eta ρ s) ≤ Lam (1 + ρ ^ 2 * α) s := by
  have hmono := F_monotone ρ α hρ hρ1 hα (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs
  have h0 : F ρ α 0 = 0 := by
    unfold F Lam eta
    simp [Real.tanh_zero]
  have hnonneg : 0 ≤ F ρ α s := by rw [← h0]; exact hmono
  unfold F at hnonneg
  linarith

/-- **The sharp two-point inequality in `ψ` form** (`q = 1 + ρ²(p-1)`). -/
theorem sharp_psi (ρ α t : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hα : 0 < α)
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    psi (1 + α) (ρ * t) ^ (1 / (1 + α)) ≤ psi (1 + ρ ^ 2 * α) t ^ (1 / (1 + ρ ^ 2 * α)) := by
  set s := Real.artanh t with hsdef
  have htanish : Real.tanh s = t := Real.tanh_artanh ⟨by linarith, ht1⟩
  have hs0 : 0 ≤ s := Real.artanh_nonneg ht0
  have hkey := sharp_Lam ρ α s hρ hρ1 hα hs0
  have h1 : psi (1 + ρ ^ 2 * α) t ^ (1 / (1 + ρ ^ 2 * α)) = Real.exp (Lam (1 + ρ ^ 2 * α) s) := by
    rw [← htanish]
    exact psi_tanh_rpow (by nlinarith [sq_nonneg ρ]) s
  have h2 : psi (1 + α) (ρ * t) ^ (1 / (1 + α)) = Real.exp (Lam (1 + α) (eta ρ s)) := by
    have : ρ * t = Real.tanh (eta ρ s) := by rw [eta_tanh ρ hρ.le hρ1 s, htanish]
    rw [this]
    exact psi_tanh_rpow (by linarith) (eta ρ s)
  rw [h1, h2]
  exact Real.exp_le_exp.mpr hkey



/-! ## Elementary monotonicity of `ψ` -/

theorem hasDerivAt_psi (p t : ℝ) (hp : 1 < p) :
    HasDerivAt (psi p) (p / 2 * ((1 + t) ^ (p - 1) - (1 - t) ^ (p - 1))) t := by
  unfold psi
  have h1 : HasDerivAt (fun t : ℝ => (1 + t) ^ p) (p * (1 + t) ^ (p - 1)) t := by
    have hin : HasDerivAt (fun t : ℝ => 1 + t) 1 t := by
      simpa using (hasDerivAt_id t).const_add (1:ℝ)
    have h := (Real.hasDerivAt_rpow_const (x := 1 + t) (p := p) (Or.inr hp.le)).comp t hin
    simpa only [Function.comp_def, mul_one] using h
  have h2 : HasDerivAt (fun t : ℝ => (1 - t) ^ p) (-(p * (1 - t) ^ (p - 1))) t := by
    have hin : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1:ℝ)
    have h := (Real.hasDerivAt_rpow_const (x := 1 - t) (p := p) (Or.inr hp.le)).comp t hin
    simpa only [Function.comp_def, mul_neg, mul_one] using h
  have h3 := (h1.add h2).div_const 2
  convert h3 using 1
  ring

theorem psi_mono_arg (p : ℝ) (hp : 1 < p) : MonotoneOn (psi p) (Set.Icc 0 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
  · intro t _
    exact (hasDerivAt_psi p t hp).continuousAt.continuousWithinAt
  · intro t _
    exact (hasDerivAt_psi p t hp).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    rw [(hasDerivAt_psi p t hp).deriv]
    have h1 : 0 ≤ (1 + t) ^ (p - 1) := Real.rpow_nonneg (by linarith [ht.1]) _
    have h2 : (1 - t) ^ (p - 1) ≤ (1 + t) ^ (p - 1) :=
      Real.rpow_le_rpow (by linarith [ht.2]) (by linarith [ht.1]) (by linarith)
    have : 0 < p / 2 := by linarith
    nlinarith

theorem psi_nonneg (r t : ℝ) (hr : 0 ≤ r) (ht0 : -1 ≤ t) (ht1 : t ≤ 1) : 0 ≤ psi r t := by
  unfold psi
  have h1 : 0 ≤ (1 + t) ^ r := Real.rpow_nonneg (by linarith) _
  have h2 : 0 ≤ (1 - t) ^ r := Real.rpow_nonneg (by linarith) _
  linarith

/-- Two-point Jensen. -/
theorem two_point_jensen {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) {r : ℝ} (hr : 1 ≤ r) :
    ((A + B) / 2) ^ r ≤ (A ^ r + B ^ r) / 2 := by
  have h := Real.rpow_arith_mean_le_arith_mean_rpow (s := Finset.univ)
    (w := fun _ : Fin 2 => (1:ℝ)/2) (z := fun i : Fin 2 => if i = 0 then A else B)
    (fun i _ => by norm_num) (by simp) (fun i _ => by
      by_cases h : i = 0
      · simp [h, hA]
      · simp [h, hB]) hr
  simp only [Fin.sum_univ_two] at h
  simp at h
  convert h using 2 <;> ring

theorem one_le_psi (r t : ℝ) (hr : 1 ≤ r) (ht0 : -1 ≤ t) (ht1 : t ≤ 1) : 1 ≤ psi r t := by
  have hA : 0 ≤ 1 + t := by linarith
  have hB : 0 ≤ 1 - t := by linarith
  have h := two_point_jensen hA hB (r := r) hr
  have hsum : (1 + t + (1 - t)) / 2 = 1 := by ring
  rw [hsum] at h
  simpa [psi] using h

/-- Power-mean monotonicity for two points: `‖·‖_p ≤ ‖·‖_q` for `p ≤ q`. -/
theorem psi_rpow_mono_exp (p q t : ℝ) (hp : 1 ≤ p) (hpq : p ≤ q) (ht0 : -1 ≤ t) (ht1 : t ≤ 1) :
    psi p t ^ (1 / p) ≤ psi q t ^ (1 / q) := by
  have hA : 0 ≤ 1 + t := by linarith
  have hB : 0 ≤ 1 - t := by linarith
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hApp : 0 ≤ (1 + t) ^ p := Real.rpow_nonneg hA p
  have hBpp : 0 ≤ (1 - t) ^ p := Real.rpow_nonneg hB p
  have hr1 : (1:ℝ) ≤ q / p := by rw [le_div_iff₀ hp0]; linarith
  have hJ := two_point_jensen hApp hBpp (r := q / p) hr1
  have e1 : ((1 + t) ^ p) ^ (q / p) = (1 + t) ^ q := by
    rw [← Real.rpow_mul hA]; congr 1; field_simp
  have e2 : ((1 - t) ^ p) ^ (q / p) = (1 - t) ^ q := by
    rw [← Real.rpow_mul hB]; congr 1; field_simp
  rw [e1, e2] at hJ
  have hpsi_p : psi p t = ((1 + t) ^ p + (1 - t) ^ p) / 2 := rfl
  have hpsi_q : psi q t = ((1 + t) ^ q + (1 - t) ^ q) / 2 := rfl
  rw [← hpsi_p, ← hpsi_q] at hJ
  have hpos : 0 ≤ psi p t := psi_nonneg p t (by linarith) ht0 ht1
  have h1 : psi p t ^ (1 / p) = (psi p t ^ (q / p)) ^ (1 / q) := by
    rw [← Real.rpow_mul hpos]
    congr 1
    field_simp
  rw [h1]
  exact Real.rpow_le_rpow (Real.rpow_nonneg hpos _) hJ (by positivity)



/-! ## The general exponent range `q ≥ 1 + ρ²(p-1)` -/

/-- **The sharp two-point inequality, general exponents, interior of the endpoint.**
For `0 ≤ ρ ≤ 1`, `p > 1` and `q ≥ 1 + ρ²(p-1)`, and `0 ≤ t < 1`:
`ψ_p(ρt)^{1/p} ≤ ψ_q(t)^{1/q}`. -/
theorem psi_general (ρ p q t : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hp : 1 < p)
    (hq : 1 + ρ ^ 2 * (p - 1) ≤ q) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    psi p (ρ * t) ^ (1 / p) ≤ psi q t ^ (1 / q) := by
  have hp1 : 0 < p - 1 := by linarith
  have hpt0 : 0 ≤ ρ * t := mul_nonneg hρ0 ht0
  have hpt1 : ρ * t ≤ 1 := by nlinarith
  rcases eq_or_lt_of_le hρ0 with hρ | hρ
  · -- ρ = 0: the exponent condition is `1 ≤ q` and `ψ_q ≥ 1`
    rw [← hρ, zero_mul, show psi p 0 = 1 from by unfold psi; simp]
    have hq1 : 1 ≤ q := by rw [← hρ] at hq; simpa using hq
    rw [Real.one_rpow]
    exact Real.one_le_rpow (one_le_psi q t hq1 (by linarith) ht1.le) (by positivity)
  by_cases hqp : p ≤ q
  · -- `q ≥ p`: monotonicity in `ρ` and power-mean monotonicity in the exponent
    have h1 : psi p (ρ * t) ≤ psi p t :=
      psi_mono_arg p hp (Set.mem_Icc.mpr ⟨hpt0, hpt1⟩) (Set.mem_Icc.mpr ⟨ht0, ht1.le⟩)
        (by nlinarith [mul_le_of_le_one_left ht0 hρ1])
    have h2 : psi p (ρ * t) ^ (1 / p) ≤ psi p t ^ (1 / p) :=
      Real.rpow_le_rpow (psi_nonneg p _ (by linarith) (by linarith) hpt1) h1 (by positivity)
    have h3 : psi p t ^ (1 / p) ≤ psi q t ^ (1 / q) :=
      psi_rpow_mono_exp p q t hp.le hqp (by linarith) ht1.le
    linarith
  · -- `q < p`: reduce to the sharp exponent `ρ_* = sqrt((q-1)/(p-1)) ≥ ρ`
    push_neg at hqp
    have hq1 : 1 < q := by
      have hpos : 0 < ρ ^ 2 * (p - 1) := mul_pos (by positivity) hp1
      linarith
    have hratio : 0 < (q - 1) / (p - 1) := by positivity
    set ρs := Real.sqrt ((q - 1) / (p - 1)) with hρsdef
    have hsq : ρs ^ 2 = (q - 1) / (p - 1) := Real.sq_sqrt hratio.le
    have hρs0 : 0 < ρs := Real.sqrt_pos.mpr hratio
    have hρs1 : ρs ≤ 1 := by
      rw [Real.sqrt_le_one]
      rw [div_le_one hp1]; linarith
    have hρle : ρ ≤ ρs := by
      have h2 : ρ ^ 2 ≤ (q - 1) / (p - 1) := by
        rw [le_div_iff₀ hp1]; nlinarith
      calc ρ = Real.sqrt (ρ ^ 2) := (Real.sqrt_sq hρ0).symm
        _ ≤ Real.sqrt ((q - 1) / (p - 1)) := Real.sqrt_le_sqrt h2
        _ = ρs := hρsdef.symm
    have hqform : 1 + ρs ^ 2 * (p - 1) = q := by
      rw [hsq, div_mul_cancel₀ _ (ne_of_gt hp1)]
      ring
    have hkey := sharp_psi ρs (p - 1) t hρs0 hρs1 hp1 ht0 ht1
    rw [show 1 + (p - 1) = p from by ring, hqform] at hkey
    have hst : ρ * t ≤ ρs * t := by nlinarith
    have hmono : psi p (ρ * t) ≤ psi p (ρs * t) :=
      psi_mono_arg p hp (Set.mem_Icc.mpr ⟨hpt0, hpt1⟩)
        (Set.mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩) hst
    have h2 : psi p (ρ * t) ^ (1 / p) ≤ psi p (ρs * t) ^ (1 / p) :=
      Real.rpow_le_rpow (psi_nonneg p _ (by linarith) (by linarith) hpt1) hmono (by positivity)
    linarith



/-- **The sharp two-point inequality, general exponents, including `t = 1`.**
For `0 ≤ ρ ≤ 1`, `p > 1`, `q ≥ 1 + ρ²(p-1)` and `0 ≤ t ≤ 1`:
`ψ_p(ρt)^{1/p} ≤ ψ_q(t)^{1/q}`.  The endpoint `t = 1` follows from the interior by continuity. -/
theorem psi_general_Icc (ρ p q t : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hp : 1 < p)
    (hq : 1 + ρ ^ 2 * (p - 1) ≤ q) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    psi p (ρ * t) ^ (1 / p) ≤ psi q t ^ (1 / q) := by
  rcases lt_or_eq_of_le ht1 with ht | ht
  · exact psi_general ρ p q t hρ0 hρ1 hp hq ht0 ht
  rw [ht]
  have hq0 : 0 < q := by nlinarith [sq_nonneg ρ, hp]
  have hbase1 : Continuous fun t : ℝ => psi p (ρ * t) := by
    have h1 : Continuous fun t : ℝ => (1 + ρ * t) ^ p :=
      (Real.continuous_rpow_const (q := p) (by linarith)).comp (by fun_prop)
    have h2 : Continuous fun t : ℝ => (1 - ρ * t) ^ p :=
      (Real.continuous_rpow_const (q := p) (by linarith)).comp (by fun_prop)
    simpa [psi] using (h1.add h2).div_const 2
  have hbase2 : Continuous fun t : ℝ => psi q t := by
    have h1 : Continuous fun t : ℝ => (1 + t) ^ q :=
      (Real.continuous_rpow_const (q := q) (by linarith)).comp (by fun_prop)
    have h2 : Continuous fun t : ℝ => (1 - t) ^ q :=
      (Real.continuous_rpow_const (q := q) (by linarith)).comp (by fun_prop)
    simpa [psi] using (h1.add h2).div_const 2
  have hpw1 : Continuous fun t : ℝ => psi p (ρ * t) ^ (1 / p) :=
    (Real.continuous_rpow_const (q := 1/p) (by positivity)).comp hbase1
  have hpw2 : Continuous fun t : ℝ => psi q t ^ (1 / q) :=
    (Real.continuous_rpow_const (q := 1/q) (by positivity)).comp hbase2
  have hclosed : IsClosed {t : ℝ | psi p (ρ * t) ^ (1 / p) - psi q t ^ (1 / q) ≤ 0} :=
    isClosed_le (hpw1.sub hpw2) continuous_const
  have hsub : Set.Ico (0:ℝ) 1 ⊆ {t : ℝ | psi p (ρ * t) ^ (1 / p) - psi q t ^ (1 / q) ≤ 0} := by
    intro s hs
    have := psi_general ρ p q s hρ0 hρ1 hp hq hs.1 hs.2
    simpa using this
  have hIcc : Set.Icc (0:ℝ) 1 ⊆ {t : ℝ | psi p (ρ * t) ^ (1 / p) - psi q t ^ (1 / q) ≤ 0} := by
    rw [← closure_Ico (by norm_num : (0:ℝ) ≠ 1)]
    exact hclosed.closure_subset_iff.mpr hsub
  have hmem := hIcc (show (1:ℝ) ∈ Set.Icc 0 1 from ⟨by norm_num, le_rfl⟩)
  simp only [Set.mem_setOf_eq] at hmem
  linarith



theorem psi_neg (r t : ℝ) : psi r (-t) = psi r t := by
  unfold psi
  rw [show 1 + -t = 1 - t from by ring, show 1 - -t = 1 + t from by ring, add_comm]

/-- **The sharp two-point inequality in full generality.**
For `0 ≤ ρ ≤ 1`, `p > 1`, `q ≥ 1 + ρ²(p-1)` and `|t| ≤ 1`:
`ψ_p(ρ t)^{1/p} ≤ ψ_q(t)^{1/q}`.
This is the one-variable form of the sharp DSBS hypercontractive inequality. -/
theorem sharp_two_point (ρ p q t : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hp : 1 < p)
    (hq : 1 + ρ ^ 2 * (p - 1) ≤ q) (ht : |t| ≤ 1) :
    psi p (ρ * t) ^ (1 / p) ≤ psi q t ^ (1 / q) := by
  by_cases ht0 : 0 ≤ t
  · exact psi_general_Icc ρ p q t hρ0 hρ1 hp hq ht0 (abs_le.mp ht).2
  · push_neg at ht0
    rw [← psi_neg q t, ← psi_neg p (ρ * t), show -(ρ * t) = ρ * -t from by ring]
    exact psi_general_Icc ρ p q (-t) hρ0 hρ1 hp hq (by linarith)
      (by linarith [(abs_le.mp ht).1])

end

end SharpDSBS
