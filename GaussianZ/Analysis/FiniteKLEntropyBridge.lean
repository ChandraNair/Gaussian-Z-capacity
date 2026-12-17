import GaussianZ.Analysis.FisherInterface

/-!
# A one-sided entropy criterion for finite Gaussian-reference KL

This file proves two analytic bridges used by the finite-Fisher endpoint
program.  First, a power bound `∫ p^(1+a) dx` makes `p (log p)₊` integrable.
Second, for a smooth positive volume density this one-sided entropy integral,
together with integrability of the reference log-density, proves genuine
`klDiv` finiteness through Mathlib's `klFun`/Radon--Nikodym characterization.
The Gaussian specialization uses only a finite second moment for the
reference log-density.  No Fisher-to-Sobolev or Fisher-to-moment assertion is
silently included.
-/

namespace GaussianZ.OUModel

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology ContDiff

universe u

/-- The elementary logarithm/power bound with the smaller power on the right. -/
lemma log_le_inv_mul_rpow {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    Real.log x ≤ a⁻¹ * x ^ a := by
  have h := Real.log_le_self (Real.rpow_nonneg hx.le a)
  rw [Real.log_rpow hx a] at h
  calc
    Real.log x = a⁻¹ * (a * Real.log x) := by field_simp
    _ ≤ a⁻¹ * x ^ a := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr ha.le)

/-- A finite `1+a` power of a positive density controls its positive entropy
integrand.  No boundedness or compact-support assumption is needed. -/
lemma integrable_mul_posLog_of_rpow
    {X : Type*} [MeasurableSpace X] {ν : Measure X} {p : X → ℝ}
    (hp : Measurable p) (hppos : ∀ x, 0 < p x)
    {a : ℝ} (ha : 0 < a)
    (hpow : Integrable (fun x ↦ p x ^ (1 + a)) ν) :
    Integrable (fun x ↦ p x * max (Real.log (p x)) 0) ν := by
  apply Integrable.mono' (hpow.const_mul a⁻¹)
  · exact (hp.mul ((Real.measurable_log.comp hp).max measurable_const)).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hppos x).le (le_max_right _ _))]
  have hmax : max (Real.log (p x)) 0 ≤ a⁻¹ * p x ^ a :=
    max_le (log_le_inv_mul_rpow (hppos x) ha) (mul_nonneg (inv_nonneg.mpr ha.le) (Real.rpow_nonneg (hppos x).le a))
  calc
    p x * max (Real.log (p x)) 0 ≤ p x * (a⁻¹ * p x ^ a) :=
      mul_le_mul_of_nonneg_left hmax (hppos x).le
    _ = a⁻¹ * p x ^ (1 + a) := by
      rw [Real.rpow_add (hppos x), Real.rpow_one]
      ring

/-- Pointwise one-sided bound for the ratio entropy.  The final `1` controls
`q < 1`, where `|q log q| < 1`. -/
lemma abs_ratio_mul_log_le {p g : ℝ} (hp : 0 < p) (hg : 0 < g) :
    |(p / g) * Real.log (p / g)| ≤
      (p / g) * max (Real.log p) 0 + (p / g) * |Real.log g| + 1 := by
  have hq : 0 < p / g := div_pos hp hg
  by_cases hq1 : 1 ≤ p / g
  · have hlogq : 0 ≤ Real.log (p / g) := Real.log_nonneg hq1
    rw [abs_of_nonneg (mul_nonneg hq.le hlogq), Real.log_div hp.ne' hg.ne']
    have hfirst : (p / g) * Real.log p ≤ (p / g) * max (Real.log p) 0 :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) hq.le
    have hsecond : -(p / g) * Real.log g ≤ (p / g) * |Real.log g| := by
      calc
        -(p / g) * Real.log g ≤ (p / g) * (-Real.log g) := le_of_eq (by ring)
        _ ≤ (p / g) * |Real.log g| :=
          mul_le_mul_of_nonneg_left (neg_le_abs _) hq.le
    nlinarith
  · have hq1' : p / g ≤ 1 := (le_of_not_ge hq1)
    have hlt := Real.abs_log_mul_self_lt (p / g) hq hq1'
    rw [mul_comm (p / g) (Real.log (p / g))]
    have hnonneg : 0 ≤ (p / g) * max (Real.log p) 0 + (p / g) * |Real.log g| := by positivity
    linarith

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Exact logarithm of the genuine unit vector-Gaussian density. -/
lemma log_vectorGaussianDensity_unit_zero (x : E) :
    Real.log (vectorGaussianDensity 1 0 x) =
      Real.log (vectorGaussianNormalizer (E := E) 1) - ‖x‖ ^ 2 / 2 := by
  rw [vectorGaussianDensity, Real.log_mul]
  · rw [Real.log_exp]
    simp
    ring
  · exact (vectorGaussianNormalizer_pos (E := E) one_ne_zero).ne'
  · exact (Real.exp_pos _).ne'

lemma integrable_log_vectorGaussianDensity_unit_zero
    (μ : Measure E) [IsProbabilityMeasure μ]
    (hsecond : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ) :
    Integrable (fun x ↦ Real.log (vectorGaussianDensity 1 0 x)) μ := by
  apply Integrable.congr ((integrable_const _).sub (hsecond.div_const 2))
  filter_upwards with x
  exact (log_vectorGaussianDensity_unit_zero x).symm

/-- **One-sided entropy criterion for finite KL.**  If `μ = p dx` and
`γ = g dx` with positive smooth densities, integrability of `p (log p)₊`
under volume and of `log g` under `μ` imply `klDiv μ γ ≠ (∞ : ℝ≥0∞)`. -/
theorem klDiv_ne_top_of_integrable_posLog
    {μ γ : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure γ]
    {p g : E → ℝ}
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (p x)))
    (hγ : γ = volume.withDensity (fun x ↦ ENNReal.ofReal (g x)))
    (hp : ∀ x, 0 < p x) (hg : ∀ x, 0 < g x)
    (hp_meas : Measurable p) (hg_meas : Measurable g)
    (hpLog : Integrable (fun x ↦ p x * max (Real.log (p x)) 0) volume)
    (hgLog : Integrable (fun x ↦ Real.log (g x)) μ) :
    klDiv μ γ ≠ (∞ : ℝ≥0∞) := by
  let q : E → ℝ := fun x ↦ p x / g x
  let qe : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (q x)
  let ge : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (g x)
  have hq : ∀ x, 0 < q x := fun x ↦ div_pos (hp x) (hg x)
  have hq_meas : Measurable q := hp_meas.div hg_meas
  have hqe_meas : Measurable qe := hq_meas.ennreal_ofReal
  have hge_meas : Measurable ge := hg_meas.ennreal_ofReal
  have hγ' : γ = volume.withDensity ge := hγ
  have hμq : μ = γ.withDensity qe := by
    rw [hγ']
    rw [← withDensity_mul volume hge_meas hqe_meas]
    rw [hμ]
    congr 1
    funext x
    simp only [ge, qe, q, Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (hg x).le]
    congr 1
    field_simp [(hg x).ne']
  have hac : μ ≪ γ := by
    rw [hμq]
    exact withDensity_absolutelyContinuous _ _
  have hrn : μ.rnDeriv γ =ᵐ[γ] qe := by
    have h := Measure.rnDeriv_withDensity γ hqe_meas
    rw [← hμq] at h
    exact h
  have hq_int : Integrable q γ := by
    have hconst : Integrable (fun _ : E ↦ (1 : ℝ)) μ := integrable_const _
    rw [hμq, integrable_withDensity_iff hqe_meas
      (ae_of_all _ fun x ↦ by simp [qe, ENNReal.ofReal_lt_top])] at hconst
    simpa [qe, q, ENNReal.toReal_ofReal (hq _).le] using hconst
  have hgLog_norm : Integrable (fun x ↦ |Real.log (g x)|) μ := by
    simpa only [Real.norm_eq_abs] using hgLog.norm
  have hqlog_int : Integrable (fun x ↦ q x * |Real.log (g x)|) γ := by
    rw [hμq, integrable_withDensity_iff hqe_meas
      (ae_of_all _ fun x ↦ by simp [qe, ENNReal.ofReal_lt_top])] at hgLog_norm
    simpa [qe, ENNReal.toReal_ofReal (hq _).le, mul_comm] using hgLog_norm
  have hpLog_q : Integrable (fun x ↦ q x * max (Real.log (p x)) 0) γ := by
    rw [hγ', integrable_withDensity_iff hge_meas
      (ae_of_all _ fun x ↦ by simp [ge, ENNReal.ofReal_lt_top])]
    apply Integrable.congr hpLog
    filter_upwards with x
    simp only [ge, q, ENNReal.toReal_ofReal (hg x).le]
    field_simp [(hg x).ne']
  have hkl : Integrable (fun x ↦ klFun (q x)) γ := by
    apply Integrable.mono'
      ((hpLog_q.add hqlog_int).add ((hq_int.add (integrable_const 2))))
    · exact (measurable_klFun.comp hq_meas).aestronglyMeasurable
    filter_upwards with x
    have hb := abs_ratio_mul_log_le (hp x) (hg x)
    change ‖klFun (q x)‖ ≤ _
    rw [klFun_apply, Real.norm_eq_abs]
    have hdecomp : |q x * Real.log (q x) + 1 - q x| ≤
        |q x * Real.log (q x)| + 1 + q x := by
      calc
        |q x * Real.log (q x) + 1 - q x| ≤ |q x * Real.log (q x) + 1| + |q x| :=
          abs_sub _ _
        _ ≤ (|q x * Real.log (q x)| + |1|) + |q x| := by
          gcongr
          exact abs_add_le _ _
        _ = |q x * Real.log (q x)| + 1 + q x := by rw [abs_of_pos (hq x)]; simp
    change |q x * Real.log (q x)| ≤
      q x * max (Real.log (p x)) 0 + q x * |Real.log (g x)| + 1 at hb
    dsimp only [q] at hb ⊢
    simp only [Pi.add_apply]
    linarith
  have hklrn : Integrable (fun x ↦ klFun (μ.rnDeriv γ x).toReal) γ := by
    apply Integrable.congr hkl
    filter_upwards [hrn] with x hx
    rw [hx]
    simp [qe, ENNReal.toReal_ofReal (hq x).le]
  exact klDiv_ne_top hac ((integrable_klFun_rnDeriv_iff hac).mp hklrn)

/-- In the project interface, a Lebesgue `1+a` moment and a finite second
moment are sufficient for finite original Gaussian-reference KL. -/
theorem klDiv_stdGaussian_ne_top_of_rpow_of_secondMoment
    {μ : Measure E} [IsProbabilityMeasure μ]
    (s : SmoothPositiveDensity μ) {a : ℝ} (ha : 0 < a)
    (hpow : Integrable (fun x ↦ s.density x ^ (1 + a)) volume)
    (hsecond : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ) :
    klDiv μ (stdGaussian E) ≠ (∞ : ℝ≥0∞) := by
  apply klDiv_ne_top_of_integrable_posLog s.density_law _ s.density_positive
    (fun x ↦ vectorGaussianDensity_pos one_ne_zero 0 x)
    s.density_contDiff.continuous.measurable (measurable_vectorGaussianDensity 1 0)
    (integrable_mul_posLog_of_rpow s.density_contDiff.continuous.measurable
      s.density_positive ha hpow)
    (integrable_log_vectorGaussianDensity_unit_zero μ hsecond)
  rw [stdGaussian_eq_vectorGaussianMeasure, vectorGaussianMeasure]

end
end GaussianZ.OUModel

#print axioms GaussianZ.OUModel.log_le_inv_mul_rpow
#print axioms GaussianZ.OUModel.integrable_mul_posLog_of_rpow
#print axioms GaussianZ.OUModel.abs_ratio_mul_log_le
#print axioms GaussianZ.OUModel.klDiv_ne_top_of_integrable_posLog
#print axioms GaussianZ.OUModel.klDiv_stdGaussian_ne_top_of_rpow_of_secondMoment
