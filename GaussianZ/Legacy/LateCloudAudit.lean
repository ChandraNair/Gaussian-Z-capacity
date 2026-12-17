import Mathlib

/-!
Independent checks for the late-cloud comparison in the frozen manuscript.
No declaration from `gaussian_z_extensions.lean` is imported.
-/

open scoped ENNReal NNReal BigOperators Matrix
open MeasureTheory Set

namespace GaussianZ.LateCloud

variable {α : Type*} [MeasurableSpace α] {ν : Measure α}

/-- Hölder for a two-parameter exponential tilt, in its real-integral form.
The right-hand powers are `Real.rpow`. -/
theorem integral_exp_mix_le [IsProbabilityMeasure ν]
    {A₀ A₁ : α → ℝ}
    (hA₀ : AEMeasurable A₀ ν) (hA₁ : AEMeasurable A₁ ν)
    (hint₀ : Integrable (fun j ↦ Real.exp (A₀ j)) ν)
    (hint₁ : Integrable (fun j ↦ Real.exp (A₁ j)) ν)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    (∫ j, Real.exp (u * A₀ j + (1 - u) * A₁ j) ∂ν) ≤
      (∫ j, Real.exp (A₀ j) ∂ν) ^ u *
        (∫ j, Real.exp (A₁ j) ∂ν) ^ (1 - u) := by
  have hu1pos : 0 < 1 - u := sub_pos.mpr hu1
  have hnn (A : α → ℝ) : 0 ≤ᵐ[ν] fun j ↦ Real.exp (A j) :=
    Filter.Eventually.of_forall fun j ↦ (Real.exp_pos _).le
  have hpq : (u⁻¹).HolderConjugate ((1 - u)⁻¹) := by
    rw [Real.holderConjugate_iff]
    constructor
    · exact (one_lt_inv₀ hu0).mpr hu1
    · simp only [inv_inv]
      ring
  have hexp_rpow (x r : ℝ) :
      (ENNReal.ofReal (Real.exp x)) ^ r =
        ENNReal.ofReal (Real.exp (x * r)) := by
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos x), ← Real.exp_mul]
  have hf : AEMeasurable (fun j ↦ ENNReal.ofReal (Real.exp (u * A₀ j))) ν := by
    fun_prop
  have hg : AEMeasurable (fun j ↦ ENNReal.ofReal (Real.exp (u * A₁ j))) ν := by
    fun_prop
  have hH := ENNReal.lintegral_mul_rpow_le_lintegral_rpow_mul_lintegral_rpow
    (μ := ν) hpq hf hg
  have hpow0 (x : ℝ) : u * x * u⁻¹ = x := by
    field_simp
  have hpow1 (x : ℝ) : u * x * (u⁻¹ - 1) = (1 - u) * x := by
    field_simp
  have hone0 : 1 / u⁻¹ = u := by field_simp
  have hone1 : 1 / (1 - u)⁻¹ = 1 - u := by field_simp
  simp_rw [hexp_rpow, hpow0, hpow1, hone0, hone1] at hH
  rw [show (fun j ↦ ENNReal.ofReal (Real.exp (u * A₀ j)) *
      ENNReal.ofReal (Real.exp ((1 - u) * A₁ j))) =
      (fun j ↦ ENNReal.ofReal (Real.exp (u * A₀ j + (1 - u) * A₁ j))) by
        funext j
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]] at hH
  rw [← ofReal_integral_eq_lintegral_ofReal hint₀ (hnn _),
    ← ofReal_integral_eq_lintegral_ofReal hint₁ (hnn _)] at hH
  have htop : (ENNReal.ofReal (∫ j, Real.exp (A₀ j) ∂ν) ^ u *
      ENNReal.ofReal (∫ j, Real.exp (A₁ j) ∂ν) ^ (1 - u)) ≠ ∞ := by
    finiteness
  calc
    (∫ j, Real.exp (u * A₀ j + (1 - u) * A₁ j) ∂ν) =
        (∫⁻ j, ENNReal.ofReal (Real.exp (u * A₀ j + (1 - u) * A₁ j)) ∂ν).toReal := by
      rw [integral_eq_lintegral_of_nonneg_ae (hnn _) (by fun_prop)]
    _ ≤ (ENNReal.ofReal (∫ j, Real.exp (A₀ j) ∂ν) ^ u *
        ENNReal.ofReal (∫ j, Real.exp (A₁ j) ∂ν) ^ (1 - u)).toReal :=
      ENNReal.toReal_mono htop hH
    _ = (∫ j, Real.exp (A₀ j) ∂ν) ^ u *
        (∫ j, Real.exp (A₁ j) ∂ν) ^ (1 - u) := by
      rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow]
      simp only [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ (Real.exp_pos _).le)]

end GaussianZ.LateCloud

namespace GaussianZ.LateCloud

variable {α : Type*} [MeasurableSpace α] {ν : Measure α}

/-- The exponential of any convex combination is integrable as soon as its
two endpoint exponentials are integrable. -/
theorem integrable_exp_mix
    {A₀ A₁ : α → ℝ}
    (hA₀ : AEMeasurable A₀ ν) (hA₁ : AEMeasurable A₁ ν)
    (hint₀ : Integrable (fun j ↦ Real.exp (A₀ j)) ν)
    (hint₁ : Integrable (fun j ↦ Real.exp (A₁ j)) ν)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Integrable (fun j ↦ Real.exp (u * A₀ j + (1 - u) * A₁ j)) ν := by
  have hu1nonneg : 0 ≤ 1 - u := sub_nonneg.mpr hu1
  have hsum : u + (1 - u) = 1 := by ring
  refine ((hint₀.const_mul u).add (hint₁.const_mul (1 - u))).mono'
    (by fun_prop) ?_
  filter_upwards [] with j
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have h := convexOn_exp.2 (Set.mem_univ (A₀ j)) (Set.mem_univ (A₁ j))
    hu0 hu1nonneg hsum
  simpa only [Pi.add_apply, smul_eq_mul] using h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A parametric exponential partition integral. -/
noncomputable def partitionIntegral (ν : Measure α) (A : E → α → ℝ) (y : E) : ℝ :=
  ∫ j, Real.exp (A y j) ∂ν

/-- The negative logarithm of a parametric exponential partition integral. -/
noncomputable def negLogPartition (ν : Measure α) (A : E → α → ℝ) (y : E) : ℝ :=
  -Real.log (partitionIntegral ν A y)

/-- Concavity of the negative log-partition function for an affine family of
exponential tilts.  No finite-alphabet or product-measure assumption occurs. -/
theorem concaveOn_negLogPartition [IsProbabilityMeasure ν]
    (A : E → α → ℝ)
    (hA : ∀ y, AEMeasurable (A y) ν)
    (hint : ∀ y, Integrable (fun j ↦ Real.exp (A y j)) ν)
    (haff : ∀ x y u j,
      A (u • x + (1 - u) • y) j = u * A x j + (1 - u) * A y j) :
    ConcaveOn ℝ Set.univ (negLogPartition ν A) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ u v hu hv huv
  have hveq : v = 1 - u := by linarith
  subst v
  by_cases hu0 : u = 0
  · subst u
    simp
  by_cases hu1 : u = 1
  · subst u
    simp
  have hu0pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
  have hu1lt : u < 1 := lt_of_le_of_ne (by linarith) hu1
  have hu1pos : 0 < 1 - u := sub_pos.mpr hu1lt
  have hmix := integrable_exp_mix (hA x) (hA y) (hint x) (hint y)
    hu0pos.le hu1lt.le
  have hposx : 0 < partitionIntegral ν A x := integral_exp_pos (hint x)
  have hposy : 0 < partitionIntegral ν A y := integral_exp_pos (hint y)
  have hposmix : 0 < partitionIntegral ν A (u • x + (1 - u) • y) := by
    unfold partitionIntegral
    have heq : (fun j ↦ Real.exp (A (u • x + (1 - u) • y) j)) =
        (fun j ↦ Real.exp (u * A x j + (1 - u) * A y j)) := by
      funext j
      rw [haff]
    rw [heq]
    exact integral_exp_pos hmix
  have hH := integral_exp_mix_le (hA x) (hA y) (hint x) (hint y) hu0pos hu1lt
  have hH' : partitionIntegral ν A (u • x + (1 - u) • y) ≤
      (partitionIntegral ν A x) ^ u * (partitionIntegral ν A y) ^ (1 - u) := by
    unfold partitionIntegral
    simpa only [haff] using hH
  have hlog := Real.log_le_log hposmix hH'
  rw [Real.log_mul (Real.rpow_pos_of_pos hposx u).ne'
      (Real.rpow_pos_of_pos hposy (1 - u)).ne',
    Real.log_rpow hposx, Real.log_rpow hposy] at hlog
  simp only [negLogPartition, smul_eq_mul]
  linarith

/-- Conditional Jensen for the same log-partition function.  The two
integrability requirements are exactly those used by the source; `hmean` is
the RD common-center identity, not an extra independent-cloud assumption. -/
theorem integral_negLogPartition_le_of_center [IsProbabilityMeasure ν]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : E → α → ℝ)
    (hA : ∀ y, AEMeasurable (A y) ν)
    (hint : ∀ y, Integrable (fun j ↦ Real.exp (A y j)) ν)
    (haff : ∀ x y u j,
      A (u • x + (1 - u) • y) j = u * A x j + (1 - u) * A y j)
    (hcont : Continuous (negLogPartition ν A))
    (Y : Ω → E) (q : E)
    (hY : Integrable Y μ) (hfY : Integrable ((negLogPartition ν A) ∘ Y) μ)
    (hmean : ∫ ω, Y ω ∂μ = q) :
    (∫ ω, negLogPartition ν A (Y ω) ∂μ) ≤ negLogPartition ν A q := by
  have hc := concaveOn_negLogPartition A hA hint haff
  have hJ := hc.le_map_integral hcont.continuousOn isClosed_univ
    (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _) hY hfY
  simpa only [Function.comp_apply, hmean] using hJ

end GaussianZ.LateCloud

namespace GaussianZ.LateCloud

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

/-- The exact exponent in the frozen late-cloud proof. -/
noncomputable def cloudExponent (w : ℝ) (q y j : E) : ℝ :=
  -(‖q - j‖ ^ 2) / (2 * w) - inner ℝ (y - q) (q - j) / w

/-- `f_q(y)=log(phi_{q,w}(y)/m_w(y))`, up to using the equivalent
negative-log-partition formula displayed in the manuscript. -/
noncomputable def cloudValue (ν : Measure E) (w : ℝ) (q y : E) : ℝ :=
  negLogPartition ν (cloudExponent w q) y

lemma cloudExponent_affine (w : ℝ) (q x y : E) (u : ℝ) (j : E) :
    cloudExponent w q (u • x + (1 - u) • y) j =
      u * cloudExponent w q x j + (1 - u) * cloudExponent w q y j := by
  have hvec : u • x + (1 - u) • y - q = u • (x - q) + (1 - u) • (y - q) := by
    module
  unfold cloudExponent
  rw [hvec, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  ring

lemma cloudExponent_eq_completed (w : ℝ) (q y j : E) :
    cloudExponent w q y j =
      (‖y - q‖ ^ 2 - ‖(q - j) + (y - q)‖ ^ 2) / (2 * w) := by
  unfold cloudExponent
  rw [norm_add_sq_real, real_inner_comm (q - j) (y - q)]
  ring

lemma cloudExponent_le (w : ℝ) (hw : 0 < w) (q y j : E) :
    cloudExponent w q y j ≤ ‖y - q‖ ^ 2 / (2 * w) := by
  rw [cloudExponent_eq_completed]
  have hs : 0 ≤ ‖(q - j) + (y - q)‖ ^ 2 := sq_nonneg _
  exact (div_le_div_iff_of_pos_right (by positivity)).mpr (by linarith)

lemma integrable_cloudExponent [IsProbabilityMeasure (ν : Measure E)]
    {w : ℝ} (hw : 0 < w) (q y : E) :
    Integrable (fun j ↦ Real.exp (cloudExponent w q y j)) ν := by
  refine (integrable_const (Real.exp (‖y - q‖ ^ 2 / (2 * w)))).mono'
    (by unfold cloudExponent; fun_prop) ?_
  filter_upwards [] with j
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (cloudExponent_le w hw q y j)

lemma cloudValue_at_center (ν : Measure E) (w : ℝ) (q : E) :
    cloudValue ν w q q =
      -Real.log (∫ j, Real.exp (-(‖q - j‖ ^ 2) / (2 * w)) ∂ν) := by
  simp [cloudValue, negLogPartition, partitionIntegral, cloudExponent]

/-- Concavity of the actual late-cloud comparison function for every fixed
reference point `q`; no Hessian differentiability assumption is needed. -/
theorem concaveOn_cloudValue [IsProbabilityMeasure (ν : Measure E)]
    {w : ℝ} (hw : 0 < w) (q : E) :
    ConcaveOn ℝ Set.univ (cloudValue ν w q) := by
  exact concaveOn_negLogPartition _ (fun _ ↦ by unfold cloudExponent; fun_prop)
    (fun _ ↦ integrable_cloudExponent hw q _) (cloudExponent_affine w q)

lemma continuousAt_cloudPartition [IsProbabilityMeasure (ν : Measure E)]
    {w : ℝ} (hw : 0 < w) (q y₀ : E) :
    ContinuousAt (partitionIntegral ν (cloudExponent w q)) y₀ := by
  unfold partitionIntegral
  apply continuousAt_of_dominated
    (bound := fun _ : E ↦ Real.exp ((‖y₀ - q‖ + 1) ^ 2 / (2 * w)))
  · exact Filter.Eventually.of_forall (fun y ↦ by
      unfold cloudExponent
      fun_prop)
  · rw [Metric.eventually_nhds_iff]
    refine ⟨1, zero_lt_one, ?_⟩
    intro y hy
    filter_upwards [] with j
    have hnorm : ‖y - q‖ ≤ ‖y₀ - q‖ + 1 := by
      have hlt : ‖y - q‖ < ‖y₀ - q‖ + 1 := calc
        ‖y - q‖ = ‖(y - y₀) + (y₀ - q)‖ := by congr 1 <;> abel
        _ ≤ ‖y - y₀‖ + ‖y₀ - q‖ := norm_add_le _ _
        _ < 1 + ‖y₀ - q‖ := by
          rw [← dist_eq_norm]
          linarith
        _ = ‖y₀ - q‖ + 1 := by ring
      exact hlt.le
    have hsquare : ‖y - q‖ ^ 2 ≤ (‖y₀ - q‖ + 1) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hnorm
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    exact (cloudExponent_le w hw q y j).trans
      (div_le_div_of_nonneg_right hsquare (by positivity))
  · exact integrable_const _
  · filter_upwards [] with j
    unfold cloudExponent
    fun_prop

lemma continuous_cloudValue [IsProbabilityMeasure (ν : Measure E)]
    {w : ℝ} (hw : 0 < w) (q : E) : Continuous (cloudValue ν w q) := by
  rw [continuous_iff_continuousAt]
  intro y₀
  exact ((continuousAt_cloudPartition hw q y₀).log
    (integral_exp_pos (integrable_cloudExponent hw q y₀)).ne').neg

/-- The conditional-Jensen inequality used in `lem:rho8`, with the exact
cloud kernel and a general probability output law. -/
theorem integral_cloudValue_le_center [IsProbabilityMeasure (ν : Measure E)]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {w : ℝ} (hw : 0 < w) (q : E) (Y : Ω → E)
    (hY : Integrable Y μ) (hfY : Integrable (cloudValue ν w q ∘ Y) μ)
    (hmean : ∫ ω, Y ω ∂μ = q) :
    (∫ ω, cloudValue ν w q (Y ω) ∂μ) ≤
      -Real.log (∫ j, Real.exp (-(‖q - j‖ ^ 2) / (2 * w)) ∂ν) := by
  rw [← cloudValue_at_center]
  exact integral_negLogPartition_le_of_center _
    (fun _ ↦ by unfold cloudExponent; fun_prop)
    (fun _ ↦ integrable_cloudExponent hw q _) (cloudExponent_affine w q)
    (continuous_cloudValue hw q) Y q hY hfY hmean

end GaussianZ.LateCloud

namespace GaussianZ.LateCloud

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
variable {ν : Measure E}

lemma integrable_norm_of_integrable_sq [IsProbabilityMeasure ν]
    {V : E → E} (hV : AEStronglyMeasurable V ν)
    (h2 : Integrable (fun j ↦ ‖V j‖ ^ 2) ν) : Integrable (fun j ↦ ‖V j‖) ν := by
  refine (((integrable_const 1).add h2).div_const 2).mono' hV.norm ?_
  filter_upwards [] with j
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  dsimp
  nlinarith [sq_nonneg (‖V j‖ - 1)]

lemma integrable_cloudExponent_term [IsProbabilityMeasure ν]
    (w : ℝ) (q y : E) (h2 : Integrable (fun j ↦ ‖q - j‖ ^ 2) ν) :
    Integrable (fun j ↦ cloudExponent w q y j) ν := by
  have hV : AEStronglyMeasurable (fun j ↦ q - j) ν :=
    (by fun_prop : Continuous (fun j ↦ q - j)).aestronglyMeasurable
  have hnorm := integrable_norm_of_integrable_sq hV h2
  have hi : Integrable (fun j ↦ inner ℝ (y - q) (q - j)) ν := by
    refine (hnorm.const_mul ‖y - q‖).mono'
      (by fun_prop : Continuous (fun j ↦ inner ℝ (y - q) (q - j))).aestronglyMeasurable ?_
    filter_upwards [] with j
    rw [Real.norm_eq_abs]
    exact abs_real_inner_le_norm _ _
  have heq : (fun j ↦ cloudExponent w q y j) =
      ((-fun j ↦ ‖q - j‖ ^ 2 / (2 * w)) -
        fun j ↦ inner ℝ (y - q) (q - j) / w) := by
    funext j
    simp only [cloudExponent, Pi.sub_apply, Pi.neg_apply]
    ring
  rw [heq]
  exact (h2.div_const (2 * w)).neg.sub (hi.div_const w)

/-- Lower logarithmic bound, obtained by completing the square before any
expectation is taken. -/
lemma neg_norm_div_le_cloudValue [IsProbabilityMeasure ν]
    {w : ℝ} (hw : 0 < w) (q y : E) :
    -(‖y - q‖ ^ 2 / (2 * w)) ≤ cloudValue ν w q y := by
  have hint := integrable_cloudExponent (ν := ν) hw q y
  have hpos : 0 < partitionIntegral ν (cloudExponent w q) y :=
    integral_exp_pos hint
  have hZ : partitionIntegral ν (cloudExponent w q) y ≤
      Real.exp (‖y - q‖ ^ 2 / (2 * w)) := by
    unfold partitionIntegral
    calc
      (∫ j, Real.exp (cloudExponent w q y j) ∂ν) ≤
          ∫ _j, Real.exp (‖y - q‖ ^ 2 / (2 * w)) ∂ν := by
        apply integral_mono hint (integrable_const _)
        intro j
        exact Real.exp_le_exp.mpr (cloudExponent_le w hw q y j)
      _ = Real.exp (‖y - q‖ ^ 2 / (2 * w)) := by simp
  have hlog := Real.log_le_log hpos hZ
  rw [Real.log_exp] at hlog
  unfold cloudValue negLogPartition
  linarith

/-- The source's upper logarithmic bound itself, before applying a
Cauchy--Schwarz/Young majorant. -/
lemma cloudValue_le_source_upper [IsProbabilityMeasure ν]
    {w : ℝ} (hw : 0 < w) (q y : E)
    (h2 : Integrable (fun j ↦ ‖q - j‖ ^ 2) ν) :
    cloudValue ν w q y ≤ ∫ j,
      (‖q - j‖ ^ 2 / (2 * w) + inner ℝ (y - q) (q - j) / w) ∂ν := by
  have hint := integrable_cloudExponent (ν := ν) hw q y
  have hAi := integrable_cloudExponent_term w q y h2
  have hJ := convexOn_exp.map_integral_le Real.continuousOn_exp isClosed_univ
    (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _) hAi hint
  have hlog := Real.log_le_log (Real.exp_pos _) hJ
  rw [Real.log_exp] at hlog
  calc
    cloudValue ν w q y ≤ ∫ j, -cloudExponent w q y j ∂ν := by
      rw [integral_neg]
      unfold cloudValue negLogPartition partitionIntegral
      linarith
    _ = ∫ j, (‖q - j‖ ^ 2 / (2 * w) + inner ℝ (y - q) (q - j) / w) ∂ν := by
      congr 1
      funext j
      unfold cloudExponent
      ring

/-- Upper logarithmic bound from exponential Jensen and the pointwise inner
product inequality.  Together with the preceding result this also gives an
absolute, square-integrable majorant. -/
lemma cloudValue_le_add_norm_div [IsProbabilityMeasure ν]
    {w : ℝ} (hw : 0 < w) (q y : E)
    (h2 : Integrable (fun j ↦ ‖q - j‖ ^ 2) ν) :
    cloudValue ν w q y ≤
      (∫ j, ‖q - j‖ ^ 2 / w ∂ν) + ‖y - q‖ ^ 2 / (2 * w) := by
  have hint := integrable_cloudExponent (ν := ν) hw q y
  have hAi := integrable_cloudExponent_term w q y h2
  have hJ := convexOn_exp.map_integral_le Real.continuousOn_exp isClosed_univ
    (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _) hAi hint
  have hlog := Real.log_le_log (Real.exp_pos _) hJ
  rw [Real.log_exp] at hlog
  have hfirst : cloudValue ν w q y ≤ ∫ j, -cloudExponent w q y j ∂ν := by
    rw [integral_neg]
    unfold cloudValue negLogPartition partitionIntegral
    linarith
  have hBint : Integrable (fun j ↦
      ‖q - j‖ ^ 2 / w + ‖y - q‖ ^ 2 / (2 * w)) ν :=
    (h2.div_const w).add (integrable_const _)
  have hpoint : (fun j ↦ -cloudExponent w q y j) ≤ (fun j ↦
      ‖q - j‖ ^ 2 / w + ‖y - q‖ ^ 2 / (2 * w)) := by
    intro j
    have hi : inner ℝ (y - q) (q - j) ≤
        (‖y - q‖ ^ 2 + ‖q - j‖ ^ 2) / 2 := by
      have hs := norm_sub_sq_real (y - q) (q - j)
      nlinarith [sq_nonneg (‖(y - q) - (q - j)‖)]
    have hid : -cloudExponent w q y j =
        (‖q - j‖ ^ 2 + 2 * inner ℝ (y - q) (q - j)) / (2 * w) := by
      unfold cloudExponent
      ring
    have hBeq : ‖q - j‖ ^ 2 / w + ‖y - q‖ ^ 2 / (2 * w) =
        (2 * ‖q - j‖ ^ 2 + ‖y - q‖ ^ 2) / (2 * w) := by ring
    change -cloudExponent w q y j ≤
      ‖q - j‖ ^ 2 / w + ‖y - q‖ ^ 2 / (2 * w)
    rw [hid, hBeq]
    exact (div_le_div_iff_of_pos_right (by positivity)).mpr (by linarith)
  calc
    cloudValue ν w q y ≤ ∫ j, -cloudExponent w q y j ∂ν := hfirst
    _ ≤ ∫ j, (‖q - j‖ ^ 2 / w + ‖y - q‖ ^ 2 / (2 * w)) ∂ν :=
      integral_mono hAi.neg hBint hpoint
    _ = (∫ j, ‖q - j‖ ^ 2 / w ∂ν) + ‖y - q‖ ^ 2 / (2 * w) := by
      rw [integral_add (h2.div_const w) (integrable_const _)]
      simp

lemma abs_cloudValue_le [IsProbabilityMeasure ν]
    {w : ℝ} (hw : 0 < w) (q y : E)
    (h2 : Integrable (fun j ↦ ‖q - j‖ ^ 2) ν) :
    |cloudValue ν w q y| ≤
      (∫ j, ‖q - j‖ ^ 2 / w ∂ν) + ‖y - q‖ ^ 2 / (2 * w) := by
  have hlo := neg_norm_div_le_cloudValue (ν := ν) hw q y
  have hup := cloudValue_le_add_norm_div hw q y h2
  have hS : 0 ≤ ∫ j, ‖q - j‖ ^ 2 / w ∂ν := by
    apply integral_nonneg
    intro j
    exact div_nonneg (sq_nonneg _) hw.le
  rw [abs_le]
  constructor <;> linarith

/-- Integrability of the cloud logarithm along an output random variable,
from the finite second moments used in the frozen proposition. -/
lemma integrable_cloudValue_comp [IsProbabilityMeasure ν]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {w : ℝ} (hw : 0 < w) (q : E) (Y : Ω → E)
    (hY : AEStronglyMeasurable Y μ) (hY2 : Integrable (fun ω ↦ ‖Y ω - q‖ ^ 2) μ)
    (h2 : Integrable (fun j ↦ ‖q - j‖ ^ 2) ν) :
    Integrable (cloudValue ν w q ∘ Y) μ := by
  let S : ℝ := ∫ j, ‖q - j‖ ^ 2 / w ∂ν
  have hmajor : Integrable (fun ω ↦ S + ‖Y ω - q‖ ^ 2 / (2 * w)) μ :=
    (integrable_const S).add (hY2.div_const (2 * w))
  refine hmajor.mono' ((continuous_cloudValue hw q).comp_aestronglyMeasurable hY) ?_
  filter_upwards [] with ω
  rw [Real.norm_eq_abs]
  exact abs_cloudValue_le hw q (Y ω) h2

/-- Centered conditional Jensen with its logarithmic integrability supplied
by finite second moments, rather than postulated separately. -/
theorem integral_cloudValue_le_center_of_second_moments [IsProbabilityMeasure ν]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {w : ℝ} (hw : 0 < w) (q : E) (Y : Ω → E)
    (hY : Integrable Y μ) (hY2 : Integrable (fun ω ↦ ‖Y ω - q‖ ^ 2) μ)
    (h2 : Integrable (fun j ↦ ‖q - j‖ ^ 2) ν)
    (hmean : ∫ ω, Y ω ∂μ = q) :
    (∫ ω, cloudValue ν w q (Y ω) ∂μ) ≤
      -Real.log (∫ j, Real.exp (-(‖q - j‖ ^ 2) / (2 * w)) ∂ν) := by
  exact integral_cloudValue_le_center hw q Y hY
    (integrable_cloudValue_comp hw q Y hY.aestronglyMeasurable hY2 h2) hmean

end GaussianZ.LateCloud

namespace GaussianZ.LateCloud

/-! ### Width mismatch, Hessian sign, and the exact residual slack -/

/-- Hessian when the Gaussian reference has width `w` but the cloud mixture
has width `t`.  At `t=w` this is `-Sigma / w^2`. -/
noncomputable def referenceCloudHessian {n : Type*} [DecidableEq n]
    (t w : ℝ) (Sigma : Matrix n n ℝ) : Matrix n n ℝ :=
  (t⁻¹ - w⁻¹) • (1 : Matrix n n ℝ) - (t ^ 2)⁻¹ • Sigma

/-- For `t >= w > 0`, the negative Hessian is positive semidefinite whenever
`Sigma` is a posterior covariance matrix. -/
theorem neg_referenceCloudHessian_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {t w : ℝ} (ht : 0 < t) (hw : 0 < w) (hwt : w ≤ t)
    {Sigma : Matrix n n ℝ} (hSigma : Sigma.PosSemidef) :
    (-referenceCloudHessian t w Sigma).PosSemidef := by
  have hcoeff : 0 ≤ w⁻¹ - t⁻¹ := by
    have h := one_div_le_one_div_of_le hw hwt
    simpa only [one_div, sub_nonneg] using h
  have hsq : 0 ≤ (t ^ 2)⁻¹ := by positivity
  have hpsd : ((w⁻¹ - t⁻¹) • (1 : Matrix n n ℝ) +
      (t ^ 2)⁻¹ • Sigma).PosSemidef :=
    (Matrix.PosSemidef.one.smul hcoeff).add (hSigma.smul hsq)
  have heq : -referenceCloudHessian t w Sigma =
      (w⁻¹ - t⁻¹) • (1 : Matrix n n ℝ) + (t ^ 2)⁻¹ • Sigma := by
    ext i j
    simp [referenceCloudHessian]
    ring
  rwa [heq]

lemma reference_mismatch_coeff_pos {t w : ℝ} (ht : 0 < t) (hwt : t < w) :
    0 < t⁻¹ - w⁻¹ := by
  have h := one_div_lt_one_div_of_lt ht hwt
  simpa only [one_div, sub_pos] using h

/-- Scalar presentation of the final residual recombination.  `hchain` is the
actual marginal-KL chain identity `(I-D)=Ef-K`; the final nonnegative marginal
KL `K` is retained, not silently reversed or discarded. -/
theorem source_cloud_residual_nonneg {B I D Ef K : ℝ}
    (hchain : I - D = Ef - K) (hJ : 0 ≤ B - Ef) (hK : 0 ≤ K) :
    0 ≤ B - I + D := by
  have hdecomp : B - I + D = (B - Ef) + K := by linarith
  rw [hdecomp]
  exact add_nonneg hJ hK

/-! ### Independently checked smaller-width Gaussian example -/

/-- `B_t(N(0,s))`, obtained from the explicit Gaussian convolution integral. -/
noncomputable def gaussianCloudB (s t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (1 + s / t) + s / (2 * (s + t))

/-- Scalar Gaussian mutual information for reproduction variance `s` and
conditional final-output noise variance `v`. -/
noncomputable def gaussianOutputInformation (s v : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (1 + s / v)

/-- Normalized cloud residual at trial width `u` versus physical width `w`.
The logarithmic change-of-width term is present explicitly. -/
noncomputable def cloudResidualAtWidth (d : ℕ) (u w B I D : ℝ) : ℝ :=
  B + (d : ℝ) / 2 * Real.log (u / w) - I + D

private lemma log_nine_eighths_cloud :
    Real.log (9 / 8 : ℝ) = 2 * Real.log 3 - 3 * Real.log 2 := by
  rw [show (9 / 8 : ℝ) = 3 ^ 2 / 2 ^ 3 by norm_num, Real.log_div, Real.log_pow,
    Real.log_pow]
  · ring
  · norm_num
  · norm_num

private lemma log_one_eighth_cloud : Real.log (1 / 8 : ℝ) = -3 * Real.log 2 := by
  rw [show (1 / 8 : ℝ) = 1 / 2 ^ 3 by norm_num, Real.log_div, Real.log_pow]
  · simp
  · norm_num
  · norm_num

private lemma log_two_ninths_cloud :
    Real.log (2 / 9 : ℝ) = Real.log 2 - 2 * Real.log 3 := by
  rw [show (2 / 9 : ℝ) = 2 / 3 ^ 2 by norm_num, Real.log_div, Real.log_pow]
  · ring
  · norm_num
  · norm_num

/-- The exact value at the genuine Gaussian RD example's smaller width. -/
theorem smaller_width_cloud_value :
    cloudResidualAtWidth 1 (1 / 2) 4
      (gaussianCloudB (1 / 2) (1 / 2))
      (gaussianOutputInformation (1 / 2) 4) 0 =
      1 / 4 + (1 / 2 : ℝ) * Real.log (2 / 9) := by
  rw [cloudResidualAtWidth, gaussianCloudB, gaussianOutputInformation]
  norm_num only [Nat.cast_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    one_div, one_mul, zero_add, mul_zero, add_zero]
  rw [log_nine_eighths_cloud, log_one_eighth_cloud, log_two_ninths_cloud]
  ring

/-- Hence the conditional-Jensen comparison cannot be generalized to every
smaller width. -/
theorem smaller_width_cloud_neg :
    cloudResidualAtWidth 1 (1 / 2) 4
      (gaussianCloudB (1 / 2) (1 / 2))
      (gaussianOutputInformation (1 / 2) 4) 0 < 0 := by
  rw [smaller_width_cloud_value]
  have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 / 9 by norm_num)
  linarith

/-- The same probability model has residual `1/18` at the physical width. -/
theorem physical_width_cloud_value :
    cloudResidualAtWidth 1 4 4
      (gaussianCloudB (1 / 2) 4)
      (gaussianOutputInformation (1 / 2) 4) 0 = 1 / 18 := by
  rw [cloudResidualAtWidth, gaussianCloudB, gaussianOutputInformation]
  norm_num only [Nat.cast_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    one_div, one_mul, zero_add, mul_zero, add_zero]
  rw [Real.log_one]
  ring

theorem physical_width_cloud_pos :
    0 < cloudResidualAtWidth 1 4 4
      (gaussianCloudB (1 / 2) 4)
      (gaussianOutputInformation (1 / 2) 4) 0 := by
  rw [physical_width_cloud_value]
  norm_num

#print axioms GaussianZ.LateCloud.integral_exp_mix_le
#print axioms GaussianZ.LateCloud.concaveOn_negLogPartition
#print axioms GaussianZ.LateCloud.integral_cloudValue_le_center_of_second_moments
#print axioms GaussianZ.LateCloud.neg_referenceCloudHessian_posSemidef
#print axioms GaussianZ.LateCloud.smaller_width_cloud_value
#print axioms GaussianZ.LateCloud.smaller_width_cloud_neg
#print axioms GaussianZ.LateCloud.physical_width_cloud_value

end GaussianZ.LateCloud

namespace GaussianZ.LateCloud

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- The general-kernel cloud quantity `B_w(nu)` from the frozen manuscript. -/
noncomputable def sourceCloudB (ν : Measure E) (w : ℝ) : ℝ :=
  ∫ q, -Real.log (∫ j, Real.exp (-(‖q - j‖ ^ 2) / (2 * w)) ∂ν) ∂ν

/-- Averaged centered Jensen over a genuine conditional output kernel.  Unlike
an asserted best-fiber bound, this integrates every `kappa q` against `nu`.
The last two hypotheses are precisely the joint logarithmic and `B_w`
integrability needed to turn the fiberwise inequalities into an integral
comparison. -/
theorem integral_kernel_cloudValue_le_sourceCloudB [IsProbabilityMeasure (ν : Measure E)]
    (κ : ProbabilityTheory.Kernel E E) [ProbabilityTheory.IsMarkovKernel κ]
    {w : ℝ} (hw : 0 < w)
    (hY : ∀ q, Integrable (fun y : E ↦ y) (κ q))
    (hY2 : ∀ q, Integrable (fun y : E ↦ ‖y - q‖ ^ 2) (κ q))
    (h2 : ∀ q, Integrable (fun j ↦ ‖q - j‖ ^ 2) ν)
    (hmean : ∀ q, (∫ y, y ∂κ q) = q)
    (hintLog : Integrable
      (fun q ↦ ∫ y, cloudValue ν w q y ∂κ q) ν)
    (hintB : Integrable
      (fun q ↦ -Real.log (∫ j, Real.exp (-(‖q - j‖ ^ 2) / (2 * w)) ∂ν)) ν) :
    (∫ q, (∫ y, cloudValue ν w q y ∂κ q) ∂ν) ≤ sourceCloudB ν w := by
  unfold sourceCloudB
  apply integral_mono hintLog hintB
  intro q
  exact integral_cloudValue_le_center_of_second_moments hw q (fun y ↦ y)
    (hY q) (hY2 q) (h2 q) (hmean q)

#print axioms GaussianZ.LateCloud.integral_kernel_cloudValue_le_sourceCloudB
#print axioms GaussianZ.LateCloud.neg_norm_div_le_cloudValue
#print axioms GaussianZ.LateCloud.cloudValue_le_source_upper

end GaussianZ.LateCloud
