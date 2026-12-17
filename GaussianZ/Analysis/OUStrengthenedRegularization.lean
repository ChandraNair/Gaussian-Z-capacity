import GaussianZ.Analysis.OUFourthMoment

/-!
# Positive-time integration for a strengthened OU log-Sobolev inequality

This file is an audit helper, not a public replacement for the ordinary OU
chain.  The differential comparison is stated independently of entropy so
that its coefficient and its endpoint limits can be checked separately.
-/

namespace GaussianZ.OUModel

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set
open scoped ENNReal NNReal RealInnerProductSpace Topology ContDiff BigOperators

/-- If `D' = M / 2` and the pointwise strengthened LSI is
`2*c*D(x) ≤ x*M(x)`, then `D(x) / x^c` is nondecreasing on positive times.
The equivalent displayed conclusion is the forward contraction from `b` to
`a ≤ b`.  No division by `D` occurs. -/
theorem ouDeficit_le_rpow_ratio_of_strengthenedLSI
    {D M : ℝ → ℝ} {c a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hderiv : ∀ x ∈ Set.Icc a b, HasDerivAt D (M x / 2) x)
    (hlsi : ∀ x ∈ Set.Icc a b, 2 * c * D x ≤ x * M x) :
    D a ≤ (a / b) ^ c * D b := by
  have hb : 0 < b := ha.trans_le hab
  let Q : ℝ → ℝ := fun x ↦ D x * x ^ (-c)
  have hQ (x : ℝ) (hx : x ∈ Set.Icc a b) :
      HasDerivAt Q ((M x / 2) * x ^ (-c) +
        D x * ((-c) * x ^ (-c - 1))) x := by
    exact (hderiv x hx).mul
      (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt (ha.trans_le hx.1))))
  have hQnonneg (x : ℝ) (hx : x ∈ Set.Ioo a b) :
      0 ≤ (M x / 2) * x ^ (-c) + D x * ((-c) * x ^ (-c - 1)) := by
    have hxpos : 0 < x := ha.trans hx.1
    have hfactor : 0 < x ^ (-c - 1) := Real.rpow_pos_of_pos hxpos _
    have hxpow : x ^ (-c) = x * x ^ (-c - 1) := by
      calc
        x ^ (-c) = x ^ (1 + (-c - 1)) := by congr 1; ring
        _ = x ^ (1 : ℝ) * x ^ (-c - 1) := Real.rpow_add hxpos _ _
        _ = x * x ^ (-c - 1) := by rw [Real.rpow_one]
    have hmain : 0 ≤ x * M x / 2 - c * D x := by
      have h := hlsi x (Set.Ioo_subset_Icc_self hx)
      linarith
    rw [hxpow]
    have heq : (M x / 2) * (x * x ^ (-c - 1)) +
        D x * ((-c) * x ^ (-c - 1)) =
        (x * M x / 2 - c * D x) * x ^ (-c - 1) := by ring
    rw [heq]
    exact mul_nonneg hmain hfactor.le
  have hmono : MonotoneOn Q (Set.Icc a b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    · intro x hx
      exact (hQ x hx).continuousAt.continuousWithinAt
    · intro x hx
      have hx' : x ∈ Set.Ioo a b := by simpa using hx
      exact (hQ x (Set.Ioo_subset_Icc_self hx')).hasDerivWithinAt
    · intro x hx
      have hx' : x ∈ Set.Ioo a b := by simpa using hx
      exact hQnonneg x hx'
  have hQab := hmono (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
  have hac : 0 < a ^ c := Real.rpow_pos_of_pos ha _
  have hbc : 0 < b ^ c := Real.rpow_pos_of_pos hb _
  have ha_neg : a ^ (-c) = (a ^ c)⁻¹ := Real.rpow_neg ha.le c
  have hb_neg : b ^ (-c) = (b ^ c)⁻¹ := Real.rpow_neg hb.le c
  dsimp [Q] at hQab
  rw [ha_neg, hb_neg] at hQab
  have hcross : D a * b ^ c ≤ D b * a ^ c := by
    have h := mul_le_mul_of_nonneg_right hQab (mul_nonneg hac.le hbc.le)
    calc
      D a * b ^ c = (D a * (a ^ c)⁻¹) * (a ^ c * b ^ c) := by
        field_simp
      _ ≤ (D b * (b ^ c)⁻¹) * (a ^ c * b ^ c) := h
      _ = D b * a ^ c := by field_simp
  rw [Real.div_rpow ha.le hb.le, div_mul_eq_mul_div]
  apply (le_div_iff₀ hbc).2
  simpa only [mul_comm (a ^ c) (D b)] using hcross

/-- Characteristic-function factorization of the actual independent-product
OU law. -/
lemma charFun_ouLaw {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν] (z : ℝ) (t : E) :
    charFun (ouLaw ν z) t = charFun ν (Real.sqrt z • t) *
      charFun (stdGaussian E) (Real.sqrt (1 - z) • t) := by
  unfold charFun ouLaw
  rw [integral_map (measurable_ouMap z).aemeasurable (by fun_prop)]
  simp only [ouMap, inner_add_left, Complex.ofReal_add, add_mul,
    Complex.exp_add, real_inner_smul_left, real_inner_smul_right, Complex.ofReal_mul]
  simpa only [real_inner_smul_right, Complex.ofReal_mul] using
    (integral_prod_mul (μ := ν) (ν := stdGaussian E)
      (fun h : E ↦ Complex.exp ((inner ℝ h (Real.sqrt z • t) : ℂ) * Complex.I))
      (fun g : E ↦ Complex.exp ((inner ℝ g (Real.sqrt (1 - z) • t) : ℂ) * Complex.I)))

/-- The actual OU kernels compose by multiplication of their squared signal
scales.  The proof is independent of smoothness, finite Fisher information,
finite KL, and moment assumptions. -/
theorem ouLaw_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν] {r w : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    ouLaw (ouLaw ν r) w = ouLaw ν (r * w) := by
  letI : IsProbabilityMeasure (ouLaw ν r) := by
    unfold ouLaw
    infer_instance
  letI : IsProbabilityMeasure (ouLaw ν (r * w)) := by
    unfold ouLaw
    infer_instance
  letI : IsProbabilityMeasure (ouLaw (ouLaw ν r) w) := by
    unfold ouLaw
    infer_instance
  apply Measure.ext_of_charFun
  funext t
  simp_rw [charFun_ouLaw, charFun_stdGaussian]
  have hsqrt : Real.sqrt r * Real.sqrt w = Real.sqrt (r * w) :=
    (Real.sqrt_mul hr0 w).symm
  have hsource : Real.sqrt r • Real.sqrt w • t = Real.sqrt (r * w) • t := by
    rw [smul_smul, hsqrt]
  have hrw1 : r * w ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hr1) (sub_nonneg.mpr hw1)]
  have hexp :
      Complex.exp (- ‖Real.sqrt (1 - r) • Real.sqrt w • t‖ ^ 2 / 2) *
        Complex.exp (- ‖Real.sqrt (1 - w) • t‖ ^ 2 / 2) =
      Complex.exp (- ‖Real.sqrt (1 - r * w) • t‖ ^ 2 / 2) := by
    rw [← Complex.exp_add]
    congr 1
    norm_cast
    simp only [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
      mul_pow, sq_abs, Real.sq_sqrt hw0,
      Real.sq_sqrt (sub_nonneg.mpr hr1), Real.sq_sqrt (sub_nonneg.mpr hw1),
      Real.sq_sqrt (sub_nonneg.mpr hrw1)]
    ring
  rw [hsource, mul_assoc, hexp]

/-- A positive-noise mixture law determines its continuous density
pointwise, independently of the decomposition used to represent it. -/
lemma vectorMixtureDensity_eq_of_law_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {a b : ℝ} {v w : ℝ≥0} (hv : v ≠ 0) (hw : w ≠ 0)
    (hlaw : vectorMixtureLaw μ a v = vectorMixtureLaw ν b w) :
    vectorMixtureDensity μ a v = vectorMixtureDensity ν b w := by
  letI : NeZero v := ⟨hv⟩
  letI : NeZero w := ⟨hw⟩
  have hd : volume.withDensity (fun y ↦ ENNReal.ofReal (vectorMixtureDensity μ a v y)) =
      volume.withDensity (fun y ↦ ENNReal.ofReal (vectorMixtureDensity ν b w y)) := by
    rw [← vectorMixtureLaw_eq_withDensity μ a,
      ← vectorMixtureLaw_eq_withDensity ν b]
    exact hlaw
  have hae : (fun y ↦ ENNReal.ofReal (vectorMixtureDensity μ a v y)) =ᵐ[volume]
      (fun y ↦ ENNReal.ofReal (vectorMixtureDensity ν b w y)) :=
    (withDensity_eq_iff_of_sigmaFinite
      (measurable_vectorMixtureDensity μ a v).ennreal_ofReal.aemeasurable
      (measurable_vectorMixtureDensity ν b w).ennreal_ofReal.aemeasurable).mp hd
  have hreal : vectorMixtureDensity μ a v =ᵐ[volume] vectorMixtureDensity ν b w := by
    filter_upwards [hae] with y hy
    exact (ENNReal.ofReal_eq_ofReal_iff
      (vectorMixtureDensity_pos μ a hv y).le
      (vectorMixtureDensity_pos ν b hw y).le).mp hy
  exact Measure.eq_of_ae_eq hreal
    (DeBruijn.contDiff_one_vectorMixtureDensity_of_decay μ a hv).continuous
    (DeBruijn.contDiff_one_vectorMixtureDensity_of_decay ν b hw).continuous

/-- Consequently the genuine Fréchet relative score is independent of the
particular representation of a positive-noise mixture law. -/
lemma vectorMixtureRelativeScore_eq_of_law_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {a b : ℝ} {v w : ℝ≥0} (hv : v ≠ 0) (hw : w ≠ 0)
    (hlaw : vectorMixtureLaw μ a v = vectorMixtureLaw ν b w) :
    vectorMixtureRelativeScore μ a v = vectorMixtureRelativeScore ν b w := by
  unfold vectorMixtureRelativeScore
  rw [vectorMixtureDensity_eq_of_law_eq μ ν hv hw hlaw]

/-- Relative Fisher information respects the proved OU semigroup identity;
this is not a bare rewriting of a source-dependent score. -/
lemma vectorOURelativeFisher_mul
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] {r x : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    vectorOURelativeFisher (ouLaw μ r) x = vectorOURelativeFisher μ (r * x) := by
  letI : IsProbabilityMeasure (ouLaw μ r) := by unfold ouLaw; infer_instance
  have hrx_le : r * x ≤ x := by
    simpa using mul_le_mul_of_nonneg_right hr1 hx0
  have hrx1 : r * x < 1 := hrx_le.trans_lt hx1
  have hlaw : vectorMixtureLaw (ouLaw μ r) (Real.sqrt x) (ouNoiseVariance x) =
      vectorMixtureLaw μ (Real.sqrt (r * x)) (ouNoiseVariance (r * x)) := by
    rw [vectorMixtureLaw_sqrt_eq_ouLaw (ouLaw μ r) hx1.le,
      vectorMixtureLaw_sqrt_eq_ouLaw μ hrx1.le,
      ouLaw_mul μ hr0 hr1 hx0 hx1.le]
  have hscore : vectorMixtureRelativeScore (ouLaw μ r) (Real.sqrt x)
      (ouNoiseVariance x) = vectorMixtureRelativeScore μ (Real.sqrt (r * x))
      (ouNoiseVariance (r * x)) :=
    vectorMixtureRelativeScore_eq_of_law_eq (ouLaw μ r) μ
      (ouNoiseVariance_ne_zero hx1) (ouNoiseVariance_ne_zero hrx1) hlaw
  unfold vectorOURelativeFisher
  rw [ouLaw_mul μ hr0 hr1 hx0 hx1.le]
  apply integral_congr_ae
  filter_upwards with y
  rw [hscore]

/-- Every field of the smooth finite-relative-Fisher interface at an OU
output follows from the existing public mixture theorems, except `C∞` of the
mixture density.  That sole analytic input is kept explicit here.  In
particular, mere second-moment finite Fisher regularization and the existing
`C¹` theorem are not silently promoted to this structure. -/
def smoothFiniteRelativeFisherSetting_ouLaw_of_contDiff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] {z : ℝ}
    (hz0 : 0 ≤ z) (hz1 : z < 1)
    (hH2 : Integrable (fun h : E ↦ ‖h‖ ^ 2) μ)
    (hsmooth : ContDiff ℝ ∞
      (vectorMixtureDensity μ (Real.sqrt z) (ouNoiseVariance z))) :
    SmoothFiniteRelativeFisherSetting (ouLaw μ z) where
  density := vectorMixtureDensity μ (Real.sqrt z) (ouNoiseVariance z)
  density_law := by
    letI : NeZero (ouNoiseVariance z) := ⟨ouNoiseVariance_ne_zero hz1⟩
    rw [← vectorMixtureLaw_sqrt_eq_ouLaw μ hz1.le,
      vectorMixtureLaw_eq_withDensity]
  density_positive := vectorMixtureDensity_pos μ _ (ouNoiseVariance_ne_zero hz1)
  density_contDiff := hsmooth
  finiteRelativeFisher := by
    change Integrable (fun y ↦ ‖vectorMixtureRelativeScore μ
      (Real.sqrt z) (ouNoiseVariance z) y‖ ^ 2) (ouLaw μ z)
    exact (vectorOURelativeScore_sq_integrable_and_relativeFisher_le
      μ hH2 hz0 hz1).1

/-- The relative Fisher information associated with the preceding canonical
OU-output setting is exactly the public genuine OU mixture Fisher integral. -/
lemma relativeFisher_ouLaw_canonical_of_contDiff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] {z : ℝ}
    (hz0 : 0 ≤ z) (hz1 : z < 1)
    (hH2 : Integrable (fun h : E ↦ ‖h‖ ^ 2) μ)
    (hsmooth : ContDiff ℝ ∞
      (vectorMixtureDensity μ (Real.sqrt z) (ouNoiseVariance z))) :
    relativeFisher (ouLaw μ z)
      (smoothFiniteRelativeFisherSetting_ouLaw_of_contDiff
        μ hz0 hz1 hH2 hsmooth).density = vectorOURelativeFisher μ z := rfl

namespace Dissipation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Interior strengthened OU contraction, conditional exactly on the
strengthened LSI being available at every later OU output.  The derivative
and the original-source Fisher notation come from the accepted ordinary
chain; the strengthened inequality itself is not inferred from that chain. -/
theorem ouDeficit_le_rpow_mul_one_interior_of_strengthenedLSI
    (μ : Measure E) [IsProbabilityMeasure μ]
    (s : SmoothFiniteRelativeFisherSetting μ) {K : ℝ}
    (hK : 1 ≤ K) (hmgf : HasSubgaussianMGF μ K) {c z : ℝ}
    (hz0 : 0 < z) (hz1 : z < 1)
    (hlsi : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      2 * c * ouDeficit μ x ≤ vectorOURelativeFisher μ x) :
    ouDeficit μ z ≤ z ^ c * ouDeficit μ 1 := by
  have hbound (b : ℝ) (hzb : z < b) (hb1 : b < 1) :
      ouDeficit μ z ≤ (z / b) ^ c * ouDeficit μ b := by
    apply ouDeficit_le_rpow_ratio_of_strengthenedLSI
      (D := ouDeficit μ) (M := ouConditionalSourceScoreSq μ s) hz0 hzb.le
    · intro x hx
      have hx0 : 0 < x := hz0.trans_le hx.1
      have hx1 : x < 1 := hx.2.trans_lt hb1
      exact hasDerivAt_ouDeficit_of_subgaussianMGF μ s hK hmgf hx0 hx1
    · intro x hx
      have hx0 : 0 < x := hz0.trans_le hx.1
      have hx1 : x < 1 := hx.2.trans_lt hb1
      rw [← (ouConditionalSourceScoreSq_integrable_and_vectorOURelativeFisher
        μ s hx0 hx1).2.2.1]
      exact hlsi x ⟨hx0, hx1⟩
  have hratio : Tendsto (fun b : ℝ ↦ z / b) (𝓝[<] (1 : ℝ)) (𝓝 z) := by
    have hcont : ContinuousAt (fun b : ℝ ↦ z / b) 1 := by
      fun_prop (disch := norm_num)
    simpa only [div_one] using
      hcont.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1)
  have hrpow : Tendsto (fun b : ℝ ↦ (z / b) ^ c) (𝓝[<] (1 : ℝ))
      (𝓝 (z ^ c)) :=
    (Real.continuousAt_rpow_const z c (Or.inl hz0.ne')).tendsto.comp hratio
  have hlim : Tendsto (fun b : ℝ ↦ (z / b) ^ c * ouDeficit μ b)
      (𝓝[<] (1 : ℝ)) (𝓝 (z ^ c * ouDeficit μ 1)) :=
    hrpow.mul (tendsto_ouDeficit_one_left_smoothFiniteRelativeFisher μ s)
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin,
    (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1) (Ioi_mem_nhds hz1)]
    with b hb1 hzb
  exact hbound b hzb hb1

/-- Smooth-source strengthened contraction on the closed parameter interval.
The only input beyond the public ordinary-MGF dissipation chain is the
pointwise strengthened LSI at the actual intermediate OU laws. -/
theorem ouDeficit_le_rpow_mul_one_of_strengthenedLSI
    (μ : Measure E) [IsProbabilityMeasure μ]
    (s : SmoothFiniteRelativeFisherSetting μ) {K : ℝ}
    (hK : 1 ≤ K) (hmgf : HasSubgaussianMGF μ K) {z : ℝ}
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hlsi : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      2 * (1 + 1 / (K + 2)) * ouDeficit μ x ≤ vectorOURelativeFisher μ x) :
    ouDeficit μ z ≤ z ^ (1 + 1 / (K + 2)) * ouDeficit μ 1 := by
  have hc : 0 < 1 + 1 / (K + 2) := by
    have : 0 < K + 2 := by linarith
    positivity
  rcases hz0.eq_or_lt with rfl | hz0pos
  · have hzpow : (0 : ℝ) ^ (1 + 1 / (K + 2)) = 0 := Real.zero_rpow hc.ne'
    rw [ouDeficit_zero, hzpow, zero_mul]
  rcases hz1.eq_or_lt with rfl | hz1lt
  · simp
  exact ouDeficit_le_rpow_mul_one_interior_of_strengthenedLSI
    μ s hK hmgf hz0pos hz1lt hlsi

/-- A's smooth strengthened LSI, supplied at fixed `K`, applies to every
intermediate law of every regularization of `μ`.  The semigroup and the
proved decomposition-independence of relative Fisher information give the
required score parameters exactly. -/
lemma strengthenedLSI_ouLaw_of_contDiff
    (μ : Measure E) [IsProbabilityMeasure μ] {K : ℝ}
    (hK : 1 ≤ K) (hmgf : HasSubgaussianMGF μ K)
    (hA : ∀ (ν : Measure E) [IsProbabilityMeasure ν]
      (q : SmoothFiniteRelativeFisherSetting ν), HasSubgaussianMGF ν K →
      2 * (1 + 1 / (K + 2)) * (klDiv ν (stdGaussian E)).toReal ≤
        relativeFisher ν q.density)
    (hsmooth : ∀ {y : ℝ}, y < 1 → ContDiff ℝ ∞
      (vectorMixtureDensity μ (Real.sqrt y) (ouNoiseVariance y)))
    {r x : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    2 * (1 + 1 / (K + 2)) * ouDeficit (ouLaw μ r) x ≤
      vectorOURelativeFisher (ouLaw μ r) x := by
  letI : IsProbabilityMeasure (ouLaw μ r) := by unfold ouLaw; infer_instance
  have hrx_le : r * x ≤ x := by
    simpa using mul_le_mul_of_nonneg_right hr1 hx0
  have hrx1 : r * x < 1 := hrx_le.trans_lt hx1
  letI : IsProbabilityMeasure (ouLaw μ (r * x)) := by unfold ouLaw; infer_instance
  have hH2 : Integrable (fun h : E ↦ ‖h‖ ^ 2) μ :=
    integrable_norm_pow_of_vector_hasSubgaussianMGF (zero_le_one.trans hK) hmgf 2
  have hs := hsmooth hrx1
  have hF := relativeFisher_ouLaw_canonical_of_contDiff μ
    (mul_nonneg hr0 hx0) hrx1 hH2 hs
  change 2 * (1 + 1 / (K + 2)) *
    (klDiv (ouLaw (ouLaw μ r) x) (stdGaussian E)).toReal ≤ _
  rw [ouLaw_mul μ hr0 hr1 hx0 hx1.le,
    vectorOURelativeFisher_mul μ hr0 hr1 hx0 hx1, ← hF]
  exact hA (ouLaw μ (r * x))
    (smoothFiniteRelativeFisherSetting_ouLaw_of_contDiff μ
      (mul_nonneg hr0 hx0) hrx1 hH2 hs)
    (hasSubgaussianMGF_ouLaw hmgf hK (mul_nonneg hr0 hx0) hrx1.le)

/-- **Regularized arbitrary-source contraction.**  Apart from the frozen
`K ≥ 1` directional MGF and finite original Gaussian KL, there are exactly
 two analytical inputs: A's strengthened LSI for smooth `K`-MGF laws, and
full smoothness of the true Gaussian-mixture densities at positive noise.
No third/fourth moment premise is added and no smoothness is imposed on the
original source. -/
theorem ouDeficit_le_rpow_mul_of_strengthenedLSI_of_contDiff
    (μ : Measure E) [IsProbabilityMeasure μ] {K : ℝ}
    (hK : 1 ≤ K) (hmgf : HasSubgaussianMGF μ K)
    (hD : klDiv μ (stdGaussian E) ≠ (∞ : ℝ≥0∞))
    (hA : ∀ (ν : Measure E) [IsProbabilityMeasure ν]
      (q : SmoothFiniteRelativeFisherSetting ν), HasSubgaussianMGF ν K →
      2 * (1 + 1 / (K + 2)) * (klDiv ν (stdGaussian E)).toReal ≤
        relativeFisher ν q.density)
    (hsmooth : ∀ {y : ℝ}, y < 1 → ContDiff ℝ ∞
      (vectorMixtureDensity μ (Real.sqrt y) (ouNoiseVariance y)))
    {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    ouDeficit μ z ≤ z ^ (1 + 1 / (K + 2)) *
      (klDiv μ (stdGaussian E)).toReal := by
  have hc : 0 < 1 + 1 / (K + 2) := by
    have : 0 < K + 2 := by linarith
    positivity
  have hH2 : Integrable (fun h : E ↦ ‖h‖ ^ 2) μ :=
    integrable_norm_pow_of_vector_hasSubgaussianMGF (zero_le_one.trans hK) hmgf 2
  rcases hz0.eq_or_lt with rfl | hz0pos
  · have hzpow : (0 : ℝ) ^ (1 + 1 / (K + 2)) = 0 := Real.zero_rpow hc.ne'
    rw [ouDeficit_zero, hzpow, zero_mul]
  rcases hz1.eq_or_lt with rfl | hz1lt
  · simp [ouDeficit_one]
  rw [← ouDeficit_one]
  have hbound (r : ℝ) (hzr : z < r) (hr1 : r < 1) :
      ouDeficit μ z ≤ (z / r) ^ (1 + 1 / (K + 2)) * ouDeficit μ r := by
    have hr0 : 0 < r := hz0pos.trans hzr
    letI : IsProbabilityMeasure (ouLaw μ r) := by unfold ouLaw; infer_instance
    have hw0 : 0 ≤ z / r := div_nonneg hz0pos.le hr0.le
    have hw1 : z / r ≤ 1 := (div_le_one hr0).2 hzr.le
    have hlaw : ouLaw (ouLaw μ r) (z / r) = ouLaw μ z := by
      rw [ouLaw_mul μ hr0.le hr1.le hw0 hw1]
      congr 1
      field_simp
    have hs := hsmooth hr1
    let sr : SmoothFiniteRelativeFisherSetting (ouLaw μ r) :=
      smoothFiniteRelativeFisherSetting_ouLaw_of_contDiff μ hr0.le hr1 hH2 hs
    have hb := ouDeficit_le_rpow_mul_one_of_strengthenedLSI
      (ouLaw μ r) sr hK (hasSubgaussianMGF_ouLaw hmgf hK hr0.le hr1.le)
      hw0 hw1 (fun x hx ↦ strengthenedLSI_ouLaw_of_contDiff μ hK hmgf hA hsmooth
        hr0.le hr1.le hx.1.le hx.2)
    unfold ouDeficit at hb ⊢
    simpa only [hlaw, ouLaw_one] using hb
  have hratio : Tendsto (fun r : ℝ ↦ z / r) (𝓝[<] (1 : ℝ)) (𝓝 z) := by
    have hcont : ContinuousAt (fun r : ℝ ↦ z / r) 1 := by
      fun_prop (disch := norm_num)
    simpa only [div_one] using
      hcont.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1)
  have hrpow : Tendsto (fun r : ℝ ↦ (z / r) ^ (1 + 1 / (K + 2)))
      (𝓝[<] (1 : ℝ)) (𝓝 (z ^ (1 + 1 / (K + 2)))) :=
    (Real.continuousAt_rpow_const z (1 + 1 / (K + 2))
      (Or.inl hz0pos.ne')).tendsto.comp hratio
  have hlim : Tendsto (fun r : ℝ ↦ (z / r) ^ (1 + 1 / (K + 2)) * ouDeficit μ r)
      (𝓝[<] (1 : ℝ)) (𝓝 (z ^ (1 + 1 / (K + 2)) * ouDeficit μ 1)) :=
    hrpow.mul (tendsto_ouDeficit_one_left μ hD)
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin,
    (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1) (Ioi_mem_nhds hz1lt)]
    with r hr1 hzr
  exact hbound r hzr hr1

end Dissipation

end
end GaussianZ.OUModel

#print axioms GaussianZ.OUModel.ouDeficit_le_rpow_ratio_of_strengthenedLSI
#print axioms GaussianZ.OUModel.charFun_ouLaw
#print axioms GaussianZ.OUModel.ouLaw_mul
#print axioms GaussianZ.OUModel.smoothFiniteRelativeFisherSetting_ouLaw_of_contDiff
#print axioms GaussianZ.OUModel.relativeFisher_ouLaw_canonical_of_contDiff
#print axioms GaussianZ.OUModel.Dissipation.ouDeficit_le_rpow_mul_one_interior_of_strengthenedLSI
#print axioms GaussianZ.OUModel.Dissipation.ouDeficit_le_rpow_mul_one_of_strengthenedLSI


namespace GaussianZ.OUModel

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set
open scoped ENNReal NNReal RealInnerProductSpace Topology ContDiff BigOperators

/-- The precise smoothness interface used by regularization follows from
smoothness of every genuine positive-variance Gaussian mixture.  No smoothness
or moment hypothesis on the source is added. -/
lemma originalOUMixtures_contDiff_of_forall_positiveVariance
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ]
    (h : ∀ (a : ℝ) (v : ℝ≥0), v ≠ 0 →
      ContDiff ℝ ∞ (vectorMixtureDensity μ a v)) :
    ∀ {y : ℝ}, y < 1 → ContDiff ℝ ∞
      (vectorMixtureDensity μ (Real.sqrt y) (ouNoiseVariance y)) := by
  intro y hy
  exact h _ _ (ouNoiseVariance_ne_zero hy)

namespace Dissipation

/-- The physical `K = 8` specialization of arbitrary-source regularized
contraction, with its two analytical premises still explicit. -/
theorem ouDeficit_le_rpow_eleven_div_ten_of_strengthenedLSI_of_contDiff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ]
    (hmgf : HasSubgaussianMGF μ (8 : ℝ))
    (hD : klDiv μ (stdGaussian E) ≠ (∞ : ℝ≥0∞))
    (hA : ∀ (ν : Measure E) [IsProbabilityMeasure ν]
      (q : SmoothFiniteRelativeFisherSetting ν), HasSubgaussianMGF ν (8 : ℝ) →
      2 * (1 + 1 / ((8 : ℝ) + 2)) * (klDiv ν (stdGaussian E)).toReal ≤
        relativeFisher ν q.density)
    (hsmooth : ∀ {y : ℝ}, y < 1 → ContDiff ℝ ∞
      (vectorMixtureDensity μ (Real.sqrt y) (ouNoiseVariance y)))
    {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    ouDeficit μ z ≤ z ^ (11 / 10 : ℝ) *
      (klDiv μ (stdGaussian E)).toReal := by
  have hexponent : 1 + 1 / ((8 : ℝ) + 2) = 11 / 10 := by norm_num
  have h := ouDeficit_le_rpow_mul_of_strengthenedLSI_of_contDiff
    μ (K := (8 : ℝ)) (by norm_num) hmgf hD hA hsmooth hz0 hz1
  rwa [hexponent] at h

end Dissipation
end GaussianZ.OUModel

#print axioms GaussianZ.OUModel.vectorMixtureDensity_eq_of_law_eq
#print axioms GaussianZ.OUModel.vectorMixtureRelativeScore_eq_of_law_eq
#print axioms GaussianZ.OUModel.vectorOURelativeFisher_mul
#print axioms GaussianZ.OUModel.Dissipation.strengthenedLSI_ouLaw_of_contDiff
#print axioms GaussianZ.OUModel.Dissipation.ouDeficit_le_rpow_mul_of_strengthenedLSI_of_contDiff
#print axioms GaussianZ.OUModel.originalOUMixtures_contDiff_of_forall_positiveVariance
#print axioms GaussianZ.OUModel.Dissipation.ouDeficit_le_rpow_eleven_div_ten_of_strengthenedLSI_of_contDiff
