import GaussianZ.RD.AttainmentCompactness
import GaussianZ.Analysis.OUGibbs

/-!
# Joint weak lower semicontinuity of KL divergence

This overlay develops the varying-reference step omitted by
`GaussianZ.RD.AttainmentCompactness`.  The variational tests used against weak
convergence are bounded and continuous.  Unbounded log-likelihood ratios occur
only in endpoint truncation arguments.
-/

namespace GaussianZ.RD.Attainment

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open InformationTheory
open scoped ENNReal NNReal Topology BoundedContinuousFunction

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]

/-- The exponential of a bounded continuous real test, with an explicit bound. -/
def bcfExp (f : X →ᵇ ℝ) : X →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x ↦ Real.exp (f x)) (Real.continuous_exp.comp f.continuous)
    (Real.exp ‖f‖) (fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (f.apply_le_norm x))

@[simp] lemma bcfExp_apply (f : X →ᵇ ℝ) (x : X) : bcfExp f x = Real.exp (f x) := rfl

/-- The real Donsker--Varadhan test objective. -/
def dvObjective (μ ν : Measure X) (f : X → ℝ) : ℝ :=
  (∫ x, f x ∂μ) - Real.log (∫ x, Real.exp (f x) ∂ν)

/-- Gibbs' inequality in extended nonnegative form.  Infinite KL needs no
absolute-continuity or integrability hypothesis. -/
lemma ofReal_dvObjective_le_klDiv
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : X →ᵇ ℝ) :
    ENNReal.ofReal (dvObjective μ ν f) ≤ klDiv μ ν := by
  by_cases htop : klDiv μ ν = ∞
  · simp [htop]
  obtain ⟨hμν, hllr⟩ := klDiv_ne_top_iff.mp htop
  have hexp_int : Integrable (fun x ↦ Real.exp (f x)) ν := by
    change Integrable (bcfExp f : X → ℝ) ν
    exact (bcfExp f).integrable ν
  have hreal := GaussianZ.OUModel.integral_sub_log_integral_exp_le_toReal_klDiv
    (f : X → ℝ) hμν hllr hexp_int (f.integrable μ)
  calc
    ENNReal.ofReal (dvObjective μ ν f) ≤ ENNReal.ofReal ((klDiv μ ν).toReal) :=
      ENNReal.ofReal_le_ofReal hreal
    _ = klDiv μ ν := ENNReal.ofReal_toReal htop

/-- Weak convergence gives convergence of every bounded-continuous DV objective,
including the changing reference measure in the logarithmic MGF term. -/
lemma tendsto_dvObjective
    [SecondCountableTopology X] [TopologicalSpace.PseudoMetrizableSpace X]
    {ι : Type*} {L : Filter ι} {μ ν : ι → ProbabilityMeasure X}
    {μ₀ ν₀ : ProbabilityMeasure X}
    (hμ : Tendsto μ L (𝓝 μ₀)) (hν : Tendsto ν L (𝓝 ν₀)) (f : X →ᵇ ℝ) :
    Tendsto (fun i ↦ dvObjective (μ i : Measure X) (ν i : Measure X) f) L
      (𝓝 (dvObjective (μ₀ : Measure X) (ν₀ : Measure X) f)) := by
  have hint : Tendsto (fun i ↦ ∫ x, f x ∂(μ i : Measure X)) L
      (𝓝 (∫ x, f x ∂(μ₀ : Measure X))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ f
  have hexp : Tendsto (fun i ↦ ∫ x, Real.exp (f x) ∂(ν i : Measure X)) L
      (𝓝 (∫ x, Real.exp (f x) ∂(ν₀ : Measure X))) := by
    simpa only [bcfExp_apply] using
      ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν (bcfExp f)
  have hexp_int : Integrable (fun x ↦ Real.exp (f x)) (ν₀ : Measure X) := by
    change Integrable (bcfExp f : X → ℝ) (ν₀ : Measure X)
    exact (bcfExp f).integrable (ν₀ : Measure X)
  have hpos : 0 < ∫ x, Real.exp (f x) ∂(ν₀ : Measure X) :=
    integral_exp_pos hexp_int
  exact hint.sub (hexp.log hpos.ne')

/-- The equivalent Young/Fenchel test objective.  Unlike `dvObjective`, this
is affine in each measure and needs no logarithm-continuity argument. -/
def youngObjective (μ ν : Measure X) (f : X → ℝ) : ℝ :=
  (∫ x, f x ∂μ) + 1 - ∫ x, Real.exp (f x) ∂ν

lemma youngObjective_le_dvObjective
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : X →ᵇ ℝ) :
    youngObjective μ ν f ≤ dvObjective μ ν f := by
  have hexp_int : Integrable (fun x ↦ Real.exp (f x)) ν := by
    change Integrable (bcfExp f : X → ℝ) ν
    exact (bcfExp f).integrable ν
  have hlog := Real.log_le_sub_one_of_pos (integral_exp_pos hexp_int)
  unfold youngObjective dvObjective
  linarith

lemma ofReal_youngObjective_le_klDiv
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : X →ᵇ ℝ) :
    ENNReal.ofReal (youngObjective μ ν f) ≤ klDiv μ ν :=
  (ENNReal.ofReal_le_ofReal (youngObjective_le_dvObjective μ ν f)).trans
    (ofReal_dvObjective_le_klDiv μ ν f)

lemma tendsto_youngObjective
    [SecondCountableTopology X] [TopologicalSpace.PseudoMetrizableSpace X]
    {ι : Type*} {L : Filter ι} {μ ν : ι → ProbabilityMeasure X}
    {μ₀ ν₀ : ProbabilityMeasure X}
    (hμ : Tendsto μ L (𝓝 μ₀)) (hν : Tendsto ν L (𝓝 ν₀)) (f : X →ᵇ ℝ) :
    Tendsto (fun i ↦ youngObjective (μ i : Measure X) (ν i : Measure X) f) L
      (𝓝 (youngObjective (μ₀ : Measure X) (ν₀ : Measure X) f)) := by
  have hint : Tendsto (fun i ↦ ∫ x, f x ∂(μ i : Measure X)) L
      (𝓝 (∫ x, f x ∂(μ₀ : Measure X))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ f
  have hexp : Tendsto (fun i ↦ ∫ x, Real.exp (f x) ∂(ν i : Measure X)) L
      (𝓝 (∫ x, Real.exp (f x) ∂(ν₀ : Measure X))) := by
    simpa only [bcfExp_apply] using
      ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν (bcfExp f)
  exact (hint.add_const 1).sub hexp

/-- Truncation to a symmetric real interval, before bundling continuous
instances. -/
def clampReal (A x : ℝ) : ℝ := max (-A) (min A x)

lemma abs_clampReal_sub_clampReal_le (A x y : ℝ) :
    |clampReal A x - clampReal A y| ≤ |x - y| := by
  have h := ((LipschitzWith.id.const_min A).const_max (-A)).dist_le_mul x y
  simpa only [clampReal, id_eq, Real.dist_eq, NNReal.coe_one, one_mul] using h

lemma abs_clampReal_le (A x : ℝ) (hA : 0 ≤ A) : |clampReal A x| ≤ A := by
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

lemma clampReal_of_mem_Icc {A x : ℝ} (hx : |x| ≤ A) : clampReal A x = x := by
  rw [abs_le] at hx
  simp [clampReal, min_eq_right hx.2, max_eq_right hx.1]

/-- A bounded-continuous truncation with the same symmetric bound. -/
def bcfClamp (A : ℝ) (hA : 0 ≤ A) (f : X →ᵇ ℝ) : X →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ clampReal A (f x))
    (continuous_const.max (continuous_const.min f.continuous)) A
    (fun x ↦ by simpa only [Real.norm_eq_abs] using abs_clampReal_le A (f x) hA)

@[simp] lemma bcfClamp_apply (A : ℝ) (hA : 0 ≤ A) (f : X →ᵇ ℝ) (x : X) :
    bcfClamp A hA f x = clampReal A (f x) := rfl

/-- On an interval of length `2A`, the exponential is Lipschitz with constant
`exp A`. -/
lemma abs_exp_sub_exp_le_of_mem_Icc {A x y : ℝ} (hA : 0 ≤ A)
    (hx : |x| ≤ A) (hy : |y| ≤ A) :
    |Real.exp x - Real.exp y| ≤ Real.exp A * |x - y| := by
  have hsub (u v : ℝ) (huv : u ≤ v) (hu : |u| ≤ A) (hv : |v| ≤ A) :
      Real.exp v - Real.exp u ≤ Real.exp A * (v - u) := by
    have hd : 0 ≤ v - u := sub_nonneg.mpr huv
    have hbase := Real.add_one_le_exp (-(v - u))
    have hmul := mul_le_mul_of_nonneg_left hbase (Real.exp_pos (v - u)).le
    have hmul' : Real.exp (v - u) * (-(v - u) + 1) ≤ 1 := by
      calc
        Real.exp (v - u) * (-(v - u) + 1) ≤
            Real.exp (v - u) * Real.exp (-(v - u)) := hmul
        _ = 1 := by rw [← Real.exp_add]; simp
    have hexp_sub_one : Real.exp (v - u) - 1 ≤ (v - u) * Real.exp (v - u) := by
      have he : 0 < Real.exp (v - u) := Real.exp_pos _
      nlinarith
    have hEv : Real.exp v = Real.exp u * Real.exp (v - u) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      Real.exp v - Real.exp u = Real.exp u * (Real.exp (v - u) - 1) := by
        rw [hEv]
        ring
      _ ≤ Real.exp u * ((v - u) * Real.exp (v - u)) :=
        mul_le_mul_of_nonneg_left hexp_sub_one (Real.exp_pos _).le
      _ = (v - u) * Real.exp v := by
        rw [hEv]
        ring
      _ ≤ Real.exp A * (v - u) := by
        rw [abs_le] at hv
        have he : Real.exp v ≤ Real.exp A := Real.exp_le_exp.mpr hv.2
        nlinarith [Real.exp_pos u, Real.exp_pos v, Real.exp_pos A]
  rcases le_total x y with hxy | hyx
  · calc
      |Real.exp x - Real.exp y| = Real.exp y - Real.exp x := by
        simpa only [neg_sub] using abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr hxy))
      _ ≤ Real.exp A * (y - x) := hsub x y hxy hx hy
      _ = Real.exp A * |x - y| := by rw [abs_of_nonpos (sub_nonpos.mpr hxy)]; ring
  · calc
      |Real.exp x - Real.exp y| = Real.exp x - Real.exp y :=
        abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hyx))
      _ ≤ Real.exp A * (x - y) := hsub y x hyx hy hx
      _ = Real.exp A * |x - y| := by rw [abs_of_nonneg (sub_nonneg.mpr hyx)]

/-- Quantitative stability of the Young objective under a common bounded
`L¹(μ+ν)` approximation. -/
lemma youngObjective_sub_le_of_bounded
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f g : X → ℝ) (hfm : Measurable f) (hgm : Measurable g)
    {A : ℝ} (hA : 0 ≤ A) (hf : ∀ x, |f x| ≤ A) (hg : ∀ x, |g x| ≤ A) :
    youngObjective μ ν f - youngObjective μ ν g ≤
      (1 + Real.exp A) * ∫ x, |f x - g x| ∂(μ + ν) := by
  let δ : X → ℝ := fun x ↦ |f x - g x|
  have hμsum : μ ≤ μ + ν := Measure.le_add_right le_rfl
  have hνsum : ν ≤ μ + ν := Measure.le_add_left le_rfl
  have hfint : Integrable f (μ + ν) := Integrable.of_bound hfm.aestronglyMeasurable A
    (ae_of_all _ fun x ↦ by simpa only [Real.norm_eq_abs] using hf x)
  have hgint : Integrable g (μ + ν) := Integrable.of_bound hgm.aestronglyMeasurable A
    (ae_of_all _ fun x ↦ by simpa only [Real.norm_eq_abs] using hg x)
  have hδmeas : Measurable δ := (hfm.sub hgm).abs
  have hδint : Integrable δ (μ + ν) := by
    apply Integrable.of_bound hδmeas.aestronglyMeasurable (2 * A)
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
    exact (abs_sub _ _).trans (by linarith [hf x, hg x])
  have hfexp : Integrable (fun x ↦ Real.exp (f x)) (μ + ν) := by
    apply Integrable.of_bound (Real.measurable_exp.comp hfm).aestronglyMeasurable
      (Real.exp A)
    filter_upwards [] with x
    change ‖Real.exp (f x)‖ ≤ Real.exp A
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (le_trans (le_abs_self _) (hf x))
  have hgexp : Integrable (fun x ↦ Real.exp (g x)) (μ + ν) := by
    apply Integrable.of_bound (Real.measurable_exp.comp hgm).aestronglyMeasurable
      (Real.exp A)
    filter_upwards [] with x
    change ‖Real.exp (g x)‖ ≤ Real.exp A
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (le_trans (le_abs_self _) (hg x))
  have hfirst : |∫ x, (f x - g x) ∂μ| ≤ ∫ x, δ x ∂(μ + ν) := by
    calc
      |∫ x, (f x - g x) ∂μ| ≤ ∫ x, |f x - g x| ∂μ :=
        abs_integral_le_integral_abs
      _ ≤ ∫ x, δ x ∂(μ + ν) :=
        integral_mono_measure hμsum (ae_of_all _ fun x ↦ abs_nonneg _) hδint
  have hsecond : |∫ x, (Real.exp (f x) - Real.exp (g x)) ∂ν| ≤
      Real.exp A * ∫ x, δ x ∂(μ + ν) := by
    have hexpdiff : Integrable (fun x ↦ |Real.exp (f x) - Real.exp (g x)|) (μ + ν) :=
      (hfexp.sub hgexp).abs
    calc
      |∫ x, (Real.exp (f x) - Real.exp (g x)) ∂ν| ≤
          ∫ x, |Real.exp (f x) - Real.exp (g x)| ∂ν :=
        abs_integral_le_integral_abs
      _ ≤ ∫ x, Real.exp A * δ x ∂ν := by
        apply integral_mono (hexpdiff.mono_measure hνsum)
          ((hδint.const_mul (Real.exp A)).mono_measure hνsum)
        intro x
        exact abs_exp_sub_exp_le_of_mem_Icc hA (hf x) (hg x)
      _ = Real.exp A * ∫ x, δ x ∂ν := integral_const_mul _ _
      _ ≤ Real.exp A * ∫ x, δ x ∂(μ + ν) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        exact integral_mono_measure hνsum (ae_of_all _ fun x ↦ abs_nonneg _) hδint
  have hparts :
      youngObjective μ ν f - youngObjective μ ν g =
        (∫ x, (f x - g x) ∂μ) - ∫ x, (Real.exp (f x) - Real.exp (g x)) ∂ν := by
    unfold youngObjective
    rw [integral_sub (hfint.mono_measure hμsum) (hgint.mono_measure hμsum),
      integral_sub (hfexp.mono_measure hνsum) (hgexp.mono_measure hνsum)]
    ring
  rw [hparts]
  have h1 : (∫ x, (f x - g x) ∂μ) ≤ ∫ x, δ x ∂(μ + ν) :=
    (le_abs_self _).trans hfirst
  have h2 : -(∫ x, (Real.exp (f x) - Real.exp (g x)) ∂ν) ≤
      Real.exp A * ∫ x, δ x ∂(μ + ν) :=
    (neg_le_abs _).trans hsecond
  dsimp only [δ] at h1 h2 ⊢
  nlinarith

/-- Bounded measurable tests can be replaced by bounded continuous tests with
arbitrarily small loss in the Young objective. -/
lemma exists_bcf_youngObjective_sub_le
    [BorelSpace X] [NormalSpace X] [TopologicalSpace.PseudoMetrizableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : X → ℝ) (hfm : Measurable f) {A : ℝ} (hA : 0 ≤ A)
    (hf : ∀ x, |f x| ≤ A) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : X →ᵇ ℝ, (∀ x, |g x| ≤ A) ∧
      youngObjective μ ν f - youngObjective μ ν g ≤ ε := by
  let C : ℝ := 1 + Real.exp A
  have hC : 0 < C := by dsimp [C]; positivity
  have hfint : Integrable f (μ + ν) := Integrable.of_bound hfm.aestronglyMeasurable A
    (ae_of_all _ fun x ↦ by simpa only [Real.norm_eq_abs] using hf x)
  obtain ⟨g, hgerror, hgint⟩ := hfint.exists_boundedContinuous_integral_sub_le
    (ε := ε / C) (div_pos hε hC)
  let g' : X →ᵇ ℝ := bcfClamp A hA g
  have hclamp (x : X) : clampReal A (f x) = f x := clampReal_of_mem_Icc (hf x)
  have hpoint (x : X) : |f x - g' x| ≤ |f x - g x| := by
    calc
      |f x - g' x| = |clampReal A (f x) - clampReal A (g x)| := by
        rw [hclamp x]
        rfl
      _ ≤ |f x - g x| := abs_clampReal_sub_clampReal_le A (f x) (g x)
  have hg'bound (x : X) : |g' x| ≤ A := abs_clampReal_le A (g x) hA
  have herror : (∫ x, |f x - g' x| ∂(μ + ν)) ≤ ε / C := by
    calc
      (∫ x, |f x - g' x| ∂(μ + ν)) ≤ ∫ x, ‖f x - g x‖ ∂(μ + ν) := by
        apply integral_mono ((hfint.sub (g'.integrable (μ + ν))).abs)
          ((hfint.sub hgint).norm)
        intro x
        simpa only [Pi.sub_apply, Real.norm_eq_abs] using hpoint x
      _ ≤ ε / C := hgerror
  refine ⟨g', hg'bound, ?_⟩
  calc
    youngObjective μ ν f - youngObjective μ ν g' ≤
        C * ∫ x, |f x - g' x| ∂(μ + ν) := by
      exact youngObjective_sub_le_of_bounded μ ν f g' hfm g'.continuous.measurable hA hf hg'bound
    _ ≤ C * (ε / C) := mul_le_mul_of_nonneg_left herror hC.le
    _ = ε := by field_simp

end
end GaussianZ.RD.Attainment

#print axioms GaussianZ.RD.Attainment.ofReal_dvObjective_le_klDiv
#print axioms GaussianZ.RD.Attainment.tendsto_dvObjective
#print axioms GaussianZ.RD.Attainment.ofReal_youngObjective_le_klDiv
#print axioms GaussianZ.RD.Attainment.tendsto_youngObjective
#print axioms GaussianZ.RD.Attainment.abs_exp_sub_exp_le_of_mem_Icc
