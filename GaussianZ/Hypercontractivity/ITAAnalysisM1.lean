/-
Copyright (c) 2026 GaussianZ contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# ITA14 Theorem 2: the analytic half of the attainment proof

This file formalises, sorry-free and against Mathlib only, the *measure-theoretic* part of the
attainment proof of Theorem 2 of C. Nair, *An extremal inequality related to hypercontractivity
of Gaussian random variables* (ITA 2014), together with the finite-dimensional purification step.

The priced functional is `φ(μ) = h(Y) - λ p h(X,Y) + λ (p-1) h(X)` on laws `μ` of `(X,Y)` on
`ℝ²`, and the identity `φ = (1-λp) h(Y) - λ h(X) + λ p I(X;Y)` (with coefficients `(-,-,+)`
when `1 < p` and `1/p < λ < 1`) is proved in `GaussianZ.Hypercontractivity.ITAExistence`
(`normal_form`, `signs`).  Everything here is stated relative to the two analytic inputs
`h` upper semicontinuous and `I` lower semicontinuous; the differential-entropy and
mutual-information theory itself is *not* in this file (see the table).

## What is proved here

| item | statement | status |
| ---- | --------- | ------ |
| (F)  | `lintegral_le_liminf_lintegral_of_lsc`: Portmanteau for a lower semicontinuous nonnegative integrand, `∫⁻ g dμ ≤ liminf ∫⁻ g dμₙ` along a weakly convergent sequence | proved |
| (F') | `lowerSemicontinuous_lintegral_ofReal_of_lsc`: `μ ↦ ∫⁻ ofReal (g x) ∂μ` is *lower semicontinuous* on `ProbabilityMeasure X` for `g` lsc and `g ≥ 0` | proved |
| (F'')| `isClosed_of_isSeqClosed_of_pseudoMetrizable`: in a pseudo-metrizable space, sequentially closed sets are closed (a `SequentialSpace` instance Mathlib lacks) | proved |
| (E)  | `isCompact_setOf_lintegral_le`: for `g` lsc, `g ≥ 0` with compact sublevel sets, `{μ : P(X) | ∫ g dμ ≤ R}` is **compact** in the weak topology (tightness by Markov, closedness by (F'), Prokhorov) | proved |
| (E') | `isCompact_secondMoment_ball`: the second-moment ball `{μ : P(ℝ²) | ∫ ‖z‖² dμ ≤ R}` is compact | proved |
| (D)  | `lowerSemicontinuous_priced`: `φ = (1-λp) h_Y - λ h_X + λ p I` is lower semicontinuous as soon as `h_Y, h_X` are upper and `I` is lower semicontinuous, for `1-λp ≤ 0 ≤ λp` | proved |
| (D') | `priced_lower_bound`: on `{h_Y ≤ A, h_X ≤ B, 0 ≤ I}` one has `φ ≥ (1-λp) A - λ B` | proved |
| (A') | `exists_minimiser_of_compact`: a lower semicontinuous functional attains its infimum on a nonempty compact set (Mathlib's `LowerSemicontinuousOn.exists_isMinOn`, packaged) | proved |
| (E'')| `isCompact_quadratic_sublevel`: the sublevels of `z ↦ x² + y²` in `ℝ²` are compact | proved |
| (E''')| `isTightMeasureSet_setOf_lintegral_le`: Markov gives tightness of `{μ : ∫ g dμ ≤ R}` | proved |
| (G)  | `exists_nontrivial_weights`: a family of more than `d+1` points of `ℝ^d` carries a nontrivial affine relation `∑ w = 0`, `∑ w i • Q i = 0` (the `finrank` argument) | proved |
| (G') | `exists_smaller_support`: moving a nonnegative weight vector along such a relation to the endpoint of the admissible line keeps the total mass and the barycentre and makes the support strictly smaller | proved |
| (G'')| `exists_reduced_weights`: hence any nonnegative weight vector can be carried by at most `d+1` points with the same mass and barycentre (`d = 3` gives the `|U| ≤ 4` of ITA14) | proved |
| capst.| `exists_minimiser_priced`: with `h_Y, h_X` weakly upper and `I` weakly lower semicontinuous, `φ` **attains** its infimum on the second-moment ball of `P(ℝ²)` | proved |

## What is *assumed* (the analytic inputs, not proved here)

* `h : P(ℝ²) → ℝ` is the differential entropy, weakly **upper** semicontinuous on the class
  of laws with a second-moment bound (`UpperSemicontinuous h`);
* `I : P(ℝ²) → ℝ` is the mutual information, weakly **lower** semicontinuous
  (`LowerSemicontinuous I`), `0 ≤ I`;
* the maximum-entropy bounds `h(Y) ≤ ½ log(2πe Σ_22)`, `h(X) ≤ ½ log(2πe Σ_11)`
  (item (A) of the task) enter only through the two numbers `A` and `B` of `(D')`.

## What is *not* done, and why

* Items (A), (B), (C) (differential entropy, its weak upper semicontinuity, and weak lower
  semicontinuity of mutual information) need a differential-entropy API which Mathlib does
  not have at all (there is no `h(μ) = -∫ log f dμ`, no max-entropy bound, and no
  `h(μ) = inf_{t>0} h(μ * N(0,tI))`); they are not attempted here.
* The two-level statement "the set of `Π ∈ P(P(ℝ²))` with `∫ (Cov ν + m_ν m_νᵀ) dΠ ⪯ K` is
  compact" cannot be *instantiated* from `isCompact_setOf_lintegral_le` in Mathlib, because
  Mathlib has no `OpensMeasurableSpace (ProbabilityMeasure X)` / `BorelSpace (ProbabilityMeasure X)`
  instance: that `P` of a Polish space is standard Borel is not available.  The abstract
  theorem (E) is stated for a general base space `X` precisely so that the instantiation at
  `X = P(ℝ²)` becomes a one-line application once such an instance exists.
-/

import Mathlib

namespace GaussianZ.ITAAnalysisM1

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal

/-! ## 1. Portmanteau for lower semicontinuous integrands -/

/-- In a pseudo-metrizable space a sequentially closed set is closed.  (Not in Mathlib: the
`SequentialSpace` instance is missing for pseudo-metrizable spaces.) -/
theorem isClosed_of_isSeqClosed_of_pseudoMetrizable {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.PseudoMetrizableSpace X] {s : Set X} (hs : IsSeqClosed s) : IsClosed s := by
  let : PseudoMetricSpace X := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  rw [← closure_subset_iff_isClosed]
  intro x hx
  rw [Metric.mem_closure_iff] at hx
  choose u hu hd using fun n : ℕ =>
    hx (1 / (n + 1)) (one_div_pos.2 (by positivity))
  refine hs (fun n => hu n) ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε' : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < ε :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (Iio_mem_nhds hε))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hε'
  refine ⟨N, fun n hn => ?_⟩
  calc dist (u n) x = dist x (u n) := dist_comm _ _
    _ < 1 / ((n : ℝ) + 1) := hd n
    _ < ε := hN n hn

/-- Portmanteau for lower semicontinuous nonnegative integrands: the integral of an lsc
nonnegative function is lower semicontinuous along a weakly convergent sequence. -/
theorem lintegral_le_liminf_lintegral_of_lsc {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [OpensMeasurableSpace Ω] {μ : Measure Ω} {μs : ℕ → Measure Ω} {f : Ω → ℝ}
    (f_lsc : LowerSemicontinuous f) (f_nn : 0 ≤ f)
    (h_opens : ∀ G, IsOpen G → μ G ≤ atTop.liminf (fun i => μs i G)) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤
      atTop.liminf (fun i => ∫⁻ x, ENNReal.ofReal (f x) ∂(μs i)) := by
  have f_meas : Measurable f :=
    measurable_of_Iic fun a => (f_lsc.isClosed_preimage a).measurableSet
  simp_rw [lintegral_eq_lintegral_meas_lt _ (Eventually.of_forall f_nn) f_meas.aemeasurable]
  calc ∫⁻ (t : ℝ) in Ioi 0, μ {a | t < f a}
      ≤ ∫⁻ (t : ℝ) in Ioi 0, atTop.liminf (fun i => (μs i) {a | t < f a}) :=
        lintegral_mono fun t => h_opens _ (f_lsc.isOpen_preimage t)
    _ ≤ atTop.liminf (fun i => ∫⁻ (t : ℝ) in Ioi 0, (μs i) {a | t < f a}) :=
        lintegral_liminf_le fun n => Antitone.measurable
          (fun s t hst => measure_mono (fun ω hω => lt_of_le_of_lt hst hω))

/-- The functional `μ ↦ ∫⁻ ofReal (f x) ∂μ` on probability measures is lower semicontinuous for
`f` lower semicontinuous and nonnegative. -/
theorem lowerSemicontinuous_lintegral_ofReal_of_lsc {Ω : Type*} [MeasurableSpace Ω]
    [TopologicalSpace Ω] [OpensMeasurableSpace Ω] [TopologicalSpace.PseudoMetrizableSpace Ω]
    [TopologicalSpace.SeparableSpace Ω]
    {f : Ω → ℝ} (f_lsc : LowerSemicontinuous f) (f_nn : 0 ≤ f) :
    LowerSemicontinuous fun μ : ProbabilityMeasure Ω => ∫⁻ x, ENNReal.ofReal (f x) ∂(μ : Measure Ω) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro a
  refine isClosed_of_isSeqClosed_of_pseudoMetrizable fun μs μ hmem hμs => ?_
  simp only [mem_preimage, mem_Iic] at hmem ⊢
  have h_opens : ∀ G, IsOpen G → (μ : Measure Ω) G ≤ atTop.liminf (fun i => (μs i : Measure Ω) G) :=
    fun G hG => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμs hG
  refine (lintegral_le_liminf_lintegral_of_lsc f_lsc f_nn h_opens).trans ?_
  refine liminf_le_of_le (isBoundedUnder_of_eventually_ge (a := 0) (Eventually.of_forall fun n => bot_le))
    fun b hb => ?_
  obtain ⟨i, hbi, hia⟩ := (hb.and (Eventually.of_forall hmem)).exists
  exact hbi.trans hia

/-! ## 2. Compactness of the covariance ball -/

/-- Markov's inequality in the form needed for tightness. -/
theorem measure_compl_le_of_lintegral_le {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {g : X → ℝ} (g_meas : Measurable g)
    {R t : ℝ} (ht : 0 < t) (hle : ∫⁻ x, ENNReal.ofReal (g x) ∂ν ≤ ENNReal.ofReal R) :
    ν {x | g x ≤ t}ᶜ ≤ ENNReal.ofReal (R / t) := by
  have h1 : ν {x | g x ≤ t}ᶜ ≤ ν {x | ENNReal.ofReal t ≤ ENNReal.ofReal (g x)} := by
    refine measure_mono fun x hx => ?_
    simp only [mem_compl_iff, mem_ofPred_eq, not_le] at hx
    exact ENNReal.ofReal_le_ofReal hx.le
  have h2 : ν {x | ENNReal.ofReal t ≤ ENNReal.ofReal (g x)} ≤
      (∫⁻ x, ENNReal.ofReal (g x) ∂ν) / ENNReal.ofReal t :=
    meas_ge_le_lintegral_div (ENNReal.measurable_ofReal.comp g_meas).aemeasurable
      (ENNReal.ofReal_ne_zero_iff.2 ht) ENNReal.ofReal_ne_top
  refine (h1.trans (h2.trans ?_))
  rw [ENNReal.ofReal_div_of_pos ht]
  exact ENNReal.div_le_div_right hle _

/-- For every `ε > 0` there is `n` with `R/(n+1) ≤ ε`: the Archimedean property in the form
needed for tightness. -/
theorem exists_nat_ofReal_div_le (R : ℝ) (_hR : 0 ≤ R) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ n : ℕ, ENNReal.ofReal (R / ((n : ℝ) + 1)) ≤ ε := by
  rcases eq_or_ne ε ⊤ with htop | htop
  · subst htop; exact ⟨0, le_top⟩
  have heq : ((ε.toNNReal : ℝ≥0) : ℝ≥0∞) = ε := ENNReal.coe_toNNReal htop
  have he0 : ε.toNNReal ≠ 0 := by
    intro h; exact hε (by rw [← heq, h]; rfl)
  have he : (0 : ℝ) < (ε.toNNReal : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 he0)
  obtain ⟨n, hn⟩ := exists_nat_gt (R / (ε.toNNReal : ℝ))
  have hn' : R < (n : ℝ) * (ε.toNNReal : ℝ) := by
    have := (div_lt_iff₀ he).1 hn
    linarith
  refine ⟨n, ?_⟩
  rw [← heq, ← ENNReal.ofReal_coe_nnreal (p := ε.toNNReal)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ (by positivity)]
  nlinarith [he.le]

/-- Tightness of the level set of the integral of a function with compact sublevel sets. -/
theorem isTightMeasureSet_setOf_lintegral_le {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    {g : X → ℝ} (g_meas : Measurable g) (g_comp : ∀ T : ℝ, IsCompact {x : X | g x ≤ T})
    {R : ℝ} (hR : 0 ≤ R) :
    IsTightMeasureSet {ν : Measure X | ∫⁻ x, ENNReal.ofReal (g x) ∂ν ≤ ENNReal.ofReal R} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_ofReal_div_le R hR hε.ne'
  refine ⟨{x : X | g x ≤ (n : ℝ) + 1}, g_comp _, fun ν hν => ?_⟩
  exact (measure_compl_le_of_lintegral_le (g := g) g_meas (by positivity) hν).trans hn

/-- **Compactness of a covariance-type ball.**  If `g : X → ℝ` is lower semicontinuous,
nonnegative, and has compact sublevel sets, then the probability measures with `∫ g dμ ≤ R`
form a compact set in the weak topology.  (Tightness: Markov.  Closedness: portmanteau for
lsc integrands.  Compactness of the closure: Prokhorov.) -/
theorem isCompact_setOf_lintegral_le {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [BorelSpace X] [T2Space X] [TopologicalSpace.PseudoMetrizableSpace X]
    [TopologicalSpace.SeparableSpace X]
    {g : X → ℝ} (g_lsc : LowerSemicontinuous g) (g_nn : 0 ≤ g)
    (g_comp : ∀ T : ℝ, IsCompact {x : X | g x ≤ T}) {R : ℝ} (hR : 0 ≤ R) :
    IsCompact {ν : ProbabilityMeasure X |
      ∫⁻ x, ENNReal.ofReal (g x) ∂(ν : Measure X) ≤ ENNReal.ofReal R} := by
  have g_meas : Measurable g :=
    measurable_of_Iic fun a => (g_lsc.isClosed_preimage a).measurableSet
  have hclosed : IsClosed {ν : ProbabilityMeasure X |
      ∫⁻ x, ENNReal.ofReal (g x) ∂(ν : Measure X) ≤ ENNReal.ofReal R} :=
    LowerSemicontinuous.isClosed_preimage
      (lowerSemicontinuous_lintegral_ofReal_of_lsc g_lsc g_nn) (ENNReal.ofReal R)
  have htight : IsTightMeasureSet
      {((ν : ProbabilityMeasure X) : Measure X) | ν ∈ {ν : ProbabilityMeasure X |
        ∫⁻ x, ENNReal.ofReal (g x) ∂(ν : Measure X) ≤ ENNReal.ofReal R}} := by
    refine (isTightMeasureSet_setOf_lintegral_le g_meas g_comp hR).subset ?_
    rintro ν ⟨ν₀, hν₀, rfl⟩
    exact hν₀
  have := isCompact_closure_of_isTightMeasureSet htight
  rwa [hclosed.closure_eq] at this



/-! ## 3. The priced functional: semicontinuity and lower bound -/

/-- The priced functional `(1-λp) h_Y - λ h_X + λ p I` is lower semicontinuous whenever `h_Y` and
`h_X` are upper semicontinuous and `I` is lower semicontinuous, provided `1 - λp ≤ 0 ≤ λp`. -/
theorem lowerSemicontinuous_priced {P : Type*} [TopologicalSpace P] {hY hX I : P → ℝ} {lam p : ℝ}
    (hY_usc : UpperSemicontinuous hY) (hX_usc : UpperSemicontinuous hX)
    (I_lsc : LowerSemicontinuous I) (hp : 1 ≤ lam * p) (hlam : 0 ≤ lam) :
    LowerSemicontinuous fun ν => (1 - lam * p) * hY ν - lam * hX ν + lam * p * I ν := by
  have hc : 1 - lam * p ≤ 0 := by linarith
  have h1 : LowerSemicontinuous fun ν => (1 - lam * p) * hY ν := by
    have heq : (fun ν => (1 - lam * p) * hY ν) = (fun y : ℝ => (-(1 - lam * p)) * y) ∘ (fun ν => -hY ν) := by
      funext ν; simp only [Function.comp_apply]; ring
    rw [heq]
    exact Continuous.comp_lowerSemicontinuous (by fun_prop) hY_usc.neg
      (fun a b hab => by simp only [neg_mul]; nlinarith)
  have h2 : LowerSemicontinuous fun ν => -lam * hX ν := by
    have heq : (fun ν => -lam * hX ν) = (fun y : ℝ => lam * y) ∘ (fun ν => -hX ν) := by
      funext ν; simp only [Function.comp_apply]; ring
    rw [heq]
    exact Continuous.comp_lowerSemicontinuous (by fun_prop) hX_usc.neg
      (fun a b hab => by simp only [mul_le_mul_of_nonneg_left hab hlam])
  have h3 : LowerSemicontinuous fun ν => lam * p * I ν := by
    have heq : (fun ν => lam * p * I ν) = (fun y : ℝ => (lam * p) * y) ∘ I := by
      funext ν; rfl
    rw [heq]
    exact Continuous.comp_lowerSemicontinuous (by fun_prop) I_lsc
      (fun a b hab => mul_le_mul_of_nonneg_left hab (by linarith))
  have h12 : LowerSemicontinuous fun ν => (1 - lam * p) * hY ν + (-lam * hX ν) := h1.add h2
  have h123 : LowerSemicontinuous fun ν =>
      ((1 - lam * p) * hY ν + (-lam * hX ν)) + lam * p * I ν := h12.add h3
  simpa only [sub_eq_add_neg, neg_mul] using h123

/-- Lower bound for the priced functional on a covariance-bounded class, using only the
maximum-entropy bounds `h_Y ≤ A`, `h_X ≤ B` and `I ≥ 0`. -/
theorem priced_lower_bound {hY hX I A B lam p : ℝ} (hp : 1 ≤ lam * p) (hlam : 0 ≤ lam)
    (hYA : hY ≤ A) (hXB : hX ≤ B) (hI : 0 ≤ I) :
    (1 - lam * p) * A - lam * B ≤ (1 - lam * p) * hY - lam * hX + lam * p * I := by
  have hc : 1 - lam * p ≤ 0 := by linarith
  have h2 : 0 ≤ lam * p := by linarith
  have e1 : (1 - lam * p) * A ≤ (1 - lam * p) * hY := mul_le_mul_of_nonpos_left hYA hc
  have e2 : -lam * B ≤ -lam * hX := by
    have := mul_le_mul_of_nonpos_left hXB (show -lam ≤ 0 by linarith)
    simpa using this
  have e3 : 0 ≤ lam * p * I := mul_nonneg h2 hI
  linarith

/-- A lower semicontinuous functional attains its infimum on a nonempty compact set. -/
theorem exists_minimiser_of_compact {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsCompact s)
    (hne : s.Nonempty) {f : X → ℝ} (hf : LowerSemicontinuous f) :
    ∃ x ∈ s, ∀ y ∈ s, f x ≤ f y := by
  obtain ⟨x, hx, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn hne hs (hf.lowerSemicontinuousOn s)
  exact ⟨x, hx, hmin⟩

/-! ## 4. The second-moment ball in `P(ℝ²)` -/

theorem isCompact_quadratic_sublevel {T : ℝ} :
    IsCompact {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 ≤ T} := by
  rcases lt_or_ge T 0 with hT | hT
  · have hempty : {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 ≤ T} = ∅ := by
      ext z
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      nlinarith [sq_nonneg z.1, sq_nonneg z.2]
    rw [hempty]; exact isCompact_empty
  · have hsub : {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 ≤ T} ⊆
        Set.Icc (-(Real.sqrt T)) (Real.sqrt T) ×ˢ Set.Icc (-(Real.sqrt T)) (Real.sqrt T) := by
      intro z hz
      simp only [mem_ofPred_eq, mem_prod, mem_Icc] at hz ⊢
      have h1 : z.1 ^ 2 ≤ T := by linarith [sq_nonneg z.2]
      have h2 : z.2 ^ 2 ≤ T := by linarith [sq_nonneg z.1]
      have hsq : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT
      have hs : (0:ℝ) ≤ Real.sqrt T := Real.sqrt_nonneg T
      constructor <;> constructor <;>
        nlinarith [sq_nonneg (z.1 - Real.sqrt T), sq_nonneg (z.1 + Real.sqrt T),
          sq_nonneg (z.2 - Real.sqrt T), sq_nonneg (z.2 + Real.sqrt T)]
    refine (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset ?_ hsub
    exact isClosed_le (by fun_prop) continuous_const

/-- **The second-moment ball in `P(ℝ²)` is compact.**  This is the tightness ingredient of the
attainment proof: `{ν : P(ℝ²) | ∫ (x² + y²) dν ≤ R}` is weakly compact. -/
theorem isCompact_secondMoment_ball {R : ℝ} (hR : 0 ≤ R) :
    IsCompact {ν : ProbabilityMeasure (ℝ × ℝ) |
      ∫⁻ z, ENNReal.ofReal (z.1 ^ 2 + z.2 ^ 2) ∂(ν : Measure (ℝ × ℝ)) ≤ ENNReal.ofReal R} := by
  refine isCompact_setOf_lintegral_le ?_ ?_ ?_ hR
  · exact (by fun_prop : Continuous fun z : ℝ × ℝ => z.1 ^ 2 + z.2 ^ 2).lowerSemicontinuous
  · intro z; positivity
  · intro T; exact isCompact_quadratic_sublevel



/-! ## 5. Purification: the `|U| ≤ d + 1` reduction -/

/-- **The core linear-algebra input for purification.**  A family of more than `d + 1` points of
`ℝ^d` carries a nontrivial affine relation: there are weights `w`, not all zero, with `∑ w = 0`
and `∑ w i • Q i = 0`.  (Such a `w` moves a weight vector along a line of constant mass and
constant barycentre.) -/
theorem exists_nontrivial_weights {d : ℕ} {ι : Type*} [Fintype ι] (Q : ι → (Fin d → ℝ))
    (h : d + 1 < Fintype.card ι) :
    ∃ w : ι → ℝ, w ≠ 0 ∧ (∑ i, w i) = 0 ∧ (∑ i, w i • Q i) = 0 := by
  let v : ι → (ℝ × (Fin d → ℝ)) := fun i => (1, Q i)
  have hli : ¬ LinearIndependent ℝ v := by
    intro hlin
    have hcard := hlin.fintype_card_le_finrank
    simp only [Module.finrank_prod, Module.finrank_self, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin] at hcard
    omega
  rw [Fintype.linearIndependent_iff] at hli
  push Not at hli
  obtain ⟨w, hw, i, hi⟩ := hli
  refine ⟨w, ?_, ?_, ?_⟩
  · intro hw0; exact hi (by simp [hw0])
  · have h := congrArg Prod.fst hw
    simp only [v] at h
    rw [Prod.fst_sum] at h
    simpa using h
  · have h := congrArg Prod.snd hw
    simp only [v] at h
    rw [Prod.snd_sum] at h
    simpa using h

/-- A finite sum equals the sum over the subtype of indices where `a ≠ 0`, for a summand that
vanishes where `a` does. -/
theorem sum_eq_sum_subtype_of_support {n : ℕ} {a : Fin n → ℝ} {M : Type*} [AddCommMonoid M]
    (f : Fin n → M) (hf : ∀ i, a i = 0 → f i = 0) :
    (∑ i, f i) = ∑ i : {i : Fin n // a i ≠ 0}, f i.val := by
  rw [← Finset.sum_subtype (Finset.univ.filter (fun i => a i ≠ 0)) (fun i => by simp)
    (fun i => f i)]
  refine (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => ?_)).symm
  exact hf i (by simpa using hi)

/-- **One-step support reduction.**  If a nonnegative weight vector has more than `d + 1` nonzero
entries, it can be moved along the affine relation of `exists_nontrivial_weights` to another
nonnegative weight vector with the same total mass, the same barycentre, and strictly smaller
support.  This is the inductive step of the `|U| ≤ d + 1` purification. -/
theorem exists_smaller_support {d n : ℕ} (Q : Fin n → (Fin d → ℝ)) {a : Fin n → ℝ} (ha : 0 ≤ a)
    (h : d + 1 < (Finset.univ.filter (fun i => a i ≠ 0)).card) :
    ∃ a' : Fin n → ℝ, 0 ≤ a' ∧ (∑ i, a' i) = ∑ i, a i ∧
      (∑ i, a' i • Q i) = ∑ i, a i • Q i ∧
      (Finset.univ.filter (fun i => a' i ≠ 0)).card
        < (Finset.univ.filter (fun i => a i ≠ 0)).card := by
  classical
  have hcard : d + 1 < Fintype.card {i : Fin n // a i ≠ 0} := by
    rw [Fintype.card_subtype]
    exact h
  obtain ⟨w, hwne, hwsum, hwQ⟩ :=
    exists_nontrivial_weights (fun i : {i : Fin n // a i ≠ 0} => Q i.val) hcard
  -- extend the relation by zero outside the support of `a`
  set w' : Fin n → ℝ := fun i => if h : a i ≠ 0 then w ⟨i, h⟩ else 0 with hw'def
  have hw'zero : ∀ i, a i = 0 → w' i = 0 := by
    intro i hi; simp [hw'def, hi]
  have hpt : ∀ i : {i : Fin n // a i ≠ 0}, w' i.val = w i := by
    intro i; simp [hw'def, i.2]
  have hsum1 : (∑ i, w' i) = 0 := by
    rw [sum_eq_sum_subtype_of_support (M := ℝ) (a := a) w' hw'zero]
    rw [show (∑ i : {i : Fin n // a i ≠ 0}, w' i.val) = ∑ i, w i from
      Finset.sum_congr rfl (fun i _ => hpt i)]
    exact hwsum
  have hsumQ : (∑ i, w' i • Q i) = 0 := by
    rw [sum_eq_sum_subtype_of_support (M := Fin d → ℝ) (a := a) (fun i => w' i • Q i)
      (fun i hi => by rw [hw'zero i hi, zero_smul])]
    rw [show (∑ i : {i : Fin n // a i ≠ 0}, w' i.val • Q i.val) = ∑ i, w i • Q i.val from
      Finset.sum_congr rfl (fun i _ => by rw [hpt i])]
    exact hwQ
  -- some entry of `w'` is negative
  have hex_neg : ∃ i : Fin n, w' i < 0 := by
    by_contra hcon
    push Not at hcon
    have hw0 : ∀ i, w' i = 0 := by
      intro i
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j (_ : j ∈ Finset.univ) => hcon j)).mp hsum1
      exact this i (Finset.mem_univ i)
    apply hwne
    funext i
    have h := hw0 i.val
    rw [hpt i] at h
    exact h
  -- the endpoint of the admissible line
  obtain ⟨i₀, hi₀N, hi₀min⟩ := Finset.exists_min_image
    (Finset.univ.filter (fun i => w' i < 0)) (fun i => a i / (-(w' i))) (by
      obtain ⟨i, hi⟩ := hex_neg
      exact ⟨i, by simp [hi]⟩)
  have hw₀ : w' i₀ < 0 := by simpa using hi₀N
  have ha₀ : a i₀ ≠ 0 := by
    intro h; rw [hw'zero i₀ h] at hw₀; exact lt_irrefl _ hw₀
  have ha₀pos : 0 < a i₀ := lt_of_le_of_ne (ha i₀) (Ne.symm ha₀)
  set t := a i₀ / (-(w' i₀)) with ht_def
  have ht_pos : 0 < t := div_pos ha₀pos (by linarith)
  have hnonneg : ∀ i, 0 ≤ a i + t * w' i := by
    intro i
    rcases lt_trichotomy (w' i) 0 with hneg | hzero | hpos
    · have hle : t ≤ a i / (-(w' i)) := hi₀min i (by simp [hneg])
      have h2 : t * (-(w' i)) ≤ a i := by
        rwa [le_div_iff₀ (by linarith)] at hle
      nlinarith [h2]
    · rw [hzero, mul_zero, add_zero]; exact ha i
    · exact add_nonneg (ha i) (mul_nonneg ht_pos.le hpos.le)
  have hzero_at : a i₀ + t * w' i₀ = 0 := by
    have hne : w' i₀ ≠ 0 := ne_of_lt hw₀
    rw [ht_def]
    field_simp
    ring
  have hnewsum : (∑ i, (a i + t * w' i)) = ∑ i, a i := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum1, mul_zero, add_zero]
  have hnewQ : (∑ i, (a i + t * w' i) • Q i) = ∑ i, a i • Q i := by
    have hpt2 : ∀ i, (a i + t * w' i) • Q i = a i • Q i + t • (w' i • Q i) := by
      intro i; rw [add_smul, smul_smul]
    simp only [hpt2]
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, hsumQ, smul_zero, add_zero]
  have hsupp_mono : Finset.univ.filter (fun i => a i + t * w' i ≠ 0)
      ⊆ Finset.univ.filter (fun i => a i ≠ 0) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    intro h; rw [h, hw'zero i h] at hi; simp at hi
  have hsupp_ssub : Finset.univ.filter (fun i => a i + t * w' i ≠ 0)
      ⊂ Finset.univ.filter (fun i => a i ≠ 0) := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hsupp_mono, fun heq => ?_⟩
    have hmem : i₀ ∈ Finset.univ.filter (fun i => a i + t * w' i ≠ 0) := by
      rw [heq]
      simp [ha₀]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact hmem hzero_at
  exact ⟨fun i => a i + t * w' i, hnonneg, hnewsum, hnewQ, Finset.card_lt_card hsupp_ssub⟩

/-- **Purification.**  Every nonnegative weight vector on `n` points of `ℝ^d` can be replaced, with
the same total mass and the same barycentre, by one carried by at most `d + 1` points.  (For
`d = 3` this is the `|U| ≤ 4` of ITA14 Theorem 2.) -/
theorem exists_reduced_weights {d n : ℕ} (Q : Fin n → (Fin d → ℝ)) (a : Fin n → ℝ) (ha : 0 ≤ a) :
    ∃ a' : Fin n → ℝ, 0 ≤ a' ∧ (∑ i, a' i) = ∑ i, a i ∧
      (∑ i, a' i • Q i) = ∑ i, a i • Q i ∧
      (Finset.univ.filter (fun i => a' i ≠ 0)).card ≤ d + 1 := by
  classical
  have key : ∀ m : ℕ, ∀ a : Fin n → ℝ, 0 ≤ a →
      (Finset.univ.filter (fun i => a i ≠ 0)).card = m →
      ∃ a' : Fin n → ℝ, 0 ≤ a' ∧ (∑ i, a' i) = ∑ i, a i ∧
        (∑ i, a' i • Q i) = ∑ i, a i • Q i ∧
        (Finset.univ.filter (fun i => a' i ≠ 0)).card ≤ d + 1 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro a ha hm
      by_cases hle : (Finset.univ.filter (fun i => a i ≠ 0)).card ≤ d + 1
      · exact ⟨a, ha, rfl, rfl, hle⟩
      · push Not at hle
        obtain ⟨a₁, ha₁, hsum₁, hQ₁, hcard₁⟩ := exists_smaller_support Q ha hle
        rw [← hsum₁, ← hQ₁]
        exact ih _ (by omega) a₁ ha₁ rfl
  exact key _ a ha rfl



/-- **Attainment on the second-moment ball (conditional form).**  If the differential entropy
`h_Y`, `h_X` are weakly *upper* and the mutual information `I` is weakly *lower* semicontinuous,
then the priced functional `φ = (1-λp) h_Y - λ h_X + λ p I` attains its infimum on the
second-moment ball `{ν : P(ℝ²) | ∫ ‖z‖² dν ≤ R}`, for `1 ≤ λ p` and `0 ≤ λ`.

The two analytic inputs are hypotheses here; the compactness of the ball and the lower
semicontinuity of `φ` are proved in this file. -/
theorem exists_minimiser_priced {hY hX I : ProbabilityMeasure (ℝ × ℝ) → ℝ} {lam p R : ℝ}
    (hY_usc : UpperSemicontinuous hY) (hX_usc : UpperSemicontinuous hX)
    (I_lsc : LowerSemicontinuous I) (hp : 1 ≤ lam * p) (hlam : 0 ≤ lam) (hR : 0 ≤ R)
    (hne : ({ν : ProbabilityMeasure (ℝ × ℝ) |
      ∫⁻ z, ENNReal.ofReal (z.1 ^ 2 + z.2 ^ 2) ∂(ν : Measure (ℝ × ℝ)) ≤
        ENNReal.ofReal R}).Nonempty) :
    ∃ ν ∈ {ν : ProbabilityMeasure (ℝ × ℝ) |
        ∫⁻ z, ENNReal.ofReal (z.1 ^ 2 + z.2 ^ 2) ∂(ν : Measure (ℝ × ℝ)) ≤ ENNReal.ofReal R},
      ∀ μ ∈ {ν : ProbabilityMeasure (ℝ × ℝ) |
        ∫⁻ z, ENNReal.ofReal (z.1 ^ 2 + z.2 ^ 2) ∂(ν : Measure (ℝ × ℝ)) ≤ ENNReal.ofReal R},
        (1 - lam * p) * hY ν - lam * hX ν + lam * p * I ν
          ≤ (1 - lam * p) * hY μ - lam * hX μ + lam * p * I μ :=
  exists_minimiser_of_compact (isCompact_secondMoment_ball hR) hne
    (lowerSemicontinuous_priced hY_usc hX_usc I_lsc hp hlam)

end GaussianZ.ITAAnalysisM1
