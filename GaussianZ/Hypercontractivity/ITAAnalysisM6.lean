/-
# ITA14 Theorem 2, analytic half — the covariance / Loewner layer

The attainment proof of Theorem 2 of C. Nair, *An extremal inequality related to
hypercontractivity of Gaussian random variables* (ITA 2014), has an analytic core: the priced
functional `φ(μ) = h(Y) - λp h(X,Y) + λ(p-1) h(X)` is weakly lower semicontinuous on the class
`{Cov + m mᵀ ≤ K}` and bounded below there, whence its infimum is attained.  This file supplies
the part of that argument that is *measure algebra and linear algebra over ℝ*, with no topology
and no entropy theory: the mean, covariance and second-moment functionals of a law on `ι → ℝ`,
the Loewner order on symmetric matrices in the form of quadratic forms, and the propagation

`Cov(μ) + m(μ)m(μ)ᵀ ≤ K  ⟹  Var_μ(z_i) ≤ K_ii  ⟹  h(z_i) ≤ (1/2) log (2 π e K_ii)`

which turns the one-dimensional maximum-entropy bound (item (A) of the analytic half) into the
explicit lower bound of item (D).

## Table: what is proved here, what is assumed, what is left

Proved (no `sorry`, no new axioms; the axiom report is `[propext, Classical.choice,
Quot.sound]`):

| item | statement |
|------|-----------|
| matrix/measure layer | `mean`, `cov`, `secondMoment` of a law on `ι → ℝ`; integrability of coordinates, coordinate products and centred products under `HasSecondMoment` (`integrable_coord`, `integrable_prod`, `integrable_centered`) |
| matrix/measure layer | `cov_self_eq_variance_map` (the coordinate variance is the variance of the coordinate's law), `marginal_variance_le` (the marginal law's variance is at most `K_ii`), `cov_symm`, `cov_self_eq_integral_sq`, `cov_self_nonneg`, `cov_self_eq_secondMoment_sub`, `secondMoment_self_eq_cov_add` (variance = second moment − mean²), `cov_self_le_secondMoment` |
| (E)-side | `cov_posSemidef`, `secondMoment_posSemidef`: the covariance and second-moment matrices are positive semidefinite (`Matrix.PosSemidef`), proved by writing the quadratic form as an integral of a square (`quadForm_cov_eq_integral_sq`, `quadForm_secondMoment_eq_integral_sq`) |
| (E)-side | `quadForm` and `LoewnerLe` (the Loewner order as `∀ x, xᵀAx ≤ xᵀBx`), `quadForm_single`, `quadForm_sub`, `loewnerLe_refl`, `loewnerLe_trans`, `loewnerLe_diag`, `loewnerLe_of_posSemidef_sub` |
| (D)-side | `Feasible K μ` (the constraint, `secondMoment μ ≤ K`), `feasible_loewnerLe`, `secondMoment_le_of_feasible`, `cov_self_le_of_feasible`: the constraint bounds every variance by the corresponding diagonal entry of `K`; `sum_secondMoment_le_trace`, `sum_cov_self_le_trace`: it bounds the sum of the variances by `tr K` |
| (E)-side | `feasible_mono` (the admissible set grows with `K`), `integral_sum_sq_le_trace`: under the constraint `∫ ‖z‖² dμ ≤ tr K`, the Markov bound behind tightness |
| (D)-side | `log_two_pi_e_mono`, `entropy_le_of_feasible`: a one-dimensional maximum-entropy bound at the variance upgrades to the bound at `K_ii` |
| (D) | `pricedFunctional_lower_bound`, `pricedFunctional_lower_bound_log`: with `1 < p`, `1/p < λ`, the inequalities `hX ≤ BX`, `hY ≤ BY`, `0 ≤ I` give `φ ≥ (1-λp)BY - λBX`, i.e. `φ ≥ -(λp-1)(1/2)log(2πe K₂₂) - λ(1/2)log(2πe K₁₁)` |
| (D) | `priced_le_of_law`: the law-level assembly of the two preceding items for laws on `Fin 2 → ℝ` |

Assumed (explicit hypotheses of `priced_le_of_law`, neither proved here nor true by fiat):

* the one-dimensional maximum-entropy bound `h(z_i) ≤ (1/2) log (2 π e Var z_i)` — item (A);
* `0 ≤ I(X;Y)` and `h(X,Y) = h(X) + h(Y) - I(X;Y)` — the definition of mutual information;
* positive variances (`0 < Cov μ i i`).  This is not cosmetic: with entropy `-∞` on singular laws
  a real-valued `h` cannot state the bound at `Var = 0`, and Lean's `Real.log 0 = 0` would then
  make `(1/2) log (2 π e · 0) = 0` an upper bound for `h`.  Degenerate laws need the
  extended-real formulation of (A) and are outside this file.

Not in this file (other items, or Mathlib gaps):

* weak upper semicontinuity of `h` (B), weak lower semicontinuity of `I` (C), and hence lower
  semicontinuity of `φ` itself (the first half of (D)): these need differential entropy, which
  Mathlib does not have;
* compactness of the constraint set in `P(P(ℝ²))` (E) and the Portmanteau/attainment argument (F);
* the `|U| ≤ 4` purification (G).
-/
import Mathlib

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory
open scoped Matrix

namespace GaussianZ.ITAAnalysisM6

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### 1. Mean, covariance and second moments of a law on `ι → ℝ` -/

/-- A law on `ι → ℝ` has finite second moments when every coordinate square is integrable. -/
def HasSecondMoment (μ : Measure (ι → ℝ)) : Prop := ∀ i : ι, Integrable (fun z => (z i) ^ 2) μ

/-- The first moment of the `i`-th coordinate. -/
noncomputable def mean (μ : Measure (ι → ℝ)) (i : ι) : ℝ := ∫ z, z i ∂μ

/-- The covariance matrix of a law on `ι → ℝ`. -/
noncomputable def cov (μ : Measure (ι → ℝ)) : Matrix ι ι ℝ :=
  Matrix.of fun i j => ∫ z, (z i - mean μ i) * (z j - mean μ j) ∂μ

/-- The second-moment matrix `i j ↦ ∫ z_i z_j`.  The constraint `Cov + m mᵀ ≤ K` of Theorem 2
is the statement `secondMoment μ ≤ K` in Loewner order. -/
noncomputable def secondMoment (μ : Measure (ι → ℝ)) : Matrix ι ι ℝ :=
  Matrix.of fun i j => ∫ z, z i * z j ∂μ

variable {μ : Measure (ι → ℝ)}

/-- Coordinates are integrable as soon as second moments are, on a finite measure. -/
lemma integrable_coord (h : HasSecondMoment μ) [IsFiniteMeasure μ] (i : ι) :
    Integrable (fun z : ι → ℝ => z i) μ := by
  refine Integrable.mono' ((h i).add (integrable_const (1 : ℝ)))
    (measurable_pi_apply i).aestronglyMeasurable ?_
  filter_upwards with z
  have hb : |z i| ≤ (z i) ^ 2 + 1 := by
    nlinarith [sq_nonneg (|z i| - 1 / 2), sq_abs (z i), abs_nonneg (z i)]
  simpa [Real.norm_eq_abs] using hb

/-- Coordinate products are integrable when second moments are. -/
lemma integrable_prod (h : HasSecondMoment μ) (i j : ι) :
    Integrable (fun z : ι → ℝ => z i * z j) μ := by
  refine Integrable.mono' ((h i).add (h j))
    ((measurable_pi_apply i).mul (measurable_pi_apply j)).aestronglyMeasurable ?_
  filter_upwards with z
  have hb : |z i| * |z j| ≤ (z i) ^ 2 + (z j) ^ 2 := by
    nlinarith [sq_nonneg (|z i| - |z j|), sq_abs (z i), sq_abs (z j), abs_nonneg (z i),
      abs_nonneg (z j)]
  rw [Real.norm_eq_abs, abs_mul]
  exact hb

/-- Centred coordinate products are integrable when second moments are. -/
lemma integrable_centered (h : HasSecondMoment μ) [IsFiniteMeasure μ] (i j : ι) :
    Integrable (fun z : ι → ℝ => (z i - mean μ i) * (z j - mean μ j)) μ := by
  have hbase : Integrable (fun z : ι → ℝ =>
      z i * z j - mean μ j * z i - mean μ i * z j + mean μ i * mean μ j) μ :=
    (((integrable_prod h i j).sub ((integrable_coord h i).const_mul (mean μ j))).sub
      ((integrable_coord h j).const_mul (mean μ i))).add (integrable_const _)
  refine hbase.congr ?_
  filter_upwards with z
  ring

/-- The covariance matrix is symmetric. -/
lemma cov_symm (i j : ι) : cov μ i j = cov μ j i := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [cov, Matrix.of_apply]
  ring

/-- The diagonal of the covariance matrix is the variance, as an integral of a square. -/
lemma cov_self_eq_integral_sq (i : ι) :
    cov μ i i = ∫ z, (z i - mean μ i) ^ 2 ∂μ := by
  simp only [cov, Matrix.of_apply, pow_two]

/-- The coordinate variance is the variance of the coordinate's law: `cov μ i i` is the
variance of the marginal `μ.map (z ↦ z i)`.  This is what makes the hypothesis
`H ≤ (1/2) log (2 π e · cov μ i i)` of `entropy_le_of_feasible` a statement about the *marginal*
law's variance, as in item (A). -/
theorem cov_self_eq_variance_map (i : ι) :
    cov μ i i = ∫ t : ℝ, (t - ∫ t, t ∂(μ.map fun z => z i)) ^ 2 ∂(μ.map fun z => z i) := by
  have hc : ∫ t : ℝ, t ∂(μ.map fun z => z i) = mean μ i := by
    have h : ∫ t : ℝ, t ∂(μ.map fun z => z i) = ∫ z : ι → ℝ, z i ∂μ :=
      integral_map (φ := fun z : ι → ℝ => z i) (f := fun t : ℝ => t)
        (measurable_pi_apply i).aemeasurable measurable_id.aestronglyMeasurable
    simpa [mean] using h
  have h2 : ∀ c : ℝ, ∫ t : ℝ, (t - c) ^ 2 ∂(μ.map fun z => z i)
      = ∫ z : ι → ℝ, (z i - c) ^ 2 ∂μ := by
    intro c
    have h : ∫ t : ℝ, (t - c) ^ 2 ∂(μ.map fun z => z i) = ∫ z : ι → ℝ, (z i - c) ^ 2 ∂μ :=
      integral_map (φ := fun z : ι → ℝ => z i) (f := fun t : ℝ => (t - c) ^ 2)
        (measurable_pi_apply i).aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))
    simpa using h
  rw [hc, h2 (mean μ i), ← cov_self_eq_integral_sq]

/-- Variances are nonnegative. -/
lemma cov_self_nonneg (i : ι) : 0 ≤ cov μ i i := by
  rw [cov_self_eq_integral_sq]
  exact integral_nonneg fun z => sq_nonneg _

/-- `∫ (z_i - m_i)² = ∫ z_i² - m_i²`: the variance is the second moment minus the square of
the mean.  (The off-diagonal version is the same computation; only the diagonal is needed for the
variance bounds of item (D).) -/
lemma cov_self_eq_secondMoment_sub (h : HasSecondMoment μ) [IsProbabilityMeasure μ] (i : ι) :
    cov μ i i = secondMoment μ i i - (mean μ i) ^ 2 := by
  have h1 : Integrable (fun z : ι → ℝ => (z i) ^ 2) μ := h i
  have h2 : Integrable (fun z : ι → ℝ => 2 * mean μ i * z i) μ :=
    (integrable_coord h i).const_mul _
  have h3 : Integrable (fun _ : ι → ℝ => (mean μ i) ^ 2) μ := integrable_const _
  have h4 : Integrable (fun z : ι → ℝ => 2 * mean μ i * z i - (mean μ i) ^ 2) μ := h2.sub h3
  have hsplit : cov μ i i = ∫ z, ((z i) ^ 2 - (2 * mean μ i * z i - (mean μ i) ^ 2)) ∂μ := by
    rw [cov_self_eq_integral_sq]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    ring
  have hreal : μ.real Set.univ = 1 := by
    rw [measureReal_def, measure_univ]
    norm_num
  have hmid : ∫ z, (2 * mean μ i * z i - (mean μ i) ^ 2) ∂μ = (mean μ i) ^ 2 := by
    rw [integral_sub h2 h3, integral_const_mul, integral_const, hreal, one_smul]
    simp only [mean]
    ring
  rw [hsplit, integral_sub h1 h4, hmid]
  simp only [secondMoment, Matrix.of_apply]
  ring

/-- On the diagonal, `secondMoment = Cov + m mᵀ`, which is the form in which `Feasible` states
the constraint of Theorem 2. -/
theorem secondMoment_self_eq_cov_add (h : HasSecondMoment μ) [IsProbabilityMeasure μ] (i : ι) :
    secondMoment μ i i = cov μ i i + (mean μ i) ^ 2 := by
  have h1 := cov_self_eq_secondMoment_sub h i
  linarith

/-- The variance is at most the corresponding second moment. -/
lemma cov_self_le_secondMoment (h : HasSecondMoment μ) [IsProbabilityMeasure μ] (i : ι) :
    cov μ i i ≤ secondMoment μ i i := by
  rw [cov_self_eq_secondMoment_sub h i]
  nlinarith [sq_nonneg (mean μ i)]

/-! ### 2. The Loewner order as a quadratic-form order, and positive semidefiniteness -/

/-- The quadratic form `x ↦ x ᵀ A x` of a matrix, written out as a double sum. -/
def quadForm (A : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ := ∑ a, ∑ b, x a * A a b * x b

/-- The Loewner order, in the form used throughout the paper: `A ≤ B` iff every quadratic form
of `A` is dominated by that of `B`. -/
def LoewnerLe (A B : Matrix ι ι ℝ) : Prop := ∀ x : ι → ℝ, quadForm A x ≤ quadForm B x

/-- A sum against a single vector. -/
lemma sum_mul_single (f : ι → ℝ) (i : ι) :
    (∑ b, f b * (Pi.single i (1 : ℝ) : ι → ℝ) b) = f i := by
  have h := Finset.sum_eq_single (s := Finset.univ)
    (f := fun b => f b * (Pi.single i (1 : ℝ) : ι → ℝ) b) i ?_ ?_
  · simpa using h
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb, mul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

lemma sum_single_mul (f : ι → ℝ) (i : ι) :
    (∑ a, (Pi.single i (1 : ℝ) : ι → ℝ) a * f a) = f i := by
  have h := Finset.sum_eq_single (s := Finset.univ)
    (f := fun a => (Pi.single i (1 : ℝ) : ι → ℝ) a * f a) i ?_ ?_
  · simpa using h
  · intro a _ ha
    rw [Pi.single_eq_of_ne ha, zero_mul]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

lemma quadForm_single (A : Matrix ι ι ℝ) (i : ι) :
    quadForm A (Pi.single i (1 : ℝ)) = A i i := by
  have h1 : ∀ a : ι, (∑ b, (Pi.single i (1 : ℝ) : ι → ℝ) a * A a b
      * (Pi.single i (1 : ℝ) : ι → ℝ) b) = (Pi.single i (1 : ℝ) : ι → ℝ) a * A a i := by
    intro a
    rw [← sum_mul_single (fun b => (Pi.single i (1 : ℝ) : ι → ℝ) a * A a b) i]
  simp only [quadForm]
  rw [Finset.sum_congr rfl fun a _ => h1 a]
  rw [← sum_single_mul (fun a => A a i) i]

lemma quadForm_sub {A B : Matrix ι ι ℝ} (x : ι → ℝ) :
    quadForm (A - B) x = quadForm A x - quadForm B x := by
  simp only [quadForm, Matrix.sub_apply]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma loewnerLe_refl (A : Matrix ι ι ℝ) : LoewnerLe A A := fun _ => le_rfl

lemma loewnerLe_trans {A B C : Matrix ι ι ℝ} (hab : LoewnerLe A B) (hbc : LoewnerLe B C) :
    LoewnerLe A C := fun x => le_trans (hab x) (hbc x)

/-- The Loewner order bounds diagonal entries.  This is the step from `Cov + m mᵀ ≤ K` to
`Var z_i ≤ K_ii`. -/
lemma loewnerLe_diag {A B : Matrix ι ι ℝ} (h : LoewnerLe A B) (i : ι) : A i i ≤ B i i := by
  have := h (Pi.single i 1)
  rwa [quadForm_single, quadForm_single] at this

/-- A positive semidefinite matrix has a nonnegative quadratic form. -/
lemma quadForm_nonneg_of_posSemidef {A : Matrix ι ι ℝ} (hA : Matrix.PosSemidef A)
    (x : ι → ℝ) : 0 ≤ quadForm A x := by
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 x
  have hstar : star x = x := by
    funext i
    simp
  rw [hstar] at h
  have hexp : x ⬝ᵥ (A *ᵥ x) = quadForm A x := by
    simp only [quadForm, dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rwa [hexp] at h

lemma loewnerLe_of_posSemidef_sub {A B : Matrix ι ι ℝ} (h : Matrix.PosSemidef (B - A)) :
    LoewnerLe A B := by
  intro x
  have h1 := quadForm_nonneg_of_posSemidef h x
  rw [quadForm_sub] at h1
  linarith

/-- The quadratic form of the covariance matrix is an integral of a square. -/
lemma quadForm_cov_eq_integral_sq (h : HasSecondMoment μ) [IsFiniteMeasure μ] (x : ι → ℝ) :
    quadForm (cov μ) x = ∫ z, (∑ i, x i * (z i - mean μ i)) ^ 2 ∂μ := by
  have hexp : ∀ z : ι → ℝ,
      (∑ i, x i * (z i - mean μ i)) ^ 2
        = ∑ i, ∑ j, x i * x j * ((z i - mean μ i) * (z j - mean μ j)) := by
    intro z
    rw [pow_two, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  simp only [quadForm, hexp]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul]
      simp only [cov, Matrix.of_apply]
      ring
    · intro j _
      exact (integrable_centered h i j).const_mul _
  · intro i _
    exact integrable_finsetSum _ fun j _ => (integrable_centered h i j).const_mul _

/-- The covariance matrix is positive semidefinite. -/
theorem cov_posSemidef (h : HasSecondMoment μ) [IsFiniteMeasure μ] :
    Matrix.PosSemidef (cov μ) := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x => ?_⟩
  · refine Matrix.IsHermitian.ext fun i j => ?_
    simp only [star_trivial]
    exact cov_symm (μ := μ) j i
  · have hstar : star x = x := by
      funext i
      simp
    rw [hstar]
    have hexp : x ⬝ᵥ (cov μ *ᵥ x) = quadForm (cov μ) x := by
      simp only [quadForm, dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hexp, quadForm_cov_eq_integral_sq h x]
    exact integral_nonneg fun z => sq_nonneg _

/-- The quadratic form of the second-moment matrix is an integral of a square. -/
lemma quadForm_secondMoment_eq_integral_sq (h : HasSecondMoment μ) (x : ι → ℝ) :
    quadForm (secondMoment μ) x = ∫ z, (∑ i, x i * z i) ^ 2 ∂μ := by
  have hexp : ∀ z : ι → ℝ,
      (∑ i, x i * z i) ^ 2 = ∑ i, ∑ j, x i * x j * (z i * z j) := by
    intro z
    rw [pow_two, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  simp only [quadForm, hexp]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul]
      simp only [secondMoment, Matrix.of_apply]
      ring
    · intro j _
      exact (integrable_prod h i j).const_mul _
  · intro i _
    exact integrable_finsetSum _ fun j _ => (integrable_prod h i j).const_mul _

/-- The second-moment matrix is positive semidefinite. -/
theorem secondMoment_posSemidef (h : HasSecondMoment μ) :
    Matrix.PosSemidef (secondMoment μ) := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x => ?_⟩
  · refine Matrix.IsHermitian.ext fun i j => ?_
    simp only [star_trivial, secondMoment, Matrix.of_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    ring
  · have hstar : star x = x := by
      funext i
      simp
    rw [hstar]
    have hexp : x ⬝ᵥ (secondMoment μ *ᵥ x) = quadForm (secondMoment μ) x := by
      simp only [quadForm, dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hexp, quadForm_secondMoment_eq_integral_sq h x]
    exact integral_nonneg fun z => sq_nonneg _

/-! ### 3. The covariance constraint `∫ z zᵀ dμ ≤ K` and the variance bound -/

/-- The constraint of Theorem 2: the second-moment matrix of `μ` is dominated by `K` in the
Loewner order.  On the diagonal `secondMoment μ i i = Cov μ i i + (m i)^2`, so this is the
paper's `Cov μ + m mᵀ ≤ K`. -/
def Feasible (K : Matrix ι ι ℝ) (μ : Measure (ι → ℝ)) : Prop :=
  Matrix.PosSemidef (K - secondMoment μ)

/-- The constraint, read as an order relation between quadratic forms. -/
lemma feasible_loewnerLe {K : Matrix ι ι ℝ} {μ : Measure (ι → ℝ)} (hK : Feasible K μ) :
    LoewnerLe (secondMoment μ) K :=
  loewnerLe_of_posSemidef_sub hK

/-- The constraint bounds each second moment by the corresponding diagonal entry of `K`. -/
lemma secondMoment_le_of_feasible {K : Matrix ι ι ℝ} {μ : Measure (ι → ℝ)}
    (hK : Feasible K μ) (i : ι) : secondMoment μ i i ≤ K i i := by
  have h := hK.diag_nonneg (i := i)
  rwa [Matrix.sub_apply, sub_nonneg] at h

/-- The constraint bounds each variance by the corresponding diagonal entry of `K`. -/
theorem cov_self_le_of_feasible (h : HasSecondMoment μ) [IsProbabilityMeasure μ]
    {K : Matrix ι ι ℝ} (hK : Feasible K μ) (i : ι) : cov μ i i ≤ K i i :=
  le_trans (cov_self_le_secondMoment h i) (secondMoment_le_of_feasible hK i)

/-- **The marginal form of the variance bound**: the law of the `i`-th coordinate has variance
at most `K_ii`.  This is the shape in which item (A) is applied. -/
theorem marginal_variance_le (h : HasSecondMoment μ) [IsProbabilityMeasure μ]
    {K : Matrix ι ι ℝ} (hK : Feasible K μ) (i : ι) :
    ∫ t : ℝ, (t - ∫ t, t ∂(μ.map fun z => z i)) ^ 2 ∂(μ.map fun z => z i) ≤ K i i := by
  rw [← cov_self_eq_variance_map]
  exact cov_self_le_of_feasible h hK i

/-- The constraint bounds the sum of the second moments by the trace of `K`. -/
theorem sum_secondMoment_le_trace {K : Matrix ι ι ℝ} {μ : Measure (ι → ℝ)}
    (hK : Feasible K μ) : ∑ i, secondMoment μ i i ≤ ∑ i, K i i :=
  Finset.sum_le_sum fun i _ => secondMoment_le_of_feasible hK i

/-- The constraint bounds the sum of the variances by the trace of `K`.  This is the quantity
used for tightness in item (E). -/
theorem sum_cov_self_le_trace (h : HasSecondMoment μ) [IsProbabilityMeasure μ]
    {K : Matrix ι ι ℝ} (hK : Feasible K μ) : ∑ i, cov μ i i ≤ ∑ i, K i i :=
  Finset.sum_le_sum fun i _ => cov_self_le_of_feasible h hK i

/-- The constraint is monotone in `K` in the Loewner order: the admissible set grows with `K`. -/
lemma feasible_mono {K K' : Matrix ι ι ℝ} {μ : Measure (ι → ℝ)} (hK : Feasible K μ)
    (hKK' : Matrix.PosSemidef (K' - K)) : Feasible K' μ := by
  have h1 : Matrix.PosSemidef ((K' - K) + (K - secondMoment μ)) := hKK'.add hK
  rwa [show (K' - K) + (K - secondMoment μ) = K' - secondMoment μ from by
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply]
    ring] at h1

/-- **The second-moment (Markov) bound behind tightness.**  Under the constraint the expectation
of `‖z‖² = ∑ z_i²` is at most `tr K`; Markov's inequality on this quantity is the tightness
input of item (E). -/
theorem integral_sum_sq_le_trace (h : HasSecondMoment μ) {K : Matrix ι ι ℝ}
    (hK : Feasible K μ) : ∫ z, (∑ i, (z i) ^ 2) ∂μ ≤ ∑ i, K i i := by
  have h2 : ∀ i : ι, ∫ z, (z i) ^ 2 ∂μ = secondMoment μ i i := by
    intro i
    simp only [secondMoment, Matrix.of_apply, sq]
  rw [integral_finsetSum (Finset.univ) (fun i _ => h i)]
  calc ∑ i, ∫ z, (z i) ^ 2 ∂μ = ∑ i, secondMoment μ i i :=
        Finset.sum_congr rfl fun i _ => h2 i
    _ ≤ ∑ i, K i i := sum_secondMoment_le_trace hK

/-! ### 4. The one-dimensional maximum-entropy bound at `K_ii` -/

/-- `log (2 π e v)` is nondecreasing on `v > 0`. -/
lemma log_two_pi_e_mono {v w : ℝ} (hv : 0 < v) (hvw : v ≤ w) :
    Real.log (2 * Real.pi * Real.exp 1 * v) ≤ Real.log (2 * Real.pi * Real.exp 1 * w) := by
  have hc : (0 : ℝ) < 2 * Real.pi * Real.exp 1 := by positivity
  exact Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hvw (le_of_lt hc))

/-- **Item (D), the entropic half.**  The one-dimensional maximum-entropy bound at the variance
of a coordinate upgrades to the bound at `K_ii` once the covariance constraint holds.  This is
the step `h(X) ≤ (1/2) log (2 π e K₁₁)` of the lower bound, given item (A). -/
theorem entropy_le_of_feasible (h : HasSecondMoment μ) [IsProbabilityMeasure μ]
    {K : Matrix ι ι ℝ} (hK : Feasible K μ) (i : ι) {H : ℝ}
    (hH : H ≤ (1 / 2) * Real.log (2 * Real.pi * Real.exp 1 * (cov μ i i)))
    (hpos : 0 < cov μ i i) :
    H ≤ (1 / 2) * Real.log (2 * Real.pi * Real.exp 1 * (K i i)) := by
  have hmono := log_two_pi_e_mono (v := cov μ i i) (w := K i i) hpos
    (cov_self_le_of_feasible h hK i)
  linarith

/-! ### 5. The explicit lower bound for the priced functional (item (D)) -/

/-- The sign pattern forced by `1 < p` and `1/p < λ`: the `h(Y)` and `h(X)` coefficients are
negative and the `I` coefficient is positive, so upper bounds on `h` and a lower bound on `I`
give a lower bound for `φ`. -/
lemma sign_pattern {p lam : ℝ} (hp : 1 < p) (h1 : 1 / p < lam) :
    0 < lam ∧ 1 < lam * p ∧ 1 - lam * p < 0 ∧ -lam < 0 := by
  have hlam : 0 < lam := lt_trans (by positivity) h1
  have hlp : 1 < lam * p := by
    have h := mul_lt_mul_of_pos_right h1 (show (0 : ℝ) < p by linarith)
    rwa [div_mul_cancel₀] at h
    linarith
  exact ⟨hlam, hlp, by linarith, by linarith⟩

/-- **Item (D), the algebraic half.**  In the normal form
`φ = (1 - λp) h(Y) - λ h(X) + λp I(X;Y)` of the priced functional, the bounds `h(X) ≤ BX`,
`h(Y) ≤ BY` and `0 ≤ I(X;Y)` give `φ ≥ (1 - λp) BY - λ BX`. -/
theorem pricedFunctional_lower_bound {p lam hX hY hXY I BX BY : ℝ} (hp : 1 < p)
    (h1 : 1 / p < lam) (hXY_eq : hXY = hX + hY - I)
    (hXle : hX ≤ BX) (hYle : hY ≤ BY) (hI : 0 ≤ I) :
    (1 - lam * p) * BY - lam * BX ≤ hY - lam * p * hXY + lam * (p - 1) * hX := by
  obtain ⟨hlam, hlp, hc1, hc2⟩ := sign_pattern hp h1
  have h3 : 0 < lam * p := by linarith
  have e1 : (1 - lam * p) * BY ≤ (1 - lam * p) * hY := by
    have hcoef : (0 : ℝ) ≤ lam * p - 1 := by linarith
    have h := mul_le_mul_of_nonneg_left hYle hcoef
    nlinarith
  have e2 : -lam * BX ≤ -lam * hX := by
    have h := mul_le_mul_of_nonneg_left hXle (le_of_lt hlam)
    nlinarith
  have e3 : 0 ≤ lam * p * I := mul_nonneg (le_of_lt h3) hI
  rw [hXY_eq]
  nlinarith

/-- **Item (D) with the explicit constant.**  With `BX = (1/2) log (2πe K₁₁)` and
`BY = (1/2) log (2πe K₂₂)` the lower bound reads
`φ ≥ -(λp - 1)(1/2)log(2πe K₂₂) - λ(1/2)log(2πe K₁₁)`. -/
theorem pricedFunctional_lower_bound_log {p lam hX hY hXY I K11 K22 : ℝ} (hp : 1 < p)
    (h1 : 1 / p < lam) (hXY_eq : hXY = hX + hY - I) (hI : 0 ≤ I)
    (hXle : hX ≤ (1 / 2) * Real.log (2 * Real.pi * Real.exp 1 * K11))
    (hYle : hY ≤ (1 / 2) * Real.log (2 * Real.pi * Real.exp 1 * K22)) :
    -((lam * p - 1) * ((1 / 2) * Real.log (2 * Real.pi * Real.exp 1 * K22)))
        - lam * ((1 / 2) * Real.log (2 * Real.pi * Real.exp 1 * K11))
      ≤ hY - lam * p * hXY + lam * (p - 1) * hX := by
  have h := pricedFunctional_lower_bound
    (BX := (1 / 2) * Real.log (2 * Real.pi * Real.exp 1 * K11))
    (BY := (1 / 2) * Real.log (2 * Real.pi * Real.exp 1 * K22)) hp h1 hXY_eq hXle hYle hI
  have e : -((lam * p - 1) * ((1 / 2) * Real.log (2 * Real.pi * Real.exp 1 * K22)))
        - lam * ((1 / 2) * Real.log (2 * Real.pi * Real.exp 1 * K11))
      = (1 - lam * p) * ((1 / 2) * Real.log (2 * Real.pi * Real.exp 1 * K22))
        - lam * ((1 / 2) * Real.log (2 * Real.pi * Real.exp 1 * K11)) := by ring
  rw [e]
  exact h

/-- **Item (D), law level.**  Let `μ` be a probability law on `ℝ² = Fin 2 → ℝ` with finite
second moments, satisfying the covariance constraint `secondMoment μ ≤ K` (on the diagonal
`Cov μ + m mᵀ ≤ K`), with nondegenerate marginals.  If the marginal entropies obey the
one-dimensional maximum-entropy bound, and if `h(X,Y) = h(X) + h(Y) - I` with `0 ≤ I`, then the
priced functional is bounded below by the explicit constant of Theorem 2's analytic half. -/
theorem priced_le_of_law (p lam : ℝ) (hp : 1 < p) (h1 : 1 / p < lam)
    {μ : Measure (Fin 2 → ℝ)} [IsProbabilityMeasure μ] (hμ : HasSecondMoment μ)
    {K : Matrix (Fin 2) (Fin 2) ℝ} (hK : Feasible K μ)
    {hX hY hXY I : ℝ}
    (hXle : hX ≤ (1 / 2) * Real.log (2 * Real.pi * Real.exp 1 * (cov μ 0 0)))
    (hYle : hY ≤ (1 / 2) * Real.log (2 * Real.pi * Real.exp 1 * (cov μ 1 1)))
    (hXpos : 0 < cov μ 0 0) (hYpos : 0 < cov μ 1 1)
    (hI : 0 ≤ I) (hXY_eq : hXY = hX + hY - I) :
    -((lam * p - 1) * ((1 / 2) * Real.log (2 * Real.pi * Real.exp 1 * (K 1 1))))
        - lam * ((1 / 2) * Real.log (2 * Real.pi * Real.exp 1 * (K 0 0)))
      ≤ hY - lam * p * hXY + lam * (p - 1) * hX := by
  have hXb := entropy_le_of_feasible hμ hK (0 : Fin 2) hXle hXpos
  have hYb := entropy_le_of_feasible hμ hK (1 : Fin 2) hYle hYpos
  exact pricedFunctional_lower_bound_log hp h1 hXY_eq hI hXb hYb

end GaussianZ.ITAAnalysisM6
