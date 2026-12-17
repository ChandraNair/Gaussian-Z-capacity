/-
# ITA14 Theorem 2, analytic half: item (C) by finite-partition discretisation

*What this file is.*  Item (C) of the project brief asks for weak lower semicontinuity of mutual
information.  The route taken here is discretisation by finite partitions rather than
mollification, KL identities, or the Donsker–Varadhan formula: a finite partition into
boxes with null frontier gives a finite coupling matrix whose discrete mutual information is
continuous in the law by the portmanteau theorem, so mutual information, being the supremum of
those discretisations, is lower semicontinuous.  Everything on the discretisation and topological
side is proved here; the identification of the supremum with the information of the law is not,
and the last section says exactly which lemma is missing and why.

Status table.

| item | status |
| ---- | ------ |
| discrete mutual information `dI` of a coupling matrix; its **continuity** in the matrix | PROVED |
| discrete Gibbs inequality: `0 ≤ dI π` for a coupling matrix `π` (the finite form of `I(X;Y) ≥ 0`, used in step (D) of the paper) | PROVED |
| range bound `dI π ≤ log m + log n` for a coupling matrix; `∑ p log p ≥ -log m` for a probability vector | PROVED |
| cell masses of a finite family of boxes are **weakly continuous** at a law for which every box frontier is null (Mathlib portmanteau) | PROVED |
| hence each discretised information `boxI · P` is weakly continuous at that law | PROVED |
| **(C), sandwich form**: a functional that dominates every discretisation everywhere and is dominated by one discretisation at the limit law is weakly lower semicontinuous there | PROVED |
| **(C), unconditional form**: the pointwise supremum of a countable family of discretisations is weakly lower semicontinuous | PROVED |
| the paper's setting (`ℝ × ℝ`): the typeclass hypotheses are discharged by instance search | PROVED |
| identification of that supremum with the mutual information of the law (the two hypotheses `hlower`, `hupper` of the sandwich theorem, for `J = I`) | **NOT DONE** — see section 7 |
| the same for weak *upper* semicontinuity of differential entropy (items (A), (B)) and for (D), (E), (F), (G) | outside this file |

No `sorry`, no new axioms; the axiom report of every theorem below is
`[propext, Classical.choice, Quot.sound]`.
-/
import Mathlib

namespace GaussianZ.ITAAnalysisM5

open MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

/-! ### 1. The discrete mutual information of a coupling matrix

Throughout, `hsum p = ∑ i, p i * log (p i)` is `-H(p)` for a probability vector `p`, written this
way because `x ↦ x * log x` is continuous on all of `ℝ` in Mathlib's convention (`0 * log 0 = 0`),
so that the entropy is a continuous function of the mass vector with no side conditions.
The discrete mutual information is `H(X) + H(Y) - H(X,Y)`, i.e. `∑ π log π - ∑ p log p - ∑ q log q`,
which is `∑ π_ij log (π_ij / (p_i q_j))` for a strictly positive coupling. -/

/-- `-H(p) = ∑ i, p i * log (p i)`. -/
noncomputable def hsum {m : ℕ} (p : Fin m → ℝ) : ℝ := ∑ i, p i * Real.log (p i)

/-- Discrete mutual information, in nats, of a matrix of cell masses:
`H(rows) + H(cols) - H(matrix)`. -/
noncomputable def dI {m n : ℕ} (π : Fin m → Fin n → ℝ) : ℝ :=
  (∑ i, ∑ j, π i j * Real.log (π i j)) - hsum (fun i => ∑ j, π i j) - hsum (fun j => ∑ i, π i j)

lemma continuous_hsum {m : ℕ} : Continuous fun p : Fin m → ℝ => hsum p := by
  unfold hsum
  exact continuous_finsetSum _ fun i _ => Real.continuous_mul_log.comp (continuous_apply i)

lemma continuous_rowSums {m n : ℕ} :
    Continuous fun π : Fin m → Fin n → ℝ => fun i => ∑ j, π i j := by
  refine continuous_pi fun i => ?_
  exact continuous_finsetSum _ fun j _ => continuous_apply_apply i j

lemma continuous_colSums {m n : ℕ} :
    Continuous fun π : Fin m → Fin n → ℝ => fun j => ∑ i, π i j := by
  refine continuous_pi fun j => ?_
  exact continuous_finsetSum _ fun i _ => continuous_apply_apply i j

lemma continuous_dI {m n : ℕ} : Continuous fun π : Fin m → Fin n → ℝ => dI π := by
  unfold dI
  refine Continuous.sub (Continuous.sub ?_ ?_) ?_
  · refine continuous_finsetSum _ fun i _ => ?_
    exact continuous_finsetSum _ fun j _ =>
      Real.continuous_mul_log.comp (continuous_apply_apply i j)
  · exact continuous_hsum.comp continuous_rowSums
  · exact continuous_hsum.comp continuous_colSums

/-! ### 2. The discrete Gibbs inequality

`0 ≤ I(X;Y)`: the information of a coupling is nonnegative.  The pointwise input is
`x (log x - log y) ≥ x - y` for `x, y ≥ 0` (with `x = 0` forced when `y = 0`), which is
`Real.self_sub_one_le_mul_log` applied to `x / y`. -/

/-- Pointwise Gibbs inequality for the logarithm: for `x, y ≥ 0`, with `x = 0` forced when
`y = 0`, we have `x - y ≤ x * (log x - log y)`. -/
lemma sub_le_mul_log_sub_log {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : y = 0 → x = 0) :
    x - y ≤ x * (Real.log x - Real.log y) := by
  rcases eq_or_lt_of_le hx with hx0 | hx0
  · rw [← hx0]; simp only [Real.log_zero, zero_mul]; linarith
  rcases eq_or_lt_of_le hy with hy0 | hy0
  · rw [← hy0, ← hxy hy0.symm]; simp
  have hpos : 0 ≤ x / y := div_nonneg hx hy
  have h1 : x / y - 1 ≤ (x / y) * Real.log (x / y) := Real.self_sub_one_le_mul_log hpos
  rw [Real.log_div hx0.ne' hy0.ne', div_mul_eq_mul_div, le_div_iff₀ hy0] at h1
  have h2 : (x / y - 1) * y = x - y := by field_simp
  linarith [h1, h2]

/-- A coupling matrix: nonnegative entries with total mass one. -/
structure IsCoupling {m n : ℕ} (π : Fin m → Fin n → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ π i j
  total : ∑ i, ∑ j, π i j = 1


/-- **Discrete Gibbs inequality**: the discrete mutual information of a coupling matrix is
nonnegative.  This is the finite form of `I(X;Y) ≥ 0`, which is what the paper's step (D) uses to
drop the information term from the lower bound for the priced functional.

The proof is the standard one: `dI π = ∑_{ij} π_ij (log π_ij - log p_i - log q_j)` and the
pointwise Gibbs inequality `x (log x - log y) ≥ x - y` with `x = π_ij`, `y = p_i q_j`
(the case `p_i q_j = 0` forces `π_ij = 0`). -/
theorem dI_nonneg {m n : ℕ} {π : Fin m → Fin n → ℝ} (h : IsCoupling π) : 0 ≤ dI π := by
  have hcol : ∑ j, ∑ i, π i j = 1 := by rw [Finset.sum_comm]; exact h.total
  -- the pointwise Gibbs step
  have key : ∀ i j, π i j - (∑ j, π i j) * (∑ i, π i j)
      ≤ π i j * (Real.log (π i j) - Real.log (∑ j, π i j) - Real.log (∑ i, π i j)) := by
    intro i j
    set p := ∑ j, π i j with hp
    set q := ∑ i, π i j with hq
    have hp0 : 0 ≤ p := Finset.sum_nonneg fun j _ => h.nonneg i j
    have hq0 : 0 ≤ q := Finset.sum_nonneg fun i _ => h.nonneg i j
    have hzero_p : p = 0 → π i j = 0 := by
      intro hz
      refine (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => h.nonneg i j)).1 ?_ j (Finset.mem_univ j)
      rw [← hp]; exact hz
    have hzero_q : q = 0 → π i j = 0 := by
      intro hz
      refine (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h.nonneg i j)).1 ?_ i (Finset.mem_univ i)
      rw [← hq]; exact hz
    rcases eq_or_lt_of_le hp0 with hpz | hpp
    · rw [← hpz, hzero_p hpz.symm]; simp
    rcases eq_or_lt_of_le hq0 with hqz | hqp
    · rw [← hqz, hzero_q hqz.symm]; simp
    have hy : 0 < p * q := mul_pos hpp hqp
    have hlog : Real.log (p * q) = Real.log p + Real.log q := Real.log_mul hpp.ne' hqp.ne'
    have h1 := sub_le_mul_log_sub_log (h.nonneg i j) hy.le (fun hh => absurd hh hy.ne')
    rw [hlog] at h1
    calc π i j - p * q ≤ π i j * (Real.log (π i j) - (Real.log p + Real.log q)) := h1
      _ = π i j * (Real.log (π i j) - Real.log p - Real.log q) := by ring
  -- the identity behind the definition
  have hId : dI π
      = ∑ i, ∑ j, π i j * (Real.log (π i j) - Real.log (∑ j, π i j) - Real.log (∑ i, π i j)) := by
    have hper : ∀ i, ∑ j, π i j * (Real.log (π i j) - Real.log (∑ j, π i j)
        - Real.log (∑ i, π i j))
        = (∑ j, π i j * Real.log (π i j)) - (∑ j, π i j) * Real.log (∑ j, π i j)
          - ∑ j, π i j * Real.log (∑ i, π i j) := by
      intro i
      simp only [mul_sub]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hthird : ∑ i, ∑ j, π i j * Real.log (∑ i, π i j)
        = ∑ j, (∑ i, π i j) * Real.log (∑ i, π i j) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul ..).symm
    simp only [hper, Finset.sum_sub_distrib]
    rw [hthird]
    unfold dI hsum
    rfl
  -- the total mass of the left side is zero
  have hleft : ∑ i, ∑ j, (π i j - (∑ j, π i j) * (∑ i, π i j)) = 0 := by
    have hzero : ∀ i, ∑ j, (π i j - (∑ j, π i j) * (∑ i, π i j)) = 0 := by
      intro i
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hcol, mul_one, sub_self]
    simp only [hzero, Finset.sum_const_zero]
  rw [hId, ← hleft]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => key i j

/-! ### 2b. The range bound `dI π ≤ log m + log n`

A coupling matrix has at most `log m + log n` nats of information.  This is what makes the
pointwise-boundedness side condition of `lowerSemicontinuousAt_boxSup` automatic for a family of
box partitions with uniformly bounded cell counts. -/

/-- `∑ p_i log p_i ≥ -log m` for a probability vector of length `m ≠ 0` (Gibbs with the uniform
distribution, using `x (log x - log y) ≥ x - y` at `y = 1/m`). -/
lemma neg_log_le_hsum {m : ℕ} (hm : m ≠ 0) {p : Fin m → ℝ} (h0 : ∀ i, 0 ≤ p i)
    (h1 : ∑ i, p i = 1) : -Real.log (m : ℝ) ≤ hsum p := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hy0 : (0 : ℝ) ≤ ((m : ℝ))⁻¹ := by positivity
  have hyne : ((m : ℝ))⁻¹ ≠ 0 := by positivity
  have hkey : ∀ i, p i - ((m : ℝ))⁻¹ ≤ p i * (Real.log (p i) - Real.log ((m : ℝ))⁻¹) :=
    fun i => sub_le_mul_log_sub_log (h0 i) hy0 (fun h => absurd h hyne)
  have hsum_le : ∑ i : Fin m, (p i - ((m : ℝ))⁻¹)
      ≤ ∑ i : Fin m, p i * (Real.log (p i) - Real.log ((m : ℝ))⁻¹) :=
    Finset.sum_le_sum fun i _ => hkey i
  have hconst : ∑ _i : Fin m, ((m : ℝ))⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hm0.ne']
  rw [Finset.sum_sub_distrib, h1, hconst, sub_self] at hsum_le
  have hsplit : ∑ i, p i * (Real.log (p i) - Real.log ((m : ℝ))⁻¹)
      = hsum p - Real.log ((m : ℝ))⁻¹ := by
    simp only [mul_sub, Finset.sum_sub_distrib, hsum, ← Finset.sum_mul, h1, one_mul]
  rw [hsplit, Real.log_inv] at hsum_le
  linarith

/-- The joint entropy term of a coupling matrix is nonpositive: every cell mass is at most one. -/
lemma sum_mul_log_nonpos {m n : ℕ} {π : Fin m → Fin n → ℝ} (h : IsCoupling π) :
    ∑ i, ∑ j, π i j * Real.log (π i j) ≤ 0 := by
  refine Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => ?_
  have hle1 : π i j ≤ 1 := by
    have h1 : π i j ≤ ∑ j, π i j :=
      Finset.single_le_sum (fun j _ => h.nonneg i j) (Finset.mem_univ j)
    have h2 : ∑ j, π i j ≤ 1 := by
      have := Finset.single_le_sum (f := fun i' => ∑ j, π i' j)
        (fun i' _ => Finset.sum_nonneg fun j _ => h.nonneg i' j) (Finset.mem_univ i)
      rw [h.total] at this
      exact this
    linarith
  exact mul_nonpos_of_nonneg_of_nonpos (h.nonneg i j) (Real.log_nonpos (h.nonneg i j) hle1)

/-- **Range bound**: the discrete mutual information of a coupling matrix with `m` rows and `n`
columns is at most `log m + log n`. -/
theorem dI_le_log {m n : ℕ} {π : Fin m → Fin n → ℝ} (h : IsCoupling π) :
    dI π ≤ Real.log (m : ℝ) + Real.log (n : ℝ) := by
  have hm : m ≠ 0 := by
    rintro rfl
    simpa using h.total
  have hn : n ≠ 0 := by
    rintro rfl
    simpa using h.total
  have hrows : -Real.log (m : ℝ) ≤ hsum (fun i => ∑ j, π i j) :=
    neg_log_le_hsum hm (fun i => Finset.sum_nonneg fun j _ => h.nonneg i j) h.total
  have hcols : -Real.log (n : ℝ) ≤ hsum (fun j => ∑ i, π i j) := by
    refine neg_log_le_hsum hn (fun j => Finset.sum_nonneg fun i _ => h.nonneg i j) ?_
    rw [Finset.sum_comm]
    exact h.total
  have hS := sum_mul_log_nonpos h
  unfold dI
  linarith


/-! ### 3. Boxes, cell masses, and weak continuity

A `Boxes α β` is a finite family of measurable rectangles `A i ×ˢ B j`.  Its cell-mass matrix
under a law `ν` on `α × β` is the coupling matrix of the discretised pair.  The portmanteau
theorem gives that the cell masses are continuous along weak convergence as soon as the frontier
of every rectangle is null for the limit law. -/

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [TopologicalSpace α] [TopologicalSpace β] [OpensMeasurableSpace α] [OpensMeasurableSpace β]
  [SecondCountableTopologyEither α β] [HasOuterApproxClosed (α × β)]

/-- A finite family of test rectangles in a product space. -/
structure Boxes (α β : Type*) [MeasurableSpace α] [MeasurableSpace β] where
  /-- number of `α`-cells -/
  m : ℕ
  /-- number of `β`-cells -/
  n : ℕ
  /-- the `α`-cells -/
  A : Fin m → Set α
  /-- the `β`-cells -/
  B : Fin n → Set β
  measA : ∀ i, MeasurableSet (A i)
  measB : ∀ j, MeasurableSet (B j)

/-- The matrix of cell masses of a law on `α × β` under a finite family of boxes. -/
noncomputable def boxMass (ν : ProbabilityMeasure (α × β)) (P : Boxes α β) :
    Fin P.m → Fin P.n → ℝ :=
  fun i j => ((ν (P.A i ×ˢ P.B j) : ℝ≥0) : ℝ)

/-- The discretised mutual information of a law: the discrete mutual information of its matrix of
cell masses under a finite family of boxes. -/
noncomputable def boxI (ν : ProbabilityMeasure (α × β)) (P : Boxes α β) : ℝ :=
  dI (boxMass ν P)

/-- Cell masses are continuous along weak convergence, at boxes with null frontier. -/
theorem tendsto_boxMass {ι : Type*} {L : Filter ι} {ν : ProbabilityMeasure (α × β)}
    {νs : ι → ProbabilityMeasure (α × β)} (hν : Tendsto νs L (𝓝 ν))
    (P : Boxes α β) (hfr : ∀ i j, ν (frontier (P.A i ×ˢ P.B j)) = 0) :
    Tendsto (fun s => boxMass (νs s) P) L (𝓝 (boxMass ν P)) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  exact NNReal.continuous_coe.tendsto _ |>.comp
    (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto hν (hfr i j))

/-- **The discretised information is weakly continuous** at a law for which the box frontiers
carry no mass.  This is the whole content of `(C)` that Mathlib's portmanteau theorem supplies. -/
theorem tendsto_boxI {ι : Type*} {L : Filter ι} {ν : ProbabilityMeasure (α × β)}
    {νs : ι → ProbabilityMeasure (α × β)} (hν : Tendsto νs L (𝓝 ν))
    (P : Boxes α β) (hfr : ∀ i j, ν (frontier (P.A i ×ˢ P.B j)) = 0) :
    Tendsto (fun s => boxI (νs s) P) L (𝓝 (boxI ν P)) :=
  continuous_dI.continuousAt.tendsto.comp (tendsto_boxMass hν P hfr)

/-- Continuity at a point, in the form used below. -/
theorem continuousAt_boxI {ν : ProbabilityMeasure (α × β)} (P : Boxes α β)
    (hfr : ∀ i j, ν (frontier (P.A i ×ˢ P.B j)) = 0) :
    ContinuousAt (fun ρ => boxI ρ P) ν :=
  tendsto_boxI tendsto_id P hfr

/-! ### 4. The sandwich theorem: discretisations give weak lower semicontinuity

If a functional majorises every discretisation everywhere and is majorised at one law by a single
discretisation, then it is weakly lower semicontinuous at that law.  This is the abstract form of
the paper's step (C): the discretisations are continuous, so their supremum is lower
semicontinuous, and a functional that is one and the same as that supremum inherits it. -/

/-- **Sandwich theorem.**  Let `J` be a real-valued functional on laws on `α × β`, let `P : σ → Boxes`
be a family of test boxes whose frontiers are null for `ν`, and assume

* `hlower : boxI ρ (P s) ≤ J ρ` for every law `ρ` and every test `s` (coarse-graining cannot
  increase information), and
* `hupper : J ν - ε ≤ boxI ν (P s)` for some test `s`, for every `ε > 0` (information is the
  supremum of its discretisations, at the single law `ν`).

Then `J` is lower semicontinuous at `ν` with respect to weak convergence. -/
theorem lowerSemicontinuousAt_of_boxI {σ : Type*} {J : ProbabilityMeasure (α × β) → ℝ}
    {ν : ProbabilityMeasure (α × β)} (P : σ → Boxes α β)
    (hfr : ∀ s, ∀ i j, ν (frontier ((P s).A i ×ˢ (P s).B j)) = 0)
    (hlower : ∀ ρ s, boxI ρ (P s) ≤ J ρ)
    (hupper : ∀ ε > 0, ∃ s, J ν - ε ≤ boxI ν (P s)) :
    LowerSemicontinuousAt J ν := by
  intro a ha
  have hε : 0 < (J ν - a) / 2 := by linarith
  obtain ⟨s, hs⟩ := hupper _ hε
  have hcont : Tendsto (fun ρ => boxI ρ (P s)) (𝓝 ν) (𝓝 (boxI ν (P s))) :=
    tendsto_boxI tendsto_id (P s) (hfr s)
  have h2 : a < boxI ν (P s) := by linarith
  have hev : ∀ᶠ ρ in 𝓝 ν, a < boxI ρ (P s) := hcont.eventually (Ioi_mem_nhds h2)
  filter_upwards [hev] with ρ hρ
  linarith [hlower ρ s]

/-! ### 5. The unconditional corollary: a supremum of discretisations

Taking `J` to be the pointwise supremum of a countable family of discretisations, both hypotheses
of the sandwich theorem hold by construction, so the supremum is weakly lower semicontinuous.
This is unconditional (no gap), and it is the strongest statement about `(C)` in this file that
does not depend on the classical approximation theorem isolated in the `Missing` section. -/

/-- The supremum of a countable family of discretisations. -/
noncomputable def boxSup {σ : Type*} (P : σ → Boxes α β)
    (ν : ProbabilityMeasure (α × β)) : ℝ :=
  ⨆ s, boxI ν (P s)

/-- **A supremum of discretisations is weakly lower semicontinuous.**  The pointwise bound
`hbdd` is what `iSup` in `ℝ` needs.  It is automatic for a family of box *partitions* with
uniformly bounded cell counts: the cell masses of a partition form a coupling matrix, and
`dI_le_log` bounds the corresponding `boxI` by `log m + log n`. -/
theorem lowerSemicontinuousAt_boxSup {σ : Type*} [Countable σ] [Nonempty σ] (P : σ → Boxes α β)
    {ν : ProbabilityMeasure (α × β)}
    (hfr : ∀ s, ∀ i j, ν (frontier ((P s).A i ×ˢ (P s).B j)) = 0)
    (hbdd : ∀ ρ, BddAbove (Set.range fun s => boxI ρ (P s))) :
    LowerSemicontinuousAt (boxSup P) ν := by
  refine lowerSemicontinuousAt_of_boxI P hfr (fun ρ s => ?_) (fun ε hε => ?_)
  · exact le_ciSup (hbdd ρ) s
  · obtain ⟨s, hs⟩ := exists_lt_of_lt_ciSup (f := fun s => boxI ν (P s))
      (show boxSup P ν - ε < boxSup P ν by linarith)
    exact ⟨s, le_of_lt hs⟩

set_option linter.unusedSectionVars false in
/-- Range bound at the level of a law and a box family. -/
theorem boxI_le_log {ν : ProbabilityMeasure (α × β)} {P : Boxes α β}
    (h : IsCoupling (boxMass ν P)) : boxI ν P ≤ Real.log (P.m : ℝ) + Real.log (P.n : ℝ) :=
  dI_le_log h

set_option linter.unusedSectionVars false in
/-- Nonnegativity of the discretised information, for a box family whose cell masses form a
coupling matrix (in particular for a genuine partition of the space).  This is `I ≥ 0` at the
level of the discretisation, the form in which the paper's step (D) uses it. -/
theorem boxI_nonneg {ν : ProbabilityMeasure (α × β)} {P : Boxes α β}
    (h : IsCoupling (boxMass ν P)) : 0 ≤ boxI ν P :=
  dI_nonneg h

/-! ### 6. The paper's setting: laws on `ℝ × ℝ`

The two typeclass assumptions `SecondCountableTopologyEither α β` and `HasOuterApproxClosed (α × β)`
are automatic for `α = β = ℝ`, so the theorems above apply verbatim to laws on the plane.  The
example below records that they are discharged by instance search rather than assumed. -/

example : SecondCountableTopologyEither ℝ ℝ := inferInstance
example : HasOuterApproxClosed (ℝ × ℝ) := inferInstance
example : OpensMeasurableSpace (ℝ × ℝ) := inferInstance

/-- The sandwich theorem in the paper's own setting, laws on `ℝ × ℝ`. -/
theorem lowerSemicontinuousAt_of_boxI_real {σ : Type*} {J : ProbabilityMeasure (ℝ × ℝ) → ℝ}
    {ν : ProbabilityMeasure (ℝ × ℝ)} (P : σ → Boxes ℝ ℝ)
    (hfr : ∀ s, ∀ i j, ν (frontier ((P s).A i ×ˢ (P s).B j)) = 0)
    (hlower : ∀ ρ s, boxI ρ (P s) ≤ J ρ)
    (hupper : ∀ ε > 0, ∃ s, J ν - ε ≤ boxI ν (P s)) :
    LowerSemicontinuousAt J ν :=
  lowerSemicontinuousAt_of_boxI P hfr hlower hupper

/-! ### 7. What is missing, precisely

`lowerSemicontinuousAt_of_boxI` derives `(C)` from two hypotheses on the functional `J`.  For
`J` = the mutual information of the law they read

* `hlower` — the *coarse-graining* (data-processing) inequality `boxI ρ P ≤ I ρ`: discretising a
  pair cannot increase its information;
* `hupper` — Dobrushin's formula `I ν = ⨆ over finite partitions P, boxI ν P`, needed only at the
  single law `ν`.

Both are classical and neither is in Mathlib in the form needed.  The gap is narrow, and this
section records exactly where it is, so that the file makes no claim it does not keep.

**(a) The martingale route.**  Mathlib *has* Lévy's upward theorem: for a filtration `ℱ` of
`ℕ`, `MeasureTheory.Filtration.tendsto_ae_condExp` and `tendsto_eLpNorm_condExp`
(`Mathlib/Probability/Martingale/Convergence.lean`) give `μ[g | ℱ n] → μ[g | ⨆ n, ℱ n]`, almost
everywhere and in `L¹`.  What is missing is the bridge from that to the *sum* form `boxI`:

  `theorem boxI_eq_integral_log_condExp`  **(missing)**
  with `ν = μ_X ⊗ μ_Y`, `g = llr μ ν`, `α` a finite partition into null-frontier cells spanning
  the σ-algebra `m`:  `boxI μ α = ∫ x, Real.log ((ν[g | m]) x) ∂μ`.

the identity "discrete information = integral of the log of the conditional density".  Its proof
is a chain rule for `rnDeriv` restricted to a finite σ-algebra; Mathlib has the `condExp` and
`rnDeriv` API (`MeasureTheory.condExp_condExp_of_le`, `MeasureTheory.setIntegral_condExp`,
`InformationTheory.map_condExp_rnDeriv_le`, ...) but no packaged statement of this identity.  A second, smaller gap: Lévy's theorem is stated for an
`ℕ`-indexed filtration, whereas `hupper` is a supremum over the *directed* set of finite
partitions, so one also needs a cofinal refining sequence (a standard-Borel / countably-generated
σ-algebra argument).

**(b) The variational route.**  `boxI μ α` is the supremum of `∫φ dμ - log ∫ e^φ dν` over the
step functions `φ` that are constant on the cells of `α`, and `I` is the same supremum over
*bounded continuous* `φ` (Donsker–Varadhan).  The `L¹` approximation half of that passage **is**
in Mathlib (`MeasureTheory.Integrable.exists_boundedContinuous_integral_sub_le`,
`MeasureTheory.MemLp.exists_boundedContinuous_eLpNorm_sub_le`,
`Mathlib/MeasureTheory/Function/ContinuousMapDense.lean`).  What is missing is the variational
formula for `klDiv` itself:

  `theorem klDiv_eq_iSup_boundedContinuous`  **(missing)**
  `klDiv μ ν = ⨆ (φ : X →ᵇ ℝ), ∫ x, φ x ∂μ - Real.log (∫ x, Real.exp (φ x) ∂ν)`
  for finite measures `μ, ν`.

Gibbs gives the `≥` direction (`klDiv` is nonnegative by construction, and
`InformationTheory.mul_log_le_toReal_klDiv` is the constant-test-function case); `≤` needs the
truncation of `llr μ ν` and its `L¹` approximation by bounded continuous functions, a chain of
standard estimates that Mathlib does not have.

**(c) The finite-sum route, cheapest on the data-processing side.**  Mathlib *does* have
`InformationTheory.klDiv_map_le` (data processing for `klDiv`), which gives `hlower` at once from
`klDiv (μ.map g) (ν.map g) ≤ klDiv μ ν` with `g` the index map of the partition.  What is missing
is the computation of `klDiv` on a *finite* type as the sum `dI` of the cell masses: Mathlib's
`klDiv` is defined through `llr` and `rnDeriv`, and `Mathlib/InformationTheory/KullbackLeibler/`
contains no finite-type formula.

**Remark on the formulation of (C) in the project brief.**  The brief proposes the product form
`I = ⨆ over bounded continuous f, g of E[f(X) g(Y)] - log E e^{f(X)} - log E e^{g(Y)}`.  That
formula is false: with the constants `f = g = -N` the expression equals `N ^ 2 + 2 * N`, which
tends to `+∞`, whereas `I(X;Y)` is finite as soon as the joint law has a density with finite
information.  The constants do not cancel in a product, which is exactly what goes wrong; the
correct statement is the Donsker–Varadhan formula over *all* bounded continuous functions on the
product space, item (b) above.  (This is an elementary computation, not a Lean theorem here.)
-/

end GaussianZ.ITAAnalysisM5

