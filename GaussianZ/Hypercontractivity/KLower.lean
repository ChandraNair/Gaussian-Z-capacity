import GaussianZ.Hypercontractivity.RLeK
import GaussianZ.Hypercontractivity.SingleLaw

/-!
# `k_p ≥ 1/p`, and Nair's characterisation `r_p = k_p = u_p`

The last comparison of Nair's chain is `r_p ≤ k_p`.  By `RLeK.nairR_le_nairK_of_one_le`
it reduces to `1 ≤ k_p * p`, i.e. `k_p ≥ 1/p`, which holds whenever `Y` is not a single
point.

The witness is elementary.  Reweight `μ` in the `Y` coordinate only,
`ν(x,y) = μ(x,y) δ_{y₀}(y) / μ_Y(y₀)` (`yLaw`).  This keeps the conditional law `μ(·|y)`
unchanged, so `D(ν‖μ) = D(ν_Y‖μ_Y) = log(1/μ_Y y₀)`, while `D(ν_X‖μ_X) ≥ 0`; hence the
priced denominator `p D(ν‖μ) - (p-1) D(ν_X‖μ_X)` is at most `p D(ν_Y‖μ_Y)` and the `k_p`
ratio at `ν` is at least `1/p`.  No product structure, no second-order expansion, no
strict-convexity equality case is needed.

Combining with `SingleLaw.nairK_le_nairR`, `SingleLaw.nairU_le_nairR`, the already
verified `nairK_le_nairU`, and `RLeK.nairR_le_nairK_of_one_le` gives
`nairK_eq_nairU_eq_nairR`.  The hypothesis `2 ≤ Fintype.card Y` is necessary: at `|Y| = 1`
every `ν_Y` equals `μ_Y`, so `k_p = 0` while `r_p = 1/p`.
-/

set_option linter.unusedVariables false

namespace GaussianZ.Hypercontractivity

open scoped BigOperators

noncomputable section

lemma exists_marginalY_lt_one {X Y : Type} [Fintype X] [Fintype Y]
    {μ : X × Y → ℝ} (hμ : IsFiniteProbability μ) (hY : 2 ≤ Fintype.card Y) :
    ∃ y, marginalY μ y < 1 := by
  by_contra h
  simp only [not_exists, not_lt] at h
  have hsum : ∑ y, marginalY μ y = 1 := by rw [sum_marginalY, hμ.2]
  have hge : (Fintype.card Y : ℝ) ≤ ∑ y, marginalY μ y := by
    calc (Fintype.card Y : ℝ) = ∑ _y : Y, (1 : ℝ) := by simp
      _ ≤ ∑ y, marginalY μ y := Finset.sum_le_sum (fun y _ => h y)
  have h2 : (2 : ℝ) ≤ (Fintype.card Y : ℝ) := by exact_mod_cast hY
  linarith

/-- Reweighting `μ` in the second coordinate only, to the point mass at `y₀`. -/
noncomputable def yLaw {X Y : Type} [Fintype X] [Fintype Y] (μ : X × Y → ℝ) (y₀ : Y) :
    X × Y → ℝ := by
  classical
  exact fun z => if z.2 = y₀ then μ z / marginalY μ y₀ else 0

lemma yLaw_nonneg {X Y : Type} [Fintype X] [Fintype Y] {μ : X × Y → ℝ}
    (hμ : ∀ z, 0 ≤ μ z) (y₀ : Y) (hmY : 0 ≤ marginalY μ y₀) :
    ∀ z, 0 ≤ yLaw μ y₀ z := by
  classical
  rintro ⟨x, y⟩
  simp only [yLaw]
  split
  · exact div_nonneg (hμ (x, y)) hmY
  · exact le_refl 0

/-- The point mass at `y₀`, as a noncomputable function so that statements do not
carry a `Decidable` argument. -/
noncomputable def deltaY {Y : Type} (y₀ : Y) : Y → ℝ := by
  classical
  exact fun y => if y = y₀ then 1 else 0

@[simp] lemma deltaY_same {Y : Type} (y₀ : Y) : deltaY y₀ y₀ = 1 := by
  classical
  simp [deltaY]

lemma deltaY_of_ne {Y : Type} {y y₀ : Y} (h : y ≠ y₀) : deltaY y₀ y = 0 := by
  classical
  simp [deltaY, h]

lemma yLaw_marginalX {X Y : Type} [Fintype X] [Fintype Y] (μ : X × Y → ℝ) (y₀ : Y) :
    marginalX (yLaw μ y₀) = fun x => μ (x, y₀) / marginalY μ y₀ := by
  classical
  funext x
  simp only [marginalX, yLaw]
  rw [Finset.sum_eq_single y₀]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ y₀) h

lemma yLaw_marginalY {X Y : Type} [Fintype X] [Fintype Y] (μ : X × Y → ℝ) (y₀ : Y)
    (hmY : marginalY μ y₀ ≠ 0) :
    marginalY (yLaw μ y₀) = deltaY y₀ := by
  classical
  funext y
  by_cases hy : y = y₀
  · rw [hy, deltaY_same]
    simp only [marginalY, yLaw, ite_true]
    rw [← Finset.sum_div, show (∑ x, μ (x, y₀)) = marginalY μ y₀ from rfl, div_self hmY]
  · rw [deltaY_of_ne hy]
    simp only [marginalY, yLaw, if_neg hy]
    simp

lemma yLaw_isFiniteProbability {X Y : Type} [Fintype X] [Fintype Y]
    {μ : X × Y → ℝ} (hμ : IsFiniteProbability μ) (y₀ : Y) (hmY : 0 < marginalY μ y₀) :
    IsFiniteProbability (yLaw μ y₀) := by
  classical
  refine ⟨yLaw_nonneg hμ.1 y₀ hmY.le, ?_⟩
  rw [show (∑ z, yLaw μ y₀ z) = ∑ x, ∑ y, yLaw μ y₀ (x, y) from Fintype.sum_prod_type _]
  have hinner : ∀ x : X, ∑ y, yLaw μ y₀ (x, y) = μ (x, y₀) / marginalY μ y₀ := by
    intro x
    simp only [yLaw]
    rw [Finset.sum_eq_single y₀]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ y₀) h
  simp only [hinner]
  rw [← Finset.sum_div, show (∑ x, μ (x, y₀)) = marginalY μ y₀ from rfl, div_self hmY.ne']

lemma finiteKL_yLaw_self {X Y : Type} [Fintype X] [Fintype Y]
    {μ : X × Y → ℝ} (hμpos : ∀ z, 0 < μ z) (y₀ : Y) (hmY : 0 < marginalY μ y₀) :
    finiteKL (yLaw μ y₀) μ = Real.log (1 / marginalY μ y₀) := by
  classical
  simp only [finiteKL]
  rw [show (∑ z, yLaw μ y₀ z * Real.log (yLaw μ y₀ z / μ z))
      = ∑ x, ∑ y, yLaw μ y₀ (x, y) * Real.log (yLaw μ y₀ (x, y) / μ (x, y))
      from Fintype.sum_prod_type _]
  have hinner : ∀ x : X, ∑ y, yLaw μ y₀ (x, y) * Real.log (yLaw μ y₀ (x, y) / μ (x, y))
      = (μ (x, y₀) / marginalY μ y₀) * Real.log (1 / marginalY μ y₀) := by
    intro x
    rw [Finset.sum_eq_single y₀]
    · simp only [yLaw, ↓reduceIte]
      have hμx : μ (x, y₀) ≠ 0 := (hμpos (x, y₀)).ne'
      have hratio : μ (x, y₀) / marginalY μ y₀ / μ (x, y₀) = 1 / marginalY μ y₀ := by
        field_simp
      rw [hratio]
    · intro b _ hb
      simp only [yLaw, if_neg hb, zero_mul]
    · intro h; exact absurd (Finset.mem_univ y₀) h
  simp only [hinner]
  rw [← Finset.sum_mul, ← Finset.sum_div,
    show (∑ x, μ (x, y₀)) = marginalY μ y₀ from rfl, div_self hmY.ne', one_mul]

lemma finiteKL_deltaY {Y : Type} [Fintype Y] {ν : Y → ℝ} (y₀ : Y) (hν : 0 < ν y₀) :
    finiteKL (deltaY y₀) ν = Real.log (1 / ν y₀) := by
  classical
  simp only [finiteKL]
  rw [Finset.sum_eq_single y₀]
  · simp only [deltaY_same, one_mul]
  · intro b _ hb
    simp only [deltaY_of_ne hb, zero_mul]
  · intro h; exact absurd (Finset.mem_univ y₀) h

lemma bddAbove_nairKSet {X Y : Type} [Fintype X] [Fintype Y]
    (μ : X × Y → ℝ) {p : ℝ} (hp : 1 ≤ p) (hμ : IsFiniteProbability μ) :
    BddAbove (nairKSet μ p) := by
  refine ⟨1, ?_⟩
  rintro r ⟨ν, hν, hAC, hden, rfl⟩
  rw [div_le_one hden]
  exact finiteKL_marginalY_le_nairRelativeDenominator hp hν hμ hAC

/-- **`k_p ≥ 1/p` for `|Y| ≥ 2`.** -/
theorem one_le_nairK_mul {X Y : Type} [Fintype X] [Fintype Y]
    (μ : X × Y → ℝ) (p : ℝ) (hp : 1 < p) (hμ : IsFiniteProbability μ)
    (hμpos : ∀ z, 0 < μ z) (hY : 2 ≤ Fintype.card Y) :
    1 ≤ nairK μ p * p := by
  classical
  have hmX : ∀ x, 0 < marginalX μ x := fun x => marginalX_pos μ hμ.2 hμpos x
  obtain ⟨y₀, hy₀⟩ := exists_marginalY_lt_one hμ hY
  have hmY : 0 < marginalY μ y₀ := marginalY_pos μ hμ.2 hμpos y₀
  have hL : 0 < Real.log (1 / marginalY μ y₀) := by
    apply Real.log_pos
    rw [lt_div_iff₀ hmY, one_mul]
    exact hy₀
  have hν : IsFiniteProbability (yLaw μ y₀) := yLaw_isFiniteProbability hμ y₀ hmY
  have hAC : FiniteAbsolutelyContinuous (yLaw μ y₀) μ := by
    intro z hz
    simp only [yLaw]
    split
    · rw [hz, zero_div]
    · rfl
  have hXAC : FiniteAbsolutelyContinuous (marginalX (yLaw μ y₀)) (marginalX μ) := by
    intro x hx
    exact absurd hx (hmX x).ne'
  have hXnn : 0 ≤ finiteKL (marginalX (yLaw μ y₀)) (marginalX μ) :=
    finiteKL_nonneg (fun x => Finset.sum_nonneg (fun y _ => hν.1 (x, y)))
      (fun x => Finset.sum_nonneg (fun y _ => hμ.1 (x, y)))
      (by rw [sum_marginalX, hν.2]) (by rw [sum_marginalX, hμ.2]) hXAC
  have hXle : finiteKL (marginalX (yLaw μ y₀)) (marginalX μ)
      ≤ finiteKL (yLaw μ y₀) μ :=
    finiteKL_marginalX_le (yLaw μ y₀) μ hν.1 hμ.1 hAC
  have hXle' : finiteKL (marginalX (yLaw μ y₀)) (marginalX μ)
      ≤ Real.log (1 / marginalY μ y₀) := by
    rw [← finiteKL_yLaw_self hμpos y₀ hmY]
    exact hXle
  have hden : 0 < nairRelativeDenominator (yLaw μ y₀) μ p := by
    unfold nairRelativeDenominator
    rw [finiteKL_yLaw_self hμpos y₀ hmY]
    nlinarith [hL, hXnn, hXle']
  have hmem : finiteKL (marginalY (yLaw μ y₀)) (marginalY μ)
      / nairRelativeDenominator (yLaw μ y₀) μ p ∈ nairKSet μ p :=
    ⟨yLaw μ y₀, hν, hAC, hden, rfl⟩
  have hle := le_csSup (bddAbove_nairKSet μ hp.le hμ) hmem
  have hratio : 1 / p ≤ finiteKL (marginalY (yLaw μ y₀)) (marginalY μ)
      / nairRelativeDenominator (yLaw μ y₀) μ p := by
    rw [div_le_div_iff₀ (by linarith : (0 : ℝ) < p) hden, one_mul]
    unfold nairRelativeDenominator
    rw [yLaw_marginalY μ y₀ hmY.ne', finiteKL_deltaY y₀ hmY, finiteKL_yLaw_self hμpos y₀ hmY]
    nlinarith [hL, hXnn, hXle']
  have hk : 1 / p ≤ nairK μ p := le_trans hratio hle
  have hp0 : (0 : ℝ) < p := by linarith
  have hfin : 1 / p * p ≤ nairK μ p * p := mul_le_mul_of_nonneg_right hk hp0.le
  rwa [one_div, inv_mul_cancel₀ hp0.ne'] at hfin

/-- **`r_p ≤ k_p` for `|Y| ≥ 2`** — the last comparison of Nair's chain. -/
theorem nairR_le_nairK {X Y : Type} [Fintype X] [Fintype Y]
    (μ : X × Y → ℝ) (p : ℝ) (hp : 1 < p) (hμ : IsFiniteProbability μ)
    (hμpos : ∀ z, 0 < μ z) (hY : 2 ≤ Fintype.card Y) :
    nairR μ p ≤ nairK μ p :=
  nairR_le_nairK_of_one_le hμ hμpos hp (one_le_nairK_mul μ p hp hμ hμpos hY)

/-- **Nair's characterisation `r_p = k_p = u_p`** for `|Y| ≥ 2`: the hypercontractive
ratio, the relative-entropy ratio and the auxiliary-information ratio agree. -/
theorem nairK_eq_nairU_eq_nairR {X Y : Type} [Fintype X] [Fintype Y]
    (μ : X × Y → ℝ) (p : ℝ) (hp : 1 < p) (hμ : IsFiniteProbability μ)
    (hμpos : ∀ z, 0 < μ z) (hY : 2 ≤ Fintype.card Y) :
    nairK μ p = nairU μ p ∧ nairU μ p = nairR μ p := by
  have hKR : nairK μ p ≤ nairR μ p := nairK_le_nairR μ p hp hμ hμpos
  have hUR : nairU μ p ≤ nairR μ p := nairU_le_nairR μ p hp hμ hμpos
  have hKU : nairK μ p ≤ nairU μ p := nairK_le_nairU μ p hp.le hμ hμpos
  have hRK : nairR μ p ≤ nairK μ p := nairR_le_nairK μ p hp hμ hμpos hY
  exact ⟨le_antisymm hKU (le_trans hUR hRK), le_antisymm hUR (le_trans hRK hKU)⟩

end

end GaussianZ.Hypercontractivity

#print axioms GaussianZ.Hypercontractivity.exists_marginalY_lt_one
#print axioms GaussianZ.Hypercontractivity.bddAbove_nairKSet
#print axioms GaussianZ.Hypercontractivity.one_le_nairK_mul
#print axioms GaussianZ.Hypercontractivity.nairR_le_nairK
#print axioms GaussianZ.Hypercontractivity.nairK_eq_nairU_eq_nairR

#check @GaussianZ.Hypercontractivity.nairK_eq_nairU_eq_nairR
