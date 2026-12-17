import GaussianZ.Hypercontractivity.RpComparison

-- Some lemma statements carry hypotheses used only through their instances; keep the
-- author's signatures and silence the unused-variable linter for this file.
set_option linter.unusedVariables false

/-!
# `r_p ≤ k_p`: the relative-entropy criterion implies hypercontractivity

Main result of this file: if the "k_p" entropy inequality
`D(ν_Y‖μ_Y) ≤ (q/p) * (p D(ν‖μ) - (p-1) D(ν_X‖μ_X))` holds for every law `ν` on `X × Y`,
then the `(p,q)` hypercontractive inequality `‖E[g|X]‖_p ≤ ‖g‖_q` holds.

The proof is variational: a Gibbs inequality for `log`-sums (Lemma 1 of the write-up), and an
explicitly constructed joint law `Q(x,y) = μ(x,y) h(x)^{p-1} g(y) / M`, `h = E[g|X]`,
`M = ∑ μ_X h^p`, for which an exact identity holds (Lemma 2 of the write-up).
-/

namespace GaussianZ.Hypercontractivity

open scoped BigOperators

noncomputable section

/-! ### Lemma 1: Gibbs' inequality in weighted form -/

/-- **Gibbs' inequality, weighted form.**  For laws `σ, τ` on a finite type, `τ ≪ σ`, and
`u ≥ 0` positive on the support of `τ`, and `q > 0`,

`q * ∑ τ log u ≤ log (∑ σ u^q) + D(τ‖σ)`.

Equivalently `∑ τ log u - (1/q) D(τ‖σ) ≤ log ‖u‖_{q,σ}`, the "one-sided variational
formula" for `L^q` norms; equality holds iff `τ = σ u^q / ∑ σ u^q`. -/
lemma weighted_gibbs {ι : Type*} [Fintype ι]
    {σ τ u : ι → ℝ} {q : ℝ}
    (hσ : ∀ i, 0 ≤ σ i) (hτ : ∀ i, 0 ≤ τ i)
    (hσ1 : ∑ i, σ i = 1) (hτ1 : ∑ i, τ i = 1)
    (hτσ : FiniteAbsolutelyContinuous τ σ)
    (hu : ∀ i, 0 ≤ u i) (hq : 0 < q)
    (hτu : ∀ i, 0 < τ i → 0 < u i)
    (hZ : 0 < ∑ i, σ i * u i ^ q) :
    q * (∑ i, τ i * Real.log (u i)) ≤
      Real.log (∑ i, σ i * u i ^ q) + finiteKL τ σ := by
  set Z := ∑ i, σ i * u i ^ q with hZdef
  set T : ι → ℝ := fun i => σ i * u i ^ q / Z with hTdef
  have hTnn : ∀ i, 0 ≤ T i := fun i =>
    div_nonneg (mul_nonneg (hσ i) (Real.rpow_nonneg (hu i) q)) hZ.le
  have hT1 : ∑ i, T i = 1 := by
    rw [hTdef, ← Finset.sum_div, ← hZdef]
    exact div_self hZ.ne'
  have hτT : FiniteAbsolutelyContinuous τ T := by
    intro i hi
    by_contra hne
    have hτi : 0 < τ i := lt_of_le_of_ne (hτ i) (Ne.symm hne)
    have hui : 0 < u i := hτu i hτi
    have huq : u i ^ q ≠ 0 := (Real.rpow_pos_of_pos hui q).ne'
    have hTi : σ i * u i ^ q = T i * Z := by
      rw [hTdef]; field_simp
    rw [hi, zero_mul] at hTi
    have hσi : σ i = 0 := by
      rcases mul_eq_zero.mp hTi with h | h
      · exact h
      · exact absurd h huq
    exact hτi.ne' (hτσ i hσi)
  have hkl : 0 ≤ finiteKL τ T := finiteKL_nonneg hτ hTnn hτ1 hT1 hτT
  have hpt : ∀ i, τ i * Real.log (τ i / T i) =
      τ i * Real.log (τ i / σ i) - q * (τ i * Real.log (u i)) + τ i * Real.log Z := by
    intro i
    by_cases hτi : τ i = 0
    · simp [hτi]
    · have hτipos : 0 < τ i := lt_of_le_of_ne (hτ i) (Ne.symm hτi)
      have hui : 0 < u i := hτu i hτipos
      have huq : u i ^ q ≠ 0 := (Real.rpow_pos_of_pos hui q).ne'
      have hσi : σ i ≠ 0 := fun h => hτi (hτσ i h)
      have hTpos : T i ≠ 0 := by
        rw [hTdef]
        exact (div_pos (mul_pos (lt_of_le_of_ne (hσ i) (Ne.symm hσi)) (Real.rpow_pos_of_pos hui q)) hZ).ne'
      have hratio : τ i / T i = (τ i / σ i) * (Z / u i ^ q) := by
        rw [hTdef]; field_simp
      rw [hratio, Real.log_mul (div_ne_zero hτi hσi) (div_ne_zero hZ.ne' huq),
        Real.log_div hZ.ne' huq, Real.log_rpow hui]
      ring
  have hsum : finiteKL τ T =
      finiteKL τ σ - q * (∑ i, τ i * Real.log (u i)) + Real.log Z := by
    unfold finiteKL
    rw [Finset.sum_congr rfl (fun i _ => hpt i)]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hτ1, one_mul]
  rw [hsum] at hkl
  linarith

/-! ### The distinguished law `Q` (Lemma 2 of the write-up) -/

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- `h(x) = E[g | X = x]` for the finite joint law `μ`. -/
def rleH (μ : X × Y → ℝ) (g : Y → ℝ) (x : X) : ℝ :=
  (∑ y, μ (x, y) * g y) / marginalX μ x

/-- `M(g) = ∑_x μ_X(x) h(x)^p = ‖E[g|X]‖_{p,μ_X}^p`. -/
def rleM (μ : X × Y → ℝ) (g : Y → ℝ) (p : ℝ) : ℝ :=
  ∑ x, marginalX μ x * rleH μ g x ^ p

/-- The law `Q(x,y) = μ(x,y) h(x)^{p-1} g(y) / M` used in the variational argument. -/
def rleQ (μ : X × Y → ℝ) (g : Y → ℝ) (p : ℝ) (z : X × Y) : ℝ :=
  μ z * rleH μ g z.1 ^ (p - 1) * g z.2 / rleM μ g p

lemma rleH_nonneg {μ : X × Y → ℝ} (hμ : ∀ z, 0 ≤ μ z)
    {g : Y → ℝ} (hg : ∀ y, 0 ≤ g y) (hμX : ∀ x, 0 < marginalX μ x) (x : X) :
    0 ≤ rleH μ g x :=
  div_nonneg (Finset.sum_nonneg fun y _ => mul_nonneg (hμ (x, y)) (hg y)) (hμX x).le

/-- `μ_X(x) h(x) = ∑_y μ(x,y) g(y)`. -/
lemma rleH_fiber {μ : X × Y → ℝ} (hμX : ∀ x, 0 < marginalX μ x) (g : Y → ℝ) (x : X) :
    marginalX μ x * rleH μ g x = ∑ y, μ (x, y) * g y := by
  rw [rleH, mul_comm, div_mul_cancel₀ _ (hμX x).ne']

/-- `h(x) * h(x)^{p-1} = h(x)^p` for `p > 1`. -/
lemma rleH_mul_rpow {μ : X × Y → ℝ} (hμ : ∀ z, 0 ≤ μ z) {g : Y → ℝ} (hg : ∀ y, 0 ≤ g y)
    {p : ℝ} (hμX : ∀ x, 0 < marginalX μ x) (hp : 1 < p) (x : X) :
    rleH μ g x * rleH μ g x ^ (p - 1) = rleH μ g x ^ p := by
  have hne : (1 : ℝ) + (p - 1) ≠ 0 := by linarith
  have hkey : rleH μ g x ^ (1 + (p - 1)) = rleH μ g x ^ (1 : ℝ) * rleH μ g x ^ (p - 1) :=
    Real.rpow_add' (rleH_nonneg hμ hg hμX x) hne
  rw [show (1 : ℝ) + (p - 1) = p by ring] at hkey
  rw [hkey, Real.rpow_one]

/-- The `x`-fiber of `Q`: `∑_y Q(x,y) = μ_X(x) h(x)^p / M`. -/
lemma rleQ_fiber {μ : X × Y → ℝ} (hμ : ∀ z, 0 ≤ μ z) {g : Y → ℝ} (hg : ∀ y, 0 ≤ g y)
    {p : ℝ} (hμX : ∀ x, 0 < marginalX μ x) (hp : 1 < p) (x : X) :
    marginalX (rleQ μ g p) x = marginalX μ x * rleH μ g x ^ p / rleM μ g p := by
  have hfiber : marginalX (rleQ μ g p) x =
      (∑ y, μ (x, y) * g y) * rleH μ g x ^ (p - 1) / rleM μ g p := by
    simp only [marginalX, rleQ]
    rw [← Finset.sum_div]
    have hfac : (∑ i, μ (x, i) * rleH μ g x ^ (p - 1) * g i)
        = (∑ i, μ (x, i) * g i) * rleH μ g x ^ (p - 1) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [hfac]
  rw [hfiber, ← rleH_fiber hμX g x, mul_assoc, rleH_mul_rpow hμ hg hμX hp]

lemma rleQ_nonneg {μ : X × Y → ℝ} (hμ : ∀ z, 0 ≤ μ z) {g : Y → ℝ} (hg : ∀ y, 0 ≤ g y)
    {p : ℝ} (hμX : ∀ x, 0 < marginalX μ x) (hM : 0 < rleM μ g p) (z : X × Y) :
    0 ≤ rleQ μ g p z :=
  div_nonneg
    (mul_nonneg (mul_nonneg (hμ z) (Real.rpow_nonneg (rleH_nonneg hμ hg hμX z.1) (p - 1)))
      (hg z.2)) hM.le

lemma rleQ_fiber_marginal {μ : X × Y → ℝ} (hμ : ∀ z, 0 ≤ μ z) {g : Y → ℝ}
    (hg : ∀ y, 0 ≤ g y) {p : ℝ} (hμX : ∀ x, 0 < marginalX μ x) (hp : 1 < p) (x : X) :
    ∑ y, rleQ μ g p (x, y) = marginalX μ x * rleH μ g x ^ p / rleM μ g p := by
  simpa only [marginalX] using rleQ_fiber hμ hg hμX hp x

lemma rleQ_sum {μ : X × Y → ℝ} (hμ : ∀ z, 0 ≤ μ z) {g : Y → ℝ} (hg : ∀ y, 0 ≤ g y)
    {p : ℝ} (hμX : ∀ x, 0 < marginalX μ x) (hp : 1 < p) (hM : 0 < rleM μ g p) :
    ∑ z, rleQ μ g p z = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [rleQ_fiber_marginal hμ hg hμX hp]
  rw [← Finset.sum_div]
  show rleM μ g p / rleM μ g p = 1
  exact div_self hM.ne'

/-- `Q_Y(y) > 0 ⟹ g(y) > 0`: the law `Q` puts no mass where `g` vanishes. -/
lemma rleQ_marginalY_pos {μ : X × Y → ℝ} (hpos : ∀ z, 0 < μ z) {g : Y → ℝ}
    (hg : ∀ y, 0 ≤ g y) {p : ℝ} (hμX : ∀ x, 0 < marginalX μ x) (hM : 0 < rleM μ g p)
    {y : Y} (hy : 0 < marginalY (rleQ μ g p) y) : 0 < g y := by
  by_contra h
  have hg0 : g y = 0 := le_antisymm (le_of_not_gt h) (hg y)
  have hzero : marginalY (rleQ μ g p) y = 0 := by
    simp only [marginalY]
    exact Finset.sum_eq_zero (fun x _ => by simp [rleQ, hg0])
  linarith

/-- The pointwise logarithmic identity behind Lemma 2(ii) of the write-up. -/
lemma rleQ_log_term {μ : X × Y → ℝ} (hpos : ∀ z, 0 < μ z) {g : Y → ℝ}
    (hg : ∀ y, 0 ≤ g y) {p : ℝ} (hμX : ∀ x, 0 < marginalX μ x) (hM : 0 < rleM μ g p)
    (hp : 1 < p) (z : X × Y) :
    rleQ μ g p z * Real.log (rleQ μ g p z / μ z) =
      rleQ μ g p z *
        ((p - 1) * Real.log (rleH μ g z.1) + Real.log (g z.2) - Real.log (rleM μ g p)) := by
  obtain ⟨x, y⟩ := z
  have hμnonneg : ∀ z : X × Y, 0 ≤ μ z := fun z => (hpos z).le
  rcases eq_or_lt_of_le (rleH_nonneg hμnonneg hg hμX x) with hx | hx
  · have hz0 : rleH μ g x ^ (p - 1) = 0 := by
      rw [← hx]; exact Real.zero_rpow (by linarith : p - 1 ≠ 0)
    have hQ0 : rleQ μ g p (x, y) = 0 := by simp [rleQ, hz0]
    simp [hQ0]
  · rcases eq_or_lt_of_le (hg y) with hy | hy
    · have hQ0 : rleQ μ g p (x, y) = 0 := by simp [rleQ, ← hy]
      simp [hQ0]
    · have hQeq : rleQ μ g p (x, y) / μ (x, y) =
          rleH μ g x ^ (p - 1) * g y / rleM μ g p := by
        have hne : μ (x, y) ≠ 0 := (hpos (x, y)).ne'
        simp only [rleQ]
        field_simp
      have hlog : Real.log (rleQ μ g p (x, y) / μ (x, y)) =
          (p - 1) * Real.log (rleH μ g x) + Real.log (g y) - Real.log (rleM μ g p) := by
        rw [hQeq, Real.log_div (by positivity) hM.ne',
          Real.log_mul (Real.rpow_pos_of_pos hx (p - 1)).ne' hy.ne', Real.log_rpow hx]
      rw [hlog]

/-- **Lemma 2(ii) of the write-up**: `D(Q‖μ) = (p-1) A + B - log M`. -/
lemma rleQ_kl {μ : X × Y → ℝ} (hpos : ∀ z, 0 < μ z) {g : Y → ℝ} (hg : ∀ y, 0 ≤ g y)
    {p : ℝ} (hμX : ∀ x, 0 < marginalX μ x) (hM : 0 < rleM μ g p) (hp : 1 < p) :
    finiteKL (rleQ μ g p) μ =
      (p - 1) * (∑ x, marginalX (rleQ μ g p) x * Real.log (rleH μ g x))
        + (∑ y, marginalY (rleQ μ g p) y * Real.log (g y)) - Real.log (rleM μ g p) := by
  have hμnonneg : ∀ z : X × Y, 0 ≤ μ z := fun z => (hpos z).le
  have hA : (∑ z : X × Y, rleQ μ g p z * Real.log (rleH μ g z.1)) =
      ∑ x, marginalX (rleQ μ g p) x * Real.log (rleH μ g x) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have hpt : ∀ y : Y, rleQ μ g p (x, y) * Real.log (rleH μ g (x, y).1)
        = rleQ μ g p (x, y) * Real.log (rleH μ g x) := fun y => by
      rw [show (x, y).1 = x from rfl]
    rw [Finset.sum_congr rfl (fun y _ => hpt y), ← Finset.sum_mul]
    rfl
  have hB : (∑ z : X × Y, rleQ μ g p z * Real.log (g z.2)) =
      ∑ y, marginalY (rleQ μ g p) y * Real.log (g y) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    have hpt : ∀ x : X, rleQ μ g p (x, y) * Real.log (g (x, y).2)
        = rleQ μ g p (x, y) * Real.log (g y) := fun x => by
      rw [show (x, y).2 = y from rfl]
    rw [Finset.sum_congr rfl (fun x _ => hpt x), ← Finset.sum_mul]
    rfl
  unfold finiteKL
  rw [Finset.sum_congr rfl (fun z _ => rleQ_log_term hpos hg hμX hM hp z)]
  have hexp : ∀ z : X × Y, rleQ μ g p z * ((p - 1) * Real.log (rleH μ g z.1)
      + Real.log (g z.2) - Real.log (rleM μ g p))
      = (p - 1) * (rleQ μ g p z * Real.log (rleH μ g z.1)) + rleQ μ g p z * Real.log (g z.2)
        - rleQ μ g p z * Real.log (rleM μ g p) := fun z => by ring
  rw [Finset.sum_congr rfl (fun z _ => hexp z)]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hB, hA,
    ← Finset.sum_mul, rleQ_sum hμnonneg hg hμX hp hM, one_mul]

/-- **Lemma 2(ii) of the write-up, marginal form**: `D(Q_X‖μ_X) = p A - log M`. -/
lemma rleQ_kl_marginal {μ : X × Y → ℝ} (hpos : ∀ z, 0 < μ z) {g : Y → ℝ}
    (hg : ∀ y, 0 ≤ g y) {p : ℝ} (hμX : ∀ x, 0 < marginalX μ x) (hM : 0 < rleM μ g p)
    (hp : 1 < p) :
    finiteKL (marginalX (rleQ μ g p)) (marginalX μ) =
      p * (∑ x, marginalX (rleQ μ g p) x * Real.log (rleH μ g x)) - Real.log (rleM μ g p) := by
  have hμnonneg : ∀ z : X × Y, 0 ≤ μ z := fun z => (hpos z).le
  have hpt : ∀ x, marginalX (rleQ μ g p) x * Real.log (marginalX (rleQ μ g p) x / marginalX μ x) =
      p * (marginalX (rleQ μ g p) x * Real.log (rleH μ g x))
        - marginalX (rleQ μ g p) x * Real.log (rleM μ g p) := by
    intro x
    rcases eq_or_lt_of_le (rleH_nonneg hμnonneg hg hμX x) with hx | hx
    · have hz0 : rleH μ g x ^ p = 0 := by
        rw [← hx]; exact Real.zero_rpow (by linarith : p ≠ 0)
      have : marginalX (rleQ μ g p) x = 0 := by
        rw [rleQ_fiber hμnonneg hg hμX hp x, hz0]; ring
      rw [this]; ring
    · rw [rleQ_fiber hμnonneg hg hμX hp x]
      have hratio : (marginalX μ x * rleH μ g x ^ p / rleM μ g p) / marginalX μ x =
          rleH μ g x ^ p / rleM μ g p := by
        have hne : marginalX μ x ≠ 0 := (hμX x).ne'
        field_simp
      rw [hratio, Real.log_div (by positivity) hM.ne', Real.log_rpow hx]
      ring
  unfold finiteKL
  rw [Finset.sum_congr rfl (fun x _ => hpt x)]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sum_marginalX,
    rleQ_sum hμnonneg hg hμX hp hM, one_mul]

/-- The algebraic core of Lemma 2(ii): the `A`-terms cancel and `log M` picks up `1/p`. -/
lemma rle_algebra {p A B L : ℝ} (hp : 1 < p) :
    B - ((p - 1) * A + B - L) + (1 / (p / (p - 1))) * (p * A - L) = (1 / p) * L := by
  have hp0 : p ≠ 0 := by linarith
  have hp1 : p - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- The `Y`-fiber form of `∑_z Q z log g(z.2)`. -/
lemma rleQ_logsum (μ : X × Y → ℝ) (g : Y → ℝ) (p : ℝ) :
    (∑ z, rleQ μ g p z * Real.log (g z.2)) =
      ∑ y, marginalY (rleQ μ g p) y * Real.log (g y) := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  have hpt : ∀ x : X, rleQ μ g p (x, y) * Real.log (g (x, y).2)
      = rleQ μ g p (x, y) * Real.log (g y) := fun x => by
    rw [show (x, y).2 = y from rfl]
  rw [Finset.sum_congr rfl (fun x _ => hpt x), ← Finset.sum_mul]
  rfl

/-- **Lemma 2(ii) of the write-up, assembled**: the exact identity
`E_Q log g - D(Q‖μ) + (1/p') D(Q_X‖μ_X) = (1/p) log M`. -/
theorem rleQ_identity {μ : X × Y → ℝ} (hpos : ∀ z, 0 < μ z) {g : Y → ℝ}
    (hg : ∀ y, 0 ≤ g y) {p : ℝ} (hμX : ∀ x, 0 < marginalX μ x) (hM : 0 < rleM μ g p)
    (hp : 1 < p) :
    (∑ z, rleQ μ g p z * Real.log (g z.2)) - finiteKL (rleQ μ g p) μ
      + (1 / (p / (p - 1))) * finiteKL (marginalX (rleQ μ g p)) (marginalX μ)
      = (1 / p) * Real.log (rleM μ g p) := by
  rw [rleQ_logsum μ g p, rleQ_kl hpos hg hμX hM hp, rleQ_kl_marginal hpos hg hμX hM hp]
  exact rle_algebra hp

/-- **Theorem 3 of the write-up, norm form.**  Let `μ` be a probability on `X × Y` with
full support, `p > 1`, `q > 0`, and assume the relative-entropy criterion
`D(ν_Y‖μ_Y) ≤ (q/p) (p D(ν‖μ) - (p-1) D(ν_X‖μ_X))` for every law `ν`. Then
`‖E[g|X]‖_{p,μ_X} ≤ ‖g‖_{q,μ_Y}` for every `g ≥ 0`. -/
theorem hc_norm_of_entropy {μ : X × Y → ℝ} {p q : ℝ}
    (hμ : IsFiniteProbability μ) (hpos : ∀ z, 0 < μ z) (hp : 1 < p) (hq : 0 < q)
    (hEC : ∀ ν : X × Y → ℝ, IsFiniteProbability ν →
      finiteKL (marginalY ν) (marginalY μ) ≤ (q / p) * nairRelativeDenominator ν μ p) :
    ∀ g : Y → ℝ, (∀ y, 0 ≤ g y) →
      (∑ x, marginalX μ x * rleH μ g x ^ p) ^ (1 / p) ≤
        (∑ y, marginalY μ y * g y ^ q) ^ (1 / q) := by
  intro g hg
  have hμnonneg : ∀ z : X × Y, 0 ≤ μ z := fun z => (hpos z).le
  have hμX : ∀ x, 0 < marginalX μ x := fun x => marginalX_pos μ hμ.2 hpos x
  have hμY : ∀ y, 0 < marginalY μ y := fun y => marginalY_pos μ hμ.2 hpos y
  have hZnn : 0 ≤ ∑ y, marginalY μ y * g y ^ q :=
    Finset.sum_nonneg (fun y _ => mul_nonneg (hμY y).le (Real.rpow_nonneg (hg y) q))
  have hMnn : 0 ≤ ∑ x, marginalX μ x * rleH μ g x ^ p :=
    Finset.sum_nonneg (fun x _ =>
      mul_nonneg (hμX x).le (Real.rpow_nonneg (rleH_nonneg hμnonneg hg hμX x) p))
  rcases eq_or_lt_of_le hZnn with hZ0 | hZpos
  · -- `Z = 0`: then `g` vanishes and both sides are `0`
    have hg0 : ∀ y, g y = 0 := by
      intro y
      have hterm : marginalY μ y * g y ^ q = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg
          (f := fun y => marginalY μ y * g y ^ q)
          (fun i _ => mul_nonneg (hμY i).le (Real.rpow_nonneg (hg i) q))).mp hZ0.symm y
          (Finset.mem_univ y)
      rcases mul_eq_zero.mp hterm with h | h
      · exact absurd h (hμY y).ne'
      · by_contra hgy
        have hpos' : 0 < g y := lt_of_le_of_ne (hg y) (Ne.symm hgy)
        exact (Real.rpow_pos_of_pos hpos' q).ne' h
    have hM0 : (∑ x, marginalX μ x * rleH μ g x ^ p) = 0 := by
      refine Finset.sum_eq_zero (fun x _ => ?_)
      have hh0 : rleH μ g x = 0 := by
        simp only [rleH, hg0, mul_zero, Finset.sum_const_zero, zero_div]
      rw [hh0, Real.zero_rpow (by linarith : p ≠ 0), mul_zero]
    rw [hM0, ← hZ0]
    have hpne : p⁻¹ ≠ 0 := by positivity
    have hqne : q⁻¹ ≠ 0 := by positivity
    simp [Real.zero_rpow hpne, Real.zero_rpow hqne]
  rcases eq_or_lt_of_le hMnn with hM0 | hMpos
  · -- `M = 0`: left side is `0`
    rw [← hM0]
    simp only [Real.zero_rpow (by positivity : (1 : ℝ) / p ≠ 0)]
    exact Real.rpow_nonneg hZnn _
  · -- main case
    have hQprob : IsFiniteProbability (rleQ μ g p) :=
      ⟨rleQ_nonneg hμnonneg hg hμX hMpos, rleQ_sum hμnonneg hg hμX hp hMpos⟩
    have hQYprob : IsFiniteProbability (marginalY (rleQ μ g p)) := by
      refine ⟨fun y => Finset.sum_nonneg (fun x _ => hQprob.1 (x, y)), ?_⟩
      rw [sum_marginalY]; exact hQprob.2
    have hτσ : FiniteAbsolutelyContinuous (marginalY (rleQ μ g p)) (marginalY μ) :=
      fun y hy => absurd hy (hμY y).ne'
    have hτu : ∀ y, 0 < marginalY (rleQ μ g p) y → 0 < g y :=
      fun y hy => rleQ_marginalY_pos hpos hg hμX hMpos hy
    -- Gibbs' inequality for the `Y`-marginal of `Q`
    have hgibbs := weighted_gibbs (σ := marginalY μ) (τ := marginalY (rleQ μ g p))
      (u := g) (q := q) (fun y => (hμY y).le) hQYprob.1
      (by rw [sum_marginalY, hμ.2]) hQYprob.2 hτσ hg hq hτu hZpos
    -- the entropy criterion at the law `Q`
    have hECQ := hEC (rleQ μ g p) hQprob
    simp only [nairRelativeDenominator] at hECQ
    have hkey : (1 / q) * finiteKL (marginalY (rleQ μ g p)) (marginalY μ)
        ≤ finiteKL (rleQ μ g p) μ
          - (1 / (p / (p - 1))) * finiteKL (marginalX (rleQ μ g p)) (marginalX μ) := by
      have h2 : (1 / q) * ((q / p) * (p * finiteKL (rleQ μ g p) μ
            - (p - 1) * finiteKL (marginalX (rleQ μ g p)) (marginalX μ)))
          = finiteKL (rleQ μ g p) μ
            - (1 / (p / (p - 1))) * finiteKL (marginalX (rleQ μ g p)) (marginalX μ) := by
        have hp0 : p ≠ 0 := by linarith
        have hp1 : p - 1 ≠ 0 := by linarith
        have hq0 : q ≠ 0 := hq.ne'
        field_simp
      calc (1 / q) * finiteKL (marginalY (rleQ μ g p)) (marginalY μ)
          ≤ (1 / q) * ((q / p) * (p * finiteKL (rleQ μ g p) μ
              - (p - 1) * finiteKL (marginalX (rleQ μ g p)) (marginalX μ))) :=
            mul_le_mul_of_nonneg_left hECQ (by positivity)
        _ = _ := h2
    have hgibbs' : (∑ y, marginalY (rleQ μ g p) y * Real.log (g y))
        ≤ (1 / q) * Real.log (∑ y, marginalY μ y * g y ^ q)
          + (1 / q) * finiteKL (marginalY (rleQ μ g p)) (marginalY μ) := by
      have h2 := mul_le_mul_of_nonneg_left hgibbs (by positivity : (0 : ℝ) ≤ 1 / q)
      have h3 : (1 / q) * (q * (∑ y, marginalY (rleQ μ g p) y * Real.log (g y)))
          = ∑ y, marginalY (rleQ μ g p) y * Real.log (g y) := by
        field_simp
      have h4 : (1 / q) * (Real.log (∑ y, marginalY μ y * g y ^ q)
            + finiteKL (marginalY (rleQ μ g p)) (marginalY μ))
          = (1 / q) * Real.log (∑ y, marginalY μ y * g y ^ q)
            + (1 / q) * finiteKL (marginalY (rleQ μ g p)) (marginalY μ) := by ring
      rw [h3, h4] at h2
      exact h2
    -- assemble
    have hid := rleQ_identity hpos hg hμX hMpos hp
    have hfinal : (1 / p) * Real.log (∑ x, marginalX μ x * rleH μ g x ^ p)
        ≤ (1 / q) * Real.log (∑ y, marginalY μ y * g y ^ q) := by
      show (1 / p) * Real.log (rleM μ g p)
        ≤ (1 / q) * Real.log (∑ y, marginalY μ y * g y ^ q)
      rw [← hid, rleQ_logsum μ g p]
      linarith [hgibbs', hkey]
    have h1 : (∑ x, marginalX μ x * rleH μ g x ^ p) ^ (1 / p)
        = Real.exp ((1 / p) * Real.log (∑ x, marginalX μ x * rleH μ g x ^ p)) := by
      rw [Real.rpow_def_of_pos hMpos, mul_comm]
    have h2 : (∑ y, marginalY μ y * g y ^ q) ^ (1 / q)
        = Real.exp ((1 / q) * Real.log (∑ y, marginalY μ y * g y ^ q)) := by
      rw [Real.rpow_def_of_pos hZpos, mul_comm]
    rw [h1, h2]
    exact Real.exp_le_exp.mpr hfinal

/-! ### Weighted Hölder and the bilinear (test-function) form

The weighted Hölder lemma is the standard one; the proof is the same as in the swarm's
`NairR` development (§`holder_weighted`), reproduced here so that this file is
self-contained. -/

lemma rle_holderConj {p : ℝ} (hp : 1 < p) : Real.HolderConjugate (p / (p - 1)) p := by
  rw [Real.holderConjugate_iff]
  constructor
  · rw [one_lt_div (by linarith)]; linarith
  · field_simp
    ring

lemma rle_holder_weighted {ι : Type*} [Fintype ι] (ν : ι → ℝ) (hν : ∀ i, 0 < ν i)
    (F G : ι → ℝ) (hF : ∀ i, 0 ≤ F i) (hG : ∀ i, 0 ≤ G i)
    {p q : ℝ} (hpq : Real.HolderConjugate p q) :
    ∑ i, ν i * (F i * G i) ≤
      (∑ i, ν i * F i ^ p) ^ (1 / p) * (∑ i, ν i * G i ^ q) ^ (1 / q) := by
  have hpqiff := (@Real.holderConjugate_iff p q).1 hpq
  have hp1 : 1 < p := hpqiff.1
  have hp0 : p ≠ 0 := by linarith
  have hsum : 1 / p + 1 / q = 1 := by simpa [one_div] using hpqiff.2
  have hq0 : q ≠ 0 := by
    intro hq
    rw [hq, div_zero] at hsum
    have hpv : (1 : ℝ) / p = 1 := by linarith
    have hpmul : p * (1 / p) = p := by rw [hpv, mul_one]
    rw [mul_one_div, div_self hp0] at hpmul
    linarith
  have hpq' : (1 : ℝ) / p + 1 / q = 1 := hsum
  have hpt : ∀ i, ν i * (F i * G i) = (ν i ^ (1 / p) * F i) * (ν i ^ (1 / q) * G i) := by
    intro i
    have hsplit : ν i ^ (1 / p) * ν i ^ (1 / q) = ν i := by
      rw [← Real.rpow_add (hν i), hpq', Real.rpow_one]
    calc ν i * (F i * G i) = (ν i ^ (1 / p) * ν i ^ (1 / q)) * (F i * G i) := by rw [hsplit]
      _ = (ν i ^ (1 / p) * F i) * (ν i ^ (1 / q) * G i) := by ring
  have hFabs : ∀ i, |ν i ^ (1 / p) * F i| ^ p = ν i * F i ^ p := by
    intro i
    have h1 : 0 ≤ ν i ^ (1 / p) := Real.rpow_nonneg (le_of_lt (hν i)) _
    rw [abs_of_nonneg (mul_nonneg h1 (hF i)), Real.mul_rpow h1 (hF i),
      ← Real.rpow_mul (le_of_lt (hν i))]
    rw [show 1 / p * p = 1 by field_simp, Real.rpow_one]
  have hGabs : ∀ i, |ν i ^ (1 / q) * G i| ^ q = ν i * G i ^ q := by
    intro i
    have h1 : 0 ≤ ν i ^ (1 / q) := Real.rpow_nonneg (le_of_lt (hν i)) _
    rw [abs_of_nonneg (mul_nonneg h1 (hG i)), Real.mul_rpow h1 (hG i),
      ← Real.rpow_mul (le_of_lt (hν i))]
    rw [show 1 / q * q = 1 by field_simp, Real.rpow_one]
  calc ∑ i, ν i * (F i * G i)
      = ∑ i, (ν i ^ (1 / p) * F i) * (ν i ^ (1 / q) * G i) := Finset.sum_congr rfl fun i _ => hpt i
    _ ≤ (∑ i, |ν i ^ (1 / p) * F i| ^ p) ^ (1 / p) *
          (∑ i, |ν i ^ (1 / q) * G i| ^ q) ^ (1 / q) := by
        simpa using Real.inner_le_Lp_mul_Lq (Finset.univ)
          (fun i => ν i ^ (1 / p) * F i) (fun i => ν i ^ (1 / q) * G i) hpq
    _ = (∑ i, ν i * F i ^ p) ^ (1 / p) * (∑ i, ν i * G i ^ q) ^ (1 / q) := by
        rw [Finset.sum_congr rfl (fun i _ => hFabs i),
          Finset.sum_congr rfl (fun i _ => hGabs i)]

/-- The double sum against `μ` as a weighted sum against `μ_X` of `f` times `E[g|X]`. -/
lemma rle_bilinear_split {μ : X × Y → ℝ} (hμX : ∀ x, 0 < marginalX μ x) (f : X → ℝ)
    (g : Y → ℝ) :
    ∑ z : X × Y, μ z * (f z.1 * g z.2) = ∑ x, marginalX μ x * (f x * rleH μ g x) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have h1 : ∀ y : Y, μ (x, y) * (f (x, y).1 * g (x, y).2) = f x * (μ (x, y) * g y) := by
    intro y
    rw [show (x, y).1 = x from rfl, show (x, y).2 = y from rfl]; ring
  rw [Finset.sum_congr rfl (fun y _ => h1 y), ← Finset.mul_sum, ← rleH_fiber hμX g x]
  ring

/-- **Theorem 3 of the write-up, bilinear form** (this is the project's
`nairHypercontractive`). -/
theorem hc_of_entropy {μ : X × Y → ℝ} {p q : ℝ}
    (hμ : IsFiniteProbability μ) (hpos : ∀ z, 0 < μ z) (hp : 1 < p) (hq : 0 < q)
    (hEC : ∀ ν : X × Y → ℝ, IsFiniteProbability ν →
      finiteKL (marginalY ν) (marginalY μ) ≤ (q / p) * nairRelativeDenominator ν μ p) :
    nairHypercontractive μ (p / (p - 1)) q := by
  intro f g hf hg
  have hμnonneg : ∀ z : X × Y, 0 ≤ μ z := fun z => (hpos z).le
  have hμX : ∀ x, 0 < marginalX μ x := fun x => marginalX_pos μ hμ.2 hpos x
  have hnorm := hc_norm_of_entropy hμ hpos hp hq hEC g hg
  have hH := rle_holder_weighted (marginalX μ) hμX f (rleH μ g) hf
    (fun x => rleH_nonneg hμnonneg hg hμX x) (rle_holderConj hp)
  have hmassX : 0 ≤ (∑ x, marginalX μ x * f x ^ (p / (p - 1))) ^ (1 / (p / (p - 1))) :=
    Real.rpow_nonneg (Finset.sum_nonneg (fun x _ =>
      mul_nonneg (hμX x).le (Real.rpow_nonneg (hf x) _))) _
  rw [rle_bilinear_split hμX f g]
  calc ∑ x, marginalX μ x * (f x * rleH μ g x)
      ≤ (∑ x, marginalX μ x * f x ^ (p / (p - 1))) ^ (1 / (p / (p - 1))) *
          (∑ x, marginalX μ x * rleH μ g x ^ p) ^ (1 / p) := hH
    _ ≤ (∑ x, marginalX μ x * f x ^ (p / (p - 1))) ^ (1 / (p / (p - 1))) *
          (∑ y, marginalY μ y * g y ^ q) ^ (1 / q) :=
        mul_le_mul_of_nonneg_left hnorm hmassX

/-! ### From the entropy criterion to `sSup`/`sInf` bookkeeping -/

/-- The `k_p` denominator dominates the numerator (data processing), so all `k_p` ratios are `≤ 1`. -/
lemma finiteKL_marginalY_le_nairRelativeDenominator {μ ν : X × Y → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hν : IsFiniteProbability ν) (hμ : IsFiniteProbability μ)
    (hAC : FiniteAbsolutelyContinuous ν μ) :
    finiteKL (marginalY ν) (marginalY μ) ≤ nairRelativeDenominator ν μ p := by
  have hDX := finiteKL_marginalX_le ν μ hν.1 hμ.1 hAC
  have hDY := finiteKL_marginalY_le ν μ hν.1 hμ.1 hAC
  have hD := finiteKL_nonneg hν.1 hμ.1 hν.2 hμ.2 hAC
  simp only [nairRelativeDenominator]
  nlinarith

/-- **Every threshold `λ ≥ k_p` satisfies the entropy criterion** (Step 0 of the write-up). -/
lemma ec_of_nairK_le {μ : X × Y → ℝ} {p lam : ℝ}
    (hμ : IsFiniteProbability μ) (hpos : ∀ z, 0 < μ z) (hp : 1 < p)
    (hlam : nairK μ p ≤ lam) :
    ∀ ν : X × Y → ℝ, IsFiniteProbability ν →
      finiteKL (marginalY ν) (marginalY μ) ≤ lam * nairRelativeDenominator ν μ p := by
  intro ν hν
  have hAC : FiniteAbsolutelyContinuous ν μ := fun z hz => absurd hz (hpos z).ne'
  have hp1 : (1 : ℝ) ≤ p := le_of_lt hp
  have hbdd : BddAbove (nairKSet μ p) := by
    refine ⟨1, ?_⟩
    rintro r ⟨ν', hν', hAC', hden', rfl⟩
    rw [div_le_one hden']
    exact finiteKL_marginalY_le_nairRelativeDenominator hp1 hν' hμ hAC'
  rcases eq_or_lt_of_le (nairRelativeDenominator_nonneg ν μ p hp1 hν hμ hAC) with hden | hden
  · have hνμ : ν = μ := (nairRelativeDenominator_eq_zero_iff ν μ p hp1 hν hμ hAC).mp hden.symm
    rw [hνμ]
    simp [nairRelativeDenominator]
  · have hmem : finiteKL (marginalY ν) (marginalY μ) / nairRelativeDenominator ν μ p
        ∈ nairKSet μ p :=
      ⟨ν, hν, hAC, hden, rfl⟩
    have hle := le_csSup hbdd hmem
    calc finiteKL (marginalY ν) (marginalY μ)
        = (finiteKL (marginalY ν) (marginalY μ) / nairRelativeDenominator ν μ p) *
            nairRelativeDenominator ν μ p := by
          field_simp
      _ ≤ nairK μ p * nairRelativeDenominator ν μ p :=
          mul_le_mul_of_nonneg_right hle hden.le
      _ ≤ lam * nairRelativeDenominator ν μ p :=
          mul_le_mul_of_nonneg_right hlam hden.le

/-- **The main comparison, conditional form.**  If `1 ≤ p * k_p`, then `r_p ≤ k_p`.
The remaining hypothesis `1 ≤ p * k_p` holds for every full-support `μ` and `p > 1` (the
product-law boundary case of the write-up); it is *not* proved in this file. -/
theorem nairR_le_nairK_of_one_le {X Y : Type} [Fintype X] [Fintype Y] {μ : X × Y → ℝ}
    {p : ℝ} (hμ : IsFiniteProbability μ) (hpos : ∀ z, 0 < μ z) (hp : 1 < p)
    (h1 : 1 ≤ nairK μ p * p) :
    nairR μ p ≤ nairK μ p := by
  have hKpos : 0 < nairK μ p := by
    by_contra hcon
    have h0 : nairK μ p ≤ 0 := le_of_not_gt hcon
    have hpnn : (0 : ℝ) ≤ p := le_of_lt (by linarith : (0 : ℝ) < p)
    have : nairK μ p * p ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h0 hpnn
    linarith
  have hEC' : ∀ ν : X × Y → ℝ, IsFiniteProbability ν →
      finiteKL (marginalY ν) (marginalY μ) ≤
        ((nairK μ p * p) / p) * nairRelativeDenominator ν μ p := by
    intro ν hν
    rw [mul_div_cancel_right₀ _ (by linarith : p ≠ 0)]
    exact ec_of_nairK_le hμ hpos hp le_rfl ν hν
  have hmem : nairK μ p ∈ nairRSet μ p :=
    ⟨h1, hc_of_entropy hμ hpos hp (by positivity) hEC'⟩
  have hbdd : BddBelow (nairRSet μ p) := by
    refine ⟨1 / p, ?_⟩
    intro r hr
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < p)]
    linarith [hr.1]
  exact csInf_le hbdd hmem

end

end GaussianZ.Hypercontractivity

#print axioms GaussianZ.Hypercontractivity.hc_norm_of_entropy
#print axioms GaussianZ.Hypercontractivity.hc_of_entropy
#print axioms GaussianZ.Hypercontractivity.ec_of_nairK_le
#print axioms GaussianZ.Hypercontractivity.nairR_le_nairK_of_one_le
