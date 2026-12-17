import GaussianZ.Hypercontractivity.LocalToAuxiliary

/-!
# Nair's hypercontractive parameter `r_p` and the `u_p ≤ r_p` interface

This module supplies the `r_p` half of Nair's characterisation
`r_p = k_p = u_p`: a source-compatible definition of the hypercontractive
parameter, its upward closure in the exponent, the two-set (indicator) form
of hypercontractivity used in the blocklength argument, the exponent algebra
of the `u_p ≤ r_p` limit, and the reduction that turns a per-auxiliary-law
exponent inequality into `nairU μ p ≤ nairR μ p`.
-/

namespace GaussianZ.Hypercontractivity

open scoped BigOperators
open Filter

noncomputable section

/-! ### The hypercontractive parameter -/

/-- Bilinear (test-function) form of Nair's `(β,γ)`-hypercontractivity for a
finite joint law `μ`: for all nonnegative `f`, `g`,
`E_μ[f(X) g(Y)] ≤ ‖f‖_{β,μ_X} ‖g‖_{γ,μ_Y}`.
Nair's norm form `‖E[g(Y)|X]‖_p ≤ ‖g‖_q` is equivalent (paper, Lemma 1.1);
the bilinear form is the one the blocklength argument uses. -/
def nairHypercontractive {X Y : Type} [Fintype X] [Fintype Y]
    (μ : X × Y → ℝ) (β γ : ℝ) : Prop :=
  ∀ f : X → ℝ, ∀ g : Y → ℝ, (∀ x, 0 ≤ f x) → (∀ y, 0 ≤ g y) →
    ∑ z : X × Y, μ z * (f z.1 * g z.2) ≤
      (∑ x, marginalX μ x * f x ^ β) ^ (1 / β) *
      (∑ y, marginalY μ y * g y ^ γ) ^ (1 / γ)

/-- Nair's admissible ratios: `r` is admitted when `q = r * p` is at least `1`
and `(p,q)`-hypercontractivity holds (with `p' = p/(p-1)`). -/
def nairRSet {X Y : Type} [Fintype X] [Fintype Y]
    (μ : X × Y → ℝ) (p : ℝ) : Set ℝ :=
  {r | 1 ≤ r * p ∧ nairHypercontractive μ (p / (p - 1)) (r * p)}

/-- Nair's finite hypercontractive parameter `r_p(X;Y) = q_p/p`. -/
def nairR {X Y : Type} [Fintype X] [Fintype Y]
    (μ : X × Y → ℝ) (p : ℝ) : ℝ :=
  sInf (nairRSet μ p)

/-! ### Monotonicity of `L^r` norms on a probability space -/

/-- `r ↦ (∑ i, P i * h i ^ r) ^ (1/r)` is nondecreasing for `P` a probability and
`h ≥ 0`. This is Jensen's inequality for the convex map `t ↦ t ^ (s/r)`. -/
lemma weighted_lpow_mono {ι : Type*} [Fintype ι] {P h : ι → ℝ}
    (hP : ∀ i, 0 ≤ P i) (hP1 : ∑ i, P i = 1) (hh : ∀ i, 0 ≤ h i)
    {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) :
    (∑ i, P i * h i ^ r) ^ (1 / r) ≤ (∑ i, P i * h i ^ s) ^ (1 / s) := by
  have hs : 0 < s := lt_of_lt_of_le hr hrs
  have hθ1 : 1 ≤ s / r := by
    rw [le_div_iff₀ hr]; linarith
  set θ := s / r with hθ
  have hkey : ∀ i, (h i ^ r) ^ θ = h i ^ s := by
    intro i
    rw [← Real.rpow_mul (hh i) r θ, hθ]
    congr 1
    field_simp
  have hjensen :
      (∑ i, P i * h i ^ r) ^ θ ≤ ∑ i, P i * h i ^ s := by
    have hmain := ConvexOn.map_sum_le (𝕜 := ℝ) (convexOn_rpow hθ1)
      (s := Set.Ici (0 : ℝ)) (f := fun x : ℝ => x ^ θ)
      (t := Finset.univ) (w := P) (p := fun i => h i ^ r)
      (fun i _ => hP i) (by simpa using hP1)
      (fun i _ => Real.rpow_nonneg (hh i) r)
    simpa [smul_eq_mul, hkey] using hmain
  have hAr : 0 ≤ ∑ i, P i * h i ^ r :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hP i) (Real.rpow_nonneg (hh i) r))
  have hstep : ((∑ i, P i * h i ^ r) ^ θ) ^ (1 / s) ≤
      (∑ i, P i * h i ^ s) ^ (1 / s) :=
    Real.rpow_le_rpow (Real.rpow_nonneg hAr θ) hjensen (by positivity)
  have hleft : ((∑ i, P i * h i ^ r) ^ θ) ^ (1 / s) =
      (∑ i, P i * h i ^ r) ^ (1 / r) := by
    rw [← Real.rpow_mul hAr θ (1 / s), hθ]
    congr 1
    field_simp
  rwa [hleft] at hstep

/-- Nair's hypercontractive set is upward closed in the exponent. -/
lemma nairHypercontractive_mono {X Y : Type} [Fintype X] [Fintype Y]
    {μ : X × Y → ℝ} (hμ : IsFiniteProbability μ)
    {β γ γ' : ℝ} (hγ : 0 < γ) (hγγ' : γ ≤ γ')
    (h : nairHypercontractive μ β γ) :
    nairHypercontractive μ β γ' := by
  intro f g hf hg
  have hmassX : (0 : ℝ) ≤ (∑ x, marginalX μ x * f x ^ β) ^ (1 / β) :=
    Real.rpow_nonneg
      (Finset.sum_nonneg (fun x _ =>
        mul_nonneg (Finset.sum_nonneg (fun y _ => hμ.1 (x, y)))
          (Real.rpow_nonneg (hf x) β))) _
  have hmassY : ∑ y, marginalY μ y = 1 := by
    rw [sum_marginalY, hμ.2]
  have hmono := weighted_lpow_mono (P := marginalY μ) (h := g)
    (fun y => Finset.sum_nonneg (fun x _ => hμ.1 (x, y))) hmassY hg hγ hγγ'
  have hγ' : 0 < γ' := lt_of_lt_of_le hγ hγγ'
  calc ∑ z : X × Y, μ z * (f z.1 * g z.2)
      ≤ (∑ x, marginalX μ x * f x ^ β) ^ (1 / β) *
          (∑ y, marginalY μ y * g y ^ γ) ^ (1 / γ) := h f g hf hg
    _ ≤ (∑ x, marginalX μ x * f x ^ β) ^ (1 / β) *
          (∑ y, marginalY μ y * g y ^ γ') ^ (1 / γ') := by
        have := mul_le_mul_of_nonneg_left hmono hmassX
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using this

/-- Upward closure of `nairRSet` in the ratio. -/
lemma mem_nairRSet_of_le {X Y : Type} [Fintype X] [Fintype Y]
    {μ : X × Y → ℝ} {p r r' : ℝ} (hμ : IsFiniteProbability μ) (hp : 1 < p)
    (hr : r ∈ nairRSet μ p) (hrr' : r ≤ r') :
    r' ∈ nairRSet μ p := by
  obtain ⟨hr1, hHC⟩ := hr
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hγ : 0 < r * p := lt_of_lt_of_le zero_lt_one hr1
  have hle : r * p ≤ r' * p := by nlinarith
  refine ⟨by nlinarith, ?_⟩
  exact nairHypercontractive_mono hμ hγ hle hHC

/-- The defining property of `nairR`: every `q > p * nairR` is an admissible
hypercontractive exponent. This is what replaces the (unnecessary) assertion
that the infimum defining `r_p` is attained. -/
lemma nairHypercontractive_of_lt {X Y : Type} [Fintype X] [Fintype Y]
    {μ : X × Y → ℝ} {p q : ℝ} (hμ : IsFiniteProbability μ) (hp : 1 < p)
    (hne : (nairRSet μ p).Nonempty) (hq : nairR μ p * p < q) :
    nairHypercontractive μ (p / (p - 1)) q := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hlt : nairR μ p < q / p := by
    rw [lt_div_iff₀ hp0]; linarith
  obtain ⟨r, hr, hrlt⟩ := exists_lt_of_csInf_lt hne hlt
  have hmem : q / p ∈ nairRSet μ p := mem_nairRSet_of_le hμ hp hr hrlt.le
  have : q / p * p = q := by field_simp
  simpa [nairRSet, this] using hmem.2

/-! ### The two-set (indicator) bound -/

/-- The blocklength form of hypercontractivity: on the `n`-fold product, joint
probabilities are bounded by the marginal probabilities of the two cylindrical
sets. (`sInf`-free statement; the `n`-fold tensorization itself is the counting
input, see the paper, Theorem 1.6.) -/
lemma nairHC_twoSet {X Y : Type} [Fintype X] [Fintype Y]
    {μ : X × Y → ℝ} {β γ : ℝ} (hβ : β ≠ 0) (hγ : γ ≠ 0)
    (h : nairHypercontractive μ β γ) (A : Set X) (B : Set Y)
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] :
    ∑ z : X × Y, μ z * ((if z.1 ∈ A then (1 : ℝ) else 0) *
        (if z.2 ∈ B then (1 : ℝ) else 0)) ≤
      (∑ x, marginalX μ x * (if x ∈ A then (1 : ℝ) else 0)) ^ (1 / β) *
      (∑ y, marginalY μ y * (if y ∈ B then (1 : ℝ) else 0)) ^ (1 / γ) := by
  classical
  have hf : ∀ x : X, (if x ∈ A then (1 : ℝ) else 0) ^ β = (if x ∈ A then (1 : ℝ) else 0) := by
    intro x
    by_cases hx : x ∈ A
    · simp [hx]
    · simp [hx, Real.zero_rpow hβ]
  have hg : ∀ y : Y, (if y ∈ B then (1 : ℝ) else 0) ^ γ = (if y ∈ B then (1 : ℝ) else 0) := by
    intro y
    by_cases hy : y ∈ B
    · simp [hy]
    · simp [hy, Real.zero_rpow hγ]
  have hmain := h (fun x => if x ∈ A then 1 else 0) (fun y => if y ∈ B then 1 else 0)
    (fun x => by split <;> norm_num) (fun y => by split <;> norm_num)
  simpa only [hf, hg] using hmain


/-! ### The exponent algebra of the `u_p ≤ r_p` limit -/

/-- The algebraic core: `C ≤ q (A - B/p')` is the same statement as
`C ≤ (q/p) (p A - (p-1) B)`, i.e. `C ≤ r_p (p I(U;XY) - (p-1) I(U;X))` with `r_p = q/p`. -/
lemma exponent_algebra {p q A B C : ℝ} (hp : 1 < p) (hq : 0 < q)
    (h : C ≤ q * (A - B / (p / (p - 1)))) :
    C ≤ (q / p) * (p * A - (p - 1) * B) := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hp1 : (0 : ℝ) < p - 1 := by linarith
  have hkey : (q / p) * (p * A - (p - 1) * B) = q * (A - B / (p / (p - 1))) := by
    field_simp
  rw [hkey]
  exact h

/-- Passing a two-set hypercontractive bound to the limit: if
`c n ≤ (a n)^(1/β) (b n)^(1/γ)` and `(1/n) log a n → x`, `(1/n) log b n → y`,
`(1/n) log c n → z`, then `z ≤ x/β + y/γ`. This is the step from Nair's
Corollary 1.7 plus the three limits to the exponent inequality. -/
lemma exponent_of_tendsto {β γ x y z : ℝ}
    {a b c : ℕ → ℝ} (ha0 : ∀ n, 0 < a n) (hb0 : ∀ n, 0 < b n) (hc0 : ∀ n, 0 < c n)
    (ha : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹ * Real.log (a n)) atTop (nhds x))
    (hb : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹ * Real.log (b n)) atTop (nhds y))
    (hc : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹ * Real.log (c n)) atTop (nhds z))
    (h : ∀ n, c n ≤ a n ^ (1 / β) * b n ^ (1 / γ)) :
    z ≤ x / β + y / γ := by
  have hlog : ∀ n, Real.log (c n) ≤
      (1 / β) * Real.log (a n) + (1 / γ) * Real.log (b n) := by
    intro n
    have hle := Real.log_le_log (hc0 n) (h n)
    rw [Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos (ha0 n) _))
      (ne_of_gt (Real.rpow_pos_of_pos (hb0 n) _)),
      Real.log_rpow (ha0 n), Real.log_rpow (hb0 n)] at hle
    exact hle
  have hdiv : ∀ n : ℕ, ((n : ℝ))⁻¹ * Real.log (c n) ≤
      (1 / β) * (((n : ℝ))⁻¹ * Real.log (a n)) +
      (1 / γ) * (((n : ℝ))⁻¹ * Real.log (b n)) := by
    intro n
    have hn : (0 : ℝ) ≤ ((n : ℝ))⁻¹ := by positivity
    have h1 := mul_le_mul_of_nonneg_left (hlog n) hn
    calc ((n : ℝ))⁻¹ * Real.log (c n)
        ≤ ((n : ℝ))⁻¹ * ((1 / β) * Real.log (a n) + (1 / γ) * Real.log (b n)) := h1
      _ = (1 / β) * (((n : ℝ))⁻¹ * Real.log (a n)) +
          (1 / γ) * (((n : ℝ))⁻¹ * Real.log (b n)) := by ring
  have hlim : Tendsto (fun n : ℕ =>
      (1 / β) * (((n : ℝ))⁻¹ * Real.log (a n)) +
      (1 / γ) * (((n : ℝ))⁻¹ * Real.log (b n))) atTop (nhds ((1 / β) * x + (1 / γ) * y)) :=
    (Filter.Tendsto.const_mul (1 / β) ha).add (Filter.Tendsto.const_mul (1 / γ) hb)
  have hfinal := le_of_tendsto_of_tendsto hc hlim (Filter.Eventually.of_forall hdiv)
  have hnorm : (1 / β) * x + (1 / γ) * y = x / β + y / γ := by ring
  rwa [hnorm] at hfinal

/-! ### From a per-auxiliary-law exponent bound to `u_p ≤ r_p` -/

/-- `nairR μ p` is nonnegative as soon as the admissible set is nonempty. -/
lemma nairR_nonneg_of_nonempty {X Y : Type} [Fintype X] [Fintype Y]
    {μ : X × Y → ℝ} {p : ℝ} (hp : 0 < p)
    (hne : (nairRSet μ p).Nonempty) : 0 ≤ nairR μ p := by
  refine le_csInf hne ?_
  intro r hr
  have h1 : 1 ≤ r * p := hr.1
  by_contra hneg
  simp only [not_le] at hneg
  nlinarith [hr.1, hp, hneg]

/-- **The `u_p ≤ r_p` interface.** If every admissible auxiliary law satisfies the
exponent inequality `I(U;Y) ≤ r_p (p I(U;XY) - (p-1) I(U;X))` — which is exactly
what the blocklength argument (paper, Lemma 5.2) produces from hypercontractivity,
tensorization and the three type-counting limits — then Nair's auxiliary supremum
is bounded by his hypercontractive parameter. -/
theorem nairU_le_nairR_of_exponent_of_nonneg {X Y : Type} [Fintype X] [Fintype Y]
    (μ : X × Y → ℝ) (p : ℝ) (hp : 1 < p) (_hμ : IsFiniteProbability μ)
    (hR : 0 ≤ nairR μ p)
    (hexp : ∀ (U : Type) [Fintype U] (P : U × (X × Y) → ℝ), IsFiniteProbability P →
      marginalY P = μ → 0 < finiteMutualInformation P →
      finiteMutualInformation (projectY P) ≤ nairR μ p * nairAuxiliaryDenominator P p) :
    nairU μ p ≤ nairR μ p := by
  by_cases hne : (nairUSet μ p).Nonempty
  · unfold nairU
    refine csSup_le hne ?_
    rintro r ⟨U, hFin, P, hP, hbase, hI, rfl⟩
    let _ := hFin
    have hden := nairAuxiliaryDenominator_pos P p hp.le hP hI
    exact (div_le_iff₀ hden).mpr (hexp U P hP hbase hI)
  · have hempty : nairUSet μ p = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    unfold nairU
    rw [hempty, Real.sSup_empty]
    exact hR

/-- `(p,p)`-hypercontractivity always holds: conditional expectation is an `L^p`
contraction, so `‖E[g(Y)|X]‖_p ≤ ‖g‖_p` and Hölder with `p, p'` closes. -/
lemma nairHypercontractive_self {X Y : Type} [Fintype X] [Fintype Y]
    {μ : X × Y → ℝ} (hμ : IsFiniteProbability μ) {p : ℝ} (hp : 1 < p) :
    nairHypercontractive μ (p / (p - 1)) p := by
  intro f g hf hg
  set β := p / (p - 1) with hβdef
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hp1 : (0 : ℝ) < p - 1 := by linarith
  have hβpos : 0 < β := by rw [hβdef]; positivity
  have hβ1 : 1 < β := by
    rw [hβdef, lt_div_iff₀ hp1]; linarith
  have hmX : ∀ x, 0 ≤ marginalX μ x := fun x => Finset.sum_nonneg (fun y _ => hμ.1 (x, y))
  have hmY : ∀ y, 0 ≤ marginalY μ y := fun y => Finset.sum_nonneg (fun x _ => hμ.1 (x, y))
  set H : X → ℝ := fun x => ∑ y, (μ (x, y) / marginalX μ x) * g y with hHdef
  have hHnn : ∀ x, 0 ≤ H x := by
    intro x
    simp only [hHdef]
    exact Finset.sum_nonneg (fun y _ => mul_nonneg
      (div_nonneg (hμ.1 (x, y)) (hmX x)) (hg y))
  -- Step 1: the left side is `∑ x, μ_X(x) f(x) H(x)`.
  have hstep1 : ∑ z : X × Y, μ z * (f z.1 * g z.2) = ∑ x, marginalX μ x * (f x * H x) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl ?_
    intro x _
    simp only [hHdef, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro y _
    by_cases hx0 : marginalX μ x = 0
    · have hzero : μ (x, y) = 0 := by
        have hsum : (∑ y, μ (x, y)) = 0 := by
          rw [← show marginalX μ x = ∑ y, μ (x, y) from rfl]; exact hx0
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hμ.1 (x, y))).mp hsum y
          (Finset.mem_univ y)
      simp [hzero, hx0]
    · field_simp
  -- Step 2: weighted Hölder.
  have hconj : β.HolderConjugate p := by
    rw [Real.holderConjugate_iff]
    refine ⟨hβ1, ?_⟩
    rw [hβdef]
    field_simp
    ring
  have hfac1 : ∀ x, |f x * (marginalX μ x) ^ (1 / β)| ^ β = marginalX μ x * f x ^ β := by
    intro x
    have h1 : 0 ≤ f x * (marginalX μ x) ^ (1 / β) :=
      mul_nonneg (hf x) (Real.rpow_nonneg (hmX x) _)
    have hpow : (marginalX μ x ^ (1 / β)) ^ β = marginalX μ x := by
      rw [one_div, Real.rpow_inv_rpow (hmX x) hβpos.ne']
    rw [abs_of_nonneg h1, Real.mul_rpow (hf x) (Real.rpow_nonneg (hmX x) _), hpow]
    ring
  have hfac2 : ∀ x, |H x * (marginalX μ x) ^ (1 / p)| ^ p = marginalX μ x * H x ^ p := by
    intro x
    have h1 : 0 ≤ H x * (marginalX μ x) ^ (1 / p) :=
      mul_nonneg (hHnn x) (Real.rpow_nonneg (hmX x) _)
    have hpow : (marginalX μ x ^ (1 / p)) ^ p = marginalX μ x := by
      rw [one_div, Real.rpow_inv_rpow (hmX x) hp0.ne']
    rw [abs_of_nonneg h1, Real.mul_rpow (hHnn x) (Real.rpow_nonneg (hmX x) _), hpow]
    ring
  have hprod : ∀ x, (f x * (marginalX μ x) ^ (1 / β)) * (H x * (marginalX μ x) ^ (1 / p))
      = marginalX μ x * (f x * H x) := by
    intro x
    have hcast : (marginalX μ x) ^ (1 / β) * (marginalX μ x) ^ (1 / p) = marginalX μ x := by
      by_cases hx0 : marginalX μ x = 0
      · have h1β : (1 : ℝ) / β ≠ 0 := (div_pos one_pos hβpos).ne'
        have h1p : (1 : ℝ) / p ≠ 0 := (div_pos one_pos hp0).ne'
        rw [hx0, Real.zero_rpow h1β, Real.zero_rpow h1p, mul_zero]
      · rw [← Real.rpow_add (lt_of_le_of_ne (hmX x) (Ne.symm hx0))]
        have hexp : 1 / β + 1 / p = 1 := by
          simpa [one_div] using (Real.holderConjugate_iff.mp hconj).2
        rw [hexp, Real.rpow_one]
    calc (f x * (marginalX μ x) ^ (1 / β)) * (H x * (marginalX μ x) ^ (1 / p))
        = f x * H x * ((marginalX μ x) ^ (1 / β) * (marginalX μ x) ^ (1 / p)) := by ring
      _ = marginalX μ x * (f x * H x) := by rw [hcast]; ring
  have hholder : ∑ x, marginalX μ x * (f x * H x) ≤
      (∑ x, marginalX μ x * f x ^ β) ^ (1 / β) *
        (∑ x, marginalX μ x * H x ^ p) ^ (1 / p) := by
    have hmain := Real.inner_le_Lp_mul_Lq (Finset.univ : Finset X)
      (fun x => f x * (marginalX μ x) ^ (1 / β))
      (fun x => H x * (marginalX μ x) ^ (1 / p)) hconj
    have hmain' : (∑ x, (f x * (marginalX μ x) ^ (1 / β)) * (H x * (marginalX μ x) ^ (1 / p)))
        ≤ (∑ x, |f x * (marginalX μ x) ^ (1 / β)| ^ β) ^ (1 / β) *
          (∑ x, |H x * (marginalX μ x) ^ (1 / p)| ^ p) ^ (1 / p) := by
      simpa using hmain
    rw [show (∑ x, (f x * (marginalX μ x) ^ (1 / β)) * (H x * (marginalX μ x) ^ (1 / p)))
        = ∑ x, marginalX μ x * (f x * H x) from
      Finset.sum_congr rfl (fun x _ => hprod x)] at hmain'
    rw [show (∑ x, |f x * (marginalX μ x) ^ (1 / β)| ^ β)
        = ∑ x, marginalX μ x * f x ^ β from
      Finset.sum_congr rfl (fun x _ => hfac1 x),
      show (∑ x, |H x * (marginalX μ x) ^ (1 / p)| ^ p)
        = ∑ x, marginalX μ x * H x ^ p from
      Finset.sum_congr rfl (fun x _ => hfac2 x)] at hmain'
    exact hmain' 
  -- Step 3: conditional Jensen.
  have hjensen : ∑ x, marginalX μ x * H x ^ p ≤ ∑ y, marginalY μ y * g y ^ p := by
    have hrhs : ∑ y, marginalY μ y * g y ^ p = ∑ x, ∑ y, μ (x, y) * g y ^ p := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro y _
      rw [← Finset.sum_mul]
      rfl
    rw [hrhs]
    refine Finset.sum_le_sum ?_
    intro x _
    by_cases hx0 : marginalX μ x = 0
    · have hH0 : H x = 0 := by
        simp only [hHdef]
        simp [hx0]
      rw [hH0, hx0, zero_mul]
      exact Finset.sum_nonneg (fun y _ => mul_nonneg (hμ.1 (x, y)) (Real.rpow_nonneg (hg y) p))
    · have hmass : ∑ y, μ (x, y) / marginalX μ x = 1 := by
        rw [← Finset.sum_div]
        rw [show (∑ y, μ (x, y)) = marginalX μ x from rfl, div_self hx0]
      have hj := ConvexOn.map_sum_le (𝕜 := ℝ) (convexOn_rpow hp.le)
        (s := Set.Ici (0 : ℝ)) (f := fun t : ℝ => t ^ p)
        (t := Finset.univ) (w := fun y => μ (x, y) / marginalX μ x) (p := g)
        (fun y _ => div_nonneg (hμ.1 (x, y)) (hmX x)) (by simpa using hmass)
        (fun y _ => hg y)
      simp only [smul_eq_mul] at hj
      have hHx : H x = ∑ y, (μ (x, y) / marginalX μ x) * g y := rfl
      rw [hHx]
      refine (mul_le_mul_of_nonneg_left hj (hmX x)).trans (le_of_eq ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro y _
      field_simp
  -- Assembly.
  have hA : 0 ≤ ∑ x, marginalX μ x * f x ^ β :=
    Finset.sum_nonneg (fun x _ => mul_nonneg (hmX x) (Real.rpow_nonneg (hf x) β))
  calc ∑ z : X × Y, μ z * (f z.1 * g z.2)
      = ∑ x, marginalX μ x * (f x * H x) := hstep1
    _ ≤ (∑ x, marginalX μ x * f x ^ β) ^ (1 / β) *
          (∑ x, marginalX μ x * H x ^ p) ^ (1 / p) := hholder
    _ ≤ (∑ x, marginalX μ x * f x ^ β) ^ (1 / β) *
          (∑ y, marginalY μ y * g y ^ p) ^ (1 / p) := by
        have hB : 0 ≤ ∑ x, marginalX μ x * H x ^ p :=
          Finset.sum_nonneg (fun x _ => mul_nonneg (hmX x) (Real.rpow_nonneg (hHnn x) p))
        have h1p : (0:ℝ) < 1 / p := div_pos one_pos hp0
        have hpow : (∑ x, marginalX μ x * H x ^ p) ^ (1 / p) ≤
            (∑ y, marginalY μ y * g y ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow hB hjensen h1p.le
        exact mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hA _)

/-- Nair's hypercontractive set is nonempty. -/
lemma nairRSet_nonempty {X Y : Type} [Fintype X] [Fintype Y]
    {μ : X × Y → ℝ} (hμ : IsFiniteProbability μ) {p : ℝ} (hp : 1 < p) :
    (nairRSet μ p).Nonempty := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  refine ⟨1, ?_, ?_⟩
  · show (1 : ℝ) ≤ 1 * p
    simpa using hp.le
  · show nairHypercontractive μ (p / (p - 1)) (1 * p)
    simpa using nairHypercontractive_self hμ hp

/-- Consequently `r_p > 0`. -/
lemma nairR_pos {X Y : Type} [Fintype X] [Fintype Y]
    {μ : X × Y → ℝ} (hμ : IsFiniteProbability μ) {p : ℝ} (hp : 1 < p) :
    0 < nairR μ p := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hne := nairRSet_nonempty hμ hp
  refine lt_of_lt_of_le (div_pos one_pos hp0) (le_csInf hne ?_)
  intro r hr
  exact (div_le_iff₀ hp0).mpr hr.1

/-- Consequently `r_p ≤ 1` (Nair: `q_p ≤ p`). -/
lemma nairR_le_one {X Y : Type} [Fintype X] [Fintype Y]
    {μ : X × Y → ℝ} (hμ : IsFiniteProbability μ) {p : ℝ} (hp : 1 < p) :
    nairR μ p ≤ 1 := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hmem : (1 : ℝ) ∈ nairRSet μ p :=
    ⟨by simpa using hp.le, by simpa using nairHypercontractive_self hμ hp⟩
  exact csInf_le ⟨1 / p, fun r hr => (div_le_iff₀ hp0).mpr hr.1⟩ hmem

/-- The defining property of `nairR` with no side condition: **every**
`q > p * r_p` is an admissible hypercontractive exponent. This is what replaces
the (unnecessary) assertion that the infimum defining `r_p` is attained. -/
lemma nairHypercontractive_of_lt' {X Y : Type} [Fintype X] [Fintype Y]
    {μ : X × Y → ℝ} {p q : ℝ} (hμ : IsFiniteProbability μ) (hp : 1 < p)
    (hq : nairR μ p * p < q) :
    nairHypercontractive μ (p / (p - 1)) q :=
  nairHypercontractive_of_lt hμ hp (nairRSet_nonempty hμ hp) hq

/-- **`u_p ≤ r_p`, modulo the blocklength exponent inequality.** If every
admissible auxiliary law satisfies `I(U;Y) ≤ r_p (pI(U;XY) - (p-1)I(U;X))` — which
is exactly what hypercontractivity plus tensorization plus the type-counting limits
give (paper, Lemmas 5.1-5.2) — then Nair's auxiliary supremum is bounded by his
hypercontractive parameter. -/
theorem nairU_le_nairR_of_exponent {X Y : Type} [Fintype X] [Fintype Y]
    (μ : X × Y → ℝ) (p : ℝ) (hp : 1 < p) (hμ : IsFiniteProbability μ)
    (hexp : ∀ (U : Type) [Fintype U] (P : U × (X × Y) → ℝ), IsFiniteProbability P →
      marginalY P = μ → 0 < finiteMutualInformation P →
      finiteMutualInformation (projectY P) ≤ nairR μ p * nairAuxiliaryDenominator P p) :
    nairU μ p ≤ nairR μ p :=
  nairU_le_nairR_of_exponent_of_nonneg μ p hp hμ (nairR_pos hμ hp).le hexp


end

end GaussianZ.Hypercontractivity


/-! ### Axiom report -/

#print axioms GaussianZ.Hypercontractivity.weighted_lpow_mono
#print axioms GaussianZ.Hypercontractivity.nairHypercontractive_mono
#print axioms GaussianZ.Hypercontractivity.mem_nairRSet_of_le
#print axioms GaussianZ.Hypercontractivity.nairHypercontractive_of_lt
#print axioms GaussianZ.Hypercontractivity.nairHC_twoSet
#print axioms GaussianZ.Hypercontractivity.exponent_algebra
#print axioms GaussianZ.Hypercontractivity.exponent_of_tendsto
#print axioms GaussianZ.Hypercontractivity.nairHypercontractive_self
#print axioms GaussianZ.Hypercontractivity.nairRSet_nonempty
#print axioms GaussianZ.Hypercontractivity.nairR_pos
#print axioms GaussianZ.Hypercontractivity.nairR_le_one
#print axioms GaussianZ.Hypercontractivity.nairHypercontractive_of_lt'
#print axioms GaussianZ.Hypercontractivity.nairU_le_nairR_of_exponent
#print axioms GaussianZ.Hypercontractivity.nairU_le_nairR_of_exponent_of_nonneg
