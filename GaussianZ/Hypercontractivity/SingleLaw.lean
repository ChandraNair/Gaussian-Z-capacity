import GaussianZ.Hypercontractivity.AuxiliaryAssembly
import GaussianZ.Hypercontractivity.RpComparison

/-! ### Fiber decomposition of `finiteKL` against a product reference -/

namespace GaussianZ.Hypercontractivity

open scoped BigOperators

noncomputable section

/-- **Fiber decomposition.** For a nonnegative mass function `P` on `U × Z` and a
strictly positive `g`, `finiteKL` against the product reference `P_u * g(·)`
decomposes over the fibres `u` into the fibre masses times the `finiteKL` of the
normalized fibre law against `g`. No normalization of `P` is needed. -/
lemma finiteKL_fiber_independent {U Z : Type} [Fintype U] [Fintype Z]
    (P : U × Z → ℝ) (hPn : ∀ uz, 0 ≤ P uz) (g : Z → ℝ) (hg : ∀ z, 0 < g z) :
    finiteKL P (fun uz => marginalX P uz.1 * g uz.2)
      = ∑ u, marginalX P u * finiteKL (fun z => P (u, z) / marginalX P u) g := by
  simp only [finiteKL]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  by_cases hP : P (u, z) = 0
  · simp [hP]
  · have hPpos : 0 < P (u, z) := lt_of_le_of_ne (hPn (u, z)) (Ne.symm hP)
    have hPupos : 0 < marginalX P u :=
      lt_of_lt_of_le hPpos (Finset.single_le_sum (f := fun z => P (u, z))
        (fun z _ => hPn (u, z)) (Finset.mem_univ z))
    have hPune : marginalX P u ≠ 0 := hPupos.ne'
    have hgz : g z ≠ 0 := (hg z).ne'
    have harg : P (u, z) / (marginalX P u * g z) = (P (u, z) / marginalX P u) / g z := by
      rw [div_div, mul_comm]
    rw [harg]
    field_simp


/-! ### The single-law information inequality (Lemma B) -/

lemma rpow_conj_of_lt_one (a p : ℝ) (ha : 0 ≤ a) (hp : 1 < p) :
    (a ^ (1 / (p / (p - 1)))) ^ (p / (p - 1)) = a := by
  rw [← Real.rpow_mul ha]
  have hexp : 1 / (p / (p - 1)) * (p / (p - 1)) = 1 := by field_simp
  rw [hexp, Real.rpow_one]

/-- **Lemma B (the single-law information inequality).** `(p,q)`-hypercontractivity
in the bilinear form bounds Nair's `k_p` ratio by `q/p` for every test law `R`.

With `a = R_X/μ_X`, `b = R_Y/μ_Y` the two densities have `L^{p'}`- and
`L^q`-norm exactly `1`, so hypercontractivity gives `∑ M ≤ 1` for
`M = μ · a^{1/(p/(p-1))} · b^{1/q}`. The log-sum inequality applied to the pair
`(R, M)` gives `0 ≤ D(R‖M)`, and expanding `log M` (it is
`log μ + (1/p') log a + (1/q) log b`, and the corrections marginalize against
`a` and `b`) gives
`D(R_Y‖μ_Y) ≤ (q/p)(p D(R‖μ) − (p−1) D(R_X‖μ_X))`. -/
theorem nairHC_singleLaw {X Y : Type} [Fintype X] [Fintype Y]
    {μ : X × Y → ℝ} (hμpos : ∀ z, 0 < μ z) (hμsum : ∑ z, μ z = 1)
    {p q : ℝ} (hp : 1 < p) (hq : 0 < q)
    (hHC : nairHypercontractive μ (p / (p - 1)) q)
    (R : X × Y → ℝ) (hR : IsFiniteProbability R) :
    finiteKL (marginalY R) (marginalY μ) ≤
      (q / p) * (p * finiteKL R μ - (p - 1) * finiteKL (marginalX R) (marginalX μ)) := by
  have hp0 : p ≠ 0 := by linarith
  have hq0 : q ≠ 0 := ne_of_gt hq
  have hmx : ∀ x, 0 < marginalX μ x := fun x => marginalX_pos μ hμsum hμpos x
  have hmy : ∀ y, 0 < marginalY μ y := fun y => marginalY_pos μ hμsum hμpos y
  set a : X → ℝ := fun x => marginalX R x / marginalX μ x with ha
  set b : Y → ℝ := fun y => marginalY R y / marginalY μ y with hb
  have ha_nn : ∀ x, 0 ≤ a x := fun x =>
    div_nonneg (Finset.sum_nonneg fun y _ => hR.1 (x, y)) (le_of_lt (hmx x))
  have hb_nn : ∀ y, 0 ≤ b y := fun y =>
    div_nonneg (Finset.sum_nonneg fun x _ => hR.1 (x, y)) (le_of_lt (hmy y))
  have hsumA : ∑ x, marginalX μ x * (a x ^ (1 / (p / (p - 1)))) ^ (p / (p - 1)) = 1 := by
    rw [Finset.sum_congr rfl fun x _ => by rw [rpow_conj_of_lt_one (a x) p (ha_nn x) hp]]
    have hx : ∀ x, marginalX μ x * a x = marginalX R x := fun x => by
      have hne : marginalX μ x ≠ 0 := ne_of_gt (hmx x)
      simp only [ha]
      field_simp
    rw [Finset.sum_congr rfl fun x _ => hx x, sum_marginalX, hR.2]
  have hsumB : ∑ y, marginalY μ y * (b y ^ (1 / q)) ^ q = 1 := by
    rw [Finset.sum_congr rfl fun y _ => by
      rw [← Real.rpow_mul (hb_nn y), show 1 / q * q = 1 by field_simp, Real.rpow_one]]
    have hy : ∀ y, marginalY μ y * b y = marginalY R y := fun y => by
      have hne : marginalY μ y ≠ 0 := ne_of_gt (hmy y)
      simp only [hb]
      field_simp
    rw [Finset.sum_congr rfl fun y _ => hy y, sum_marginalY, hR.2]
  set M : X × Y → ℝ :=
    fun z => μ z * a z.1 ^ (1 / (p / (p - 1))) * b z.2 ^ (1 / q) with hM
  have hM_nn : ∀ z, 0 ≤ M z := fun z => by
    simp only [hM]
    exact mul_nonneg (mul_nonneg (le_of_lt (hμpos z)) (Real.rpow_nonneg (ha_nn z.1) _))
      (Real.rpow_nonneg (hb_nn z.2) _)
  have hMsum : ∑ z, M z ≤ 1 := by
    have hdual := hHC (fun x => a x ^ (1 / (p / (p - 1)))) (fun y => b y ^ (1 / q))
      (fun x => Real.rpow_nonneg (ha_nn x) _) (fun y => Real.rpow_nonneg (hb_nn y) _)
    rw [hsumA, hsumB, Real.one_rpow, Real.one_rpow, one_mul] at hdual
    calc ∑ z, M z
        = ∑ z, μ z * (a z.1 ^ (1 / (p / (p - 1))) * b z.2 ^ (1 / q)) := by
          refine Finset.sum_congr rfl (fun z _ => ?_)
          simp only [hM]
          ring
      _ ≤ 1 := hdual
  have hAC : ∀ z, M z = 0 → R z = 0 := by
    intro z hz
    by_contra hne
    have hRpos : 0 < R z := lt_of_le_of_ne (hR.1 z) (Ne.symm hne)
    have hax : 0 < a z.1 := by
      simp only [ha]
      exact div_pos (lt_of_lt_of_le hRpos (Finset.single_le_sum
        (f := fun y => R (z.1, y)) (fun y _ => hR.1 (z.1, y)) (Finset.mem_univ z.2)))
        (hmx z.1)
    have hby : 0 < b z.2 := by
      simp only [hb]
      exact div_pos (lt_of_lt_of_le hRpos (Finset.single_le_sum
        (f := fun x => R (x, z.2)) (fun x _ => hR.1 (x, z.2)) (Finset.mem_univ z.1)))
        (hmy z.2)
    have hpos : 0 < M z := by
      simp only [hM]
      exact mul_pos (mul_pos (hμpos z) (Real.rpow_pos_of_pos hax _))
        (Real.rpow_pos_of_pos hby _)
    exact absurd hz (ne_of_gt hpos)
  have hlogsum := aggregated_log_le_logSum R M 1 (∑ z, M z) hR.1 hM_nn hAC hR.2 rfl
  have hsumMpos : 0 < ∑ z, M z := by
    have hne : (∑ z, M z) ≠ 0 := by
      intro h0
      have hM0 : ∀ z, M z = 0 := fun z => (Finset.sum_eq_zero_iff_of_nonneg
        (fun z _ => hM_nn z)).mp h0 z (Finset.mem_univ z)
      have hR0 : ∀ z, R z = 0 := fun z => hAC z (hM0 z)
      have := hR.2
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun z _ => hR.1 z) |>.mpr (fun z _ => hR0 z)] at this
      exact one_ne_zero this.symm
    exact lt_of_le_of_ne (Finset.sum_nonneg fun z _ => hM_nn z) (Ne.symm hne)
  have hlog0 : 0 ≤ Real.log (1 / ∑ z, M z) := by
    apply Real.log_nonneg
    rw [one_le_div hsumMpos]
    simpa using hMsum
  have hpoint : ∀ z, R z * Real.log (R z / M z) =
      R z * Real.log (R z / μ z)
        - (1 / (p / (p - 1))) * (R z * Real.log (a z.1))
        - (1 / q) * (R z * Real.log (b z.2)) := by
    intro z
    by_cases hz : R z = 0
    · simp [hz]
    · have hRpos : 0 < R z := lt_of_le_of_ne (hR.1 z) (Ne.symm hz)
      have hax : 0 < a z.1 := by
        simp only [ha]
        exact div_pos (lt_of_lt_of_le hRpos (Finset.single_le_sum
          (f := fun y => R (z.1, y)) (fun y _ => hR.1 (z.1, y)) (Finset.mem_univ z.2)))
          (hmx z.1)
      have hby : 0 < b z.2 := by
        simp only [hb]
        exact div_pos (lt_of_lt_of_le hRpos (Finset.single_le_sum
          (f := fun x => R (x, z.2)) (fun x _ => hR.1 (x, z.2)) (Finset.mem_univ z.1)))
          (hmy z.2)
      have hMpos : 0 < M z := by
        simp only [hM]
        exact mul_pos (mul_pos (hμpos z) (Real.rpow_pos_of_pos hax _))
          (Real.rpow_pos_of_pos hby _)
      have hMdef : M z = μ z * (a z.1 ^ (1 / (p / (p - 1))) * b z.2 ^ (1 / q)) := by
        simp only [hM]; ring
      have hlogM : Real.log (M z) = Real.log (μ z)
          + (1 / (p / (p - 1))) * Real.log (a z.1) + (1 / q) * Real.log (b z.2) := by
        rw [hMdef,
          Real.log_mul (ne_of_gt (hμpos z)) (ne_of_gt (mul_pos
            (Real.rpow_pos_of_pos hax _) (Real.rpow_pos_of_pos hby _))),
          Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos hax _))
            (ne_of_gt (Real.rpow_pos_of_pos hby _)),
          Real.log_rpow hax, Real.log_rpow hby]
        ring
      rw [Real.log_div (ne_of_gt hRpos) (ne_of_gt hMpos), hlogM,
        Real.log_div (ne_of_gt hRpos) (ne_of_gt (hμpos z))]
      ring
  have hkeyX : ∑ z, R z * Real.log (a z.1) = finiteKL (marginalX R) (marginalX μ) := by
    rw [Fintype.sum_prod_type]
    simp only [finiteKL, ha, marginalX]
    exact Finset.sum_congr rfl fun x _ => (Finset.sum_mul _ _ _).symm
  have hkeyY : ∑ z, R z * Real.log (b z.2) = finiteKL (marginalY R) (marginalY μ) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [finiteKL, hb, marginalY]
    exact Finset.sum_congr rfl fun y _ => (Finset.sum_mul _ _ _).symm
  have hkey : finiteKL R μ - (1 / (p / (p - 1))) * finiteKL (marginalX R) (marginalX μ)
      - (1 / q) * finiteKL (marginalY R) (marginalY μ) = ∑ z, R z * Real.log (R z / M z) := by
    rw [show finiteKL R μ = ∑ z, R z * Real.log (R z / μ z) from rfl, ← hkeyX, ← hkeyY,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun z _ => (hpoint z).symm
  have hmain : 0 ≤ finiteKL R μ - (1 / (p / (p - 1))) * finiteKL (marginalX R) (marginalX μ)
      - (1 / q) * finiteKL (marginalY R) (marginalY μ) := by
    rw [hkey]
    exact le_trans (by simpa using hlog0) hlogsum
  have step : (1 / q) * finiteKL (marginalY R) (marginalY μ) ≤
      finiteKL R μ - (1 / (p / (p - 1))) * finiteKL (marginalX R) (marginalX μ) := by
    linarith
  have hmul : finiteKL (marginalY R) (marginalY μ) ≤
      q * (finiteKL R μ - (1 / (p / (p - 1))) * finiteKL (marginalX R) (marginalX μ)) := by
    have h := mul_le_mul_of_nonneg_left step (le_of_lt hq)
    have hq' : q * (1 / q * finiteKL (marginalY R) (marginalY μ))
        = finiteKL (marginalY R) (marginalY μ) := by field_simp
    rwa [hq'] at h
  have hcoef : q * (finiteKL R μ - (1 / (p / (p - 1))) * finiteKL (marginalX R) (marginalX μ))
      = (q / p) * (p * finiteKL R μ - (p - 1) * finiteKL (marginalX R) (marginalX μ)) := by
    have hp1ne : p - 1 ≠ 0 := by linarith
    field_simp
  rwa [hcoef] at hmul


/-! ### The chain rules and the priced auxiliary bound (Lemma C) -/

/-- `I(U;Z) = ∑_u P_u D(Q^u‖ν_Z)` in fiber form: the mutual information of `P`
against the product of its own marginals, with the `Z`-marginal of `P` equal to
`g`. -/
lemma finiteMutualInformation_eq_sum_fiber {U Z : Type} [Fintype U] [Fintype Z]
    (P : U × Z → ℝ) (hP : IsFiniteProbability P) (g : Z → ℝ) (hg : ∀ z, 0 < g z)
    (href : ∀ uz, marginalY P uz = g uz) :
    finiteMutualInformation P
      = ∑ u, marginalX P u * finiteKL (fun z => P (u, z) / marginalX P u) g := by
  unfold finiteMutualInformation
  have hfun : (fun uz : U × Z => marginalX P uz.1 * marginalY P uz.2)
      = fun uz => marginalX P uz.1 * g uz.2 := by
    funext uz
    rw [href uz.2]
  rw [hfun]
  exact finiteKL_fiber_independent P hP.1 g hg

/-- The `Y`-marginal of a normalized fibre is the fibre of the `(U,Y)` projection. -/
lemma marginalY_fiber_eq {U X Y : Type} [Fintype U] [Fintype X] [Fintype Y]
    (P : U × (X × Y) → ℝ) (u : U) :
    marginalY (fun z : X × Y => P (u, z) / marginalX P u)
      = fun y => projectY P (u, y) / marginalX P u := by
  funext y
  simp only [marginalY, projectY, Finset.sum_div]

/-- The `X`-marginal of a normalized fibre is the fibre of the `(U,X)` projection. -/
lemma marginalX_fiber_eq {U X Y : Type} [Fintype U] [Fintype X] [Fintype Y]
    (P : U × (X × Y) → ℝ) (u : U) :
    marginalX (fun z : X × Y => P (u, z) / marginalX P u)
      = fun x => projectX P (u, x) / marginalX P u := by
  funext x
  simp only [marginalX, projectX, Finset.sum_div]

/-- **Lemma C.** A single-law information inequality with constant `lam`, valid for
every law on `X × Y`, gives Nair's priced inequality for every auxiliary law: the
three mutual informations are fibre averages of the single-law quantities, so the
priced bound is the `P_u`-weighted sum of the single-law bounds, and the branches
of zero mass contribute nothing. -/
theorem nairAuxiliaryPricedBound_of_singleLaw {X Y : Type} [Fintype X] [Fintype Y]
    {μ : X × Y → ℝ} (hμpos : ∀ z, 0 < μ z) (hμsum : ∑ z, μ z = 1)
    {p lam : ℝ}
    (h : ∀ R : X × Y → ℝ, IsFiniteProbability R →
      finiteKL (marginalY R) (marginalY μ) ≤
        lam * (p * finiteKL R μ - (p - 1) * finiteKL (marginalX R) (marginalX μ))) :
    NairAuxiliaryPricedBound μ p lam := by
  intro U _ P hP hbase _
  have hmx : ∀ x, 0 < marginalX μ x := fun x => marginalX_pos μ hμsum hμpos x
  have hmy : ∀ y, 0 < marginalY μ y := fun y => marginalY_pos μ hμsum hμpos y
  have hmY : ∀ z : X × Y, marginalY P z = μ z := fun z => congrFun hbase z
  set Rf : U → X × Y → ℝ := fun u z => P (u, z) / marginalX P u with hRf
  have hRprob : ∀ u, 0 < marginalX P u → IsFiniteProbability (Rf u) := by
    intro u hu
    refine ⟨fun z => div_nonneg (hP.1 (u, z)) (le_of_lt hu), ?_⟩
    simp only [hRf]
    rw [← Finset.sum_div]
    exact div_self hu.ne'
  have hA : finiteMutualInformation P
      = ∑ u, marginalX P u * finiteKL (Rf u) μ := by
    rw [finiteMutualInformation_eq_sum_fiber P hP μ hμpos hmY]
  have hBY : ∀ y, marginalY (projectY P) y = marginalY μ y := by
    intro y
    rw [marginalY_projectY]
    simp only [marginalY]
    exact Finset.sum_congr rfl (fun x _ => hmY (x, y))
  have hB : finiteMutualInformation (projectY P)
      = ∑ u, marginalX P u * finiteKL (marginalY (Rf u)) (marginalY μ) := by
    have h1 := finiteMutualInformation_eq_sum_fiber (projectY P)
      (projectY_isFiniteProbability hP) (marginalY μ) hmy hBY
    simp only [marginalX_projectY] at h1
    rw [h1]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    simp only [← marginalY_fiber_eq]
    rfl
  have hCX : ∀ x, marginalY (projectX P) x = marginalX μ x := by
    intro x
    rw [marginalY_projectX]
    simp only [marginalY]
    exact Finset.sum_congr rfl (fun y _ => hmY (x, y))
  have hC : finiteMutualInformation (projectX P)
      = ∑ u, marginalX P u * finiteKL (marginalX (Rf u)) (marginalX μ) := by
    have h1 := finiteMutualInformation_eq_sum_fiber (projectX P)
      (projectX_isFiniteProbability hP) (marginalX μ) hmx hCX
    simp only [marginalX_projectX] at h1
    rw [h1]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    simp only [← marginalX_fiber_eq]
    rfl
  have hsumle : ∑ u, marginalX P u * finiteKL (marginalY (Rf u)) (marginalY μ)
      ≤ ∑ u, marginalX P u * (lam * (p * finiteKL (Rf u) μ
          - (p - 1) * finiteKL (marginalX (Rf u)) (marginalX μ))) := by
    refine Finset.sum_le_sum (fun u _ => ?_)
    by_cases hu : marginalX P u = 0
    · simp [hu]
    · have hupos : 0 < marginalX P u :=
        lt_of_le_of_ne (Finset.sum_nonneg (fun z _ => hP.1 (u, z))) (Ne.symm hu)
      exact mul_le_mul_of_nonneg_left (h (Rf u) (hRprob u hupos)) (le_of_lt hupos)
  have hdist : ∀ (f g : U → ℝ),
      ∑ u, marginalX P u * (lam * (p * f u - (p - 1) * g u))
        = lam * (p * (∑ u, marginalX P u * f u)
            - (p - 1) * (∑ u, marginalX P u * g u)) := by
    intro f g
    have hterm : ∀ u, marginalX P u * (lam * (p * f u - (p - 1) * g u))
        = lam * (p * (marginalX P u * f u) - (p - 1) * (marginalX P u * g u)) :=
      fun u => by ring
    simp only [hterm]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hB, hC, hA, ← hdist]
  exact hsumle


/-! ### Assembly: `k_p ≤ r_p` and `u_p ≤ r_p` -/

lemma nairU_le_one {X Y : Type} [Fintype X] [Fintype Y] (μ : X × Y → ℝ) {p : ℝ}
    (hp : 1 ≤ p) : nairU μ p ≤ 1 := by
  unfold nairU
  by_cases hne : (nairUSet μ p).Nonempty
  · refine csSup_le hne (fun r hr => ?_)
    rcases hr with ⟨U, hF, P, hP, hbase, hI, rfl⟩
    let _ : Fintype U := hF
    exact nairAuxiliaryRatio_le_one P p hp hP hI
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    norm_num

/-- **`k_p ≤ r_p`.** Every admissible hypercontractive exponent `q` bounds every
element of Nair's relative-entropy ratio set by `q/p`, and `q > p * r_p` is always
admissible, so the supremum `k_p` is at most `r_p`. -/
theorem nairK_le_nairR {X Y : Type} [Fintype X] [Fintype Y]
    (μ : X × Y → ℝ) (p : ℝ) (hp : 1 < p) (hμ : IsFiniteProbability μ)
    (hμpos : ∀ z, 0 < μ z) : nairK μ p ≤ nairR μ p := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hRpos : 0 < nairR μ p := nairR_pos hμ hp
  unfold nairK
  by_cases hne : (nairKSet μ p).Nonempty
  · refine csSup_le hne (fun r hr => ?_)
    rcases hr with ⟨ν, hν, _hAC, hden, rfl⟩
    set ratio := finiteKL (marginalY ν) (marginalY μ) / nairRelativeDenominator ν μ p with hratio
    have hbound : ∀ lam, nairR μ p < lam → ratio ≤ lam := by
      intro lam hlt
      have hlampos : 0 < lam := lt_trans hRpos hlt
      have hHC : nairHypercontractive μ (p / (p - 1)) (lam * p) :=
        nairHypercontractive_of_lt' hμ hp (by nlinarith)
      have hsingle := nairHC_singleLaw hμpos hμ.2 hp (mul_pos hlampos hp0) hHC ν hν
      rw [mul_div_cancel_right₀ lam hp0.ne'] at hsingle
      exact (div_le_iff₀ hden).mpr hsingle
    by_contra hcon
    rw [not_le] at hcon
    have hmid : nairR μ p < (nairR μ p + ratio) / 2 := by linarith
    have hle := hbound _ hmid
    linarith
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact hRpos.le

/-- **`u_p ≤ r_p`.** Nair's auxiliary supremum is bounded by his hypercontractive
ratio: every `lam > r_p` is an admissible exponent by upward closure, the single-law
inequality of `nairHC_singleLaw` then holds with constant `lam`, and summing it over
the branches of an auxiliary law gives the priced bound, hence `u_p ≤ lam`. -/
theorem nairU_le_nairR {X Y : Type} [Fintype X] [Fintype Y]
    (μ : X × Y → ℝ) (p : ℝ) (hp : 1 < p) (hμ : IsFiniteProbability μ)
    (hμpos : ∀ z, 0 < μ z) : nairU μ p ≤ nairR μ p := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hRpos : 0 < nairR μ p := nairR_pos hμ hp
  have hpriced : ∀ lam, nairR μ p < lam → NairAuxiliaryPricedBound μ p lam := by
    intro lam hlt
    have hlampos : 0 < lam := lt_trans hRpos hlt
    have hHC : nairHypercontractive μ (p / (p - 1)) (lam * p) :=
      nairHypercontractive_of_lt' hμ hp (by nlinarith)
    refine nairAuxiliaryPricedBound_of_singleLaw hμpos hμ.2 (fun R hR => ?_)
    have hsingle := nairHC_singleLaw hμpos hμ.2 hp (mul_pos hlampos hp0) hHC R hR
    rwa [mul_div_cancel_right₀ lam hp0.ne'] at hsingle
  by_cases hne : (nairUSet μ p).Nonempty
  · have hbound : ∀ lam, nairR μ p < lam → nairU μ p ≤ lam := by
      intro lam hlt
      have hlampos : 0 < lam := lt_trans hRpos hlt
      exact nairU_le_of_auxiliaryPricedBound μ p lam hp.le hlampos.le (hpriced lam hlt)
    by_contra hcon
    rw [not_le] at hcon
    have hmid : nairR μ p < (nairR μ p + nairU μ p) / 2 := by linarith
    have hle := hbound _ hmid
    linarith
  · unfold nairU
    rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact hRpos.le

end

end GaussianZ.Hypercontractivity

#print axioms GaussianZ.Hypercontractivity.finiteKL_fiber_independent
#print axioms GaussianZ.Hypercontractivity.nairHC_singleLaw
#print axioms GaussianZ.Hypercontractivity.finiteMutualInformation_eq_sum_fiber
#print axioms GaussianZ.Hypercontractivity.marginalY_fiber_eq
#print axioms GaussianZ.Hypercontractivity.marginalX_fiber_eq
#print axioms GaussianZ.Hypercontractivity.nairAuxiliaryPricedBound_of_singleLaw
#print axioms GaussianZ.Hypercontractivity.nairU_le_one
#print axioms GaussianZ.Hypercontractivity.nairK_le_nairR
#print axioms GaussianZ.Hypercontractivity.nairU_le_nairR

#check @GaussianZ.Hypercontractivity.nairK_le_nairR
#check @GaussianZ.Hypercontractivity.nairU_le_nairR
