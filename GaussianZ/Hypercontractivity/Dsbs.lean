import GaussianZ.Hypercontractivity.SharpTwoPoint
import GaussianZ.Hypercontractivity.KLower

/-!
# The sharp two-point theorem in the project's own definitions

`SharpDSBS.sharp_two_point` proves the one-variable form
`ψ_p(ρ t)^{1/p} ≤ ψ_q(t)^{1/q}` of the Bonami–Beckner / Nair–Wang two-point region.
This module carries it over to the project's `nairHypercontractive` for the doubly
symmetric binary source, which is the form in which the sharpness statement is used.
-/

namespace GaussianZ.Hypercontractivity

open scoped BigOperators

noncomputable section

/-- The sign on `Fin 2`, `σ 0 = 1`, `σ 1 = -1`. -/
def sgn2 (i : Fin 2) : ℝ := if i = 0 then 1 else -1

@[simp] lemma sgn2_zero : sgn2 0 = 1 := by simp [sgn2]
@[simp] lemma sgn2_one : sgn2 1 = -1 := by simp [sgn2]
lemma sgn2_ne (i : Fin 2) : sgn2 i ≠ 0 := by fin_cases i <;> simp
lemma sgn2_mul_self (i : Fin 2) : sgn2 i * sgn2 i = 1 := by fin_cases i <;> simp
lemma sum_sgn2 : ∑ i : Fin 2, sgn2 i = 0 := by rw [Fin.sum_univ_two]; simp

/-- The doubly symmetric binary source with correlation `ρ`. -/
def dsbs (ρ : ℝ) : Fin 2 × Fin 2 → ℝ := fun z => (1 / 4) * (1 + ρ * sgn2 z.1 * sgn2 z.2)

lemma dsbs_apply (ρ : ℝ) (x y : Fin 2) : dsbs ρ (x, y) = (1 / 4) * (1 + ρ * sgn2 x * sgn2 y) :=
  rfl

lemma dsbs_nonneg {ρ : ℝ} (hρ : |ρ| ≤ 1) : ∀ z, 0 ≤ dsbs ρ z := by
  rintro ⟨x, y⟩
  rw [dsbs_apply]
  have h : sgn2 x * sgn2 y = 1 ∨ sgn2 x * sgn2 y = -1 := by
    fin_cases x <;> fin_cases y <;> simp
  have h1 := (abs_le.mp hρ).1
  have h2 := (abs_le.mp hρ).2
  rcases h with h | h
  · have h' : ρ * sgn2 x * sgn2 y = ρ := by rw [mul_assoc, h, mul_one]
    rw [h']; nlinarith
  · have h' : ρ * sgn2 x * sgn2 y = -ρ := by rw [mul_assoc, h]; ring
    rw [h']; nlinarith

lemma dsbs_sum {ρ : ℝ} : ∑ z : Fin 2 × Fin 2, dsbs ρ z = 1 := by
  rw [Fintype.sum_prod_type]
  have hinner : ∀ x : Fin 2, ∑ y, dsbs ρ (x, y) = 1 / 2 := by
    intro x
    rw [Fin.sum_univ_two, dsbs_apply, dsbs_apply]
    simp only [sgn2_zero, sgn2_one]
    ring
  simp only [hinner]
  simp

lemma dsbs_isFiniteProbability {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    IsFiniteProbability (dsbs ρ) :=
  ⟨dsbs_nonneg hρ, dsbs_sum⟩

lemma marginalX_dsbs (ρ : ℝ) : marginalX (dsbs ρ) = fun _ => 1 / 2 := by
  funext x
  rw [marginalX, Fin.sum_univ_two, dsbs_apply, dsbs_apply]
  simp only [sgn2_zero, sgn2_one]
  ring

lemma marginalY_dsbs (ρ : ℝ) : marginalY (dsbs ρ) = fun _ => 1 / 2 := by
  funext y
  rw [marginalY, Fin.sum_univ_two, dsbs_apply, dsbs_apply]
  simp only [sgn2_zero, sgn2_one]
  ring

/-- The two-point conditional expectation of `g` under the DSBS, written out. -/
def dT (ρ : ℝ) (g : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun x => (1 / 2) * ((1 + ρ * sgn2 x) * g 0 + (1 - ρ * sgn2 x) * g 1)

/-- `dT` is the conditional expectation of `g` given `X = x`. -/
lemma dT_eq_condExp (ρ : ℝ) (g : Fin 2 → ℝ) (x : Fin 2) :
    dT ρ g x = (∑ y, dsbs ρ (x, y) * g y) / marginalX (dsbs ρ) x := by
  rw [marginalX_dsbs, Fin.sum_univ_two, dsbs_apply, dsbs_apply]
  simp only [sgn2_zero, sgn2_one]
  rw [dT]
  ring

/-- `dT` is affine in `σ`, with the correlation `ρ` on the coefficient. -/
lemma dT_eq (ρ : ℝ) (g : Fin 2 → ℝ) (x : Fin 2) :
    dT ρ g x = (g 0 + g 1) / 2 + ρ * ((g 0 - g 1) / 2) * sgn2 x := by
  rw [dT]
  fin_cases x <;> simp <;> ring


/-! ### The two sums, and the norm form -/

lemma psi_nonneg {r t : ℝ} (ht : |t| ≤ 1) : 0 ≤ SharpDSBS.psi r t := by
  rw [SharpDSBS.psi]
  have h1 : 0 ≤ 1 + t := by linarith [(abs_le.mp ht).1]
  have h2 : 0 ≤ 1 - t := by linarith [(abs_le.mp ht).2]
  have h3 : 0 ≤ (1 + t) ^ r := Real.rpow_nonneg h1 r
  have h4 : 0 ≤ (1 - t) ^ r := Real.rpow_nonneg h2 r
  linarith

/-- `(a^p * X)^{1/p} = a * X^{1/p}`. -/
lemma rpow_mul_rpow {a X p : ℝ} (ha : 0 ≤ a) (hX : 0 ≤ X) (hp : 0 < p) :
    (a ^ p * X) ^ (1 / p) = a * X ^ (1 / p) := by
  have h1 : (a ^ p) ^ (1 / p) = a := by
    rw [one_div, Real.rpow_rpow_inv ha hp.ne']
  rw [Real.mul_rpow (Real.rpow_nonneg ha p) hX, h1]

lemma sum_dT_pow {ρ : ℝ} {g : Fin 2 → ℝ} {p : ℝ} :
    ∑ x : Fin 2, (1 / 2 : ℝ) * (dT ρ g x) ^ p
      = (1 / 2) * (((g 0 + g 1) / 2 + ρ * ((g 0 - g 1) / 2)) ^ p
                 + ((g 0 + g 1) / 2 - ρ * ((g 0 - g 1) / 2)) ^ p) := by
  rw [Fin.sum_univ_two, dT_eq ρ g 0, dT_eq ρ g 1, sgn2_zero, sgn2_one]
  ring

lemma sum_g_pow {g : Fin 2 → ℝ} {q : ℝ} :
    ∑ y : Fin 2, (1 / 2 : ℝ) * g y ^ q
      = (1 / 2) * (((g 0 + g 1) / 2 + ((g 0 - g 1) / 2)) ^ q
                 + ((g 0 + g 1) / 2 - ((g 0 - g 1) / 2)) ^ q) := by
  rw [Fin.sum_univ_two]
  have h0 : (g 0 + g 1) / 2 + (g 0 - g 1) / 2 = g 0 := by ring
  have h1 : (g 0 + g 1) / 2 - (g 0 - g 1) / 2 = g 1 := by ring
  rw [h0, h1]; ring

/-- `a^p ψ_p(ρ b/a)` is the two-point `p`-sum. -/
lemma psi_identity {a b ρ p : ℝ} (ha : 0 < a) (_hp : 0 < p)
    (hp1 : 0 ≤ a + ρ * b) (hp2 : 0 ≤ a - ρ * b) :
    a ^ p * SharpDSBS.psi p (ρ * b / a) = (1 / 2) * ((a + ρ * b) ^ p + (a - ρ * b) ^ p) := by
  have h1 : a + ρ * b = a * (1 + ρ * b / a) := by field_simp
  have h2 : a - ρ * b = a * (1 - ρ * b / a) := by field_simp
  have h3 : 0 ≤ 1 + ρ * b / a := by
    have e : 1 + ρ * b / a = (a + ρ * b) / a := by field_simp
    rw [e]; positivity
  have h4 : 0 ≤ 1 - ρ * b / a := by
    have e : 1 - ρ * b / a = (a - ρ * b) / a := by field_simp
    rw [e]; positivity
  rw [h1, h2, Real.mul_rpow ha.le h3, Real.mul_rpow ha.le h4, SharpDSBS.psi]
  ring

/-- **The norm form of the sharp two-point theorem** for the DSBS. -/
theorem dsbs_norm {ρ p q : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hp : 1 < p)
    (hq : 1 + ρ ^ 2 * (p - 1) ≤ q) {g : Fin 2 → ℝ} (hg : ∀ y, 0 ≤ g y) :
    (∑ x, marginalX (dsbs ρ) x * dT ρ g x ^ p) ^ (1 / p)
      ≤ (∑ y, marginalY (dsbs ρ) y * g y ^ q) ^ (1 / q) := by
  have hp0 : 0 < p := by linarith
  have hq1 : 0 < q := by nlinarith
  set a := (g 0 + g 1) / 2 with ha
  set b := (g 0 - g 1) / 2 with hb
  have ha0 : 0 ≤ a := by rw [ha]; linarith [hg 0, hg 1]
  have hba : b ≤ a := by rw [hb, ha]; linarith [hg 1]
  have hmb : -a ≤ b := by rw [hb, ha]; linarith [hg 0]
  have hplus : 0 ≤ a + ρ * b := by
    have e : a + ρ * b = ((1 + ρ) * g 0 + (1 - ρ) * g 1) / 2 := by rw [ha, hb]; ring
    rw [e]; nlinarith [hg 0, hg 1]
  have hminus : 0 ≤ a - ρ * b := by
    have e : a - ρ * b = ((1 - ρ) * g 0 + (1 + ρ) * g 1) / 2 := by rw [ha, hb]; ring
    rw [e]; nlinarith [hg 0, hg 1]
  have hg0 : g 0 = a + b := by rw [ha, hb]; ring
  have hg1 : g 1 = a - b := by rw [ha, hb]; ring
  rw [marginalX_dsbs, marginalY_dsbs, sum_dT_pow, sum_g_pow]
  rcases lt_or_eq_of_le ha0 with hapos | hazero
  · have ht : |b / a| ≤ 1 := by
      rw [abs_div, abs_of_pos hapos, div_le_one hapos]; exact abs_le.mpr ⟨hmb, hba⟩
    have hkey := SharpDSBS.sharp_two_point ρ p q (b / a) hρ0 hρ1 hp hq ht
    have htρ : |ρ * b / a| ≤ 1 := by
      have e : ρ * b / a = ρ * (b / a) := by ring
      rw [e, abs_mul]
      calc |ρ| * |b / a| ≤ 1 * 1 :=
            mul_le_mul (abs_le.mpr ⟨by linarith, hρ1⟩) ht (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hkey' : SharpDSBS.psi p (ρ * b / a) ^ (1 / p)
        ≤ SharpDSBS.psi q (b / a) ^ (1 / q) := by
      convert hkey using 2
      ring
    have hA : (1 / 2) * ((a + ρ * b) ^ p + (a - ρ * b) ^ p)
        = a ^ p * SharpDSBS.psi p (ρ * b / a) := (psi_identity hapos hp0 hplus hminus).symm
    have hBb : (1 / 2) * ((a + (g 0 - g 1) / 2) ^ q + (a - (g 0 - g 1) / 2) ^ q) = a ^ q * SharpDSBS.psi q (b / a) := by
      have := psi_identity (a := a) (b := b) (ρ := 1) (p := q) hapos hq1
        (by rw [one_mul]; linarith) (by rw [one_mul]; linarith)
      simpa [hb, ht, one_mul] using this.symm
    rw [show (1 / 2) * ((a + (g 0 - g 1) / 2) ^ q + (a - (g 0 - g 1) / 2) ^ q)
        = a ^ q * SharpDSBS.psi q (b / a) from hBb, hA]
    have e1 : (a ^ p * SharpDSBS.psi p (ρ * b / a)) ^ (1 / p)
        = a * SharpDSBS.psi p (ρ * b / a) ^ (1 / p) :=
      rpow_mul_rpow ha0 (psi_nonneg htρ) hp0
    have e2 : (a ^ q * SharpDSBS.psi q (b / a)) ^ (1 / q)
        = a * SharpDSBS.psi q (b / a) ^ (1 / q) :=
      rpow_mul_rpow ha0 (psi_nonneg ht) hq1
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left hkey' ha0
  · have haz : a = 0 := hazero.symm
    have hb0 : b = 0 := by
      have h : |b| ≤ a := abs_le.mpr ⟨hmb, hba⟩
      rw [haz] at h
      exact abs_eq_zero.mp (le_antisymm h (abs_nonneg b))
    have hpa : (g 0 + g 1) / 2 = 0 := by rw [← ha]; exact haz
    have hpb : (g 0 - g 1) / 2 = 0 := by rw [← hb]; exact hb0
    have e1 : (1 / 2 : ℝ) * (((g 0 + g 1) / 2 + ρ * ((g 0 - g 1) / 2)) ^ p
        + ((g 0 + g 1) / 2 - ρ * ((g 0 - g 1) / 2)) ^ p) = 0 := by
      rw [hpa, hpb]
      simp only [mul_zero, add_zero, sub_zero, Real.zero_rpow hp0.ne']
    have e2 : (1 / 2 : ℝ) * (((g 0 + g 1) / 2 + ((g 0 - g 1) / 2)) ^ q
        + ((g 0 + g 1) / 2 - ((g 0 - g 1) / 2)) ^ q) = 0 := by
      rw [hpa, hpb]
      simp only [mul_zero, add_zero, sub_zero, Real.zero_rpow hq1.ne']
    rw [e1, e2, Real.zero_rpow (by positivity : (1 : ℝ) / p ≠ 0),
      Real.zero_rpow (by positivity : (1 : ℝ) / q ≠ 0)]


/-! ### The bilinear form -/

lemma dT_nonneg {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {g : Fin 2 → ℝ} (hg : ∀ y, 0 ≤ g y)
    (x : Fin 2) : 0 ≤ dT ρ g x := by
  rw [dT]
  have hs : sgn2 x = 1 ∨ sgn2 x = -1 := by fin_cases x <;> simp
  rcases hs with h | h <;> rw [h] <;> nlinarith [hg 0, hg 1]

/-- **The sharp two-point theorem in the project's bilinear form.**  For the DSBS with
correlation `ρ`, hypercontractivity holds at every pair with `q ≥ 1 + ρ²(p-1)`. -/
theorem dsbs_nairHypercontractive {ρ p q : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hp : 1 < p)
    (hq : 1 + ρ ^ 2 * (p - 1) ≤ q) :
    nairHypercontractive (dsbs ρ) (p / (p - 1)) q := by
  have hp0 : 0 < p := by linarith
  have hconj : Real.HolderConjugate (p / (p - 1)) p := rle_holderConj hp
  intro f g hf hg
  have hstep : ∑ z : Fin 2 × Fin 2, dsbs ρ z * (f z.1 * g z.2)
      = ∑ x : Fin 2, (1 / 2 : ℝ) * (f x * dT ρ g x) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have hx := dT_eq_condExp ρ g x
    rw [marginalX_dsbs] at hx
    have hm : ∑ y : Fin 2, dsbs ρ (x, y) * g y = (1 / 2) * dT ρ g x := by
      rw [hx]; field_simp
    calc ∑ y : Fin 2, dsbs ρ (x, y) * (f x * g y)
        = f x * ∑ y : Fin 2, dsbs ρ (x, y) * g y := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun y _ => by ring)
      _ = f x * ((1 / 2) * dT ρ g x) := by rw [hm]
      _ = (1 / 2) * (f x * dT ρ g x) := by ring
  rw [hstep, marginalX_dsbs, marginalY_dsbs]
  have hholder := rle_holder_weighted (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun _ => by norm_num)
    f (dT ρ g) hf (fun x => dT_nonneg hρ0 hρ1 hg x) hconj
  have hnorm : (∑ x : Fin 2, (1 / 2 : ℝ) * (dT ρ g x) ^ p) ^ (1 / p)
      ≤ (∑ y : Fin 2, (1 / 2 : ℝ) * g y ^ q) ^ (1 / q) := by
    simpa only [marginalX_dsbs, marginalY_dsbs] using dsbs_norm hρ0 hρ1 hp hq hg
  have hnn : 0 ≤ (∑ x : Fin 2, (1 / 2 : ℝ) * f x ^ (p / (p - 1))) ^ (1 / (p / (p - 1))) :=
    Real.rpow_nonneg (Finset.sum_nonneg (fun x _ =>
      mul_nonneg (by norm_num) (Real.rpow_nonneg (hf x) _))) _
  exact hholder.trans (mul_le_mul_of_nonneg_left hnorm hnn)


/-- **Sharpness in the project's own terms.**  The hypercontractive ratio of the DSBS is at
most the Bonami–Beckner threshold, `nairR (dsbs ρ) p ≤ (1 + ρ²(p-1))/p`. -/
theorem nairR_dsbs_le {ρ p : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hp : 1 < p) :
    nairR (dsbs ρ) p ≤ (1 + ρ ^ 2 * (p - 1)) / p := by
  have hp0 : 0 < p := by linarith
  refine csInf_le ⟨1 / p, ?_⟩ ?_
  · rintro r ⟨hr1, _⟩
    rw [div_le_iff₀ hp0]; linarith
  · have e : (1 + ρ ^ 2 * (p - 1)) / p * p = 1 + ρ ^ 2 * (p - 1) := by field_simp
    refine ⟨?_, ?_⟩
    · rw [e]; nlinarith [sq_nonneg ρ]
    · rw [e]
      exact dsbs_nairHypercontractive hρ0 hρ1 hp le_rfl

end

end GaussianZ.Hypercontractivity

#print axioms GaussianZ.Hypercontractivity.dsbs_norm
#print axioms GaussianZ.Hypercontractivity.dsbs_nairHypercontractive
#print axioms GaussianZ.Hypercontractivity.nairR_dsbs_le
#check @GaussianZ.Hypercontractivity.dsbs_nairHypercontractive
