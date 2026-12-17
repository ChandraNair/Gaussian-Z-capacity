import Mathlib

/-! A finite-type relative-entropy perturbation module. -/

namespace GaussianZ.Hypercontractivity

open scoped BigOperators Topology
open Filter

noncomputable section

variable {α : Type*} [Fintype α]

/-- Finite relative entropy, without a support convention. -/
def finiteKL (P Q : α → ℝ) : ℝ :=
  ∑ x, P x * Real.log (P x / Q x)

@[simp] lemma finiteKL_self (P : α → ℝ) : finiteKL P P = 0 := by
  simp [finiteKL]

lemma finiteKL_term_hasDerivAt (M : ℝ → ℝ) (v μ : ℝ)
    (hM : HasDerivAt M v 0) (hμ : M 0 = μ) (hpos : μ ≠ 0) :
    HasDerivAt (fun t => M t * Real.log (M t / μ)) v 0 := by
  have hdiv : HasDerivAt (fun t => M t / μ) (v / μ) 0 := hM.div_const μ
  have hval : M 0 / μ = 1 := by rw [hμ, div_self hpos]
  have hlog := hdiv.log (by rw [hval]; exact one_ne_zero)
  have hprod := hM.mul hlog
  rw [hμ] at hprod
  convert hprod using 1
  field_simp
  simp

/-- A normalized path has zero first-order change of joint KL at the base law. -/
lemma finiteKL_path_hasDerivAt (M : ℝ → α → ℝ) (v : α → ℝ)
    (hM : ∀ x, HasDerivAt (fun t => M t x) (v x) 0)
    (hfull : ∀ x, M 0 x ≠ 0) :
    HasDerivAt (fun t => finiteKL (M t) (M 0)) (∑ x, v x) 0 := by
  have hterm : ∀ x : α, HasDerivAt
      (fun t => M t x * Real.log (M t x / M 0 x)) (v x) 0 :=
    fun x => finiteKL_term_hasDerivAt (fun t => M t x) (v x) (M 0 x) (hM x) rfl (hfull x)
  have hsum := HasDerivAt.sum (u := (Finset.univ : Finset α)) (fun x _ => hterm x)
  convert hsum using 1
  ext t
  simp only [finiteKL, Finset.sum_apply]

lemma zero_of_probability_path (M : ℝ → α → ℝ) (v : α → ℝ)
    (hM : ∀ x, HasDerivAt (fun t => M t x) (v x) 0)
    (hprob : ∀ t, ∑ x, M t x = 1) : ∑ x, v x = 0 := by
  have hsum := HasDerivAt.sum (u := (Finset.univ : Finset α)) (fun x _ => hM x)
  have hconst : HasDerivAt (fun _ : ℝ => (1 : ℝ)) (∑ x, v x) 0 := by
    convert hsum using 1
    ext t
    simpa only [Finset.sum_apply] using (hprob t).symm
  have hzero : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 0 := hasDerivAt_const 0 1
  exact (hzero.unique hconst).symm

lemma finiteKL_probability_path_hasDerivAt_zero (M : ℝ → α → ℝ) (v : α → ℝ)
    (hM : ∀ x, HasDerivAt (fun t => M t x) (v x) 0)
    (hprob : ∀ t, ∑ x, M t x = 1) (hfull : ∀ x, M 0 x ≠ 0) :
    HasDerivAt (fun t => finiteKL (M t) (M 0)) 0 0 := by
  have hsum := zero_of_probability_path M v hM hprob
  have h := finiteKL_path_hasDerivAt M v hM hfull
  simp [hsum] at h
  exact h

/-- A locally normalized path has zero total first-order mass change. -/
lemma zero_of_locally_probability_path (M : ℝ → α → ℝ) (v : α → ℝ)
    (hM : ∀ x, HasDerivAt (fun t => M t x) (v x) 0)
    (hprob : ∀ᶠ t in 𝓝 0, ∑ x, M t x = 1) : ∑ x, v x = 0 := by
  have hsum0 := HasDerivAt.sum (u := (Finset.univ : Finset α)) (fun x _ => hM x)
  have hsum : HasDerivAt (fun t => ∑ x, M t x) (∑ x, v x) 0 := by
    convert hsum0 using 1
    ext t
    simp only [Finset.sum_apply]
  have hconst : HasDerivAt (fun _ : ℝ => (1 : ℝ)) (∑ x, v x) 0 :=
    hsum.congr_of_eventuallyEq (by
      filter_upwards [hprob] with t ht
      exact ht.symm)
  have hzero : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 0 := hasDerivAt_const 0 1
  exact (hzero.unique hconst).symm

/-- Local normalization near the base point suffices for the joint KL derivative. -/
lemma finiteKL_locally_probability_path_hasDerivAt_zero (M : ℝ → α → ℝ) (v : α → ℝ)
    (hM : ∀ x, HasDerivAt (fun t => M t x) (v x) 0)
    (hprob : ∀ᶠ t in 𝓝 0, ∑ x, M t x = 1) (hfull : ∀ x, M 0 x ≠ 0) :
    HasDerivAt (fun t => finiteKL (M t) (M 0)) 0 0 := by
  have hsum := zero_of_locally_probability_path M v hM hprob
  simpa [hsum] using finiteKL_path_hasDerivAt M v hM hfull

/-- The second branch in Nair's small mixture perturbation. -/

def mixtureTilde (ν μ : α → ℝ) (t : ℝ) (x : α) : ℝ := (μ x - t * ν x) / (1 - t)

omit [Fintype α] in
@[simp] lemma mixtureTilde_zero (ν μ : α → ℝ) : mixtureTilde ν μ 0 = μ := by
  ext x
  simp [mixtureTilde]

lemma mixtureTilde_mass (ν μ : α → ℝ)
    (hν : ∑ x, ν x = 1) (hμ : ∑ x, μ x = 1) (t : ℝ) (ht : t ≠ 1) :
    ∑ x, mixtureTilde ν μ t x = 1 := by
  calc
    ∑ x, mixtureTilde ν μ t x = (∑ x, μ x - t * ∑ x, ν x) / (1 - t) := by
      simp_rw [mixtureTilde]
      rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = 1 := by
      rw [hν, hμ, mul_one]
      exact div_self (sub_ne_zero.mpr ht.symm)

omit [Fintype α] in
lemma mixtureTilde_hasDerivAt (ν μ : α → ℝ) (x : α) :
    HasDerivAt (fun t => mixtureTilde ν μ t x) (μ x - ν x) 0 := by
  have hnum0 := (hasDerivAt_const (0 : ℝ) (μ x)).sub
    ((hasDerivAt_id (0 : ℝ)).mul_const (ν x))
  change HasDerivAt (fun t : ℝ => μ x - t * ν x) (0 - 1 * ν x) 0 at hnum0
  have hnum : HasDerivAt (fun t : ℝ => μ x - t * ν x) (-ν x) 0 := by
    convert hnum0 using 1; ring
  have hden0 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 0)
  change HasDerivAt (fun t : ℝ => 1 - t) (0 - 1) 0 at hden0
  have hden : HasDerivAt (fun t : ℝ => 1 - t) (-1) 0 := by
    convert hden0 using 1; ring
  have hq := hnum.div hden (by norm_num : (1 : ℝ) - 0 ≠ 0)
  change HasDerivAt (fun t : ℝ => (μ x - t * ν x) / (1 - t)) _ 0 at hq
  convert hq using 1 <;> norm_num [mixtureTilde]; ring

lemma weighted_mixtureKL_hasDerivAt_zero (ν μ : α → ℝ)
    (hν : ∑ x, ν x = 1) (hμ : ∑ x, μ x = 1) (hfull : ∀ x, μ x ≠ 0) :
    HasDerivAt (fun t => (1 - t) * finiteKL (mixtureTilde ν μ t) μ) 0 0 := by
  have hpath : HasDerivAt (fun t : ℝ => finiteKL (mixtureTilde ν μ t)
      (mixtureTilde ν μ 0)) 0 0 := by
    apply finiteKL_locally_probability_path_hasDerivAt_zero (mixtureTilde ν μ)
      (fun x => μ x - ν x)
    · exact mixtureTilde_hasDerivAt ν μ
    · filter_upwards [eventually_ne_nhds (show (0 : ℝ) ≠ 1 by norm_num)] with t ht
      exact mixtureTilde_mass ν μ hν hμ t ht
    · intro x
      rw [mixtureTilde_zero]
      exact hfull x
  have hw : HasDerivAt (fun t : ℝ => 1 - t) (-1) 0 := by
    have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 0)
    change HasDerivAt (fun t : ℝ => 1 - t) (0 - 1) 0 at h
    convert h using 1; ring
  rw [mixtureTilde_zero] at hpath
  have hprod := hw.mul hpath
  convert hprod using 1; simp

/-- Nair's weighted conditional-divergence perturbation at an output coordinate. -/
def auxiliaryMixtureScore (ν μ : α → ℝ) (t : ℝ) : ℝ :=
  t * finiteKL ν μ + (1 - t) * finiteKL (mixtureTilde ν μ t) μ

lemma auxiliaryMixtureScore_hasDerivAt (ν μ : α → ℝ)
    (hν : ∑ x, ν x = 1) (hμ : ∑ x, μ x = 1) (hfull : ∀ x, μ x ≠ 0) :
    HasDerivAt (auxiliaryMixtureScore ν μ) (finiteKL ν μ) 0 := by
  have hfirst : HasDerivAt (fun t : ℝ => t * finiteKL ν μ) (finiteKL ν μ) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (finiteKL ν μ)
  have h := hfirst.add (weighted_mixtureKL_hasDerivAt_zero ν μ hν hμ hfull)
  change HasDerivAt (auxiliaryMixtureScore ν μ) (finiteKL ν μ + 0) 0 at h
  simpa using h

@[simp] lemma auxiliaryMixtureScore_zero (ν μ : α → ℝ) :
    auxiliaryMixtureScore ν μ 0 = 0 := by
  simp [auxiliaryMixtureScore]

/-- The first marginal of a finite joint mass function. -/
def marginalX {X Y : Type*} [Fintype X] [Fintype Y] (ν : X × Y → ℝ) (x : X) : ℝ :=
  ∑ y, ν (x, y)

/-- The second marginal of a finite joint mass function. -/
def marginalY {X Y : Type*} [Fintype X] [Fintype Y] (ν : X × Y → ℝ) (y : Y) : ℝ :=
  ∑ x, ν (x, y)

lemma sum_marginalX {X Y : Type*} [Fintype X] [Fintype Y] (ν : X × Y → ℝ) :
    ∑ x, marginalX ν x = ∑ z, ν z := (Fintype.sum_prod_type ν).symm

lemma sum_marginalY {X Y : Type*} [Fintype X] [Fintype Y] (ν : X × Y → ℝ) :
    ∑ y, marginalY ν y = ∑ z, ν z := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_comm

lemma nonempty_of_sum_eq_one (μ : α → ℝ) (hμ : ∑ x, μ x = 1) : Nonempty α := by
  by_contra hα
  let _ : IsEmpty α := not_nonempty_iff.mp hα
  simp at hμ

lemma marginalX_pos {X Y : Type*} [Fintype X] [Fintype Y] (μ : X × Y → ℝ)
    (hμ : ∑ z, μ z = 1) (hpos : ∀ z, 0 < μ z) (x : X) : 0 < marginalX μ x := by
  have hY : Nonempty Y := (nonempty_of_sum_eq_one μ hμ).map Prod.snd
  exact Finset.sum_pos (fun y _ => hpos (x, y)) (Finset.univ_nonempty_iff.mpr hY)

lemma marginalY_pos {X Y : Type*} [Fintype X] [Fintype Y] (μ : X × Y → ℝ)
    (hμ : ∑ z, μ z = 1) (hpos : ∀ z, 0 < μ z) (y : Y) : 0 < marginalY μ y := by
  have hX : Nonempty X := (nonempty_of_sum_eq_one μ hμ).map Prod.fst
  exact Finset.sum_pos (fun x _ => hpos (x, y)) (Finset.univ_nonempty_iff.mpr hX)

/-- Nair's score `I(U_ε;Y) - λ * (p * I(U_ε;X,Y) - (p - 1) * I(U_ε;X))`. -/
def nairAuxiliaryScore {X Y : Type*} [Fintype X] [Fintype Y]
    (ν μ : X × Y → ℝ) (l p : ℝ) (t : ℝ) : ℝ :=
  auxiliaryMixtureScore (marginalY ν) (marginalY μ) t -
    l * (p * auxiliaryMixtureScore ν μ t -
      (p - 1) * auxiliaryMixtureScore (marginalX ν) (marginalX μ) t)

@[simp] lemma nairAuxiliaryScore_zero {X Y : Type*} [Fintype X] [Fintype Y]
    (ν μ : X × Y → ℝ) (l p : ℝ) : nairAuxiliaryScore ν μ l p 0 = 0 := by
  simp [nairAuxiliaryScore]

/-- The exact first-order perturbation in the proof of `k_p ≤ u_p` in Nair's
*Equivalent formulations of hypercontractivity using information measures*. -/
theorem nairAuxiliaryScore_hasDerivAt {X Y : Type*} [Fintype X] [Fintype Y]
    (ν μ : X × Y → ℝ) (l p : ℝ)
    (hν : ∑ z, ν z = 1) (hμ : ∑ z, μ z = 1) (hpos : ∀ z, 0 < μ z) :
    HasDerivAt (nairAuxiliaryScore ν μ l p)
      (finiteKL (marginalY ν) (marginalY μ) -
        l * (p * finiteKL ν μ - (p - 1) * finiteKL (marginalX ν) (marginalX μ))) 0 := by
  have hY : HasDerivAt (auxiliaryMixtureScore (marginalY ν) (marginalY μ))
      (finiteKL (marginalY ν) (marginalY μ)) 0 :=
    auxiliaryMixtureScore_hasDerivAt _ _ (by rw [sum_marginalY, hν])
      (by rw [sum_marginalY, hμ]) (fun y => (marginalY_pos μ hμ hpos y).ne')
  have hJ : HasDerivAt (auxiliaryMixtureScore ν μ) (finiteKL ν μ) 0 :=
    auxiliaryMixtureScore_hasDerivAt _ _ hν hμ (fun z => (hpos z).ne')
  have hX : HasDerivAt (auxiliaryMixtureScore (marginalX ν) (marginalX μ))
      (finiteKL (marginalX ν) (marginalX μ)) 0 :=
    auxiliaryMixtureScore_hasDerivAt _ _ (by rw [sum_marginalX, hν])
      (by rw [sum_marginalX, hμ]) (fun x => (marginalX_pos μ hμ hpos x).ne')
  have hinner := (hJ.const_mul p).sub (hX.const_mul (p - 1))
  have h := hY.sub (hinner.const_mul l)
  change HasDerivAt (nairAuxiliaryScore ν μ l p)
    (finiteKL (marginalY ν) (marginalY μ) -
      l * (p * finiteKL ν μ - (p - 1) * finiteKL (marginalX ν) (marginalX μ))) 0 at h
  exact h

end
end GaussianZ.Hypercontractivity

#print axioms GaussianZ.Hypercontractivity.finiteKL_probability_path_hasDerivAt_zero
#print axioms GaussianZ.Hypercontractivity.finiteKL_locally_probability_path_hasDerivAt_zero
#print axioms GaussianZ.Hypercontractivity.mixtureTilde_mass
#print axioms GaussianZ.Hypercontractivity.mixtureTilde_hasDerivAt
#print axioms GaussianZ.Hypercontractivity.weighted_mixtureKL_hasDerivAt_zero
#print axioms GaussianZ.Hypercontractivity.auxiliaryMixtureScore_hasDerivAt
#print axioms GaussianZ.Hypercontractivity.nairAuxiliaryScore_hasDerivAt
