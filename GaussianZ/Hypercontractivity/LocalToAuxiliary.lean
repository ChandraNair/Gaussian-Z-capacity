import GaussianZ.Hypercontractivity.BinaryAuxiliary

/-!
# Nair's relative-entropy to auxiliary-information comparison

Finite KL positivity, log-sum marginalization, and the deduction `k_p ≤ u_p`
from the verified binary perturbation.
-/

namespace GaussianZ.Hypercontractivity

open scoped BigOperators Topology
open Filter

noncomputable section

/-- A nonnegative normalized real-valued finite mass function. -/
def IsFiniteProbability {α : Type*} [Fintype α] (P : α → ℝ) : Prop :=
  (∀ x, 0 ≤ P x) ∧ ∑ x, P x = 1

/-- Absolute continuity for finite real mass functions. -/
def FiniteAbsolutelyContinuous {α : Type*} [Fintype α] (P Q : α → ℝ) : Prop :=
  ∀ x, Q x = 0 → P x = 0

lemma finiteKL_eq_sum_klFun {α : Type*} [Fintype α] {P Q : α → ℝ}
    (hP : ∑ x, P x = 1) (hQ : ∑ x, Q x = 1)
    (hAC : FiniteAbsolutelyContinuous P Q) :
    finiteKL P Q = ∑ x, Q x * InformationTheory.klFun (P x / Q x) := by
  have hterm (x : α) : P x * Real.log (P x / Q x) + Q x - P x =
      Q x * InformationTheory.klFun (P x / Q x) := by
    by_cases hx : Q x = 0
    · have hPx : P x = 0 := hAC x hx
      simp [hx, hPx, InformationTheory.klFun]
    · simp only [InformationTheory.klFun]
      field_simp [hx]
  unfold finiteKL
  calc
    ∑ x, P x * Real.log (P x / Q x) =
        ∑ x, (P x * Real.log (P x / Q x) + Q x - P x) := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hP, hQ]
      ring
    _ = ∑ x, Q x * InformationTheory.klFun (P x / Q x) :=
      Finset.sum_congr rfl (fun x _ => hterm x)

/-- Finite KL divergence is nonnegative, including zero-reference coordinates
under the absolute-continuity hypothesis. -/
lemma finiteKL_nonneg {α : Type*} [Fintype α] {P Q : α → ℝ}
    (hP_nonneg : ∀ x, 0 ≤ P x) (hQ_nonneg : ∀ x, 0 ≤ Q x)
    (hP : ∑ x, P x = 1) (hQ : ∑ x, Q x = 1)
    (hAC : FiniteAbsolutelyContinuous P Q) : 0 ≤ finiteKL P Q := by
  rw [finiteKL_eq_sum_klFun hP hQ hAC]
  exact Finset.sum_nonneg (fun x hx =>
    mul_nonneg (hQ_nonneg x) (InformationTheory.klFun_nonneg
      (div_nonneg (hP_nonneg x) (hQ_nonneg x))))

/-- Equality in finite Gibbs' inequality forces equality of the two finite laws. -/
lemma finiteKL_eq_zero_iff {α : Type*} [Fintype α] {P Q : α → ℝ}
    (hP_nonneg : ∀ x, 0 ≤ P x) (hQ_nonneg : ∀ x, 0 ≤ Q x)
    (hP : ∑ x, P x = 1) (hQ : ∑ x, Q x = 1)
    (hAC : FiniteAbsolutelyContinuous P Q) : finiteKL P Q = 0 ↔ P = Q := by
  constructor
  · intro hzero
    have hs : ∑ x, Q x * InformationTheory.klFun (P x / Q x) = 0 := by
      rw [← finiteKL_eq_sum_klFun hP hQ hAC, hzero]
    funext x
    have hxzero : Q x * InformationTheory.klFun (P x / Q x) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun y hy =>
        mul_nonneg (hQ_nonneg y) (InformationTheory.klFun_nonneg
          (div_nonneg (hP_nonneg y) (hQ_nonneg y))))).mp hs x (Finset.mem_univ x)
    by_cases hQx : Q x = 0
    · have hPx : P x = 0 := hAC x hQx
      simp [hPx, hQx]
    · have hk : InformationTheory.klFun (P x / Q x) = 0 :=
        (mul_eq_zero.mp hxzero).resolve_left hQx
      have hratio : P x / Q x = 1 :=
        (InformationTheory.klFun_eq_zero_iff
          (div_nonneg (hP_nonneg x) (hQ_nonneg x))).mp hk
      exact (div_eq_one_iff_eq hQx).mp hratio
  · rintro rfl
    simp

/-- Expansion of one fiber's log-sum into its aggregated KL term and the KL of
normalized fiber laws. -/
lemma fiber_logSum_identity {a b A B : ℝ}
    (hab : b = 0 → a = 0)
    (hA : 0 < A) (hB : 0 < B) :
    a * Real.log (a / b) = a * Real.log (A / B) +
      A * ((a / A) * Real.log ((a / A) / (b / B))) := by
  by_cases hb0 : b = 0
  · have ha0 : a = 0 := hab hb0
    simp [ha0, hb0]
  by_cases ha0 : a = 0
  · simp [ha0]
  have hratio : (a / A) / (b / B) = (a / b) / (A / B) := by
    field_simp [hA.ne', hB.ne', ha0, hb0]
  rw [hratio, Real.log_div (div_ne_zero ha0 hb0) (div_ne_zero hA.ne' hB.ne')]
  have hcoeff : A * (a / A) = a := by field_simp [hA.ne']
  calc
    a * Real.log (a / b) = a * Real.log (A / B) +
        a * (Real.log (a / b) - Real.log (A / B)) := by ring
    _ = a * Real.log (A / B) +
        (A * (a / A)) * (Real.log (a / b) - Real.log (A / B)) := by rw [hcoeff]
    _ = _ := by ring

/-- The finite log-sum inequality, with the normalized-fiber KL as a nonnegative
residual. Zero masses are handled through absolute continuity. -/
lemma aggregated_log_le_logSum {ι : Type*} [Fintype ι]
    (a b : ι → ℝ) (A B : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hAC : ∀ i, b i = 0 → a i = 0)
    (hsum_a : ∑ i, a i = A) (hsum_b : ∑ i, b i = B) :
    A * Real.log (A / B) ≤ ∑ i, a i * Real.log (a i / b i) := by
  have hA_nonneg : 0 ≤ A := hsum_a ▸ Finset.sum_nonneg (fun i _ => ha i)
  by_cases hA0 : A = 0
  · have ha0 : ∀ i, a i = 0 := by
      have hs : ∑ i, a i = 0 := hsum_a.trans hA0
      exact fun i => (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => ha j)).mp hs i (Finset.mem_univ i)
    simp [hA0, ha0]
  have hApos : 0 < A := lt_of_le_of_ne hA_nonneg (Ne.symm hA0)
  have hBpos : 0 < B := by
    have hB_nonneg : 0 ≤ B := hsum_b ▸ Finset.sum_nonneg (fun i _ => hb i)
    by_contra hBnot
    have hB0 : B = 0 := le_antisymm (le_of_not_gt hBnot) hB_nonneg
    have hb0 : ∀ i, b i = 0 := by
      have hs : ∑ i, b i = 0 := hsum_b.trans hB0
      exact fun i => (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => hb j)).mp hs i (Finset.mem_univ i)
    have ha0 : ∀ i, a i = 0 := fun i => hAC i (hb0 i)
    have : A = 0 := by
      rw [← hsum_a]
      exact Finset.sum_eq_zero (fun i _ => ha0 i)
    exact hApos.ne' this
  have hnorm_a : ∑ i, a i / A = 1 := by
    rw [← Finset.sum_div, hsum_a, div_self hA0]
  have hnorm_b : ∑ i, b i / B = 1 := by
    rw [← Finset.sum_div, hsum_b, div_self hBpos.ne']
  have hnorm_ac : FiniteAbsolutelyContinuous (fun i => a i / A) (fun i => b i / B) := by
    intro i hzero
    have hbi : b i = 0 := by
      by_contra hbi
      exact (div_ne_zero hbi hBpos.ne') hzero
    change a i / A = 0
    rw [hAC i hbi, zero_div]
  have hKL : 0 ≤ finiteKL (fun i => a i / A) (fun i => b i / B) :=
    finiteKL_nonneg (fun i => div_nonneg (ha i) hApos.le)
      (fun i => div_nonneg (hb i) hBpos.le) hnorm_a hnorm_b hnorm_ac
  have hidentity : ∑ i, a i * Real.log (a i / b i) =
      A * Real.log (A / B) + A * finiteKL (fun i => a i / A) (fun i => b i / B) := by
    simp only [finiteKL, Finset.mul_sum]
    calc
      ∑ i, a i * Real.log (a i / b i) =
          ∑ i, (a i * Real.log (A / B) +
            A * (a i / A * Real.log ((a i / A) / (b i / B)))) :=
        Finset.sum_congr rfl (fun i _ => fiber_logSum_identity (hAC i) hApos hBpos)
      _ = (∑ i, a i * Real.log (A / B)) +
          ∑ i, A * (a i / A * Real.log ((a i / A) / (b i / B))) :=
        Finset.sum_add_distrib
      _ = A * Real.log (A / B) +
          ∑ i, A * (a i / A * Real.log ((a i / A) / (b i / B))) := by
        rw [← Finset.sum_mul, hsum_a]
  rw [hidentity]
  have := mul_nonneg hApos.le hKL
  linarith


lemma finiteKL_marginalX_le {X Y : Type*} [Fintype X] [Fintype Y]
    (ν μ : X × Y → ℝ) (hν : ∀ z, 0 ≤ ν z) (hμ : ∀ z, 0 ≤ μ z)
    (hAC : FiniteAbsolutelyContinuous ν μ) :
    finiteKL (marginalX ν) (marginalX μ) ≤ finiteKL ν μ := by
  unfold finiteKL
  rw [Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro x hx
  exact aggregated_log_le_logSum (fun y => ν (x, y)) (fun y => μ (x, y))
    (marginalX ν x) (marginalX μ x) (fun y => hν (x, y)) (fun y => hμ (x, y))
    (fun y hy => hAC (x, y) hy) rfl rfl

lemma finiteKL_marginalY_le {X Y : Type*} [Fintype X] [Fintype Y]
    (ν μ : X × Y → ℝ) (hν : ∀ z, 0 ≤ ν z) (hμ : ∀ z, 0 ≤ μ z)
    (hAC : FiniteAbsolutelyContinuous ν μ) :
    finiteKL (marginalY ν) (marginalY μ) ≤ finiteKL ν μ := by
  calc
    finiteKL (marginalY ν) (marginalY μ) =
        ∑ y, marginalY ν y * Real.log (marginalY ν y / marginalY μ y) := rfl
    _ ≤ ∑ y, ∑ x, ν (x, y) * Real.log (ν (x, y) / μ (x, y)) := by
      apply Finset.sum_le_sum
      intro y hy
      exact aggregated_log_le_logSum (fun x => ν (x, y)) (fun x => μ (x, y))
        (marginalY ν y) (marginalY μ y) (fun x => hν (x, y)) (fun x => hμ (x, y))
        (fun x hx => hAC (x, y) hx) rfl rfl
    _ = finiteKL ν μ := by
      unfold finiteKL
      rw [Fintype.sum_prod_type]
      exact Finset.sum_comm

lemma finiteKL_projectX_le {U X Y : Type*} [Fintype U] [Fintype X] [Fintype Y]
    (P Q : U × (X × Y) → ℝ) (hP : ∀ z, 0 ≤ P z) (hQ : ∀ z, 0 ≤ Q z)
    (hAC : FiniteAbsolutelyContinuous P Q) :
    finiteKL (projectX P) (projectX Q) ≤ finiteKL P Q := by
  calc
    finiteKL (projectX P) (projectX Q) =
        ∑ u, ∑ x, projectX P (u, x) * Real.log (projectX P (u, x) / projectX Q (u, x)) := by
      unfold finiteKL
      rw [Fintype.sum_prod_type]
    _ ≤ ∑ u, ∑ x, ∑ y, P (u, (x, y)) * Real.log (P (u, (x, y)) / Q (u, (x, y))) := by
      apply Finset.sum_le_sum
      intro u hu
      apply Finset.sum_le_sum
      intro x hx
      exact aggregated_log_le_logSum (fun y => P (u, (x, y))) (fun y => Q (u, (x, y)))
        (projectX P (u, x)) (projectX Q (u, x)) (fun y => hP (u, (x, y)))
        (fun y => hQ (u, (x, y))) (fun y hy => hAC (u, (x, y)) hy) rfl rfl
    _ = finiteKL P Q := by
      unfold finiteKL
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro u hu
      rw [Fintype.sum_prod_type]

lemma finiteKL_projectY_le {U X Y : Type*} [Fintype U] [Fintype X] [Fintype Y]
    (P Q : U × (X × Y) → ℝ) (hP : ∀ z, 0 ≤ P z) (hQ : ∀ z, 0 ≤ Q z)
    (hAC : FiniteAbsolutelyContinuous P Q) :
    finiteKL (projectY P) (projectY Q) ≤ finiteKL P Q := by
  calc
    finiteKL (projectY P) (projectY Q) =
        ∑ u, ∑ y, projectY P (u, y) * Real.log (projectY P (u, y) / projectY Q (u, y)) := by
      unfold finiteKL
      rw [Fintype.sum_prod_type]
    _ ≤ ∑ u, ∑ y, ∑ x, P (u, (x, y)) * Real.log (P (u, (x, y)) / Q (u, (x, y))) := by
      apply Finset.sum_le_sum
      intro u hu
      apply Finset.sum_le_sum
      intro y hy
      exact aggregated_log_le_logSum (fun x => P (u, (x, y))) (fun x => Q (u, (x, y)))
        (projectY P (u, y)) (projectY Q (u, y)) (fun x => hP (u, (x, y)))
        (fun x => hQ (u, (x, y))) (fun x hx => hAC (u, (x, y)) hx) rfl rfl
    _ = finiteKL P Q := by
      unfold finiteKL
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro u hu
      rw [Fintype.sum_prod_type, Finset.sum_comm]


/-- The product of the two actual marginals of a finite joint mass function. -/
def independentReference {U Z : Type*} [Fintype U] [Fintype Z]
    (P : U × Z → ℝ) : U × Z → ℝ :=
  fun uz => marginalX P uz.1 * marginalY P uz.2

lemma independentReference_nonneg {U Z : Type*} [Fintype U] [Fintype Z]
    (P : U × Z → ℝ) (hP : ∀ uz, 0 ≤ P uz) :
    ∀ uz, 0 ≤ independentReference P uz := by
  intro uz
  exact mul_nonneg (Finset.sum_nonneg (fun z _ => hP (uz.1, z)))
    (Finset.sum_nonneg (fun u _ => hP (u, uz.2)))

lemma independentReference_mass {U Z : Type*} [Fintype U] [Fintype Z]
    (P : U × Z → ℝ) (hP : ∑ uz, P uz = 1) :
    ∑ uz, independentReference P uz = 1 := by
  calc
    ∑ uz, independentReference P uz = ∑ u, marginalX P u * ∑ z, marginalY P z := by
      simp only [independentReference, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro u hu
      exact (Finset.mul_sum _ _ _).symm
    _ = ∑ u, marginalX P u := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [sum_marginalY, hP, mul_one]
    _ = 1 := by rw [sum_marginalX, hP]

lemma finiteMutualInformation_nonneg {U Z : Type*} [Fintype U] [Fintype Z]
    (P : U × Z → ℝ) (hP : IsFiniteProbability P) :
    0 ≤ finiteMutualInformation P := by
  have hac : FiniteAbsolutelyContinuous P (independentReference P) := by
    intro uz hzero
    change marginalX P uz.1 * marginalY P uz.2 = 0 at hzero
    rcases mul_eq_zero.mp hzero with hu | hz
    · exact (Finset.sum_eq_zero_iff_of_nonneg
        (fun z _ => hP.1 (uz.1, z))).mp hu uz.2 (Finset.mem_univ _)
    · exact (Finset.sum_eq_zero_iff_of_nonneg
        (fun u _ => hP.1 (u, uz.2))).mp hz uz.1 (Finset.mem_univ _)
  exact finiteKL_nonneg hP.1 (independentReference_nonneg P hP.1) hP.2
    (independentReference_mass P hP.2) hac

lemma marginalX_projectX {U X Y : Type*} [Fintype U] [Fintype X] [Fintype Y]
    (P : U × (X × Y) → ℝ) (u : U) :
    marginalX (projectX P) u = marginalX P u := by
  unfold marginalX projectX
  rw [Fintype.sum_prod_type]

lemma marginalY_projectX {U X Y : Type*} [Fintype U] [Fintype X] [Fintype Y]
    (P : U × (X × Y) → ℝ) (x : X) :
    marginalY (projectX P) x = ∑ y, marginalY P (x, y) := by
  unfold marginalY projectX
  exact Finset.sum_comm

lemma marginalX_projectY {U X Y : Type*} [Fintype U] [Fintype X] [Fintype Y]
    (P : U × (X × Y) → ℝ) (u : U) :
    marginalX (projectY P) u = marginalX P u := by
  unfold marginalX projectY
  rw [Fintype.sum_prod_type]
  exact Finset.sum_comm

lemma marginalY_projectY {U X Y : Type*} [Fintype U] [Fintype X] [Fintype Y]
    (P : U × (X × Y) → ℝ) (y : Y) :
    marginalY (projectY P) y = ∑ x, marginalY P (x, y) := by
  unfold marginalY projectY
  exact Finset.sum_comm

lemma independentReference_projectX {U X Y : Type*} [Fintype U] [Fintype X] [Fintype Y]
    (P : U × (X × Y) → ℝ) :
    projectX (independentReference P) = independentReference (projectX P) := by
  funext ⟨u, x⟩
  change (∑ y, marginalX P u * marginalY P (x, y)) =
    marginalX (projectX P) u * marginalY (projectX P) x
  rw [← Finset.mul_sum, marginalX_projectX, marginalY_projectX]

lemma independentReference_projectY {U X Y : Type*} [Fintype U] [Fintype X] [Fintype Y]
    (P : U × (X × Y) → ℝ) :
    projectY (independentReference P) = independentReference (projectY P) := by
  funext ⟨u, y⟩
  change (∑ x, marginalX P u * marginalY P (x, y)) =
    marginalX (projectY P) u * marginalY (projectY P) y
  rw [← Finset.mul_sum, marginalX_projectY, marginalY_projectY]

lemma finiteMutualInformation_projectX_le {U X Y : Type*} [Fintype U] [Fintype X] [Fintype Y]
    (P : U × (X × Y) → ℝ) (hP : ∀ z, 0 ≤ P z) :
    finiteMutualInformation (projectX P) ≤ finiteMutualInformation P := by
  unfold finiteMutualInformation
  change finiteKL (projectX P) (independentReference (projectX P)) ≤
    finiteKL P (independentReference P)
  rw [← independentReference_projectX]
  have hac : FiniteAbsolutelyContinuous P (independentReference P) := by
    intro uz hzero
    change marginalX P uz.1 * marginalY P uz.2 = 0 at hzero
    rcases mul_eq_zero.mp hzero with hu | hz
    · exact (Finset.sum_eq_zero_iff_of_nonneg
        (fun z _ => hP (uz.1, z))).mp hu uz.2 (Finset.mem_univ _)
    · exact (Finset.sum_eq_zero_iff_of_nonneg
        (fun u _ => hP (u, uz.2))).mp hz uz.1 (Finset.mem_univ _)
  exact finiteKL_projectX_le P (independentReference P) hP
    (independentReference_nonneg P hP) hac

lemma finiteMutualInformation_projectY_le {U X Y : Type*} [Fintype U] [Fintype X] [Fintype Y]
    (P : U × (X × Y) → ℝ) (hP : ∀ z, 0 ≤ P z) :
    finiteMutualInformation (projectY P) ≤ finiteMutualInformation P := by
  unfold finiteMutualInformation
  change finiteKL (projectY P) (independentReference (projectY P)) ≤
    finiteKL P (independentReference P)
  rw [← independentReference_projectY]
  have hac : FiniteAbsolutelyContinuous P (independentReference P) := by
    intro uz hzero
    change marginalX P uz.1 * marginalY P uz.2 = 0 at hzero
    rcases mul_eq_zero.mp hzero with hu | hz
    · exact (Finset.sum_eq_zero_iff_of_nonneg
        (fun z _ => hP (uz.1, z))).mp hu uz.2 (Finset.mem_univ _)
    · exact (Finset.sum_eq_zero_iff_of_nonneg
        (fun u _ => hP (u, uz.2))).mp hz uz.1 (Finset.mem_univ _)
  exact finiteKL_projectY_le P (independentReference P) hP
    (independentReference_nonneg P hP) hac


lemma nair_gap_lower_bound {p A B : ℝ} (hp : 1 ≤ p) (hBA : B ≤ A) :
    A ≤ p * A - (p - 1) * B := by
  have hcorrect := mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hBA)
  nlinarith

lemma nair_gap_pos {p A B : ℝ} (hp : 1 ≤ p) (hA : 0 < A) (hBA : B ≤ A) :
    0 < p * A - (p - 1) * B := by
  have hcorrect := mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hBA)
  nlinarith

/-- The priced denominator in Nair's relative-entropy functional. -/
def nairRelativeDenominator {X Y : Type*} [Fintype X] [Fintype Y]
    (ν μ : X × Y → ℝ) (p : ℝ) : ℝ :=
  p * finiteKL ν μ - (p - 1) * finiteKL (marginalX ν) (marginalX μ)

/-- The priced denominator for a finite auxiliary law. -/
def nairAuxiliaryDenominator {U X Y : Type*} [Fintype U] [Fintype X] [Fintype Y]
    (P : U × (X × Y) → ℝ) (p : ℝ) : ℝ :=
  p * finiteMutualInformation P - (p - 1) * finiteMutualInformation (projectX P)

lemma nairRelativeDenominator_pos {X Y : Type*} [Fintype X] [Fintype Y]
    (ν μ : X × Y → ℝ) (p : ℝ) (hp : 1 ≤ p)
    (hν : ∀ z, 0 ≤ ν z) (hμ : ∀ z, 0 ≤ μ z)
    (hAC : FiniteAbsolutelyContinuous ν μ) (hD : 0 < finiteKL ν μ) :
    0 < nairRelativeDenominator ν μ p := by
  simpa [nairRelativeDenominator] using
    nair_gap_pos hp hD (finiteKL_marginalX_le ν μ hν hμ hAC)

lemma nairRelativeDenominator_nonneg {X Y : Type*} [Fintype X] [Fintype Y]
    (ν μ : X × Y → ℝ) (p : ℝ) (hp : 1 ≤ p)
    (hν : IsFiniteProbability ν) (hμ : IsFiniteProbability μ)
    (hAC : FiniteAbsolutelyContinuous ν μ) :
    0 ≤ nairRelativeDenominator ν μ p := by
  have hchain : finiteKL ν μ ≤ nairRelativeDenominator ν μ p := by
    simpa [nairRelativeDenominator] using nair_gap_lower_bound hp
      (finiteKL_marginalX_le ν μ hν.1 hμ.1 hAC)
  exact (finiteKL_nonneg hν.1 hμ.1 hν.2 hμ.2 hAC).trans hchain

/-- The relative-entropy denominator vanishes precisely at the trivial law.
This justifies excluding its undefined `0/0` ratio from `nairKSet`. -/
lemma nairRelativeDenominator_eq_zero_iff {X Y : Type*} [Fintype X] [Fintype Y]
    (ν μ : X × Y → ℝ) (p : ℝ) (hp : 1 ≤ p)
    (hν : IsFiniteProbability ν) (hμ : IsFiniteProbability μ)
    (hAC : FiniteAbsolutelyContinuous ν μ) :
    nairRelativeDenominator ν μ p = 0 ↔ ν = μ := by
  constructor
  · intro hzero
    have hchain : finiteKL ν μ ≤ nairRelativeDenominator ν μ p := by
      simpa [nairRelativeDenominator] using nair_gap_lower_bound hp
        (finiteKL_marginalX_le ν μ hν.1 hμ.1 hAC)
    have hD : finiteKL ν μ = 0 := by
      apply le_antisymm
      · simpa [hzero] using hchain
      · exact finiteKL_nonneg hν.1 hμ.1 hν.2 hμ.2 hAC
    exact (finiteKL_eq_zero_iff hν.1 hμ.1 hν.2 hμ.2 hAC).mp hD
  · rintro rfl
    simp [nairRelativeDenominator]

/-- Nair's `k_p`, restricted to ratios with positive denominator. The omitted
zero-denominator case is the trivial case `ν = μ`, after the KL marginalization
inequality; excluding it avoids the undefined `0/0` ratio. -/
def nairKSet {X Y : Type} [Fintype X] [Fintype Y]
    (μ : X × Y → ℝ) (p : ℝ) : Set ℝ :=
  {r | ∃ ν : X × Y → ℝ, IsFiniteProbability ν ∧
    FiniteAbsolutelyContinuous ν μ ∧ 0 < nairRelativeDenominator ν μ p ∧
    r = finiteKL (marginalY ν) (marginalY μ) / nairRelativeDenominator ν μ p}

/-- Nair's auxiliary-information ratio set. Every finite auxiliary alphabet in
`Type` is included, exactly as in the source's `I(U;X,Y) > 0` restriction. -/
def nairUSet {X Y : Type} [Fintype X] [Fintype Y]
    (μ : X × Y → ℝ) (p : ℝ) : Set ℝ :=
  {r | ∃ (U : Type) (_ : Fintype U) (P : U × (X × Y) → ℝ),
    IsFiniteProbability P ∧ marginalY P = μ ∧ 0 < finiteMutualInformation P ∧
    r = finiteMutualInformation (projectY P) / nairAuxiliaryDenominator P p}

/-- The finite relative-entropy characterization `k_p(X;Y)`. -/
def nairK {X Y : Type} [Fintype X] [Fintype Y]
    (μ : X × Y → ℝ) (p : ℝ) : ℝ := sSup (nairKSet μ p)

/-- The finite auxiliary-information characterization `u_p(X;Y)`. -/
def nairU {X Y : Type} [Fintype X] [Fintype Y]
    (μ : X × Y → ℝ) (p : ℝ) : ℝ := sSup (nairUSet μ p)

lemma projectX_isFiniteProbability {U X Y : Type*} [Fintype U] [Fintype X] [Fintype Y]
    {P : U × (X × Y) → ℝ} (hP : IsFiniteProbability P) :
    IsFiniteProbability (projectX P) := by
  refine ⟨fun ux => Finset.sum_nonneg (fun y _ => hP.1 (ux.1, (ux.2, y))), ?_⟩
  rw [Fintype.sum_prod_type]
  calc
    ∑ u, ∑ x, projectX P (u, x) = ∑ u, marginalX P u := by
      apply Finset.sum_congr rfl
      intro u hu
      exact marginalX_projectX P u
    _ = ∑ z, P z := sum_marginalX P
    _ = 1 := hP.2

lemma projectY_isFiniteProbability {U X Y : Type*} [Fintype U] [Fintype X] [Fintype Y]
    {P : U × (X × Y) → ℝ} (hP : IsFiniteProbability P) :
    IsFiniteProbability (projectY P) := by
  refine ⟨fun uy => Finset.sum_nonneg (fun x _ => hP.1 (uy.1, (x, uy.2))), ?_⟩
  rw [Fintype.sum_prod_type]
  calc
    ∑ u, ∑ y, projectY P (u, y) = ∑ u, marginalX P u := by
      apply Finset.sum_congr rfl
      intro u hu
      exact marginalX_projectY P u
    _ = ∑ z, P z := sum_marginalX P
    _ = 1 := hP.2

lemma nairAuxiliaryDenominator_pos {U X Y : Type*} [Fintype U] [Fintype X] [Fintype Y]
    (P : U × (X × Y) → ℝ) (p : ℝ) (hp : 1 ≤ p)
    (hP : IsFiniteProbability P) (hI : 0 < finiteMutualInformation P) :
    0 < nairAuxiliaryDenominator P p := by
  simpa [nairAuxiliaryDenominator] using
    nair_gap_pos hp hI (finiteMutualInformation_projectX_le P hP.1)

lemma nairAuxiliaryRatio_le_one {U X Y : Type*} [Fintype U] [Fintype X] [Fintype Y]
    (P : U × (X × Y) → ℝ) (p : ℝ) (hp : 1 ≤ p)
    (hP : IsFiniteProbability P) (hI : 0 < finiteMutualInformation P) :
    finiteMutualInformation (projectY P) / nairAuxiliaryDenominator P p ≤ 1 := by
  have hden := nairAuxiliaryDenominator_pos P p hp hP hI
  apply (div_le_one hden).2
  have hle : finiteMutualInformation P ≤ nairAuxiliaryDenominator P p := by
    simpa [nairAuxiliaryDenominator] using
      nair_gap_lower_bound hp (finiteMutualInformation_projectX_le P hP.1)
  exact (finiteMutualInformation_projectY_le P hP.1).trans hle

lemma bddAbove_nairUSet {X Y : Type} [Fintype X] [Fintype Y]
    (μ : X × Y → ℝ) (p : ℝ) (hp : 1 ≤ p) : BddAbove (nairUSet μ p) := by
  refine ⟨1, ?_⟩
  intro r hr
  rcases hr with ⟨U, hFin, P, hP, hbase, hI, rfl⟩
  exact nairAuxiliaryRatio_le_one P p hp hP hI

lemma nairU_nonneg {X Y : Type} [Fintype X] [Fintype Y]
    (μ : X × Y → ℝ) (p : ℝ) (hp : 1 ≤ p) : 0 ≤ nairU μ p := by
  unfold nairU
  by_cases hne : (nairUSet μ p).Nonempty
  · obtain ⟨r, hr⟩ := hne
    have hrnonneg : 0 ≤ r := by
      rcases hr with ⟨U, hFin, P, hP, hbase, hI, rfl⟩
      exact div_nonneg (finiteMutualInformation_nonneg (projectY P)
        (projectY_isFiniteProbability hP)) (nairAuxiliaryDenominator_pos P p hp hP hI).le
    exact hrnonneg.trans (le_csSup (bddAbove_nairUSet μ p hp) hr)
  · have hempty : nairUSet μ p = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    rw [hempty, Real.sSup_empty]


/-- Every ratio in Nair's relative-entropy ratio set is dominated by `u_p`.
The midpoint argument is the final supremum step of the source's perturbation. -/
lemma nairKSetRatio_le_nairU {X Y : Type} [Fintype X] [Fintype Y]
    (μ : X × Y → ℝ) (p : ℝ) (hp : 1 ≤ p)
    (hμ : IsFiniteProbability μ) (hμ_pos : ∀ z, 0 < μ z)
    {r : ℝ} (hr : r ∈ nairKSet μ p) : r ≤ nairU μ p := by
  rcases hr with ⟨ν, hν, hAC, hden, rfl⟩
  by_cases hr_nonpos : finiteKL (marginalY ν) (marginalY μ) /
      nairRelativeDenominator ν μ p ≤ 0
  · exact hr_nonpos.trans (nairU_nonneg μ p hp)
  have hr_pos : 0 < finiteKL (marginalY ν) (marginalY μ) /
      nairRelativeDenominator ν μ p := lt_of_not_ge hr_nonpos
  by_contra hnot
  have hur : nairU μ p < finiteKL (marginalY ν) (marginalY μ) /
      nairRelativeDenominator ν μ p := lt_of_not_ge hnot
  let l := (nairU μ p + finiteKL (marginalY ν) (marginalY μ) /
    nairRelativeDenominator ν μ p) / 2
  have hul : nairU μ p < l := by
    dsimp [l]
    linarith
  have hlr : l < finiteKL (marginalY ν) (marginalY μ) /
      nairRelativeDenominator ν μ p := by
    dsimp [l]
    linarith
  have hl_pos : 0 < l := by
    dsimp [l]
    have hUnonneg := nairU_nonneg μ p hp
    linarith
  have hd : 0 < finiteKL (marginalY ν) (marginalY μ) -
      l * nairRelativeDenominator ν μ p := sub_pos.mpr ((lt_div_iff₀ hden).mp hlr)
  obtain ⟨t, ht, ht₁, hscore, hnonneg, hmass⟩ :=
    nairAuxiliaryInformationScore_exists_pos ν μ l p hν.2 hμ.2 hν.1 hμ_pos
      (by simpa [nairRelativeDenominator] using hd)
  let Q := binaryAuxiliaryJoint ν μ t
  have hQ : IsFiniteProbability Q := ⟨hnonneg, hmass⟩
  have hI : 0 < finiteMutualInformation Q := by
    by_contra hI
    have hIzero : finiteMutualInformation Q = 0 :=
      le_antisymm (le_of_not_gt hI) (finiteMutualInformation_nonneg Q hQ)
    have hIYzero : finiteMutualInformation (projectY Q) = 0 := by
      apply le_antisymm
      · simpa [hIzero] using finiteMutualInformation_projectY_le Q hQ.1
      · exact finiteMutualInformation_nonneg (projectY Q) (projectY_isFiniteProbability hQ)
    have hIXzero : finiteMutualInformation (projectX Q) = 0 := by
      apply le_antisymm
      · simpa [hIzero] using finiteMutualInformation_projectX_le Q hQ.1
      · exact finiteMutualInformation_nonneg (projectX Q) (projectX_isFiniteProbability hQ)
    have hscorezero : nairAuxiliaryInformationScore ν μ l p t = 0 := by
      change finiteMutualInformation (projectY Q) -
        l * (p * finiteMutualInformation Q -
          (p - 1) * finiteMutualInformation (projectX Q)) = 0
      rw [hIzero, hIYzero, hIXzero]
      ring
    rw [hscorezero] at hscore
    exact (lt_irrefl 0) hscore
  have hdenQ := nairAuxiliaryDenominator_pos Q p hp hQ hI
  have hl_ratio : l < finiteMutualInformation (projectY Q) /
      nairAuxiliaryDenominator Q p := by
    apply (lt_div_iff₀ hdenQ).2
    change 0 < finiteMutualInformation (projectY Q) -
      l * (p * finiteMutualInformation Q -
        (p - 1) * finiteMutualInformation (projectX Q)) at hscore
    have hpositive := sub_pos.mp hscore
    simpa [nairAuxiliaryDenominator] using hpositive
  have hratio_le : finiteMutualInformation (projectY Q) /
      nairAuxiliaryDenominator Q p ≤ nairU μ p := by
    unfold nairU
    apply le_csSup (bddAbove_nairUSet μ p hp)
    have hbase : marginalY Q = μ := by
      funext z
      exact binaryAuxiliaryJoint_marginalY ν μ t ht₁.ne z
    exact ⟨Bool, inferInstance, Q, hQ, hbase, hI, rfl⟩
  exact (not_lt_of_ge hratio_le) (hul.trans hl_ratio)

/-- **Nair's local-to-auxiliary comparison.** For `1 ≤ p` and a strictly
positive finite probability law `μ`, the relative-entropy supremum is bounded by
the auxiliary-information supremum. -/
theorem nairK_le_nairU {X Y : Type} [Fintype X] [Fintype Y]
    (μ : X × Y → ℝ) (p : ℝ) (hp : 1 ≤ p)
    (hμ : IsFiniteProbability μ) (hμ_pos : ∀ z, 0 < μ z) :
    nairK μ p ≤ nairU μ p := by
  by_cases hk : (nairKSet μ p).Nonempty
  · unfold nairK
    apply csSup_le hk
    intro r hr
    exact nairKSetRatio_le_nairU μ p hp hμ hμ_pos hr
  · have hempty : nairKSet μ p = ∅ := Set.not_nonempty_iff_eq_empty.mp hk
    have hkzero : nairK μ p = 0 := by simp [nairK, hempty, Real.sSup_empty]
    rw [hkzero]
    exact nairU_nonneg μ p hp

end
end GaussianZ.Hypercontractivity

#print axioms GaussianZ.Hypercontractivity.nairKSetRatio_le_nairU
#print axioms GaussianZ.Hypercontractivity.nairK_le_nairU

#print axioms GaussianZ.Hypercontractivity.finiteMutualInformation_nonneg
#print axioms GaussianZ.Hypercontractivity.finiteMutualInformation_projectX_le
#print axioms GaussianZ.Hypercontractivity.finiteMutualInformation_projectY_le

#print axioms GaussianZ.Hypercontractivity.finiteKL_nonneg
#print axioms GaussianZ.Hypercontractivity.aggregated_log_le_logSum
