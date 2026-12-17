import GaussianZ.Hypercontractivity.Perturbation

/-! Finite binary auxiliary laws used in Nair's hypercontractivity perturbation. -/

namespace GaussianZ.Hypercontractivity

open scoped BigOperators Topology
open Filter

noncomputable section

/-- Mutual information of a finite joint mass function, measured against the
product of its two marginals. -/
def finiteMutualInformation {U Z : Type*} [Fintype U] [Fintype Z]
    (P : U × Z → ℝ) : ℝ :=
  finiteKL P (fun uz => marginalX P uz.1 * marginalY P uz.2)

/-- The binary auxiliary joint law with branches `ν` and `mixtureTilde ν μ t`. -/
def binaryAuxiliaryJoint {α : Type*} [Fintype α]
    (ν μ : α → ℝ) (t : ℝ) : Bool × α → ℝ
  | (true, x) => t * ν x
  | (false, x) => (1 - t) * mixtureTilde ν μ t x

lemma binaryAuxiliaryJoint_marginalY {α : Type*} [Fintype α]
    (ν μ : α → ℝ) (t : ℝ) (ht : t ≠ 1) (x : α) :
    marginalY (binaryAuxiliaryJoint ν μ t) x = μ x := by
  simp only [marginalY, Fintype.sum_bool, binaryAuxiliaryJoint]
  dsimp [mixtureTilde]
  field_simp [sub_ne_zero.mpr ht.symm]
  ring

lemma binaryAuxiliaryJoint_marginalX_true {α : Type*} [Fintype α]
    (ν μ : α → ℝ) (t : ℝ) (hν : ∑ x, ν x = 1) :
    marginalX (binaryAuxiliaryJoint ν μ t) true = t := by
  simp [marginalX, binaryAuxiliaryJoint, ← Finset.mul_sum, hν]

lemma binaryAuxiliaryJoint_marginalX_false {α : Type*} [Fintype α]
    (ν μ : α → ℝ) (t : ℝ)
    (hν : ∑ x, ν x = 1) (hμ : ∑ x, μ x = 1) (ht : t ≠ 1) :
    marginalX (binaryAuxiliaryJoint ν μ t) false = 1 - t := by
  simp [marginalX, binaryAuxiliaryJoint, ← Finset.mul_sum,
    mixtureTilde_mass ν μ hν hμ t ht]

/-- The binary auxiliary mutual information is the weighted sum of the two
branch relative entropies against their common output marginal. -/
lemma auxiliaryMixtureScore_eq_finiteMutualInformation {α : Type*} [Fintype α]
    (ν μ : α → ℝ) (hν : ∑ x, ν x = 1) (hμ : ∑ x, μ x = 1)
    (t : ℝ) (ht₁ : t ≠ 1) :
    auxiliaryMixtureScore ν μ t = finiteMutualInformation (binaryAuxiliaryJoint ν μ t) := by
  by_cases ht₀ : t = 0
  · subst t
    unfold auxiliaryMixtureScore finiteMutualInformation finiteKL
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp [binaryAuxiliaryJoint, mixtureTilde_zero,
      binaryAuxiliaryJoint_marginalY ν μ 0 (by norm_num),
      binaryAuxiliaryJoint_marginalX_true ν μ 0 hν,
      binaryAuxiliaryJoint_marginalX_false ν μ 0 hν hμ (by norm_num)]
  unfold auxiliaryMixtureScore finiteMutualInformation finiteKL
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [binaryAuxiliaryJoint,
    binaryAuxiliaryJoint_marginalY ν μ t ht₁,
    binaryAuxiliaryJoint_marginalX_true ν μ t hν,
    binaryAuxiliaryJoint_marginalX_false ν μ t hν hμ ht₁]
  congr 1
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    rw [mul_div_mul_left _ _ ht₀, mul_assoc]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    rw [mul_div_mul_left _ _ (sub_ne_zero.mpr ht₁.symm), mul_assoc]



/-- A positive derivative at a root makes the function positive on a punctured
right neighborhood of the root. -/
lemma eventually_pos_right_of_hasDerivAt {f : ℝ → ℝ} {a : ℝ}
    (hf : HasDerivAt f a 0) (ha : 0 < a) (hfzero : f 0 = 0) :
    ∀ᶠ t in 𝓝[>] 0, 0 < f t := by
  have hmono : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 :=
    nhdsWithin_mono _ (fun _ ht => ne_of_gt ht)
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hf).mono_left hmono
  filter_upwards [hslope.eventually (eventually_gt_nhds ha), self_mem_nhdsWithin] with t hs ht
  exact pos_of_slope_pos ht hs hfzero

lemma binaryAuxiliaryJoint_eventually_nonneg {α : Type*} [Fintype α]
    (ν μ : α → ℝ) (hν : ∀ x, 0 ≤ ν x) (hμ : ∀ x, 0 < μ x) :
    ∀ᶠ t in 𝓝[>] 0, t < 1 → ∀ uz, 0 ≤ binaryAuxiliaryJoint ν μ t uz := by
  have htilde : ∀ᶠ t in 𝓝 0, ∀ x, 0 < mixtureTilde ν μ t x :=
    Filter.eventually_all.2 (fun x => by
      have hval : 0 < mixtureTilde ν μ 0 x := by simpa using hμ x
      exact (mixtureTilde_hasDerivAt ν μ x).continuousAt.eventually (eventually_gt_nhds hval))
  have hright : ∀ᶠ t in 𝓝[>] 0, ∀ x, 0 < mixtureTilde ν μ t x :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds htilde
  filter_upwards [hright, self_mem_nhdsWithin] with t hpt ht
  intro ht₁ ⟨b, x⟩
  change 0 < t at ht
  cases b
  · exact mul_nonneg (sub_nonneg.mpr ht₁.le) (hpt x).le
  · exact mul_nonneg ht.le (hν x)

lemma binaryAuxiliaryJoint_mass {α : Type*} [Fintype α]
    (ν μ : α → ℝ) (hμ : ∑ x, μ x = 1)
    (t : ℝ) (ht : t ≠ 1) : ∑ uz, binaryAuxiliaryJoint ν μ t uz = 1 := by
  calc
    ∑ uz, binaryAuxiliaryJoint ν μ t uz =
        ∑ x, marginalY (binaryAuxiliaryJoint ν μ t) x := (sum_marginalY _).symm
    _ = ∑ x, μ x := by
      apply Finset.sum_congr rfl
      intro x hx
      exact binaryAuxiliaryJoint_marginalY ν μ t ht x
    _ = 1 := hμ

/-- Project a joint law on `U × (X × Y)` to `U × X`. -/
def projectX {U X Y : Type*} [Fintype U] [Fintype X] [Fintype Y]
    (P : U × (X × Y) → ℝ) : U × X → ℝ :=
  fun ux => ∑ y, P (ux.1, (ux.2, y))

/-- Project a joint law on `U × (X × Y)` to `U × Y`. -/
def projectY {U X Y : Type*} [Fintype U] [Fintype X] [Fintype Y]
    (P : U × (X × Y) → ℝ) : U × Y → ℝ :=
  fun uy => ∑ x, P (uy.1, (x, uy.2))

lemma sum_mixtureTilde_snd {X Y : Type*} [Fintype X] [Fintype Y]
    (ν μ : X × Y → ℝ) (t : ℝ) (y : Y) :
    (∑ x, mixtureTilde ν μ t (x, y)) = mixtureTilde (marginalY ν) (marginalY μ) t y := by
  unfold mixtureTilde marginalY
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum]

lemma sum_mixtureTilde_fst {X Y : Type*} [Fintype X] [Fintype Y]
    (ν μ : X × Y → ℝ) (t : ℝ) (x : X) :
    (∑ y, mixtureTilde ν μ t (x, y)) = mixtureTilde (marginalX ν) (marginalX μ) t x := by
  unfold mixtureTilde marginalX
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum]

lemma projectY_binaryAuxiliaryJoint {X Y : Type*} [Fintype X] [Fintype Y]
    (ν μ : X × Y → ℝ) (t : ℝ) :
    projectY (binaryAuxiliaryJoint ν μ t) =
      binaryAuxiliaryJoint (marginalY ν) (marginalY μ) t := by
  funext ⟨b, y⟩
  cases b
  · simp only [projectY, binaryAuxiliaryJoint, ← Finset.mul_sum]
    rw [sum_mixtureTilde_snd]
  · simp [projectY, binaryAuxiliaryJoint, ← Finset.mul_sum, marginalY]

lemma projectX_binaryAuxiliaryJoint {X Y : Type*} [Fintype X] [Fintype Y]
    (ν μ : X × Y → ℝ) (t : ℝ) :
    projectX (binaryAuxiliaryJoint ν μ t) =
      binaryAuxiliaryJoint (marginalX ν) (marginalX μ) t := by
  funext ⟨b, x⟩
  cases b
  · simp only [projectX, binaryAuxiliaryJoint, ← Finset.mul_sum]
    rw [sum_mixtureTilde_fst]
  · simp [projectX, binaryAuxiliaryJoint, ← Finset.mul_sum, marginalX]

/-- Nair's perturbation, written with the actual mutual informations of the
binary auxiliary joint law and its two coordinate projections. -/
def nairAuxiliaryInformationScore {X Y : Type*} [Fintype X] [Fintype Y]
    (ν μ : X × Y → ℝ) (l p : ℝ) (t : ℝ) : ℝ :=
  finiteMutualInformation (projectY (binaryAuxiliaryJoint ν μ t)) -
    l * (p * finiteMutualInformation (binaryAuxiliaryJoint ν μ t) -
      (p - 1) * finiteMutualInformation (projectX (binaryAuxiliaryJoint ν μ t)))

lemma nairAuxiliaryInformationScore_eq {X Y : Type*} [Fintype X] [Fintype Y]
    (ν μ : X × Y → ℝ) (hν : ∑ z, ν z = 1) (hμ : ∑ z, μ z = 1)
    (l p t : ℝ) (ht : t ≠ 1) :
    nairAuxiliaryInformationScore ν μ l p t = nairAuxiliaryScore ν μ l p t := by
  unfold nairAuxiliaryInformationScore nairAuxiliaryScore
  rw [projectY_binaryAuxiliaryJoint, projectX_binaryAuxiliaryJoint,
    auxiliaryMixtureScore_eq_finiteMutualInformation _ _ (by rw [sum_marginalY, hν])
      (by rw [sum_marginalY, hμ]) t ht,
    auxiliaryMixtureScore_eq_finiteMutualInformation ν μ hν hμ t ht,
    auxiliaryMixtureScore_eq_finiteMutualInformation _ _ (by rw [sum_marginalX, hν])
      (by rw [sum_marginalX, hμ]) t ht]

/-- The exact derivative of `I(U_t;Y) - λ * (p * I(U_t;X,Y) -
(p - 1) * I(U_t;X))` at the base law. -/
theorem nairAuxiliaryInformationScore_hasDerivAt {X Y : Type*} [Fintype X] [Fintype Y]
    (ν μ : X × Y → ℝ) (l p : ℝ)
    (hν : ∑ z, ν z = 1) (hμ : ∑ z, μ z = 1) (hpos : ∀ z, 0 < μ z) :
    HasDerivAt (nairAuxiliaryInformationScore ν μ l p)
      (finiteKL (marginalY ν) (marginalY μ) -
        l * (p * finiteKL ν μ - (p - 1) * finiteKL (marginalX ν) (marginalX μ))) 0 := by
  apply (nairAuxiliaryScore_hasDerivAt ν μ l p hν hμ hpos).congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds (show (0 : ℝ) ≠ 1 by norm_num)] with t ht
  exact nairAuxiliaryInformationScore_eq ν μ hν hμ l p t ht

@[simp] lemma nairAuxiliaryInformationScore_zero {X Y : Type*} [Fintype X] [Fintype Y]
    (ν μ : X × Y → ℝ) (hν : ∑ z, ν z = 1) (hμ : ∑ z, μ z = 1) (l p : ℝ) :
    nairAuxiliaryInformationScore ν μ l p 0 = 0 := by
  rw [nairAuxiliaryInformationScore_eq ν μ hν hμ l p 0 (by norm_num),
    nairAuxiliaryScore_zero]


/-- The local perturbation used by Nair: if the displayed first-order variation
is positive, a small binary auxiliary probability law has strictly positive
priced information. -/
theorem nairAuxiliaryInformationScore_exists_pos {X Y : Type*} [Fintype X] [Fintype Y]
    (ν μ : X × Y → ℝ) (l p : ℝ)
    (hν : ∑ z, ν z = 1) (hμ : ∑ z, μ z = 1)
    (hν_nonneg : ∀ z, 0 ≤ ν z) (hμ_pos : ∀ z, 0 < μ z)
    (hd : 0 < finiteKL (marginalY ν) (marginalY μ) -
      l * (p * finiteKL ν μ - (p - 1) * finiteKL (marginalX ν) (marginalX μ))) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ 0 < nairAuxiliaryInformationScore ν μ l p t ∧
      (∀ uz, 0 ≤ binaryAuxiliaryJoint ν μ t uz) ∧
      ∑ uz, binaryAuxiliaryJoint ν μ t uz = 1 := by
  have hderiv := nairAuxiliaryInformationScore_hasDerivAt ν μ l p hν hμ hμ_pos
  have hscore := eventually_pos_right_of_hasDerivAt hderiv hd
    (nairAuxiliaryInformationScore_zero ν μ hν hμ l p)
  have ht₁ : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have hnonneg := binaryAuxiliaryJoint_eventually_nonneg ν μ hν_nonneg hμ_pos
  have hevent : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < 1 ∧
      0 < nairAuxiliaryInformationScore ν μ l p t ∧
      ∀ uz, 0 ≤ binaryAuxiliaryJoint ν μ t uz := by
    filter_upwards [self_mem_nhdsWithin, ht₁, hscore, hnonneg] with t ht ht₁ hs hn
    exact ⟨ht, ht₁, hs, hn ht₁⟩
  obtain ⟨t, ht, ht₁, hs, hn⟩ := hevent.exists
  exact ⟨t, ht, ht₁, hs, hn, binaryAuxiliaryJoint_mass ν μ hμ t ht₁.ne⟩

end
end GaussianZ.Hypercontractivity
#print axioms GaussianZ.Hypercontractivity.binaryAuxiliaryJoint_eventually_nonneg
#print axioms GaussianZ.Hypercontractivity.binaryAuxiliaryJoint_mass
#print axioms GaussianZ.Hypercontractivity.nairAuxiliaryInformationScore_exists_pos
#print axioms GaussianZ.Hypercontractivity.nairAuxiliaryInformationScore_eq
#print axioms GaussianZ.Hypercontractivity.nairAuxiliaryInformationScore_hasDerivAt

#print axioms GaussianZ.Hypercontractivity.auxiliaryMixtureScore_eq_finiteMutualInformation
