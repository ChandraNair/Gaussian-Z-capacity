/-
# The Kullback--Leibler chain rules used by the rewrite

This file collects, in a self-contained module over Mathlib only, the measure-theoretic
identities for `klDiv` that components 2 and 5 of the manuscript use:

* invariance under a measurable equivalence (`klDiv_map_equiv`), in particular under an
  invertible linear map or an orthogonal rotation;
* splitting of relative entropy for products (`klDiv_prod_eq_add`);
* the chain rule with a product reference (mutual information plus marginal divergences),
  `klDiv_joint_prod_eq_add`, and its one-reference corollary `klDiv_joint_prod_marginal`;
* kernel/conditional forms: the averaged conditional KL identity
  `klDiv_compProd_same_left_eq_lintegral`, its real form and the expected-divergence identity
  `average_klDiv_eq_joint_mi_add_marginal`.

These statements are the same measure-theoretic chain rules used in the Gaussian-Z proof
(`GaussianZ.V11.RelativeEntropy`); they are restated here as a dependency-free component of
the hypercontractivity rewrite.
-/
import Mathlib

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace GaussianZ.ITAKLChain

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Mutual information of a probability law on a product space, defined as the relative
entropy against the product of its marginals. -/
noncomputable def mutualInformation (P : Measure (X × Y)) : ℝ≥0∞ :=
  klDiv P (P.fst.prod P.snd)

/-- Invariance of relative entropy under a measurable change of coordinates, by applying
data processing in both directions. -/
theorem klDiv_map_equiv {X' : Type*} [MeasurableSpace X']
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : X ≃ᵐ X') :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rw [Measure.map_map e.symm.measurable e.measurable,
      Measure.map_map e.symm.measurable e.measurable] at h
  have he : e.symm ∘ e = id := funext e.symm_apply_apply
  simpa [he] using h

/-- Relative entropy is invariant under an invertible linear isometry, in particular under an
orthogonal change of coordinates. -/
theorem klDiv_map_linearIsometryEquiv
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : E ≃ₗᵢ[ℝ] F) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν :=
  klDiv_map_equiv μ ν e.toMeasurableEquiv

/-- Relative entropy is invariant under an invertible continuous linear map (an invertible
linear map between finite-dimensional spaces is automatically continuous). -/
theorem klDiv_map_continuousLinearEquiv
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : E ≃L[ℝ] F) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  let e' : E ≃ᵐ F :=
    { toEquiv := e.toEquiv
      measurable_toFun := e.continuous.measurable
      measurable_invFun := e.symm.continuous.measurable }
  exact klDiv_map_equiv μ ν e'

/-- Relative entropy is unchanged when the two coordinates of both joint distributions are
interchanged. -/
theorem klDiv_map_swap (μ ν : Measure (X × Y)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv (μ.map Prod.swap) (ν.map Prod.swap) = klDiv μ ν := by
  exact klDiv_map_equiv μ ν (MeasurableEquiv.prodComm : X × Y ≃ᵐ Y × X)

/-- Joint relative entropy against `P.fst ⊗ γ` splits into mutual information and the
divergence of the second marginal. -/
theorem klDiv_joint_prod_marginal [StandardBorelSpace X] [Nonempty X]
    (P : Measure (X × Y)) [IsProbabilityMeasure P]
    (γ : Measure Y) [IsProbabilityMeasure γ] :
    klDiv P (P.fst.prod γ) = mutualInformation P + klDiv P.snd γ := by
  let κ := (P.map Prod.swap).condKernel
  have hdis : P.snd.compProd κ = P.map Prod.swap := by
    simpa [κ] using (Measure.disintegrate (P.map Prod.swap) (P.map Prod.swap).condKernel)
  have hchain := klDiv_compProd_eq_add P.snd γ κ (Kernel.const Y P.fst)
  rw [hdis, Measure.compProd_const, Measure.compProd_const] at hchain
  rw [← Measure.prod_swap (μ := P.fst) (ν := γ),
      ← Measure.prod_swap (μ := P.fst) (ν := P.snd),
      klDiv_map_swap, klDiv_map_swap] at hchain
  exact hchain.trans (add_comm _ _)

/-- Finite-real form of `klDiv_joint_prod_marginal`. -/
theorem klDiv_joint_prod_marginal_real [StandardBorelSpace X] [Nonempty X]
    (P : Measure (X × Y)) [IsProbabilityMeasure P]
    (γ : Measure Y) [IsProbabilityMeasure γ]
    (h : klDiv P (P.fst.prod γ) ≠ ⊤) :
    (klDiv P (P.fst.prod γ)).toReal =
      (mutualInformation P).toReal + (klDiv P.snd γ).toReal := by
  have hh := klDiv_joint_prod_marginal P γ
  rw [hh] at h ⊢
  rw [ENNReal.add_ne_top] at h
  exact ENNReal.toReal_add h.1 h.2

/-- Full decomposition of the divergence of a joint law against a product reference:
mutual information plus both marginal divergences. -/
theorem klDiv_joint_prod_eq_add [StandardBorelSpace X] [Nonempty X]
    [StandardBorelSpace Y] [Nonempty Y]
    (P : Measure (X × Y)) [IsProbabilityMeasure P]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Measure Y) [IsProbabilityMeasure ν] :
    klDiv P (μ.prod ν) =
      mutualInformation P + klDiv P.fst μ + klDiv P.snd ν := by
  let κ := P.condKernel
  have hdis : P.fst.compProd κ = P := Measure.disintegrate _ _
  have h := klDiv_compProd_eq_add P.fst μ κ (Kernel.const X ν)
  rw [hdis, Measure.compProd_const, Measure.compProd_const,
    klDiv_joint_prod_marginal P ν] at h
  rw [h]
  ac_rfl

/-- Relative entropy of products of independent probability distributions. -/
theorem klDiv_prod_eq_add
    (μ μ' : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (ν ν' : Measure Y) [IsProbabilityMeasure ν] [IsProbabilityMeasure ν'] :
    klDiv (μ.prod ν) (μ'.prod ν') = klDiv μ μ' + klDiv ν ν' := by
  have h := klDiv_compProd_eq_add μ μ' (Kernel.const X ν) (Kernel.const X ν')
  simp only [Measure.compProd_const] at h
  have h₂ := klDiv_compProd_left ν ν' (Kernel.const Y μ)
  simp only [Measure.compProd_const] at h₂
  rw [← Measure.prod_swap (μ := μ) (ν := ν),
      ← Measure.prod_swap (μ := μ) (ν := ν'), klDiv_map_swap] at h₂
  rw [h, ← h₂]

section KernelKL

variable [MeasurableSpace.CountableOrCountablyGenerated X Y]
variable (κ η : Kernel X Y)

/-- A jointly measurable expression for the KL integrand of two kernels. -/
lemma measurable_kernel_klFun :
    Measurable (fun p : X × Y => ENNReal.ofReal
      (klFun (κ.rnDeriv η p.1 p.2).toReal)) := by
  exact ENNReal.measurable_ofReal.comp
    (measurable_klFun.comp (ENNReal.measurable_toReal.comp (κ.measurable_rnDeriv η)))

variable [IsMarkovKernel κ] [IsMarkovKernel η]

/-- An expression for the KL of each kernel section, using jointly measurable kernel
Radon--Nikodym derivatives. -/
lemma klDiv_kernel_eq_lintegral (a : X) (h : κ a ≪ η a) :
    klDiv (κ a) (η a) =
      ∫⁻ y, ENNReal.ofReal (klFun (κ.rnDeriv η a y).toReal) ∂η a := by
  rw [klDiv_eq_lintegral_klFun_of_ac h]
  apply lintegral_congr_ae
  filter_upwards [κ.rnDeriv_eq_rnDeriv_measure (η := η) (a := a)] with y hy
  rw [hy]

/-- The conditional KL divergence is measurable on the conditioning space. -/
theorem measurable_klDiv_kernel : Measurable (fun x => klDiv (κ x) (η x)) := by
  classical
  have heq : (fun x => klDiv (κ x) (η x)) =
      Set.piecewise {x | κ x ≪ η x}
        (fun x => ∫⁻ y, ENNReal.ofReal (klFun (κ.rnDeriv η x y).toReal) ∂η x)
        (fun _ => ⊤) := by
    funext x
    by_cases h : κ x ≪ η x
    · simpa [Set.piecewise, h] using klDiv_kernel_eq_lintegral κ η x h
    · simp [Set.piecewise, h]
  rw [heq]
  exact (Measurable.lintegral_kernel_prod_right' (κ := η)
    (measurable_kernel_klFun κ η)).piecewise
      (Kernel.measurableSet_absolutelyContinuous κ η) measurable_const

/-- The relative entropy of composition-products with the same first marginal is the
average conditional relative entropy. -/
theorem klDiv_compProd_same_left_eq_lintegral
    (μ : Measure X) [IsFiniteMeasure μ] :
    klDiv (μ.compProd κ) (μ.compProd η) =
      ∫⁻ x, klDiv (κ x) (η x) ∂μ := by
  by_cases h : μ.compProd κ ≪ μ.compProd η
  · have hae : ∀ᵐ x ∂μ, κ x ≪ η x :=
      Measure.absolutelyContinuous_compProd_right_iff.mp h
    have hk : κ =ᵐ[μ] η.withDensity (κ.rnDeriv η) := by
      filter_upwards [hae] with x hx using (Kernel.withDensity_rnDeriv_eq hx).symm
    have hj : μ.compProd κ =
        (μ.compProd η).withDensity (fun p => κ.rnDeriv η p.1 p.2) := by
      rw [Measure.compProd_congr hk, Measure.compProd_withDensity (κ.measurable_rnDeriv η)]
    have hr : (μ.compProd κ).rnDeriv (μ.compProd η) =ᵐ[μ.compProd η]
        (fun p => κ.rnDeriv η p.1 p.2) := by
      rw [hj]
      exact Measure.rnDeriv_withDensity _ (κ.measurable_rnDeriv η)
    rw [klDiv_eq_lintegral_klFun_of_ac h]
    calc
      _ = ∫⁻ p, ENNReal.ofReal (klFun (κ.rnDeriv η p.1 p.2).toReal) ∂μ.compProd η := by
        apply lintegral_congr_ae
        filter_upwards [hr] with p hp
        rw [hp]
      _ = ∫⁻ x, ∫⁻ y, ENNReal.ofReal (klFun (κ.rnDeriv η x y).toReal) ∂η x ∂μ := by
        rw [Measure.lintegral_compProd (measurable_kernel_klFun κ η)]
      _ = ∫⁻ x, klDiv (κ x) (η x) ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [hae] with x hx using (klDiv_kernel_eq_lintegral κ η x hx).symm
  · rw [klDiv_of_not_ac h, eq_comm]
    apply lintegral_eq_top_of_measure_eq_top_ne_zero
      (measurable_klDiv_kernel κ η).aemeasurable
    have hbad : μ {x | ¬ κ x ≪ η x} ≠ 0 := by
      intro hz
      exact h (Measure.absolutelyContinuous_compProd_right_iff.mpr (ae_iff.mpr hz))
    intro hzero
    apply hbad
    apply measure_mono_null _ hzero
    intro x hx
    exact klDiv_of_not_ac hx

/-- Integral form of the conditional KL chain rule, without finiteness assumptions. -/
theorem klDiv_compProd_eq_add_lintegral
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv (μ.compProd κ) (ν.compProd η) =
      klDiv μ ν + ∫⁻ x, klDiv (κ x) (η x) ∂μ := by
  rw [klDiv_compProd_eq_add, klDiv_compProd_same_left_eq_lintegral]

/-- Bochner-integral form of the averaged conditional divergence, for finite joint
relative entropy. -/
theorem klDiv_compProd_same_left_eq_integral_real
    (μ : Measure X) [IsFiniteMeasure μ]
    (h : klDiv (μ.compProd κ) (μ.compProd η) ≠ ⊤) :
    (klDiv (μ.compProd κ) (μ.compProd η)).toReal =
      ∫ x, (klDiv (κ x) (η x)).toReal ∂μ := by
  rw [klDiv_compProd_same_left_eq_lintegral] at h ⊢
  exact (integral_toReal (measurable_klDiv_kernel κ η).aemeasurable
    (ae_lt_top (measurable_klDiv_kernel κ η) h)).symm

/-- If joint relative entropy is finite, the conditional KLs are integrable. -/
theorem integrable_klDiv_kernel_real
    (μ : Measure X) [IsFiniteMeasure μ]
    (h : klDiv (μ.compProd κ) (μ.compProd η) ≠ ⊤) :
    Integrable (fun x => (klDiv (κ x) (η x)).toReal) μ := by
  rw [klDiv_compProd_same_left_eq_lintegral] at h
  exact integrable_toReal_of_lintegral_ne_top (measurable_klDiv_kernel κ η).aemeasurable h

end KernelKL

/-- The expected conditional divergence against a fixed reference equals mutual information
plus the marginal divergence of the output. -/
theorem average_klDiv_eq_joint_mi_add_marginal
  [StandardBorelSpace X] [Nonempty X]
  [MeasurableSpace.CountableOrCountablyGenerated X Y]
  (ν : Measure X) [IsProbabilityMeasure ν]
  (κ : Kernel X Y) [IsMarkovKernel κ]
  (γ : Measure Y) [IsProbabilityMeasure γ] :
  (∫⁻ x, klDiv (κ x) γ ∂ν) =
    mutualInformation (ν.compProd κ) + klDiv (ν.compProd κ).snd γ := by
  have h := klDiv_compProd_same_left_eq_lintegral κ (Kernel.const X γ) ν
  rw [Measure.compProd_const] at h
  simp only [Kernel.const_apply] at h
  rw [← h]
  have h2 := klDiv_joint_prod_marginal (ν.compProd κ) γ
  simpa only [Measure.fst_compProd] using h2

end GaussianZ.ITAKLChain
