import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Relative entropy identities for the Gaussian Z proof

This module supplies measure-theoretic identities used in the divergence
reassembly and rotation argument.  The identities initially take values in
the extended nonnegative reals, so they are valid without assuming finiteness
of the relative entropies or mutual information.
-/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace GaussianZ.V11.RelativeEntropy

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Invariance of relative entropy under a measurable change of coordinates,
by applying data processing in both directions. -/
theorem klDiv_map_equiv (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : X ≃ᵐ Y) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rw [Measure.map_map e.symm.measurable e.measurable,
      Measure.map_map e.symm.measurable e.measurable] at h
  have he : e.symm ∘ e = id := funext e.symm_apply_apply
  simpa [he] using h

/-- Relative entropy is unchanged when the two coordinates of both joint
distributions are interchanged. -/
theorem klDiv_map_swap (μ ν : Measure (X × Y))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv (μ.map Prod.swap) (ν.map Prod.swap) = klDiv μ ν := by
  exact klDiv_map_equiv μ ν (MeasurableEquiv.prodComm : X × Y ≃ᵐ Y × X)

/-- Joint relative entropy with one marginal as part of the reference
distribution splits into mutual information and divergence of the other
marginal.

In the notation of the proof, this is the second expansion of the joint
relative entropy against `P_Q ⊗ γ`, used in equation (20).
A standard Borel space for the first coordinate ensures the existence of the
conditional distribution of that coordinate given the second coordinate. -/
theorem klDiv_joint_prod_marginal [StandardBorelSpace X] [Nonempty X]
    (P : Measure (X × Y)) [IsProbabilityMeasure P]
    (γ : Measure Y) [IsProbabilityMeasure γ] :
    klDiv P (P.fst.prod γ) =
      klDiv P (P.fst.prod P.snd) + klDiv P.snd γ := by
  let κ := (P.map Prod.swap).condKernel
  have hdis : P.snd.compProd κ = P.map Prod.swap := by
    simpa [κ] using (Measure.disintegrate (P.map Prod.swap) (P.map Prod.swap).condKernel)
  have hchain := klDiv_compProd_eq_add P.snd γ κ (Kernel.const Y P.fst)
  rw [hdis, Measure.compProd_const, Measure.compProd_const] at hchain
  rw [← Measure.prod_swap (μ := P.fst) (ν := γ),
      ← Measure.prod_swap (μ := P.fst) (ν := P.snd),
      klDiv_map_swap, klDiv_map_swap] at hchain
  exact hchain.trans (add_comm _ _)

/-- Finite-real form of the preceding identity.  Finiteness is made explicit
to avoid interpreting an infinite divergence as zero using `ENNReal.toReal`. -/
theorem klDiv_joint_prod_marginal_real [StandardBorelSpace X] [Nonempty X]
    (P : Measure (X × Y)) [IsProbabilityMeasure P]
    (γ : Measure Y) [IsProbabilityMeasure γ]
    (h : klDiv P (P.fst.prod γ) ≠ ⊤) :
    (klDiv P (P.fst.prod γ)).toReal =
      (klDiv P (P.fst.prod P.snd)).toReal + (klDiv P.snd γ).toReal := by
  have hh := klDiv_joint_prod_marginal P γ
  rw [hh] at h ⊢
  rw [ENNReal.add_ne_top] at h
  exact ENNReal.toReal_add h.1 h.2

/-- Full decomposition of the divergence of a joint distribution
against a product reference: mutual information plus both marginal KLs. -/
theorem klDiv_joint_prod_eq_add
    [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Y] [Nonempty Y]
    (P : Measure (X × Y)) [IsProbabilityMeasure P]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Measure Y) [IsProbabilityMeasure ν] :
    klDiv P (μ.prod ν) =
      klDiv P (P.fst.prod P.snd) + klDiv P.fst μ + klDiv P.snd ν := by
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

/-- An expression for the KL of each kernel section, using jointly
measurable kernel Radon–Nikodym derivatives. -/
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

/-- The relative entropy of composition-products with the same first
marginal is the average conditional relative entropy.  This integral variant
of the chain rule is valid under the countable generation condition used
by Mathlib's jointly measurable kernel Radon–Nikodym derivatives. -/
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

/-- Integral form of the conditional KL chain rule, without finiteness
assumptions on the relative entropies themselves. -/
theorem klDiv_compProd_eq_add_lintegral
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv (μ.compProd κ) (ν.compProd η) =
      klDiv μ ν + ∫⁻ x, klDiv (κ x) (η x) ∂μ := by
  rw [klDiv_compProd_eq_add, klDiv_compProd_same_left_eq_lintegral]

/-- Bochner-integral form of the averaged conditional divergence, for
finite joint relative entropy. -/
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

/-- The two expansions from equation (20) of the proof identify the expected
conditional divergence to a common reference measure with the sum of mutual
information and marginal divergence. -/
theorem average_klDiv_eq_joint_mi_add_marginal
    [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace.CountableOrCountablyGenerated X Y]
    (ν : Measure X) [IsProbabilityMeasure ν]
    (κ : Kernel X Y) [IsMarkovKernel κ]
    (γ : Measure Y) [IsProbabilityMeasure γ] :
    (∫⁻ x, klDiv (κ x) γ ∂ν) =
      klDiv (ν.compProd κ) (ν.prod (ν.compProd κ).snd) +
      klDiv (ν.compProd κ).snd γ := by
  have h := klDiv_compProd_same_left_eq_lintegral κ (Kernel.const X γ) ν
  rw [Measure.compProd_const] at h
  simp only [Kernel.const_apply] at h
  rw [← h]
  simpa only [Measure.fst_compProd] using klDiv_joint_prod_marginal (ν.compProd κ) γ


/-- Exact KL comparison with exponential tilting.  The real-valued equality
requires finite original KL and integrability of the score under the numerator
measure, and exponential integrability under the original reference measure. -/
theorem klDiv_tilted_right_real
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (f : X → ℝ) (hKL : klDiv P Q ≠ ⊤)
    (hfP : Integrable f P) (hfQ : Integrable (fun x => Real.exp (f x)) Q) :
    (klDiv P (Q.tilted f)).toReal =
      (klDiv P Q).toReal - (∫ x, f x ∂P) +
        Real.log (∫ x, Real.exp (f x) ∂Q) := by
  obtain ⟨hAC, hint⟩ := klDiv_ne_top_iff.mp hKL
  let : IsProbabilityMeasure (Q.tilted f) := isProbabilityMeasure_tilted hfQ
  have hAC' : P ≪ Q.tilted f := hAC.trans (absolutelyContinuous_tilted hfQ)
  have hint' := integrable_llr_tilted_right hAC hfP hint hfQ
  rw [toReal_klDiv hAC' hint', toReal_klDiv hAC hint,
      integral_llr_tilted_right hAC hfP hfQ hint]
  simp only [probReal_univ]
  ring

/-- Gibbs variational lower bound on KL, as used in the information comparisons
of Part 2 and the subgaussian score estimate of Part 3. -/
theorem klDiv_variational_lower_bound
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (f : X → ℝ) (hKL : klDiv P Q ≠ ⊤)
    (hfP : Integrable f P) (hfQ : Integrable (fun x => Real.exp (f x)) Q) :
    (∫ x, f x ∂P) - Real.log (∫ x, Real.exp (f x) ∂Q) ≤
      (klDiv P Q).toReal := by
  have h := klDiv_tilted_right_real P Q f hKL hfP hfQ
  have hnonneg : 0 ≤ (klDiv P (Q.tilted f)).toReal := ENNReal.toReal_nonneg
  linarith

end GaussianZ.V11.RelativeEntropy
