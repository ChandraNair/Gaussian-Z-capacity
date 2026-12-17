import GaussianZ.SuperpositionInformation
import Mathlib.Probability.StrongLaw

/-!
# Information density for Gaussian input and arbitrary positive AWGN noise

This is a statement about the independent drawing ensemble.  It does not assign
a Gaussian law to any subsequently selected finite deterministic codebook.
-/

namespace GaussianZ.ResidualGaussian

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal NNReal

/-- Gaussian input/power `p` and actual additive Gaussian noise power `s`. -/
abbrev joint (p s : ℝ≥0) : Measure (ℝ × ℝ) :=
  GaussianZ.awgnJoint (gaussianReal 0 p) s

abbrev reference (p s : ℝ≥0) : Measure (ℝ × ℝ) :=
  (gaussianReal 0 p).prod (joint p s).snd

noncomputable def informationDensity (p s : ℝ≥0) : ℝ × ℝ → ℝ :=
  llr (joint p s) (reference p s)

lemma joint_eq_compProd (p s : ℝ≥0) :
    joint p s = (gaussianReal 0 p) ⊗ₘ GaussianZ.awgnKernel s :=
  (GaussianZ.compProd_awgnKernel (gaussianReal 0 p) s).symm

lemma joint_absolutelyContinuous_reference (p s : ℝ≥0) (hs : s ≠ 0) :
    joint p s ≪ reference p s := by
  exact GaussianZ.awgnJoint_absolutelyContinuous_prod_marginals
    (gaussianReal 0 p) hs

lemma jointMutualInformation_ne_top (p s : ℝ≥0) (hs : s ≠ 0) :
    GaussianZ.jointMutualInformation (joint p s) ≠ ∞ := by
  rw [GaussianZ.SuperpositionInformation.jointMutualInformation_awgnJoint_gaussian_eq_unit
    p s hs]
  exact GaussianZ.InformationApproximation.jointMutualInformation_awgnJoint_gaussian_ne_top _

lemma integrable_informationDensity (p s : ℝ≥0) (hs : s ≠ 0) :
    Integrable (informationDensity p s) (joint p s) := by
  have hfin : GaussianZ.jointMutualInformation (joint p s) ≠ ∞ :=
    jointMutualInformation_ne_top p s hs
  have hac := joint_absolutelyContinuous_reference p s hs
  have hfst : (joint p s).map Prod.fst = gaussianReal 0 p := by
    change (GaussianZ.awgnJoint (gaussianReal 0 p) s).fst = _
    rw [← GaussianZ.compProd_awgnKernel (gaussianReal 0 p) s]
    exact Measure.fst_compProd _ _
  have hEq : GaussianZ.jointMutualInformation (joint p s) =
      klDiv (joint p s) (reference p s) := by
    rw [GaussianZ.jointMutualInformation, hfst]
    rfl
  have htop : klDiv (joint p s) (reference p s) ≠ ∞ := by rwa [← hEq]
  exact (klDiv_ne_top_iff.mp htop).2

lemma integral_informationDensity (p s : ℝ≥0) (hs : s ≠ 0) :
    (∫ q, informationDensity p s q ∂joint p s) =
      (1 / 2 : ℝ) * Real.log (1 + (p : ℝ) / (s : ℝ)) := by
  have hac := joint_absolutelyContinuous_reference p s hs
  have hint := integrable_informationDensity p s hs
  have hfst : (joint p s).map Prod.fst = gaussianReal 0 p := by
    change (GaussianZ.awgnJoint (gaussianReal 0 p) s).fst = _
    rw [← GaussianZ.compProd_awgnKernel (gaussianReal 0 p) s]
    exact Measure.fst_compProd _ _
  have hEq : GaussianZ.jointMutualInformation (joint p s) =
      klDiv (joint p s) (reference p s) := by
    rw [GaussianZ.jointMutualInformation, hfst]
    rfl
  have hmi := GaussianZ.SuperpositionInformation.toReal_jointMutualInformation_awgnJoint_gaussian_nonzeroNoise
    p s hs
  rw [hEq, InformationTheory.toReal_klDiv hac hint] at hmi
  change (∫ q, llr (joint p s) (reference p s) q ∂joint p s) = _
  simpa using hmi

lemma measurable_informationDensity (p s : ℝ≥0) :
    Measurable (informationDensity p s) := measurable_llr _ _

/-- Actual infinite-iid information-density strong law at nondegenerate noise. -/
lemma ae_tendsto_average_informationDensity (p s : ℝ≥0) (hs : s ≠ 0) :
    let μ : Measure (ℕ → ℝ × ℝ) := Measure.infinitePi (fun _ ↦ joint p s)
    ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ ↦ (∑ i ∈ Finset.range n, informationDensity p s (ω i)) / (n : ℝ))
      atTop (nhds ((1 / 2 : ℝ) * Real.log (1 + (p : ℝ) / (s : ℝ)))) := by
  let μ : Measure (ℕ → ℝ × ℝ) := Measure.infinitePi (fun _ ↦ joint p s)
  let X : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun i ω ↦ informationDensity p s (ω i)
  have hmeas : Measurable (informationDensity p s) := measurable_informationDensity p s
  have hint : Integrable (X 0) μ := by
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ joint p s) 0).integrable_comp_of_integrable
      (integrable_informationDensity p s hs)
  have hind : Pairwise (fun i j ↦ IndepFun (X i) (X j) μ) := by
    intro i j hij
    have hi : iIndepFun (fun k (ω : ℕ → ℝ × ℝ) ↦ ω k) μ := by
      exact iIndepFun_infinitePi (fun _ ↦ measurable_id)
    exact (hi.indepFun hij).comp hmeas hmeas
  have hident : ∀ i, IdentDistrib (X i) (X 0) μ μ := by
    intro i
    let ei : (ℕ → ℝ × ℝ) → ℝ × ℝ := fun ω ↦ ω i
    let e0 : (ℕ → ℝ × ℝ) → ℝ × ℝ := fun ω ↦ ω 0
    have he : IdentDistrib ei e0 μ μ := by
      refine ⟨(measurable_pi_apply i).aemeasurable,
        (measurable_pi_apply 0).aemeasurable, ?_⟩
      rw [(measurePreserving_eval_infinitePi (fun _ : ℕ ↦ joint p s) i).map_eq,
        (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ joint p s) 0).map_eq]
    exact he.comp hmeas
  have h := strong_law_ae_real X hint hind hident
  have hmean : (∫ ω, X 0 ω ∂μ) =
      (1 / 2 : ℝ) * Real.log (1 + (p : ℝ) / (s : ℝ)) := by
    calc
      (∫ ω, X 0 ω ∂μ) = ∫ q, informationDensity p s q
          ∂μ.map (fun ω ↦ ω 0) := by
        rw [integral_map (measurable_pi_apply 0).aemeasurable hmeas.aestronglyMeasurable]
      _ = ∫ q, informationDensity p s q ∂joint p s := by
        rw [(measurePreserving_eval_infinitePi (fun _ : ℕ ↦ joint p s) 0).map_eq]
      _ = _ := integral_informationDensity p s hs
  rw [hmean] at h
  simpa only [μ, X] using h

/-- Strictly sub-information averages have vanishing lower-tail probability. -/
lemma tendsto_measureReal_average_informationDensity_below (p s : ℝ≥0) (hs : s ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    let μ : Measure (ℕ → ℝ × ℝ) := Measure.infinitePi (fun _ ↦ joint p s)
    Tendsto (fun n : ℕ ↦ μ.real {ω |
      (∑ i ∈ Finset.range n, informationDensity p s (ω i)) / (n : ℝ) <
        (1 / 2 : ℝ) * Real.log (1 + (p : ℝ) / (s : ℝ)) - ε}) atTop (nhds 0) := by
  let C : ℝ := (1 / 2 : ℝ) * Real.log (1 + (p : ℝ) / (s : ℝ))
  let μ : Measure (ℕ → ℝ × ℝ) := Measure.infinitePi (fun _ ↦ joint p s)
  let A : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun n ω ↦
    (∑ i ∈ Finset.range n, informationDensity p s (ω i)) / (n : ℝ)
  have hmeas : Measurable (informationDensity p s) := measurable_informationDensity p s
  have hm (n : ℕ) : AEStronglyMeasurable (A n) μ := by
    apply Measurable.aestronglyMeasurable
    apply Measurable.div_const
    exact Finset.measurable_sum _ (fun i _ ↦ hmeas.comp (measurable_pi_apply i))
  have htim : TendstoInMeasure μ A atTop (fun _ ↦ C) := by
    apply tendstoInMeasure_of_tendsto_ae hm
    simpa only [A, C, μ] using ae_tendsto_average_informationDensity p s hs
  have hnorm := (tendstoInMeasure_iff_measureReal_norm.mp htim) ε hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hnorm
  · exact Eventually.of_forall fun _ ↦ measureReal_nonneg
  · apply Eventually.of_forall
    intro n
    apply measureReal_mono _ (measure_ne_top _ _)
    intro ω hω
    change ε ≤ ‖A n ω - C‖
    change A n ω < C - ε at hω
    rw [Real.norm_eq_abs]
    calc
      ε ≤ -(A n ω - C) := by linarith
      _ ≤ |A n ω - C| := neg_le_abs _

end
end GaussianZ.ResidualGaussian

#print axioms GaussianZ.ResidualGaussian.jointMutualInformation_ne_top
#print axioms GaussianZ.ResidualGaussian.integrable_informationDensity
#print axioms GaussianZ.ResidualGaussian.integral_informationDensity
#print axioms GaussianZ.ResidualGaussian.ae_tendsto_average_informationDensity
#print axioms GaussianZ.ResidualGaussian.tendsto_measureReal_average_informationDensity_below
