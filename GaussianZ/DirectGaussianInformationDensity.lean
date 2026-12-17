import GaussianZ.InformationApproximation.GaussianAWGNQuantization
import GaussianZ.GaussianEnsemble
import Mathlib.Probability.StrongLaw

/-!
Direct physical Gaussian information-density coding components.
This development uses finite real codebooks; Gaussian laws occur only as the
auxiliary codebook-generation ensemble and physical noise laws.
-/

namespace GaussianZ.DirectGaussian

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal NNReal

/-- The Gaussian input/channel joint law, its independent-marginal law, and
its actual log-likelihood information density. -/
abbrev joint (v : ℝ≥0) : Measure (ℝ × ℝ) :=
  GaussianZ.awgnJoint (gaussianReal 0 v) 1

abbrev reference (v : ℝ≥0) : Measure (ℝ × ℝ) :=
  (gaussianReal 0 v).prod (joint v).snd

noncomputable def informationDensity (v : ℝ≥0) : ℝ × ℝ → ℝ :=
  llr (joint v) (reference v)

lemma joint_eq_compProd (v : ℝ≥0) :
    joint v = (gaussianReal 0 v) ⊗ₘ GaussianZ.awgnKernel 1 :=
  (GaussianZ.compProd_awgnKernel (gaussianReal 0 v) 1).symm

lemma joint_absolutelyContinuous_reference (v : ℝ≥0) :
    joint v ≪ reference v := by
  exact GaussianZ.awgnJoint_absolutelyContinuous_prod_marginals
    (gaussianReal 0 v) (by norm_num : (1 : ℝ≥0) ≠ 0)

lemma integrable_informationDensity (v : ℝ≥0) :
    Integrable (informationDensity v) (joint v) := by
  have hfin : GaussianZ.jointMutualInformation (joint v) ≠ ∞ :=
    GaussianZ.InformationApproximation.jointMutualInformation_awgnJoint_gaussian_ne_top v
  have hac := joint_absolutelyContinuous_reference v
  have hfst : (joint v).map Prod.fst = gaussianReal 0 v := by
    change (GaussianZ.awgnJoint (gaussianReal 0 v) 1).fst = _
    rw [← GaussianZ.compProd_awgnKernel (gaussianReal 0 v) 1]
    exact Measure.fst_compProd _ _
  have hEq : GaussianZ.jointMutualInformation (joint v) = klDiv (joint v) (reference v) := by
    rw [GaussianZ.jointMutualInformation, hfst]
    rfl
  have htop : klDiv (joint v) (reference v) ≠ ∞ := by rwa [← hEq]
  exact (klDiv_ne_top_iff.mp htop).2

lemma integral_informationDensity (v : ℝ≥0) :
    (∫ p, informationDensity v p ∂joint v) = (1 / 2 : ℝ) * Real.log (1 + (v : ℝ)) := by
  have hac := joint_absolutelyContinuous_reference v
  have hint := integrable_informationDensity v
  have hfst : (joint v).map Prod.fst = gaussianReal 0 v := by
    change (GaussianZ.awgnJoint (gaussianReal 0 v) 1).fst = _
    rw [← GaussianZ.compProd_awgnKernel (gaussianReal 0 v) 1]
    exact Measure.fst_compProd _ _
  have hEq : GaussianZ.jointMutualInformation (joint v) = klDiv (joint v) (reference v) := by
    rw [GaussianZ.jointMutualInformation, hfst]
    rfl
  have hmi := GaussianZ.InformationApproximation.toReal_jointMutualInformation_awgnJoint_gaussian v
  rw [hEq, InformationTheory.toReal_klDiv hac hint] at hmi
  change (∫ p, llr (joint v) (reference v) p ∂joint v) = _
  simpa using hmi


lemma measurable_informationDensity (v : ℝ≥0) : Measurable (informationDensity v) := by
  exact measurable_llr _ _

/-- Infinite independent scalar joint trials carry the actual information-
density strong law. -/
lemma ae_tendsto_average_informationDensity (v : ℝ≥0) :
    let μ : Measure (ℕ → ℝ × ℝ) := Measure.infinitePi (fun _ ↦ joint v)
    ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ ↦ (∑ i ∈ Finset.range n, informationDensity v (ω i)) / (n : ℝ))
      atTop (nhds ((1 / 2 : ℝ) * Real.log (1 + (v : ℝ)))) := by
  let μ : Measure (ℕ → ℝ × ℝ) := Measure.infinitePi (fun _ ↦ joint v)
  let X : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun i ω ↦ informationDensity v (ω i)
  have hmeas : Measurable (informationDensity v) := measurable_informationDensity v
  have hint : Integrable (X 0) μ := by
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ joint v) 0).integrable_comp_of_integrable
      (integrable_informationDensity v)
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
      rw [(measurePreserving_eval_infinitePi (fun _ : ℕ ↦ joint v) i).map_eq,
        (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ joint v) 0).map_eq]
    exact he.comp hmeas
  have h := strong_law_ae_real X hint hind hident
  have hmean : (∫ ω, X 0 ω ∂μ) = (1 / 2 : ℝ) * Real.log (1 + (v : ℝ)) := by
    calc
      (∫ ω, X 0 ω ∂μ) = ∫ p, informationDensity v p
          ∂μ.map (fun ω ↦ ω 0) := by
        rw [integral_map (measurable_pi_apply 0).aemeasurable hmeas.aestronglyMeasurable]
      _ = ∫ p, informationDensity v p ∂joint v := by
        rw [(measurePreserving_eval_infinitePi (fun _ : ℕ ↦ joint v) 0).map_eq]
      _ = _ := integral_informationDensity v
  rw [hmean] at h
  simpa only [μ, X] using h


/-- The probability of an information-density average falling a fixed strict
margin below Gaussian mutual information vanishes. -/
lemma tendsto_measureReal_average_informationDensity_below (v : ℝ≥0)
    {ε : ℝ} (hε : 0 < ε) :
    let μ : Measure (ℕ → ℝ × ℝ) := Measure.infinitePi (fun _ ↦ joint v)
    Tendsto (fun n : ℕ ↦ μ.real {ω |
      (∑ i ∈ Finset.range n, informationDensity v (ω i)) / (n : ℝ) <
        (1 / 2 : ℝ) * Real.log (1 + (v : ℝ)) - ε}) atTop (nhds 0) := by
  let C : ℝ := (1 / 2 : ℝ) * Real.log (1 + (v : ℝ))
  let μ : Measure (ℕ → ℝ × ℝ) := Measure.infinitePi (fun _ ↦ joint v)
  let A : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun n ω ↦
    (∑ i ∈ Finset.range n, informationDensity v (ω i)) / (n : ℝ)
  have hmeas : Measurable (informationDensity v) := measurable_informationDensity v
  have hm (n : ℕ) : AEStronglyMeasurable (A n) μ := by
    apply Measurable.aestronglyMeasurable
    apply Measurable.div_const
    exact Finset.measurable_sum _ (fun i _ ↦ hmeas.comp (measurable_pi_apply i))
  have htim : TendstoInMeasure μ A atTop (fun _ ↦ C) := by
    apply tendstoInMeasure_of_tendsto_ae hm
    simpa only [A, C, μ] using ae_tendsto_average_informationDensity v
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
end GaussianZ.DirectGaussian

#print axioms GaussianZ.DirectGaussian.integrable_informationDensity
#print axioms GaussianZ.DirectGaussian.integral_informationDensity
#print axioms GaussianZ.DirectGaussian.ae_tendsto_average_informationDensity
#print axioms GaussianZ.DirectGaussian.tendsto_measureReal_average_informationDensity_below
