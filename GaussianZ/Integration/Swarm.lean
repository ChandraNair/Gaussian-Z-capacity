import GaussianZ.Integration.Trusted
import GaussianZ.RegularChannel
import GaussianZ.PhysicalCoding
import GaussianZ.Extensions
import GaussianZ.Analysis.Intermediate
import GaussianZ.RD.GaussianCloudMGF
import GaussianZ.RD.CloudReference
import GaussianZ.RD.GaussianAtomVariation
import GaussianZ.Analysis

/-!
# Cross-swarm integration checks

This file combines the older independently checked components with the new
hierarchical modules.  The raw regular-channel and physical-Markov modules are
included; the invalid old universal interfaces and unfinished generic
additive-channel appendix are excluded.  Definitional bridges below allow
subsequent integration to choose one scalar implementation without silently
changing its meaning.  They prove no coding, RD-attainment, OU/LSI, or capacity
statement.
-/

namespace GaussianZ.SwarmIntegrationAudit

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- Old and new expected total-block-power definitions are identical. -/
theorem blockPower_eq_total {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] (μ : Measure Ω) (X : Ω → E) :
    WeightedInformation.blockPower μ X = BlockPower.total μ X := rfl

/-- All three normalized-power interfaces denote `P₂/a²`. -/
theorem normalizedPower_eq_contact (a P₂ : ℝ) :
    WeightedInformation.normalizedPower a P₂ = Contact.normalizedPower a P₂ := rfl

/-- The extra-noise definitions agree definitionally. -/
theorem extraNoise_eq_N (a : ℝ) :
    Contact.extraNoise a = GaussianDeficitAudit.N a := rfl

/-- The traditional contact weight agrees across the old scalar deficit,
current contact, and extension-support presentations. -/
theorem contact_weight_eq_deficit (a P₂ v : ℝ) :
    Contact.weight a P₂ v = GaussianDeficitAudit.contactBeta a P₂ v := rfl

/-- Support-rate contact weight bridge. -/
theorem support_contactWeight_eq_contact (a P₂ v : ℝ) :
    Support.contactWeight a P₂ v = Contact.weight a P₂ v := rfl

/-- Generic OU weight bridge. -/
theorem ou_weight_eq_checked (A N Q : ℝ) :
    OU.contactWeight A N Q = OUReassemblyAudit.contactBeta A N Q := rfl

/-- OU signal-fraction bridge. -/
theorem ou_signalFraction_eq_checked (A N : ℝ) :
    OU.signalFraction A N = OUReassemblyAudit.rotationZ A N := rfl

/-- OU coefficient bridge. -/
theorem ou_coefficient_eq_checked (A N Q K : ℝ) :
    OU.coefficient A N Q K = OUReassemblyAudit.rotationCoefficient A N Q K := rfl

/-- OU critical-coefficient bridge. -/
theorem ou_criticalK_eq_checked (A N Q : ℝ) :
    OU.criticalK A N Q = OUReassemblyAudit.rotationKstar A N Q := rfl

/-- Frozen first Gaussian support rate in the current contact notation. -/
theorem support_rate1_eq_checked (a P₁ P₂ v : ℝ) :
    Contact.rate1 a P₁ P₂ v = GaussianDeficitAudit.supportR1 a P₁ P₂ v := rfl

/-- Frozen second Gaussian support rate in the current contact notation. -/
theorem support_rate2_eq_checked (a P₂ v : ℝ) :
    Contact.rate2 a P₂ v = GaussianDeficitAudit.supportR2 a P₂ v := rfl

/-- Extension-support rate notation agrees with the current contact module. -/
theorem extension_supportRate1_eq_contact (a P₁ P₂ v : ℝ) :
    Support.supportRate1 a P₁ P₂ v = Contact.rate1 a P₁ P₂ v := rfl

/-- Second extension-support rate bridge. -/
theorem extension_supportRate2_eq_contact (a P₂ v : ℝ) :
    Support.supportRate2 a P₂ v = Contact.rate2 a P₂ v := rfl

/-- The three weighted-rate functionals on a pair are definitionally equal. -/
theorem support_weightedObjective_eq_code (β : ℝ) (r : ℝ × ℝ) :
    Support.weightedObjective β r =
      FiniteCode.FiniteTwoUserBlockCode.weightedRate β r := rfl

/-- Extension weighted-rate notation agrees with operational finite-code
weighted-rate notation. -/
theorem extension_weighted_eq_code (β : ℝ) (r : ℝ × ℝ) :
    Extensions.weighted β r =
      FiniteCode.FiniteTwoUserBlockCode.weightedRate β r := rfl

/-- Gaussian single-user rate expressions agree. -/
theorem support_rate_eq_code_capacity (P : ℝ) :
    Support.singleUserRate P = FiniteCode.AchievableCodeSequence.awgnCapacity P := rfl

/-- The RD chain in the new hierarchical module can also be obtained directly
from the independently checked `RDAudit` component, with no new hypothesis. -/
theorem RD_kl_chain_via_checked {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace.CountableOrCountablyGenerated X Y]
    (μ : Measure X) [IsFiniteMeasure μ]
    (κ η : Kernel X Y) [IsMarkovKernel κ] [IsMarkovKernel η]
    (h_ac : μ ⊗ₘ κ ≪ μ ⊗ₘ η) :
    InformationTheory.klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η) =
      ∫⁻ x, InformationTheory.klDiv (κ x) (η x) ∂μ :=
  RDAudit.klDiv_compProd_right_eq_lintegral μ κ η h_ac

/-- The normalized finite-dimensional Gaussian cloud integral is the exact
Gaussian normalizer times the intermediate module's *unnormalized* cloud
integral.  This is the cross-module normalization adapter; it is not an
identification of the two cloud posteriors. -/
theorem gaussianCloud_eq_normalizer_mul_cloudIntegral {ι : Type*} [Fintype ι]
    (ν : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ν]
    (w : ℝ) (q : EuclideanSpace ℝ ι) :
    RD.gaussianCloud ν w q =
      Real.exp (-(Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi * w)) *
        Analysis.Intermediate.cloudIntegral ν w q := by
  rw [RD.gaussianCloud_eq_integral, Analysis.Intermediate.cloudIntegral,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with j
  rw [Analysis.Intermediate.gaussianKernel, RD.gaussianLogDensity, ← Real.exp_add]
  congr 1
  ring

/-- The regular additive Gaussian channel is definitionally/provably the same
kernel as the AWGN kernel used in the entropy/MI component. -/
theorem memorylessKernel_gaussian_add (v : ℝ≥0) :
    RegularChannel.memorylessKernel (gaussianReal 0 v)
      (fun p : ℝ × ℝ ↦ p.1 + p.2) measurable_add = GaussianZ.awgnKernel v := by
  apply Kernel.ext
  intro x
  rw [RegularChannel.memorylessKernel_apply_measure]
  change (gaussianReal 0 v).map (fun z : ℝ ↦ x + z) = gaussianReal x v
  simpa using (gaussianReal_map_const_add (μ := (0 : ℝ)) (v := v) x)

/-- The independent input/noise realization in the regular-channel module has
exactly the shear joint law used to prove the AWGN information identity. -/
theorem map_add_joint_eq_awgnJoint (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (v : ℝ≥0) :
    (μ.prod (gaussianReal 0 v)).map (fun p : ℝ × ℝ ↦ (p.1, p.1 + p.2)) =
      GaussianZ.awgnJoint μ v := by
  have h := RegularChannel.map_input_output_prod μ (gaussianReal 0 v)
    (fun x : ℝ ↦ x) (fun p : ℝ × ℝ ↦ p.1 + p.2) measurable_id measurable_add
  rw [memorylessKernel_gaussian_add, GaussianZ.compProd_awgnKernel] at h
  simpa using h

/-- The physical receiver-two subtraction is exactly the previously checked
finite-code genie output, so the decoder and channel Markov layers share one
operation rather than two algebraically separate models. -/
theorem receiver₂Subtracted_eq_genieOutput {n : ℕ}
    (C : FiniteCode.FiniteTwoUserBlockCode n) {a : ℝ}
    (P : FiniteCode.GaussianZPhysicalCode C a) (ω : C.Ω) :
    PhysicalCoding.receiver₂Subtracted C a P ω =
      FiniteCode.FiniteTwoUserBlockCode.genieOutput a (C.X₁ ω) (C.Y₂ ω) := rfl

end

end GaussianZ.SwarmIntegrationAudit

#print axioms GaussianZ.SwarmIntegrationAudit.blockPower_eq_total
#print axioms GaussianZ.SwarmIntegrationAudit.normalizedPower_eq_contact
#print axioms GaussianZ.SwarmIntegrationAudit.extraNoise_eq_N
#print axioms GaussianZ.SwarmIntegrationAudit.contact_weight_eq_deficit
#print axioms GaussianZ.SwarmIntegrationAudit.support_contactWeight_eq_contact
#print axioms GaussianZ.SwarmIntegrationAudit.ou_weight_eq_checked
#print axioms GaussianZ.SwarmIntegrationAudit.ou_signalFraction_eq_checked
#print axioms GaussianZ.SwarmIntegrationAudit.ou_coefficient_eq_checked
#print axioms GaussianZ.SwarmIntegrationAudit.ou_criticalK_eq_checked
#print axioms GaussianZ.SwarmIntegrationAudit.support_rate1_eq_checked
#print axioms GaussianZ.SwarmIntegrationAudit.support_rate2_eq_checked
#print axioms GaussianZ.SwarmIntegrationAudit.extension_supportRate1_eq_contact
#print axioms GaussianZ.SwarmIntegrationAudit.extension_supportRate2_eq_contact
#print axioms GaussianZ.SwarmIntegrationAudit.support_weightedObjective_eq_code
#print axioms GaussianZ.SwarmIntegrationAudit.extension_weighted_eq_code
#print axioms GaussianZ.SwarmIntegrationAudit.support_rate_eq_code_capacity
#print axioms GaussianZ.SwarmIntegrationAudit.RD_kl_chain_via_checked

-- Direct checks of substantial new probabilistic/analytic components.
#print axioms GaussianZ.RD.isMarkovKernel_cloudKernel
#print axioms GaussianZ.RD.rnDeriv_cloudKernel
#print axioms GaussianZ.RD.gaussianCloud_kl_add_distortion_of_secondMoment
#print axioms GaussianZ.OUModel.hasSubgaussianMGF_stdGaussian
#print axioms GaussianZ.Analysis.Intermediate.integral_rpow_mul_le
#print axioms GaussianZ.Analysis.Intermediate.cloudInformation_nonneg

#print axioms GaussianZ.SwarmIntegrationAudit.receiver₂Subtracted_eq_genieOutput
#print axioms GaussianZ.RegularChannel.memorylessKernel_apply_measure
#print axioms GaussianZ.RegularChannel.map_input_output_prod
#print axioms GaussianZ.RegularChannel.map_sender_aux_output_prod
#print axioms GaussianZ.RegularChannel.condIndepFun_of_indepFun_sender_noise
#print axioms GaussianZ.PhysicalCoding.receiver₂Subtracted_channel
#print axioms GaussianZ.PhysicalCoding.physical_markov₁
#print axioms GaussianZ.PhysicalCoding.physical_markov₂_subtracted

#print axioms GaussianZ.SwarmIntegrationAudit.memorylessKernel_gaussian_add
#print axioms GaussianZ.SwarmIntegrationAudit.map_add_joint_eq_awgnJoint

#print axioms GaussianZ.SwarmIntegrationAudit.gaussianCloud_eq_normalizer_mul_cloudIntegral

#print axioms GaussianZ.Analysis.Intermediate.neg_log_postNoise_comparison
#print axioms GaussianZ.Analysis.Intermediate.intermediate_kernel_reassembly_kl
#print axioms GaussianZ.Analysis.Intermediate.integrable_tiltedLog_of_outer_bounds
#print axioms GaussianZ.Analysis.Intermediate.integrable_and_cloudInformation_le_of_secondMoment
#print axioms GaussianZ.Analysis.Intermediate.integral_llr_le_toReal_jointInformation_of_output_nonneg
#print axioms GaussianZ.RD.gaussian_backward_mgf_le_of_all_actions
#print axioms GaussianZ.RD.cloud_conditional_kl_ne_top_and_toReal_eq
#print axioms GaussianZ.RD.neg_two_le_gaussian_atomMixture_log_div
#print axioms GaussianZ.OUModel.hasSubgaussianMGF_ouLaw
#print axioms GaussianZ.OU.physical_frozen_coefficient_le_one_of_threshold
