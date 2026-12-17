import GaussianZ.Coding.WeightedInformation
import GaussianZ.Legacy.IntermediateComparison
import GaussianZ.Legacy.LogSteps
import GaussianZ.Legacy.MGFSteps
import GaussianZ.FiniteCodeFano
import GaussianZ.Legacy.GaussianMaxEntropy
import GaussianZ.Legacy.PointwiseAWGN
import GaussianZ.Legacy.GaussianCrossEntropy
import GaussianZ.Legacy.GaussianDeficitAudit
import GaussianZ.Legacy.OUReassemblyAudit
import GaussianZ.Legacy.LateCloudAudit
import GaussianZ.Legacy.RDChainRules
import GaussianZ.Legacy.RDScalarChecks
import GaussianZ.ConditionalInformation

/-!
# Compatibility of independently checked Gaussian-Z components

This module deliberately imports only the reviewed standalone components, not
`gaussian_z_extensions.lean`.  It checks their simultaneous elaboration and
records definitional/proved bridges between independently developed interfaces.
No theorem in the `GaussianZ.IntegrationAudit` namespace uses either sourced
`FiniteCode.external_*` declaration; the axiom audit at the end checks this.

The analytic components remain bounded to their original statements.  In
particular, these bridges do not derive regular conditional Markov laws,
vector conditional MI, RD attainment, OU/LSI, a block dual, or achievability.
-/

namespace GaussianZ.IntegrationAudit

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- The coding and weighted-information files use exactly the same actual
KL(joint || product-of-marginals) notion of mutual information. -/
theorem mutualInformation_eq {Ω X Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure Ω) (X₀ : Ω → X) (Y₀ : Ω → Y) :
    WeightedInformation.mi μ X₀ Y₀ = FiniteCode.mutualInformation μ X₀ Y₀ := rfl

/-- The joint-law MI used by the scalar real-output AWGN theorem agrees with
random-variable MI after mapping to the joint input/output law. -/
theorem jointMutualInformation_map_pair {Ω X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) (X₀ : Ω → X) (Y₀ : Ω → ℝ)
    (hX : Measurable X₀) (hY : Measurable Y₀) :
    PointwisePower.jointMutualInformation (μ.map fun ω ↦ (X₀ ω, Y₀ ω)) =
      WeightedInformation.mi μ X₀ Y₀ := by
  unfold PointwisePower.jointMutualInformation WeightedInformation.mi
  rw [Measure.map_map measurable_fst (hX.prodMk hY),
    Measure.map_map measurable_snd (hX.prodMk hY)]
  rfl

/-- The two independently written scalar differential-entropy definitions are
literally the same integral (`llr` unfolds to the logarithmic RN density). -/
theorem differentialEntropy_eq (μ : Measure ℝ) :
    GaussianCrossEntropy.differentialEntropy μ =
      PointwisePower.differentialEntropy μ := rfl

/-- Costa's normalized power in the coding component is the same quantity as
`Q = P₂ / a²` in the Gaussian-support/pricing component. -/
theorem normalizedPower_eq_Q (a P₂ : ℝ) :
    WeightedInformation.normalizedPower a P₂ = GaussianDeficitAudit.Q a P₂ := rfl

/-- Expected total block power has the same meaning in the coding and
weighted-information interfaces. -/
theorem blockPower_eq_power₁ {n : ℕ} (C : FiniteCode.FiniteTwoUserBlockCode n) :
    WeightedInformation.blockPower C.law C.X₁ = C.power₁ := rfl

/-- Second-user expected total block power interface. -/
theorem blockPower_eq_power₂ {n : ℕ} (C : FiniteCode.FiniteTwoUserBlockCode n) :
    WeightedInformation.blockPower C.law C.X₂ = C.power₂ := rfl

/-- Finite-code finiteness fields and `β ≥ 0` suffice to identify the real
weighted-information value with the two ordinary real code informations.
There is no convention here that infinite MI is zero. -/
theorem weightedInformation_eq_code_sum {n : ℕ}
    (C : FiniteCode.FiniteTwoUserBlockCode n) {β : ℝ} (hβ : 0 ≤ β) :
    WeightedInformation.weightedInformation C.law C.X₁ C.Y₁ C.X₂ C.Y₂ β =
      C.information₁ + β * C.information₂ := by
  exact WeightedInformation.weightedInformation_eq C.law C.X₁ C.Y₁ C.X₂ C.Y₂
    hβ C.information₁_finite C.information₂_finite

/-- Sender-source independence and the finite second-moment fields of an
operational finite code imply the reviewed deterministic-auxiliary source
admissibility predicate after arbitrary rescaling. -/
theorem constantAuxAdmissible_of_finiteCode {n : ℕ} {U : Type*}
    [MeasurableSpace U] (C : FiniteCode.FiniteTwoUserBlockCode n) (u : U) (a : ℝ) :
    WeightedInformation.ConstantAuxAdmissible C.law u C.X₁ C.X₂ a := by
  exact WeightedInformation.constantAuxAdmissible_of_indepFun
    C.law u C.X₁ C.X₂ a C.independent_inputs C.integrable_X₁ C.integrable_X₂

/-- The second average total-block budget transports exactly to the normalized
power `P₂/a²` under Costa rescaling. -/
theorem rescaled_power₂_le {n : ℕ} (C : FiniteCode.FiniteTwoUserBlockCode n)
    {P₁ P₂ : ℝ} (hpower : C.PowerConstrained P₁ P₂) (a : ℝ) :
    WeightedInformation.blockPower C.law (fun ω ↦ a⁻¹ • C.X₂ ω) ≤
      (n : ℝ) * WeightedInformation.normalizedPower a P₂ := by
  exact WeightedInformation.blockPower_inv_smul_le C.law C.X₂ a P₂ n hpower.2

/-! ## Raw-parameter and edge-case interface checks -/

/-- The Lean definition of normalized power has value zero at `a = 0`; the
measurably-equivalent MI rescaling theorem correctly does *not* apply there. -/
theorem normalizedPower_at_zero (P₂ : ℝ) :
    WeightedInformation.normalizedPower 0 P₂ = 0 := by
  simp [WeightedInformation.normalizedPower]

/-- Message cardinalities in the operational model are genuinely nonzero. -/
theorem positive_messages {n : ℕ} (C : FiniteCode.FiniteTwoUserBlockCode n) :
    0 < C.M₁ ∧ 0 < C.M₂ := ⟨C.M₁_pos, C.M₂_pos⟩

/-- At blocklength zero the defined real rates are zero by division-by-zero
convention, even for nonsingleton alphabets.  Consequently the exact
`log M = n * rate` identities retain their explicit `n > 0` hypotheses. -/
theorem rates_at_blocklength_zero (C : FiniteCode.FiniteTwoUserBlockCode 0) :
    C.rate₁ = 0 ∧ C.rate₂ = 0 := by
  constructor <;>
    simp [FiniteCode.FiniteTwoUserBlockCode.rate₁,
      FiniteCode.FiniteTwoUserBlockCode.rate₂]

/-- One-message codes have zero rate at every blocklength, including zero. -/
theorem singleton_rates {n : ℕ} (C : FiniteCode.FiniteTwoUserBlockCode n)
    (h₁ : C.M₁ = 1) (h₂ : C.M₂ = 1) : C.rate₁ = 0 ∧ C.rate₂ = 0 :=
  ⟨C.rate_of_card_one₁ h₁, C.rate_of_card_one₂ h₂⟩

/-- The new joint-law MI in the conditional-information module is the same
ordinary MI used by the previously checked weighted-information module. -/
theorem conditional_jointMutualInformation_map_pair {Ω X Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure Ω) (X₀ : Ω → X) (Y₀ : Ω → Y)
    (hX : Measurable X₀) (hY : Measurable Y₀) :
    GaussianZ.jointMutualInformation (μ.map fun ω ↦ (X₀ ω, Y₀ ω)) =
      WeightedInformation.mi μ X₀ Y₀ := by
  unfold GaussianZ.jointMutualInformation WeightedInformation.mi
  rw [Measure.map_map measurable_fst (hX.prodMk hY),
    Measure.map_map measurable_snd (hX.prodMk hY)]
  rfl

/-- On real outputs, the generic and scalar joint-law MI interfaces agree. -/
theorem conditional_jointMutualInformation_eq_pointwise {X : Type*}
    [MeasurableSpace X] (ρ : Measure (X × ℝ)) :
    GaussianZ.jointMutualInformation ρ = PointwisePower.jointMutualInformation ρ := rfl

/-- The independently checked RD chain rule can replace the local auxiliary
copy in the conditional-information module with exactly the same scope. -/
theorem conditional_kl_chain_via_RDAudit {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace.CountableOrCountablyGenerated X Y]
    (μ : Measure X) [IsFiniteMeasure μ]
    (κ η : Kernel X Y) [IsMarkovKernel κ] [IsMarkovKernel η]
    (h_ac : μ ⊗ₘ κ ≪ μ ⊗ₘ η) :
    InformationTheory.klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η) =
      ∫⁻ x, InformationTheory.klDiv (κ x) (η x) ∂μ :=
  RDAudit.klDiv_compProd_right_eq_lintegral μ κ η h_ac

/-- FanoCore's MI is not another scalar convention. -/
theorem FanoCore_mutualInformation_eq {Ω X Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure Ω) (X₀ : Ω → X) (Y₀ : Ω → Y) :
    FiniteCode.FanoCore.mutualInformation μ X₀ Y₀ =
      WeightedInformation.mi μ X₀ Y₀ := rfl

/-- The finite-code modules also share the exact uniform-message law. -/
theorem FanoCore_uniformMessageLaw_eq (M : ℕ) [NeZero M] :
    FiniteCode.FanoCore.uniformMessageLaw M = FiniteCode.uniformMessageLaw M := rfl

/-- A proved replacement with exactly the old sourced uniform-Fano signature.
The separate Markov-DPI external is not involved. -/
theorem fano_uniform_reconstruction_replacement
    {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    {M : ℕ} [NeZero M] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Ω → Fin M) (Y : Ω → 𝒴) (decoder : 𝒴 → Fin M)
    (hW : Measurable W) (hY : Measurable Y) (hd : Measurable decoder)
    (huniform : μ.map W = FiniteCode.uniformMessageLaw M) :
    Real.log M ≤ (FiniteCode.mutualInformation μ W (decoder ∘ Y)).toReal +
      Real.binEntropy (μ.real {ω | decoder (Y ω) ≠ W ω}) +
      μ.real {ω | decoder (Y ω) ≠ W ω} * Real.log M := by
  exact FiniteCode.FanoCore.fano_uniform_reconstruction μ W Y decoder
    hW hY hd huniform

end

end GaussianZ.IntegrationAudit

#print axioms GaussianZ.IntegrationAudit.mutualInformation_eq
#print axioms GaussianZ.IntegrationAudit.jointMutualInformation_map_pair
#print axioms GaussianZ.IntegrationAudit.differentialEntropy_eq
#print axioms GaussianZ.IntegrationAudit.normalizedPower_eq_Q
#print axioms GaussianZ.IntegrationAudit.blockPower_eq_power₁
#print axioms GaussianZ.IntegrationAudit.blockPower_eq_power₂
#print axioms GaussianZ.IntegrationAudit.weightedInformation_eq_code_sum
#print axioms GaussianZ.IntegrationAudit.constantAuxAdmissible_of_finiteCode
#print axioms GaussianZ.IntegrationAudit.rescaled_power₂_le
#print axioms GaussianZ.IntegrationAudit.normalizedPower_at_zero
#print axioms GaussianZ.IntegrationAudit.positive_messages
#print axioms GaussianZ.IntegrationAudit.rates_at_blocklength_zero
#print axioms GaussianZ.IntegrationAudit.singleton_rates
#print axioms GaussianZ.IntegrationAudit.conditional_jointMutualInformation_map_pair
#print axioms GaussianZ.IntegrationAudit.conditional_jointMutualInformation_eq_pointwise
#print axioms GaussianZ.IntegrationAudit.conditional_kl_chain_via_RDAudit
#print axioms GaussianZ.IntegrationAudit.FanoCore_mutualInformation_eq
#print axioms GaussianZ.IntegrationAudit.FanoCore_uniformMessageLaw_eq
#print axioms GaussianZ.IntegrationAudit.fano_uniform_reconstruction_replacement
#print axioms GaussianZ.FiniteCode.FanoCore.fano_uniform_reconstruction

-- Direct audits of the newly imported conditional-MI/density and Fano cores.
#print axioms GaussianZ.condMutualInformation_eq_averaged
#print axioms GaussianZ.condMutualInformation_map_le
#print axioms GaussianZ.differentialEntropy_prod
#print axioms GaussianZ.jointMutualInformation_ne_top_and_toReal_eq_entropy
#print axioms GaussianZ.FiniteCode.FanoCore.klDiv_joint_prod_ne_top_of_uniform_fst
#print axioms GaussianZ.FiniteCode.FanoCore.binary_fano_algebra

-- Verified AWGN entropy/MI identities and improved finite-code trust boundary.
#print axioms GaussianZ.awgnJoint_jointMutualInformation_ne_top_and_toReal_eq
#print axioms GaussianZ.toReal_jointMutualInformation_awgnJoint
#print axioms GaussianZ.jointMutualInformation_awgnJoint_dirac_zero
#print axioms GaussianZ.FiniteCode.FiniteTwoUserBlockCode.fano_uniform_reconstruction
#print axioms GaussianZ.FiniteCode.FiniteTwoUserBlockCode.fano₁
#print axioms GaussianZ.FiniteCode.FiniteTwoUserBlockCode.weighted_fano
#print axioms GaussianZ.FiniteCode.AchievableCodeSequence.pointwise_awgn_bounds_of_averagePower

#print axioms GaussianZ.FiniteCode.MarkovDPI.markov_data_processing
#print axioms GaussianZ.FiniteCode.FiniteTwoUserBlockCode.markov_data_processing
