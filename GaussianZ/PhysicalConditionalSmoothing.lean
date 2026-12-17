import GaussianZ.ConditionalSmoothing
import GaussianZ.PhysicalCoding

/-! Receiver-2 specialization of the conditional additive-noise development. -/

namespace GaussianZ.PhysicalCoding

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory Real InformationTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory

open GaussianZ GaussianZ.FiniteCode GaussianZ.FiniteCode.FiniteTwoUserBlockCode
open GaussianZ.RegularChannel GaussianZ.ConditionalInformation
open GaussianZ.ConditionalSmoothing

/-- Joint sender/noise independence gives independence of the complete receiver-2
input pair and its noise. -/
theorem independent_input_pair_noise₂ {n : ℕ} (C : FiniteTwoUserBlockCode n) {a : ℝ}
    (P : GaussianZPhysicalCode C a) :
    IndepFun (fun ω ↦ (C.X₂ ω, C.X₁ ω)) P.Z₂ C.law := by
  have hφ : Measurable (fun q : (Fin C.M₁ × C.R₁) × (Fin C.M₂ × C.R₂) ↦
      (C.encoder₂ q.2, C.encoder₁ q.1)) :=
    (C.encoder₂_measurable.comp measurable_snd).prodMk
      (C.encoder₁_measurable.comp measurable_fst)
  change IndepFun (fun ω ↦ (C.encoder₂ (C.source₂ ω), C.encoder₁ (C.source₁ ω)))
    P.Z₂ C.law
  simpa only [Function.comp_def] using
    P.independent_senders_noises.comp hφ measurable_snd

/-- Exact receiver-2 conditional kernel from the original code law.  This uses
raw independence and the physical channel equation, not the code's
`information₂_finite` field. -/
theorem physical_cmi₂_eq_condMutualInformation_additive {n : ℕ}
    (C : FiniteTwoUserBlockCode n) {a : ℝ} (P : GaussianZPhysicalCode C a) :
    cmi C.law C.X₂ C.X₁ C.Y₂ = condMutualInformation (C.law.map C.X₂)
      (conditionalAdditiveKernel
        (condDistrib Prod.snd Prod.fst (C.law.map fun ω ↦ (C.X₂ ω, C.X₁ ω)))
        (C.law.map P.Z₂) (fun x u : Block n ↦ a • u + x) (by fun_prop)) := by
  exact cmi_eq_condMutualInformation_additiveJoint_of_indepFun C.law C.X₂ C.X₁ P.Z₂ C.Y₂
    (fun x u : Block n ↦ a • u + x) (by fun_prop)
    C.X₂_measurable C.X₁_measurable P.Z₂_measurable C.Y₂_measurable
    (independent_input_pair_noise₂ C P) (by simpa only [] using P.channel₂)

/-- Receiver-2 conditional smoothing for any explicitly supplied Haar-density
representation of its independent noise law. -/
theorem physical_cmi₂_eq_lintegral_entropy {n : ℕ}
    (C : FiniteTwoUserBlockCode n) {a : ℝ} (P : GaussianZPhysicalCode C a)
    (base : Measure (Block n)) [SigmaFinite base] [base.IsAddLeftInvariant]
    (noiseDensity : Block n → ℝ≥0∞) (hmeas : Measurable noiseDensity)
    (hγdensity : C.law.map P.Z₂ = base.withDensity noiseDensity)
    (hvolγ : base ≪ C.law.map P.Z₂)
    (hlognoise : Integrable (fun z ↦ Real.log ((noiseDensity z).toReal)) (C.law.map P.Z₂))
    (hlogout : ∀ x, Integrable
      (fun y ↦ Real.log (((conditionalAdditiveKernel
        (condDistrib Prod.snd Prod.fst (C.law.map fun ω ↦ (C.X₂ ω, C.X₁ ω)))
        (C.law.map P.Z₂) (fun x u : Block n ↦ a • u + x) (by fun_prop) x).snd.rnDeriv
          base y).toReal))
      (conditionalAdditiveKernel
        (condDistrib Prod.snd Prod.fst (C.law.map fun ω ↦ (C.X₂ ω, C.X₁ ω)))
        (C.law.map P.Z₂) (fun x u : Block n ↦ a • u + x) (by fun_prop) x).snd) :
    cmi C.law C.X₂ C.X₁ C.Y₂ = ∫⁻ x,
      ENNReal.ofReal (differentialEntropy
        (conditionalAdditiveKernel
          (condDistrib Prod.snd Prod.fst (C.law.map fun ω ↦ (C.X₂ ω, C.X₁ ω)))
          (C.law.map P.Z₂) (fun x u : Block n ↦ a • u + x) (by fun_prop) x).snd base -
        differentialEntropy (C.law.map P.Z₂) base) ∂(C.law.map C.X₂) := by
  rw [physical_cmi₂_eq_condMutualInformation_additive C P]
  exact condMutualInformation_additiveJoint_eq_lintegral base (C.law.map C.X₂)
    (conditionalAdditiveKernel
      (condDistrib Prod.snd Prod.fst (C.law.map fun ω ↦ (C.X₂ ω, C.X₁ ω)))
      (C.law.map P.Z₂) (fun x u : Block n ↦ a • u + x) (by fun_prop))
    (condDistrib Prod.snd Prod.fst (C.law.map fun ω ↦ (C.X₂ ω, C.X₁ ω)))
    (C.law.map P.Z₂) (fun x u : Block n ↦ a • u + x)
    (fun x ↦ by fun_prop)
    (fun x ↦ conditionalAdditiveKernel_apply
      (condDistrib Prod.snd Prod.fst (C.law.map fun ω ↦ (C.X₂ ω, C.X₁ ω)))
      (C.law.map P.Z₂) (fun x u : Block n ↦ a • u + x) (by fun_prop) x)
    noiseDensity hmeas hγdensity hvolγ hlognoise hlogout

/-- The zero-block receiver-2 conditional information is exactly zero.  No
standard-Gaussian density, `log 0=0`, or finiteness hypothesis is used. -/
theorem physical_cmi₂_zero_block {C : FiniteTwoUserBlockCode 0} {a : ℝ}
    (P : GaussianZPhysicalCode C a) :
    cmi C.law C.X₂ C.X₁ C.Y₂ = 0 := by
  exact cmi_additive_of_indepFun_subsingleton C.law C.X₂ C.X₁ P.Z₂ C.Y₂
    (fun x u : Block 0 ↦ a • u + x) (by fun_prop)
    C.X₂_measurable C.X₁_measurable P.Z₂_measurable C.Y₂_measurable
    (independent_input_pair_noise₂ C P) (by simpa only [] using P.channel₂)

end
end GaussianZ.PhysicalCoding
