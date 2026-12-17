import Mathlib
import GaussianZ.FiniteCodeFano
import GaussianZ.RegularChannel
import GaussianZ.VectorConditionalInformation
import GaussianZ.BlockGaussian
import GaussianZ.Coding.WeightedInformation

/-!
# Raw physical Gaussian-Z codes have the receiver Markov fields

This module discharges the conditional-independence fields of the checked
finite-code model from the raw sender/noise independence fields.  It does not
assert a mutual-information bound or a capacity result.
-/

namespace GaussianZ.PhysicalCoding

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory

open GaussianZ.FiniteCode
open GaussianZ.FiniteCode.FiniteTwoUserBlockCode
open GaussianZ.RegularChannel

abbrev Block (n : ℕ) := GaussianZ.FiniteCode.Block n

/-- Codeword subtraction at receiver 2, reconstructed from a genie revelation
of the first codeword. -/
def receiver₂Subtracted {n : ℕ} (C : FiniteTwoUserBlockCode n) (a : ℝ)
    (P : GaussianZPhysicalCode C a) : C.Ω → Block n :=
  fun ω ↦ genieOutput a (C.X₁ ω) (C.Y₂ ω)

theorem receiver₂Subtracted_channel {n : ℕ} (C : FiniteTwoUserBlockCode n) {a : ℝ}
    (P : GaussianZPhysicalCode C a) :
    receiver₂Subtracted C a P =ᵐ[C.law] fun ω ↦ C.X₂ ω + P.Z₂ ω := by
  filter_upwards [P.channel₂] with ω hω
  simp only [receiver₂Subtracted, genieOutput]
  rw [hω]
  abel

/-- Receiver 1: sender/noise independence and `Y₁=X₁+Z₁` imply
`W₁ → X₁ → Y₁`. -/
theorem physical_markov₁ {n : ℕ} (C : FiniteTwoUserBlockCode n) {a : ℝ}
    (P : GaussianZPhysicalCode C a) :
    C.W₁ ⟂ᵢ[C.X₁, C.X₁_measurable; C.law] C.Y₁ := by
  let u : C.Ω → Fin C.M₁ × Block n := fun ω ↦ (C.W₁ ω, C.X₁ ω)
  have hu : Measurable u := C.W₁_measurable.prodMk C.X₁_measurable
  have hφ : Measurable (fun q : (Fin C.M₁ × C.R₁) × (Fin C.M₂ × C.R₂) ↦
      (q.1.1, C.encoder₁ q.1)) :=
    (measurable_fst.comp measurable_fst).prodMk
      (C.encoder₁_measurable.comp measurable_fst)
  have hindep : IndepFun u P.Z₁ C.law := by
    change IndepFun (fun ω ↦ ((C.source₁ ω).1, C.encoder₁ (C.source₁ ω))) P.Z₁ C.law
    simpa only [Function.comp_def, id_eq] using
      P.independent_senders_noises.comp hφ measurable_fst
  have hm := condIndepFun_of_indepFun_sender_noise C.law u Prod.snd Prod.fst P.Z₁
    (fun p : Block n × Block n ↦ p.1 + p.2) hu measurable_snd measurable_fst
    P.Z₁_measurable measurable_add hindep
  have hm' : (fun ω ↦ C.W₁ ω) ⟂ᵢ[C.X₁, C.X₁_measurable; C.law]
      (fun ω ↦ C.X₁ ω + P.Z₁ ω) := by
    simpa only [u, Function.comp_def] using hm
  exact CondIndepFun.congr_right_of_ae
    (hX := C.X₁_measurable) (hW := C.W₁_measurable)
    (hY := C.X₁_measurable.add P.Z₁_measurable) (hY' := C.Y₁_measurable)
    hm' P.channel₁.symm

/-- Receiver 2 after the genie subtraction: `W₂ → X₂ → X₂+Z₂`. -/
theorem physical_markov₂_subtracted {n : ℕ} (C : FiniteTwoUserBlockCode n) {a : ℝ}
    (P : GaussianZPhysicalCode C a) :
    C.W₂ ⟂ᵢ[C.X₂, C.X₂_measurable; C.law] receiver₂Subtracted C a P := by
  let u : C.Ω → Fin C.M₂ × Block n := fun ω ↦ (C.W₂ ω, C.X₂ ω)
  have hu : Measurable u := C.W₂_measurable.prodMk C.X₂_measurable
  have hφ : Measurable (fun q : (Fin C.M₁ × C.R₁) × (Fin C.M₂ × C.R₂) ↦
      (q.2.1, C.encoder₂ q.2)) :=
    (measurable_fst.comp measurable_snd).prodMk
      (C.encoder₂_measurable.comp measurable_snd)
  have hindep : IndepFun u P.Z₂ C.law := by
    change IndepFun (fun ω ↦ ((C.source₂ ω).1, C.encoder₂ (C.source₂ ω))) P.Z₂ C.law
    simpa only [Function.comp_def, id_eq] using
      P.independent_senders_noises.comp hφ measurable_snd
  have hm := condIndepFun_of_indepFun_sender_noise C.law u Prod.snd Prod.fst P.Z₂
    (fun p : Block n × Block n ↦ p.1 + p.2) hu measurable_snd measurable_fst
    P.Z₂_measurable measurable_add hindep
  have hm' : (fun ω ↦ C.W₂ ω) ⟂ᵢ[C.X₂, C.X₂_measurable; C.law]
      (fun ω ↦ C.X₂ ω + P.Z₂ ω) := by
    simpa only [u, Function.comp_def] using hm
  exact CondIndepFun.congr_right_of_ae
    (hX := C.X₂_measurable) (hW := C.W₂_measurable)
    (hY := C.X₂_measurable.add P.Z₂_measurable)
    (hY' := C.Y₂_measurable.sub ((measurable_const_smul a).comp C.X₁_measurable))
    hm' (receiver₂Subtracted_channel C P).symm

end
end GaussianZ.PhysicalCoding

namespace GaussianZ.PhysicalCoding

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory

open GaussianZ.FiniteCode
open GaussianZ.FiniteCode.FiniteTwoUserBlockCode
open GaussianZ.RegularChannel

/-- The original receiver-2 Markov field, before genie subtraction. -/
theorem physical_markov₂ {n : ℕ} (C : FiniteTwoUserBlockCode n) {a : ℝ}
    (P : GaussianZPhysicalCode C a) :
    C.W₂ ⟂ᵢ[C.X₂, C.X₂_measurable; C.law] C.Y₂ := by
  let u : C.Ω → Fin C.M₂ × Block n := fun ω ↦ (C.W₂ ω, C.X₂ ω)
  let z : C.Ω → Block n × Block n := fun ω ↦ (C.X₁ ω, P.Z₂ ω)
  have hu : Measurable u := C.W₂_measurable.prodMk C.X₂_measurable
  have hz : Measurable z := C.X₁_measurable.prodMk P.Z₂_measurable
  have hpair : IndepFun (fun ω ↦ (C.source₁ ω, C.source₂ ω)) P.Z₂ C.law := by
    simpa only [Function.comp_def, id_eq] using
      P.independent_senders_noises.comp measurable_id measurable_snd
  have hBAC : IndepFun C.source₂ (fun ω ↦ (C.source₁ ω, P.Z₂ ω)) C.law :=
    indepFun_snd_prodMk_of_indepFun C.law C.source₁ C.source₂ P.Z₂
      C.source₁_measurable C.source₂_measurable P.Z₂_measurable
      C.independent_senders hpair
  have hφ : Measurable (fun q : Fin C.M₂ × C.R₂ ↦ (q.1, C.encoder₂ q)) :=
    measurable_fst.prodMk C.encoder₂_measurable
  have hψ : Measurable (fun q : (Fin C.M₁ × C.R₁) × Block n ↦
      (C.encoder₁ q.1, q.2)) :=
    (C.encoder₁_measurable.comp measurable_fst).prodMk measurable_snd
  have hindep : IndepFun u z C.law := by
    change IndepFun (fun ω ↦ ((C.source₂ ω).1, C.encoder₂ (C.source₂ ω)))
      (fun ω ↦ (C.encoder₁ (C.source₁ ω), P.Z₂ ω)) C.law
    simpa only [Function.comp_def] using hBAC.comp hφ hψ
  have hm := condIndepFun_of_indepFun_sender_noise C.law u Prod.snd Prod.fst z
    (fun p : Block n × (Block n × Block n) ↦ a • p.2.1 + p.1 + p.2.2)
    hu measurable_snd measurable_fst hz (by fun_prop) hindep
  have hm' : (fun ω ↦ C.W₂ ω) ⟂ᵢ[C.X₂, C.X₂_measurable; C.law]
      (fun ω ↦ a • C.X₁ ω + C.X₂ ω + P.Z₂ ω) := by
    simpa only [u, z, Function.comp_def] using hm
  exact CondIndepFun.congr_right_of_ae
    (hX := C.X₂_measurable) (hW := C.W₂_measurable)
    (hY := (((measurable_const_smul a).comp C.X₁_measurable).add
      C.X₂_measurable).add P.Z₂_measurable) (hY' := C.Y₂_measurable)
    hm' P.channel₂.symm

/-- On a genie fiber, the second input stays conditionally independent of
its Gaussian noise after revelation of the first codeword. -/
theorem genie_input_noise_condIndep {n : ℕ} (C : FiniteTwoUserBlockCode n) {a : ℝ}
    (P : GaussianZPhysicalCode C a) :
    C.X₂ ⟂ᵢ[C.X₁, C.X₁_measurable; C.law] P.Z₂ := by
  let u : C.Ω → Block n × Block n := fun ω ↦ (C.X₂ ω, C.X₁ ω)
  have hu : Measurable u := C.X₂_measurable.prodMk C.X₁_measurable
  have hφ : Measurable (fun q : (Fin C.M₁ × C.R₁) × (Fin C.M₂ × C.R₂) ↦
      (C.encoder₂ q.2, C.encoder₁ q.1)) :=
    (C.encoder₂_measurable.comp measurable_snd).prodMk
      (C.encoder₁_measurable.comp measurable_fst)
  have hindep : IndepFun u P.Z₂ C.law := by
    change IndepFun (fun ω ↦ (C.encoder₂ (C.source₂ ω), C.encoder₁ (C.source₁ ω)))
      P.Z₂ C.law
    simpa only [Function.comp_def] using
      P.independent_senders_noises.comp hφ measurable_snd
  simpa only [u, Function.comp_def] using
    (condIndepFun_of_indepFun_sender_noise C.law u Prod.snd Prod.fst P.Z₂
      (fun p : Block n × Block n ↦ p.2) hu measurable_snd measurable_fst
      P.Z₂_measurable measurable_snd hindep)

/-- The genie receiver has a receiver Markov chain after conditioning on both
its own input and the revealed first codeword. -/
theorem genie_markov₂_conditioned {n : ℕ} (C : FiniteTwoUserBlockCode n) {a : ℝ}
    (P : GaussianZPhysicalCode C a) :
    C.W₂ ⟂ᵢ[(fun ω ↦ (C.X₂ ω, C.X₁ ω)),
      C.X₂_measurable.prodMk C.X₁_measurable; C.law] receiver₂Subtracted C a P := by
  let u : C.Ω → Fin C.M₂ × (Block n × Block n) :=
    fun ω ↦ (C.W₂ ω, (C.X₂ ω, C.X₁ ω))
  have hu : Measurable u :=
    C.W₂_measurable.prodMk (C.X₂_measurable.prodMk C.X₁_measurable)
  have hφ : Measurable (fun q : (Fin C.M₁ × C.R₁) × (Fin C.M₂ × C.R₂) ↦
      (q.2.1, (C.encoder₂ q.2, C.encoder₁ q.1))) :=
    (measurable_fst.comp measurable_snd).prodMk
      ((C.encoder₂_measurable.comp measurable_snd).prodMk
        (C.encoder₁_measurable.comp measurable_fst))
  have hindep : IndepFun u P.Z₂ C.law := by
    change IndepFun (fun ω ↦ ((C.source₂ ω).1,
      (C.encoder₂ (C.source₂ ω), C.encoder₁ (C.source₁ ω)))) P.Z₂ C.law
    simpa only [Function.comp_def] using
      P.independent_senders_noises.comp hφ measurable_snd
  have hm := condIndepFun_of_indepFun_sender_noise C.law u Prod.snd Prod.fst P.Z₂
    (fun p : (Block n × Block n) × Block n ↦ p.1.1 + p.2)
    hu measurable_snd measurable_fst P.Z₂_measurable
    ((measurable_fst.comp measurable_fst).add measurable_snd) hindep
  have hm' : (fun ω ↦ C.W₂ ω) ⟂ᵢ[(fun ω ↦ (C.X₂ ω, C.X₁ ω)),
      C.X₂_measurable.prodMk C.X₁_measurable; C.law]
      (fun ω ↦ C.X₂ ω + P.Z₂ ω) := by
    simpa only [u, Function.comp_def] using hm
  exact CondIndepFun.congr_right_of_ae
    (hX := C.X₂_measurable.prodMk C.X₁_measurable) (hW := C.W₂_measurable)
    (hY := C.X₂_measurable.add P.Z₂_measurable)
    (hY' := C.Y₂_measurable.sub ((measurable_const_smul a).comp C.X₁_measurable))
    hm' (receiver₂Subtracted_channel C P).symm

/-- Its noise law is the same standard Gaussian on `X₁` regular conditional
fibers; no positive-probability restriction is used. -/
theorem genie_noise_condDistrib {n : ℕ} (C : FiniteTwoUserBlockCode n) {a : ℝ}
    (P : GaussianZPhysicalCode C a) :
    condDistrib P.Z₂ C.X₁ C.law =ᵐ[C.law.map C.X₁]
      Kernel.const (Block n) (stdGaussian (Block n)) := by
  have hpair : IndepFun (fun ω ↦ (C.source₁ ω, C.source₂ ω)) P.Z₂ C.law := by
    simpa only [Function.comp_def, id_eq] using
      P.independent_senders_noises.comp measurable_id measurable_snd
  have hindep : IndepFun C.X₁ P.Z₂ C.law := by
    have hφ : Measurable (fun q : (Fin C.M₁ × C.R₁) × (Fin C.M₂ × C.R₂) ↦
        C.encoder₁ q.1) := C.encoder₁_measurable.comp measurable_fst
    change IndepFun (fun ω ↦ C.encoder₁ (C.source₁ ω)) P.Z₂ C.law
    simpa only [Function.comp_def, id_eq] using hpair.comp hφ measurable_id
  have h := condDistrib_eq_const_of_indepFun C.law C.X₁ P.Z₂
    C.X₁_measurable P.Z₂_measurable hindep
  rwa [P.noise₂_law] at h

end
end GaussianZ.PhysicalCoding

namespace GaussianZ.PhysicalCoding

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory

open GaussianZ.FiniteCode
open GaussianZ.FiniteCode.FiniteTwoUserBlockCode
open GaussianZ.RegularChannel
open GaussianZ.ConditionalInformation

/-- Genie subtraction changes the observation by a left-invertible conditional
recoding, hence leaves actual vector conditional MI unchanged even at `∞`. -/
theorem cmi_genie_subtracted {n : ℕ} (C : FiniteTwoUserBlockCode n) {a : ℝ}
    (P : GaussianZPhysicalCode C a) :
    cmi C.law C.X₁ C.X₂ C.Y₂ =
      cmi C.law C.X₁ C.X₂ (receiver₂Subtracted C a P) := by
  let g : Block n × Block n → Block n := fun p ↦ p.2 - a • p.1
  let g' : Block n × Block n → Block n := fun p ↦ p.2 + a • p.1
  have hg : Measurable g := measurable_snd.sub
    ((measurable_const_smul a).comp measurable_fst)
  have hg' : Measurable g' := measurable_snd.add
    ((measurable_const_smul a).comp measurable_fst)
  have hleft : ∀ x v, g' (x, g (x, v)) = v := by
    intro x v
    dsimp only [g, g']
    abel
  symm
  change cmi C.law C.X₁ C.X₂ (fun ω ↦ C.Y₂ ω - a • C.X₁ ω) = cmi C.law C.X₁ C.X₂ C.Y₂
  exact cmi_conditional_map_right_eq_of_leftInverse C.law C.X₁ C.X₂ C.Y₂
    C.X₁_measurable C.X₂_measurable C.Y₂_measurable g hg g' hg' hleft

/-- The regular genie Markov theorem is exactly a zero-CMI statement for the
message, the subtracted observation, and the joint conditioning variable. -/
theorem genie_message_cmi_eq_zero {n : ℕ} (C : FiniteTwoUserBlockCode n) {a : ℝ}
    (P : GaussianZPhysicalCode C a) :
    cmi C.law (fun ω ↦ (C.X₂ ω, C.X₁ ω)) C.W₂ (receiver₂Subtracted C a P) = 0 := by
  exact cmi_eq_zero_of_condIndepFun C.law (fun ω ↦ (C.X₂ ω, C.X₁ ω)) C.W₂
    (receiver₂Subtracted C a P) (C.X₂_measurable.prodMk C.X₁_measurable)
    C.W₂_measurable
    (C.Y₂_measurable.sub ((measurable_const_smul a).comp C.X₁_measurable))
    (genie_markov₂_conditioned C P)

/-- Real form of the exact genie transition, with no finiteness silently
introduced or discarded. -/
theorem cmiReal_genie_subtracted {n : ℕ} (C : FiniteTwoUserBlockCode n) {a : ℝ}
    (P : GaussianZPhysicalCode C a) :
    cmiReal C.law C.X₁ C.X₂ C.Y₂ =
      cmiReal C.law C.X₁ C.X₂ (receiver₂Subtracted C a P) := by
  exact congrArg ENNReal.toReal (cmi_genie_subtracted C P)

end
end GaussianZ.PhysicalCoding

namespace GaussianZ.PhysicalCoding

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory

open GaussianZ.FiniteCode
open GaussianZ.FiniteCode.FiniteTwoUserBlockCode
open GaussianZ.RegularChannel
open GaussianZ.BlockGaussian
open GaussianZ.WeightedInformation

/-- The first receiver codeword MI is finite from the code's own second moment
and raw independent Gaussian noise. -/
theorem physical_information₁_ne_top {n : ℕ} (C : FiniteTwoUserBlockCode n) {a : ℝ}
    (P : GaussianZPhysicalCode C a) :
    mutualInformation C.law C.X₁ C.Y₁ ≠ ∞ := by
  have hpair : IndepFun (fun ω ↦ (C.source₁ ω, C.source₂ ω)) P.Z₁ C.law := by
    simpa only [Function.comp_def, id_eq] using
      P.independent_senders_noises.comp measurable_id measurable_fst
  have hindep : IndepFun C.X₁ P.Z₁ C.law := by
    have hφ : Measurable (fun q : (Fin C.M₁ × C.R₁) × (Fin C.M₂ × C.R₂) ↦
        C.encoder₁ q.1) := C.encoder₁_measurable.comp measurable_fst
    change IndepFun (fun ω ↦ C.encoder₁ (C.source₁ ω)) P.Z₁ C.law
    simpa only [Function.comp_def, id_eq] using hpair.comp hφ measurable_id
  exact rawAWGN_mi_ne_top_of_add_ae C.law C.X₁ P.Z₁ C.Y₁
    C.X₁_measurable P.Z₁_measurable C.Y₁_measurable hindep P.noise₁_law
    P.channel₁ (C.integrable_X₁.div_const 2)

/-- After genie subtraction, receiver 2 has finite actual codeword MI. -/
theorem physical_information₂_subtracted_ne_top {n : ℕ}
    (C : FiniteTwoUserBlockCode n) {a : ℝ} (P : GaussianZPhysicalCode C a) :
    mutualInformation C.law C.X₂ (receiver₂Subtracted C a P) ≠ ∞ := by
  have hpair : IndepFun (fun ω ↦ (C.source₁ ω, C.source₂ ω)) P.Z₂ C.law := by
    simpa only [Function.comp_def, id_eq] using
      P.independent_senders_noises.comp measurable_id measurable_snd
  have hindep : IndepFun C.X₂ P.Z₂ C.law := by
    have hφ : Measurable (fun q : (Fin C.M₁ × C.R₁) × (Fin C.M₂ × C.R₂) ↦
        C.encoder₂ q.2) := C.encoder₂_measurable.comp measurable_snd
    change IndepFun (fun ω ↦ C.encoder₂ (C.source₂ ω)) P.Z₂ C.law
    simpa only [Function.comp_def, id_eq] using hpair.comp hφ measurable_id
  exact rawAWGN_mi_ne_top_of_add_ae C.law C.X₂ P.Z₂ (receiver₂Subtracted C a P)
    C.X₂_measurable P.Z₂_measurable
    (C.Y₂_measurable.sub ((measurable_const_smul a).comp C.X₁_measurable))
    hindep P.noise₂_law (receiver₂Subtracted_channel C P) (C.integrable_X₂.div_const 2)

/-- Costa rescaling preserves the finite genie-subtracted MI, including its
real-valued interpretation through the explicitly finite left side. -/
theorem physical_information₂_subtracted_inv_smul_ne_top {n : ℕ}
    (C : FiniteTwoUserBlockCode n) {a : ℝ} (P : GaussianZPhysicalCode C a)
    (ha : a ≠ 0) :
    mi C.law (fun ω ↦ a⁻¹ • C.X₂ ω)
      (fun ω ↦ a⁻¹ • receiver₂Subtracted C a P ω) ≠ ∞ := by
  rw [mi_inv_smul C.law C.X₂ (receiver₂Subtracted C a P) C.X₂_measurable
    (C.Y₂_measurable.sub ((measurable_const_smul a).comp C.X₁_measurable)) ha]
  exact physical_information₂_subtracted_ne_top C P

end
end GaussianZ.PhysicalCoding

namespace GaussianZ.PhysicalCoding

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory

open GaussianZ.FiniteCode
open GaussianZ.FiniteCode.FiniteTwoUserBlockCode
open GaussianZ.WeightedInformation

/-- **Scoped source recoding bridge.** This transports the existing code's
`information₂_finite` field through Costa's original unconditioned scaling;
it is not presented as a derivation of that field from raw independence. -/
theorem information₂_inv_smul_ne_top_of_code_field {n : ℕ}
    (C : FiniteTwoUserBlockCode n) {a : ℝ} (ha : a ≠ 0) :
    mi C.law (fun ω ↦ a⁻¹ • C.X₂ ω) (fun ω ↦ a⁻¹ • C.Y₂ ω) ≠ ∞ := by
  rw [mi_inv_smul C.law C.X₂ C.Y₂ C.X₂_measurable C.Y₂_measurable ha]
  exact C.information₂_finite

end
end GaussianZ.PhysicalCoding
