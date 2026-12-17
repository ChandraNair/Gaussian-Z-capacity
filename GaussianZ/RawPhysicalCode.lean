import GaussianZ.OriginalInformation

/-!
# Raw physical codes without redundant Markov/finiteness premises

`FiniteTwoUserBlockCode` stores four fields which are consequences of an actual
Gaussian-Z realization: two receiver Markov statements and two mutual-
information finiteness statements.  This file checks that implication by
starting with a raw structure which does not have those four fields and then
constructing both the existing finite code and its existing physical
realization.  The proof uses only full-sender-pair independence, joint
independence from the noise pair, deterministic own-output decoders, the raw
channel equations and finite codeword second moments.
-/

namespace GaussianZ.PhysicalCoding.RawAudit

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory

open GaussianZ FiniteCode RegularChannel InformationFiniteness
open GaussianZ.FiniteCode.FiniteTwoUserBlockCode

abbrev Block (n : ℕ) := GaussianZ.FiniteCode.Block n

/-- The operational data and physical Gaussian-Z realization of a finite code,
without the four derivable `markov`/`information_finite` fields of
`FiniteTwoUserBlockCode`.  There is deliberately no hypothesis that a
sender's message is independent of its own private randomness. -/
structure RawGaussianZCode (n : ℕ) (a : ℝ) where
  M₁ : ℕ
  M₂ : ℕ
  [M₁_ne : NeZero M₁]
  [M₂_ne : NeZero M₂]
  Ω : Type
  [ms : MeasurableSpace Ω]
  [standard : StandardBorelSpace Ω]
  law : Measure Ω
  [prob : IsProbabilityMeasure law]
  R₁ : Type
  R₂ : Type
  [msR₁ : MeasurableSpace R₁]
  [msR₂ : MeasurableSpace R₂]
  source₁ : Ω → Fin M₁ × R₁
  source₂ : Ω → Fin M₂ × R₂
  source₁_measurable : Measurable source₁
  source₂_measurable : Measurable source₂
  encoder₁ : Fin M₁ × R₁ → Block n
  encoder₂ : Fin M₂ × R₂ → Block n
  encoder₁_measurable : Measurable encoder₁
  encoder₂_measurable : Measurable encoder₂
  Y₁ : Ω → Block n
  Y₂ : Ω → Block n
  Y₁_measurable : Measurable Y₁
  Y₂_measurable : Measurable Y₂
  decoder₁ : Block n → Fin M₁
  decoder₂ : Block n → Fin M₂
  decoder₁_measurable : Measurable decoder₁
  decoder₂_measurable : Measurable decoder₂
  uniform₁ : law.map (fun ω ↦ (source₁ ω).1) = uniformMessageLaw M₁
  uniform₂ : law.map (fun ω ↦ (source₂ ω).1) = uniformMessageLaw M₂
  independent_senders : IndepFun source₁ source₂ law
  integrable_X₁ : Integrable (fun ω ↦ ‖encoder₁ (source₁ ω)‖ ^ 2) law
  integrable_X₂ : Integrable (fun ω ↦ ‖encoder₂ (source₂ ω)‖ ^ 2) law
  Z₁ : Ω → Block n
  Z₂ : Ω → Block n
  Z₁_measurable : Measurable Z₁
  Z₂_measurable : Measurable Z₂
  noise₁_law : law.map Z₁ = stdGaussian (Block n)
  noise₂_law : law.map Z₂ = stdGaussian (Block n)
  independent_senders_noises : IndepFun
    (fun ω ↦ (source₁ ω, source₂ ω)) (fun ω ↦ (Z₁ ω, Z₂ ω)) law
  independent_noises : IndepFun Z₁ Z₂ law
  channel₁ : (fun ω ↦ Y₁ ω) =ᵐ[law] fun ω ↦ encoder₁ (source₁ ω) + Z₁ ω
  channel₂ : (fun ω ↦ Y₂ ω) =ᵐ[law]
    fun ω ↦ a • encoder₁ (source₁ ω) + encoder₂ (source₂ ω) + Z₂ ω

attribute [instance] RawGaussianZCode.M₁_ne RawGaussianZCode.M₂_ne
  RawGaussianZCode.ms RawGaussianZCode.standard RawGaussianZCode.prob
  RawGaussianZCode.msR₁ RawGaussianZCode.msR₂

namespace RawGaussianZCode

variable {n : ℕ} {a : ℝ} (C : RawGaussianZCode n a)

def W₁ : C.Ω → Fin C.M₁ := fun ω ↦ (C.source₁ ω).1
def W₂ : C.Ω → Fin C.M₂ := fun ω ↦ (C.source₂ ω).1
def X₁ : C.Ω → Block n := fun ω ↦ C.encoder₁ (C.source₁ ω)
def X₂ : C.Ω → Block n := fun ω ↦ C.encoder₂ (C.source₂ ω)

theorem W₁_measurable : Measurable C.W₁ := measurable_fst.comp C.source₁_measurable
theorem W₂_measurable : Measurable C.W₂ := measurable_fst.comp C.source₂_measurable
theorem X₁_measurable : Measurable C.X₁ :=
  C.encoder₁_measurable.comp C.source₁_measurable
theorem X₂_measurable : Measurable C.X₂ :=
  C.encoder₂_measurable.comp C.source₂_measurable

/-- Operational error, expected total-block power and finite-block rate,
with exactly the same conventions as `FiniteTwoUserBlockCode`. -/
noncomputable def error₁ : ℝ := C.law.real {ω | C.decoder₁ (C.Y₁ ω) ≠ C.W₁ ω}
noncomputable def error₂ : ℝ := C.law.real {ω | C.decoder₂ (C.Y₂ ω) ≠ C.W₂ ω}
noncomputable def power₁ : ℝ := ∫ ω, ‖C.X₁ ω‖ ^ 2 ∂C.law
noncomputable def power₂ : ℝ := ∫ ω, ‖C.X₂ ω‖ ^ 2 ∂C.law
noncomputable def rate₁ : ℝ := Real.log C.M₁ / (n : ℝ)
noncomputable def rate₂ : ℝ := Real.log C.M₂ / (n : ℝ)

/-- The complete sender pair is independent of either receiver noise. -/
theorem independent_senders_noise₁ :
    IndepFun (fun ω ↦ (C.source₁ ω, C.source₂ ω)) C.Z₁ C.law := by
  simpa only [Function.comp_def, id_eq] using
    C.independent_senders_noises.comp measurable_id measurable_fst

theorem independent_senders_noise₂ :
    IndepFun (fun ω ↦ (C.source₁ ω, C.source₂ ω)) C.Z₂ C.law := by
  simpa only [Function.comp_def, id_eq] using
    C.independent_senders_noises.comp measurable_id measurable_snd

/-- The joint codeword pair is independent of receiver-two noise. -/
theorem independent_input_pair_noise₂ :
    IndepFun (fun ω ↦ (C.X₁ ω, C.X₂ ω)) C.Z₂ C.law := by
  have hφ : Measurable
      (fun q : (Fin C.M₁ × C.R₁) × (Fin C.M₂ × C.R₂) ↦
        (C.encoder₁ q.1, C.encoder₂ q.2)) :=
    (C.encoder₁_measurable.comp measurable_fst).prodMk
      (C.encoder₂_measurable.comp measurable_snd)
  change IndepFun (fun ω ↦ (C.encoder₁ (C.source₁ ω), C.encoder₂ (C.source₂ ω)))
    C.Z₂ C.law
  simpa only [Function.comp_def, id_eq] using
    C.independent_senders_noise₂.comp hφ measurable_id

/-- Receiver-one Markov structure from raw full-pair sender/noise
independence. -/
theorem raw_markov₁ : C.W₁ ⟂ᵢ[C.X₁, C.X₁_measurable; C.law] C.Y₁ := by
  let u : C.Ω → Fin C.M₁ × Block n := fun ω ↦ (C.W₁ ω, C.X₁ ω)
  have hu : Measurable u := C.W₁_measurable.prodMk C.X₁_measurable
  have hφ : Measurable
      (fun q : (Fin C.M₁ × C.R₁) × (Fin C.M₂ × C.R₂) ↦
        (q.1.1, C.encoder₁ q.1)) :=
    (measurable_fst.comp measurable_fst).prodMk
      (C.encoder₁_measurable.comp measurable_fst)
  have hindep : IndepFun u C.Z₁ C.law := by
    change IndepFun (fun ω ↦ ((C.source₁ ω).1, C.encoder₁ (C.source₁ ω)))
      C.Z₁ C.law
    simpa only [Function.comp_def, id_eq] using
      C.independent_senders_noise₁.comp hφ measurable_id
  have hm := condIndepFun_of_indepFun_sender_noise C.law u Prod.snd Prod.fst C.Z₁
    (fun p : Block n × Block n ↦ p.1 + p.2) hu measurable_snd measurable_fst
    C.Z₁_measurable measurable_add hindep
  have hm' : (fun ω ↦ C.W₁ ω) ⟂ᵢ[C.X₁, C.X₁_measurable; C.law]
      (fun ω ↦ C.X₁ ω + C.Z₁ ω) := by
    simpa only [u, Function.comp_def] using hm
  exact CondIndepFun.congr_right_of_ae
    (hX := C.X₁_measurable) (hW := C.W₁_measurable)
    (hY := C.X₁_measurable.add C.Z₁_measurable) (hY' := C.Y₁_measurable)
    hm' C.channel₁.symm

/-- Original receiver-two Markov structure.  The proof does not use the
second sender's message/private-randomness independence. -/
theorem raw_markov₂ : C.W₂ ⟂ᵢ[C.X₂, C.X₂_measurable; C.law] C.Y₂ := by
  let u : C.Ω → Fin C.M₂ × Block n := fun ω ↦ (C.W₂ ω, C.X₂ ω)
  let z : C.Ω → Block n × Block n := fun ω ↦ (C.X₁ ω, C.Z₂ ω)
  have hu : Measurable u := C.W₂_measurable.prodMk C.X₂_measurable
  have hz : Measurable z := C.X₁_measurable.prodMk C.Z₂_measurable
  have hBAC : IndepFun C.source₂ (fun ω ↦ (C.source₁ ω, C.Z₂ ω)) C.law :=
    indepFun_snd_prodMk_of_indepFun C.law C.source₁ C.source₂ C.Z₂
      C.source₁_measurable C.source₂_measurable C.Z₂_measurable
      C.independent_senders C.independent_senders_noise₂
  have hφ : Measurable (fun q : Fin C.M₂ × C.R₂ ↦ (q.1, C.encoder₂ q)) :=
    measurable_fst.prodMk C.encoder₂_measurable
  have hψ : Measurable
      (fun q : (Fin C.M₁ × C.R₁) × Block n ↦ (C.encoder₁ q.1, q.2)) :=
    (C.encoder₁_measurable.comp measurable_fst).prodMk measurable_snd
  have hindep : IndepFun u z C.law := by
    change IndepFun (fun ω ↦ ((C.source₂ ω).1, C.encoder₂ (C.source₂ ω)))
      (fun ω ↦ (C.encoder₁ (C.source₁ ω), C.Z₂ ω)) C.law
    simpa only [Function.comp_def] using hBAC.comp hφ hψ
  have hm := condIndepFun_of_indepFun_sender_noise C.law u Prod.snd Prod.fst z
    (fun p : Block n × (Block n × Block n) ↦ a • p.2.1 + p.1 + p.2.2)
    hu measurable_snd measurable_fst hz (by fun_prop) hindep
  have hm' : (fun ω ↦ C.W₂ ω) ⟂ᵢ[C.X₂, C.X₂_measurable; C.law]
      (fun ω ↦ a • C.X₁ ω + C.X₂ ω + C.Z₂ ω) := by
    simpa only [u, z, Function.comp_def] using hm
  exact CondIndepFun.congr_right_of_ae
    (hX := C.X₂_measurable) (hW := C.W₂_measurable)
    (hY := (((measurable_const_smul a).comp C.X₁_measurable).add
      C.X₂_measurable).add C.Z₂_measurable) (hY' := C.Y₂_measurable)
    hm' C.channel₂.symm

/-- Raw AWGN reference argument for original receiver-one information. -/
theorem raw_information₁_ne_top :
    FiniteCode.mutualInformation C.law C.X₁ C.Y₁ ≠ ∞ := by
  have hφ : Measurable
      (fun q : (Fin C.M₁ × C.R₁) × (Fin C.M₂ × C.R₂) ↦ C.encoder₁ q.1) :=
    C.encoder₁_measurable.comp measurable_fst
  have hindep : IndepFun C.X₁ C.Z₁ C.law := by
    change IndepFun (fun ω ↦ C.encoder₁ (C.source₁ ω)) C.Z₁ C.law
    simpa only [Function.comp_def, id_eq] using
      C.independent_senders_noise₁.comp hφ measurable_id
  exact BlockGaussian.rawAWGN_mi_ne_top_of_add_ae C.law C.X₁ C.Z₁ C.Y₁
    C.X₁_measurable C.Z₁_measurable C.Y₁_measurable hindep C.noise₁_law
    C.channel₁ (C.integrable_X₁.div_const 2)

/-- Original (not genie-subtracted) receiver-two information is finite. -/
theorem raw_information₂_ne_top :
    FiniteCode.mutualInformation C.law C.X₂ C.Y₂ ≠ ∞ := by
  exact OriginalInformation.originalInformation₂_ne_top_of_raw C.law a
    C.X₁ C.X₂ C.Z₂ C.Y₂ C.X₁_measurable C.X₂_measurable C.Z₂_measurable
    C.Y₂_measurable C.independent_input_pair_noise₂ C.noise₂_law C.channel₂
    C.integrable_X₁ C.integrable_X₂

/-- The real weighted block sum is therefore available directly from the raw
physical premises; neither stored finiteness field is needed. -/
theorem raw_weightedInformation_eq {β : ℝ} (hβ : 0 ≤ β) :
    WeightedInformation.weightedInformation C.law C.X₁ C.Y₁ C.X₂ C.Y₂ β =
      (FiniteCode.mutualInformation C.law C.X₁ C.Y₁).toReal +
        β * (FiniteCode.mutualInformation C.law C.X₂ C.Y₂).toReal := by
  exact WeightedInformation.weightedInformation_eq C.law C.X₁ C.Y₁ C.X₂ C.Y₂
    hβ C.raw_information₁_ne_top C.raw_information₂_ne_top

/-- Construct the current finite-code object while *deriving*, not assuming,
its two Markov and two information-finiteness fields. -/
def toFiniteTwoUserBlockCode : FiniteTwoUserBlockCode n where
  M₁ := C.M₁
  M₂ := C.M₂
  Ω := C.Ω
  law := C.law
  R₁ := C.R₁
  R₂ := C.R₂
  source₁ := C.source₁
  source₂ := C.source₂
  source₁_measurable := C.source₁_measurable
  source₂_measurable := C.source₂_measurable
  encoder₁ := C.encoder₁
  encoder₂ := C.encoder₂
  encoder₁_measurable := C.encoder₁_measurable
  encoder₂_measurable := C.encoder₂_measurable
  Y₁ := C.Y₁
  Y₂ := C.Y₂
  Y₁_measurable := C.Y₁_measurable
  Y₂_measurable := C.Y₂_measurable
  decoder₁ := C.decoder₁
  decoder₂ := C.decoder₂
  decoder₁_measurable := C.decoder₁_measurable
  decoder₂_measurable := C.decoder₂_measurable
  uniform₁ := C.uniform₁
  uniform₂ := C.uniform₂
  independent_senders := C.independent_senders
  integrable_X₁ := C.integrable_X₁
  integrable_X₂ := C.integrable_X₂
  markov₁ := C.raw_markov₁
  markov₂ := C.raw_markov₂
  information₁_finite := C.raw_information₁_ne_top
  information₂_finite := C.raw_information₂_ne_top

/-- The same raw noise variables realize the constructed code in the existing
physical-code interface. -/
def toGaussianZPhysicalCode : GaussianZPhysicalCode C.toFiniteTwoUserBlockCode a where
  Z₁ := C.Z₁
  Z₂ := C.Z₂
  Z₁_measurable := C.Z₁_measurable
  Z₂_measurable := C.Z₂_measurable
  noise₁_law := C.noise₁_law
  noise₂_law := C.noise₂_law
  independent_senders_noises := C.independent_senders_noises
  independent_noises := C.independent_noises
  channel₁ := C.channel₁
  channel₂ := C.channel₂

@[simp] theorem toCode_X₁ (ω : C.Ω) : C.toFiniteTwoUserBlockCode.X₁ ω = C.X₁ ω := rfl
@[simp] theorem toCode_X₂ (ω : C.Ω) : C.toFiniteTwoUserBlockCode.X₂ ω = C.X₂ ω := rfl
@[simp] theorem toCode_W₁ (ω : C.Ω) : C.toFiniteTwoUserBlockCode.W₁ ω = C.W₁ ω := rfl
@[simp] theorem toCode_W₂ (ω : C.Ω) : C.toFiniteTwoUserBlockCode.W₂ ω = C.W₂ ω := rfl

/-- Explicit zero-dimensional check: both original KL mutual informations
vanish, independently of the Gaussian/log-density conventions. -/
theorem raw_information_eq_zero_zeroBlock (C : RawGaussianZCode 0 a) :
    FiniteCode.mutualInformation C.law C.X₁ C.Y₁ = 0 ∧
      FiniteCode.mutualInformation C.law C.X₂ C.Y₂ = 0 := by
  constructor
  · have hX : C.X₁ = fun _ ↦ (0 : Block 0) :=
      funext fun ω ↦ Subsingleton.elim _ _
    have hY : C.Y₁ = fun _ ↦ (0 : Block 0) :=
      funext fun ω ↦ Subsingleton.elim _ _
    rw [hX, hY]
    exact FiniteCode.mutualInformation_const C.law 0 0
  · exact OriginalInformation.originalInformation₂_zeroBlock_eq_zero C.law C.X₂ C.Y₂

/-- At blocklength zero the operational powers and defined real rates are
exactly zero; no positive-blocklength division is used. -/
theorem raw_power_rate_eq_zero_zeroBlock (C : RawGaussianZCode 0 a) :
    C.power₁ = 0 ∧ C.power₂ = 0 ∧ C.rate₁ = 0 ∧ C.rate₂ = 0 := by
  have hX₁ : C.X₁ = fun _ ↦ (0 : Block 0) := funext fun ω ↦ Subsingleton.elim _ _
  have hX₂ : C.X₂ = fun _ ↦ (0 : Block 0) := funext fun ω ↦ Subsingleton.elim _ _
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [power₁, power₂, rate₁, rate₂, hX₁, hX₂]

end RawGaussianZCode

end
end GaussianZ.PhysicalCoding.RawAudit

#print axioms GaussianZ.PhysicalCoding.RawAudit.RawGaussianZCode.raw_markov₁
#print axioms GaussianZ.PhysicalCoding.RawAudit.RawGaussianZCode.raw_markov₂
#print axioms GaussianZ.PhysicalCoding.RawAudit.RawGaussianZCode.raw_information₁_ne_top
#print axioms GaussianZ.PhysicalCoding.RawAudit.RawGaussianZCode.raw_information₂_ne_top
#print axioms GaussianZ.PhysicalCoding.RawAudit.RawGaussianZCode.raw_weightedInformation_eq
#print axioms GaussianZ.PhysicalCoding.RawAudit.RawGaussianZCode.toFiniteTwoUserBlockCode
#print axioms GaussianZ.PhysicalCoding.RawAudit.RawGaussianZCode.toGaussianZPhysicalCode
#print axioms GaussianZ.PhysicalCoding.RawAudit.RawGaussianZCode.raw_information_eq_zero_zeroBlock
#print axioms GaussianZ.PhysicalCoding.RawAudit.RawGaussianZCode.raw_power_rate_eq_zero_zeroBlock
