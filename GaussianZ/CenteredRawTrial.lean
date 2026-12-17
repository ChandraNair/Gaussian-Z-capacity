import GaussianZ.PhysicalEnvelope
import GaussianZ.RawPhysicalCode
import GaussianZ.BlockGaussianCrossEntropy

/-!
# Global centering of genuine finite Gaussian-Z trials

A raw physical code is recentered by subtracting the two expected codewords.
The sources and noises are unchanged, while both channel outputs receive the
corresponding deterministic translations.  Thus the construction preserves
all physical laws and mutual informations and lowers expected power by the
squared means.  No Gaussian input or power constraint is assumed.
-/

namespace GaussianZ.PhysicalEnvelope.Centering

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory

open GaussianZ FiniteCode RegularChannel InformationFiniteness
open GaussianZ.FiniteCode.FiniteTwoUserBlockCode
open GaussianZ.PhysicalCoding.RawAudit

/-- Finite second moment on a probability space gives a finite first moment. -/
theorem integrable_of_integrable_norm_sq
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (μ : Measure Ω) [IsFiniteMeasure μ] (X : Ω → E)
    (hX : AEStronglyMeasurable X μ)
    (hX2 : Integrable (fun ω ↦ ‖X ω‖ ^ 2) μ) : Integrable X μ :=
  (memLp_two_iff_integrable_sq_norm hX).2 hX2 |>.integrable (by norm_num)

/-- Separate deterministic translations leave KL mutual information unchanged. -/
theorem mi_sub_const
    {Ω E F : Type*} [MeasurableSpace Ω]
    [AddGroup E] [MeasurableSpace E] [MeasurableAdd E]
    [AddGroup F] [MeasurableSpace F] [MeasurableAdd F]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → E) (Y : Ω → F) (hX : Measurable X) (hY : Measurable Y)
    (c : E) (d : F) :
    WeightedInformation.mi μ (fun ω ↦ X ω - c) (fun ω ↦ Y ω - d) =
      WeightedInformation.mi μ X Y := by
  let eX : E ≃ᵐ E := MeasurableEquiv.addRight (-c)
  let eY : F ≃ᵐ F := MeasurableEquiv.addRight (-d)
  simpa only [eX, eY, MeasurableEquiv.coe_addRight, sub_eq_add_neg] using
    WeightedInformation.mi_map_measurableEquiv μ X Y hX hY eX eY

variable {n : ℕ} {a : ℝ}
variable (C : FiniteTwoUserBlockCode n) (P : GaussianZPhysicalCode C a)

/-- Expected first codeword. -/
noncomputable def meanOne : FiniteCode.Block n := ∫ ω, C.X₁ ω ∂C.law

/-- Expected second codeword. -/
noncomputable def meanTwo : FiniteCode.Block n := ∫ ω, C.X₂ ω ∂C.law

lemma integrable_X_one : Integrable C.X₁ C.law :=
  integrable_of_integrable_norm_sq C.law C.X₁
    C.X₁_measurable.aestronglyMeasurable C.integrable_X₁

lemma integrable_X_two : Integrable C.X₂ C.law :=
  integrable_of_integrable_norm_sq C.law C.X₂
    C.X₂_measurable.aestronglyMeasurable C.integrable_X₂

lemma integrable_centered_X_one_sq :
    Integrable (fun ω ↦ ‖C.X₁ ω - meanOne C‖ ^ 2) C.law := by
  exact (GaussianZ.PhysicalCoding.PricedBlock.integral_centered_norm_sq
    C.law C.X₁ (integrable_X_one C) C.integrable_X₁).1

lemma integrable_centered_X_two_sq :
    Integrable (fun ω ↦ ‖C.X₂ ω - meanTwo C‖ ^ 2) C.law := by
  exact (GaussianZ.PhysicalCoding.PricedBlock.integral_centered_norm_sq
    C.law C.X₂ (integrable_X_two C) C.integrable_X₂).1

/-- The recentered code, with the same sources and noises as the original.
Decoders undo the output translations, although decoders are irrelevant to
the priced dual itself. -/
noncomputable def rawRecenter : RawGaussianZCode n a where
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
  encoder₁ := fun s ↦ C.encoder₁ s - meanOne C
  encoder₂ := fun s ↦ C.encoder₂ s - meanTwo C
  encoder₁_measurable := C.encoder₁_measurable.sub measurable_const
  encoder₂_measurable := C.encoder₂_measurable.sub measurable_const
  Y₁ := fun ω ↦ C.Y₁ ω - meanOne C
  Y₂ := fun ω ↦ C.Y₂ ω - (a • meanOne C + meanTwo C)
  Y₁_measurable := C.Y₁_measurable.sub measurable_const
  Y₂_measurable := C.Y₂_measurable.sub measurable_const
  decoder₁ := fun y ↦ C.decoder₁ (y + meanOne C)
  decoder₂ := fun y ↦ C.decoder₂ (y + (a • meanOne C + meanTwo C))
  decoder₁_measurable := C.decoder₁_measurable.comp (measurable_add_const _)
  decoder₂_measurable := C.decoder₂_measurable.comp (measurable_add_const _)
  uniform₁ := C.uniform₁
  uniform₂ := C.uniform₂
  independent_senders := C.independent_senders
  integrable_X₁ := integrable_centered_X_one_sq C
  integrable_X₂ := integrable_centered_X_two_sq C
  Z₁ := P.Z₁
  Z₂ := P.Z₂
  Z₁_measurable := P.Z₁_measurable
  Z₂_measurable := P.Z₂_measurable
  noise₁_law := P.noise₁_law
  noise₂_law := P.noise₂_law
  independent_senders_noises := P.independent_senders_noises
  independent_noises := P.independent_noises
  channel₁ := by
    filter_upwards [P.channel₁] with ω hω
    change C.Y₁ ω - meanOne C = C.X₁ ω - meanOne C + P.Z₁ ω
    rw [hω]
    abel
  channel₂ := by
    filter_upwards [P.channel₂] with ω hω
    change C.Y₂ ω - (a • meanOne C + meanTwo C) =
      a • (C.X₁ ω - meanOne C) +
        (C.X₂ ω - meanTwo C) + P.Z₂ ω
    rw [hω]
    simp only [smul_sub]
    abel

/-- The recentered finite code and its genuine physical realization. -/
noncomputable def centeredCode : FiniteTwoUserBlockCode n :=
  (rawRecenter C P).toFiniteTwoUserBlockCode

noncomputable def centeredPhysical : GaussianZPhysicalCode (centeredCode C P) a :=
  (rawRecenter C P).toGaussianZPhysicalCode

@[simp] lemma centeredCode_law : (centeredCode C P).law = C.law := rfl
@[simp] lemma centeredCode_X_one (ω : C.Ω) :
    (centeredCode C P).X₁ ω = C.X₁ ω - meanOne C := rfl
@[simp] lemma centeredCode_X_two (ω : C.Ω) :
    (centeredCode C P).X₂ ω = C.X₂ ω - meanTwo C := rfl
@[simp] lemma centeredCode_Y_one (ω : C.Ω) :
    (centeredCode C P).Y₁ ω = C.Y₁ ω - meanOne C := rfl
@[simp] lemma centeredCode_Y_two (ω : C.Ω) :
    (centeredCode C P).Y₂ ω = C.Y₂ ω - (a • meanOne C + meanTwo C) := rfl

lemma centeredCode_mean_one :
    (∫ ω, (centeredCode C P).X₁ ω ∂(centeredCode C P).law) = 0 := by
  change (∫ ω, C.X₁ ω - meanOne C ∂C.law) = 0
  rw [integral_sub (integrable_X_one C) (integrable_const _), integral_const]
  simp [meanOne]

lemma centeredCode_mean_two :
    (∫ ω, (centeredCode C P).X₂ ω ∂(centeredCode C P).law) = 0 := by
  change (∫ ω, C.X₂ ω - meanTwo C ∂C.law) = 0
  rw [integral_sub (integrable_X_two C) (integrable_const _), integral_const]
  simp [meanTwo]

lemma centeredCode_information_one :
    FiniteCode.mutualInformation (centeredCode C P).law
      (centeredCode C P).X₁ (centeredCode C P).Y₁ =
    FiniteCode.mutualInformation C.law C.X₁ C.Y₁ := by
  exact mi_sub_const C.law C.X₁ C.Y₁ C.X₁_measurable C.Y₁_measurable
    (meanOne C) (meanOne C)

lemma centeredCode_information_two :
    FiniteCode.mutualInformation (centeredCode C P).law
      (centeredCode C P).X₂ (centeredCode C P).Y₂ =
    FiniteCode.mutualInformation C.law C.X₂ C.Y₂ := by
  exact mi_sub_const C.law C.X₂ C.Y₂ C.X₂_measurable C.Y₂_measurable
    (meanTwo C) (a • meanOne C + meanTwo C)

@[simp] lemma centeredCode_W_one (ω : C.Ω) :
    (centeredCode C P).W₁ ω = C.W₁ ω := rfl
@[simp] lemma centeredCode_W_two (ω : C.Ω) :
    (centeredCode C P).W₂ ω = C.W₂ ω := rfl

@[simp] lemma centeredCode_decoded_one (ω : C.Ω) :
    (centeredCode C P).decoder₁ ((centeredCode C P).Y₁ ω) = C.decoder₁ (C.Y₁ ω) := by
  change C.decoder₁ (C.Y₁ ω - meanOne C + meanOne C) = C.decoder₁ (C.Y₁ ω)
  rw [sub_add_cancel]

@[simp] lemma centeredCode_decoded_two (ω : C.Ω) :
    (centeredCode C P).decoder₂ ((centeredCode C P).Y₂ ω) = C.decoder₂ (C.Y₂ ω) := by
  change C.decoder₂ (C.Y₂ ω - (a • meanOne C + meanTwo C) +
    (a • meanOne C + meanTwo C)) = C.decoder₂ (C.Y₂ ω)
  rw [sub_add_cancel]

lemma centeredCode_error_one : (centeredCode C P).error₁ = C.error₁ := by
  unfold FiniteTwoUserBlockCode.error₁
  apply congrArg C.law.real
  ext ω
  change (¬ C.decoder₁ (C.Y₁ ω - meanOne C + meanOne C) = C.W₁ ω) ↔
    (¬ C.decoder₁ (C.Y₁ ω) = C.W₁ ω)
  rw [sub_add_cancel]

lemma centeredCode_error_two : (centeredCode C P).error₂ = C.error₂ := by
  unfold FiniteTwoUserBlockCode.error₂
  apply congrArg C.law.real
  ext ω
  change (¬ C.decoder₂ (C.Y₂ ω - (a • meanOne C + meanTwo C) +
    (a • meanOne C + meanTwo C)) = C.W₂ ω) ↔
    (¬ C.decoder₂ (C.Y₂ ω) = C.W₂ ω)
  rw [sub_add_cancel]

@[simp] lemma centeredCode_rate_one : (centeredCode C P).rate₁ = C.rate₁ := rfl
@[simp] lemma centeredCode_rate_two : (centeredCode C P).rate₂ = C.rate₂ := rfl

lemma centeredCode_power_one :
    (centeredCode C P).power₁ = C.power₁ - ‖meanOne C‖ ^ 2 := by
  exact (GaussianZ.PhysicalCoding.PricedBlock.integral_centered_norm_sq
    C.law C.X₁ (integrable_X_one C) C.integrable_X₁).2

lemma centeredCode_power_two :
    (centeredCode C P).power₂ = C.power₂ - ‖meanTwo C‖ ^ 2 := by
  exact (GaussianZ.PhysicalCoding.PricedBlock.integral_centered_norm_sq
    C.law C.X₂ (integrable_X_two C) C.integrable_X₂).2


lemma centeredCode_power_le {P₁ P₂ : ℝ}
    (h : C.PowerConstrained P₁ P₂) : (centeredCode C P).PowerConstrained P₁ P₂ := by
  constructor
  · rw [centeredCode_power_one]
    exact (sub_le_self _ (sq_nonneg _)).trans h.1
  · rw [centeredCode_power_two]
    exact (sub_le_self _ (sq_nonneg _)).trans h.2


/-- Centering as a raw physical trial, including its physical realization. -/
noncomputable def centeredTrial {p : Params} {n : ℕ} (t : RawTrial p n) :
    RawTrial p n :=
  ⟨centeredCode t.1 t.2, centeredPhysical t.1 t.2⟩

lemma rawValue_centeredTrial (p : Params) (v : ℝ) {n : ℕ} (t : RawTrial p n) :
    rawValue p v (centeredTrial t) = rawValue p v t := by
  have h₁ : WeightedInformation.mi (centeredTrial t).1.law
      (centeredTrial t).1.X₁ (centeredTrial t).1.Y₁ =
      WeightedInformation.mi t.1.law t.1.X₁ t.1.Y₁ := by
    exact centeredCode_information_one t.1 t.2
  have h₂ : WeightedInformation.mi (centeredTrial t).1.law
      (fun ω ↦ p.a⁻¹ • (centeredTrial t).1.X₂ ω)
      (fun ω ↦ p.a⁻¹ • (centeredTrial t).1.Y₂ ω) =
      WeightedInformation.mi t.1.law
        (fun ω ↦ p.a⁻¹ • t.1.X₂ ω) (fun ω ↦ p.a⁻¹ • t.1.Y₂ ω) := by
    calc
      WeightedInformation.mi (centeredTrial t).1.law
          (fun ω ↦ p.a⁻¹ • (centeredTrial t).1.X₂ ω)
          (fun ω ↦ p.a⁻¹ • (centeredTrial t).1.Y₂ ω) =
          WeightedInformation.mi (centeredTrial t).1.law
            (centeredTrial t).1.X₂ (centeredTrial t).1.Y₂ := by
        exact WeightedInformation.mi_inv_smul (centeredTrial t).1.law
          (centeredTrial t).1.X₂ (centeredTrial t).1.Y₂
          (centeredTrial t).1.X₂_measurable (centeredTrial t).1.Y₂_measurable
          (ne_of_gt p.ha)
      _ = WeightedInformation.mi t.1.law t.1.X₂ t.1.Y₂ := by
        exact centeredCode_information_two t.1 t.2
      _ = WeightedInformation.mi t.1.law
          (fun ω ↦ p.a⁻¹ • t.1.X₂ ω) (fun ω ↦ p.a⁻¹ • t.1.Y₂ ω) := by
        symm
        exact WeightedInformation.mi_inv_smul t.1.law t.1.X₂ t.1.Y₂
          t.1.X₂_measurable t.1.Y₂_measurable (ne_of_gt p.ha)
  unfold rawValue WeightedInformation.weightedInformation
  apply congrArg ENNReal.toReal
  unfold WeightedInformation.weightedInformationENN
  rw [h₁, h₂]

lemma rawPowerOne_centeredTrial {p : Params} {n : ℕ} (t : RawTrial p n) :
    rawPowerOne (centeredTrial t) = rawPowerOne t - ‖meanOne t.1‖ ^ 2 := by
  exact centeredCode_power_one t.1 t.2

lemma rawPowerTwo_centeredTrial (p : Params) {n : ℕ} (t : RawTrial p n) :
    rawPowerTwo p (centeredTrial t) = rawPowerTwo p t -
      WeightedInformation.normalizedPower p.a (‖meanTwo t.1‖ ^ 2) := by
  calc
    rawPowerTwo p (centeredTrial t) =
        WeightedInformation.normalizedPower p.a (centeredCode t.1 t.2).power₂ := by
      exact WeightedInformation.blockPower_inv_smul t.1.law
        (fun ω ↦ (centeredCode t.1 t.2).X₂ ω) p.a
    _ = WeightedInformation.normalizedPower p.a
        (t.1.power₂ - ‖meanTwo t.1‖ ^ 2) := by rw [centeredCode_power_two]
    _ = WeightedInformation.normalizedPower p.a t.1.power₂ -
        WeightedInformation.normalizedPower p.a (‖meanTwo t.1‖ ^ 2) := by
      unfold WeightedInformation.normalizedPower
      ring
    _ = rawPowerTwo p t -
        WeightedInformation.normalizedPower p.a (‖meanTwo t.1‖ ^ 2) := by
      unfold rawPowerTwo
      rw [WeightedInformation.blockPower_inv_smul]
      rfl

/-- A raw trial is centered when both genuine vector codeword means vanish. -/
def IsCenteredRawTrial {p : Params} {n : ℕ} (t : RawTrial p n) : Prop :=
  (∫ ω, t.1.X₁ ω ∂t.1.law) = 0 ∧ (∫ ω, t.1.X₂ ω ∂t.1.law) = 0

lemma isCenteredRawTrial_centeredTrial {p : Params} {n : ℕ} (t : RawTrial p n) :
    IsCenteredRawTrial (centeredTrial t) :=
  ⟨centeredCode_mean_one t.1 t.2, centeredCode_mean_two t.1 t.2⟩

/-- The exact priced expression on one raw trial. -/
noncomputable def rawPricedValue (p : Params) (v : ℝ) {n : ℕ} (t : RawTrial p n) : ℝ :=
  rawValue p v t - OperationalGeometry.contactLambda₁ p * rawPowerOne t -
    OperationalGeometry.contactLambda₂ p v * rawPowerTwo p t

/-- The frozen Gaussian contact bound at block length `n`. -/
noncomputable def rawPricedContactBound (p : Params) (v : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * (GaussianZ.Region.weightedValue
    (GaussianZ.Region.contactBeta p v) (GaussianZ.Region.gaussianPoint p v) -
    OperationalGeometry.contactLambda₁ p * p.P₁ -
    OperationalGeometry.contactLambda₂ p v * OperationalGeometry.equivalentPower p)

lemma rawPricedContactDual_iff_trials (p : Params) :
    OperationalGeometry.RawPricedContactDual p ↔
      ∀ v ∈ GaussianZ.Region.privatePowerInterval p,
        ∀ (n : ℕ) (t : RawTrial p n), 0 < n →
          rawPricedValue p v t ≤ rawPricedContactBound p v n := by
  constructor
  · intro h v hv n t hn
    exact h v hv n t.1 t.2 hn
  · intro h v hv n C P hn
    exact h v hv n ⟨C, P⟩ hn

/-- The precise remaining analytic statement after global centering.  It is
kept conditional: no physical positivity or priced dual is asserted here. -/
def CenteredRawPricedContactDual (p : Params) : Prop :=
  ∀ v ∈ GaussianZ.Region.privatePowerInterval p,
    ∀ (n : ℕ) (t : RawTrial p n), 0 < n → IsCenteredRawTrial t →
      rawPricedValue p v t ≤ rawPricedContactBound p v n

/-- Centering strictly reduces the priced power terms while leaving the raw
information value unchanged. -/
lemma rawPricedValue_le_centeredTrial (p : Params) {v : ℝ} (hv : 0 ≤ v)
    {n : ℕ} (t : RawTrial p n) :
    rawPricedValue p v t ≤ rawPricedValue p v (centeredTrial t) := by
  unfold rawPricedValue
  rw [rawValue_centeredTrial, rawPowerOne_centeredTrial, rawPowerTwo_centeredTrial]
  have h₁ : 0 ≤ OperationalGeometry.contactLambda₁ p * ‖meanOne t.1‖ ^ 2 :=
    mul_nonneg (OperationalGeometry.contactLambda₁_pos p).le (sq_nonneg _)
  have h₂ : 0 ≤ OperationalGeometry.contactLambda₂ p v *
      WeightedInformation.normalizedPower p.a (‖meanTwo t.1‖ ^ 2) :=
    mul_nonneg (OperationalGeometry.contactLambda₂_pos p hv).le
      (div_nonneg (sq_nonneg _) (sq_nonneg _))
  nlinarith

/-- A bound proved only for centered physical trials covers every raw trial.
The centered analytic premise remains explicit and is not discharged here. -/
theorem rawPricedContactDual_of_centered (p : Params)
    (h : CenteredRawPricedContactDual p) :
    OperationalGeometry.RawPricedContactDual p := by
  rw [rawPricedContactDual_iff_trials]
  intro v hv n t hn
  exact (rawPricedValue_le_centeredTrial p hv.1 t).trans
    (h v hv n (centeredTrial t) hn (isCenteredRawTrial_centeredTrial t))


/-- The raw priced dual is exactly its centered-trial restriction.  The forward
implication is restriction; the reverse uses the genuine recentering trial. -/
theorem rawPricedContactDual_iff_centered (p : Params) :
    OperationalGeometry.RawPricedContactDual p ↔ CenteredRawPricedContactDual p := by
  constructor
  · intro h v hv n t hn _ht
    exact (rawPricedContactDual_iff_trials p).1 h v hv n t hn
  · exact rawPricedContactDual_of_centered p

end
end GaussianZ.PhysicalEnvelope.Centering

#print axioms GaussianZ.PhysicalEnvelope.Centering.rawRecenter
#print axioms GaussianZ.PhysicalEnvelope.Centering.centeredCode_information_one
#print axioms GaussianZ.PhysicalEnvelope.Centering.centeredCode_information_two
#print axioms GaussianZ.PhysicalEnvelope.Centering.centeredCode_power_one
#print axioms GaussianZ.PhysicalEnvelope.Centering.centeredCode_power_two
#print axioms GaussianZ.PhysicalEnvelope.Centering.rawValue_centeredTrial
#print axioms GaussianZ.PhysicalEnvelope.Centering.rawPowerTwo_centeredTrial
#print axioms GaussianZ.PhysicalEnvelope.Centering.rawPricedValue_le_centeredTrial
#print axioms GaussianZ.PhysicalEnvelope.Centering.rawPricedContactDual_of_centered
#print axioms GaussianZ.PhysicalEnvelope.Centering.centeredCode_error_one
#print axioms GaussianZ.PhysicalEnvelope.Centering.centeredCode_error_two
#print axioms GaussianZ.PhysicalEnvelope.Centering.centeredCode_power_le
#print axioms GaussianZ.PhysicalEnvelope.Centering.centeredPhysical
#print axioms GaussianZ.PhysicalEnvelope.Centering.centeredCode
#print axioms GaussianZ.PhysicalEnvelope.Centering.centeredCode_mean_one
#print axioms GaussianZ.PhysicalEnvelope.Centering.centeredCode_mean_two
#print axioms GaussianZ.PhysicalEnvelope.Centering.rawPowerOne_centeredTrial
#print axioms GaussianZ.PhysicalEnvelope.Centering.rawPricedContactDual_iff_trials
#print axioms GaussianZ.PhysicalEnvelope.Centering.rawPricedContactDual_iff_centered

-- Complete foundation audit for every declaration in this module.
#print axioms GaussianZ.PhysicalEnvelope.Centering.integrable_of_integrable_norm_sq
#print axioms GaussianZ.PhysicalEnvelope.Centering.mi_sub_const
#print axioms GaussianZ.PhysicalEnvelope.Centering.meanOne
#print axioms GaussianZ.PhysicalEnvelope.Centering.meanTwo
#print axioms GaussianZ.PhysicalEnvelope.Centering.integrable_X_one
#print axioms GaussianZ.PhysicalEnvelope.Centering.integrable_X_two
#print axioms GaussianZ.PhysicalEnvelope.Centering.integrable_centered_X_one_sq
#print axioms GaussianZ.PhysicalEnvelope.Centering.integrable_centered_X_two_sq
#print axioms GaussianZ.PhysicalEnvelope.Centering.centeredTrial
#print axioms GaussianZ.PhysicalEnvelope.Centering.IsCenteredRawTrial
#print axioms GaussianZ.PhysicalEnvelope.Centering.isCenteredRawTrial_centeredTrial
#print axioms GaussianZ.PhysicalEnvelope.Centering.rawPricedValue
#print axioms GaussianZ.PhysicalEnvelope.Centering.rawPricedContactBound
#print axioms GaussianZ.PhysicalEnvelope.Centering.CenteredRawPricedContactDual

#print axioms GaussianZ.PhysicalEnvelope.Centering.centeredCode_law
#print axioms GaussianZ.PhysicalEnvelope.Centering.centeredCode_X_one
#print axioms GaussianZ.PhysicalEnvelope.Centering.centeredCode_X_two
#print axioms GaussianZ.PhysicalEnvelope.Centering.centeredCode_Y_one
#print axioms GaussianZ.PhysicalEnvelope.Centering.centeredCode_Y_two
#print axioms GaussianZ.PhysicalEnvelope.Centering.centeredCode_W_one
#print axioms GaussianZ.PhysicalEnvelope.Centering.centeredCode_W_two
#print axioms GaussianZ.PhysicalEnvelope.Centering.centeredCode_decoded_one
#print axioms GaussianZ.PhysicalEnvelope.Centering.centeredCode_decoded_two
#print axioms GaussianZ.PhysicalEnvelope.Centering.centeredCode_rate_one
