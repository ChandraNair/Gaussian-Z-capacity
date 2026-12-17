import GaussianZ.CriticalSlopeOperational

/-!
# Endpoint-only finite-code inputs for critical support

The critical-slope conclusion does not need the whole contact family.  This
module isolates the Sato finite-block inequality actually used by the proof,
then derives the support threshold from that raw physical-code inequality and
operational attainment of the Sato point.  Neither input is constructed here.
-/

namespace GaussianZ.CriticalSlope.EndpointReduction

noncomputable section

open GaussianZ
open GaussianZ.FiniteCode
open GaussianZ.FiniteCode.FiniteTwoUserBlockCode
open GaussianZ.OperationalGeometry

/-- The unpriced finite raw-code inequality at the Sato contact only.  This is
the Sato specialization of `RawContactBlockDual`; no other contact is involved. -/
def RawSatoContactBlockDual (p : Region.Params) : Prop :=
  ∀ (n : ℕ) (C : FiniteTwoUserBlockCode n)
    (_P : GaussianZPhysicalCode C (toFiniteParams p).a), 0 < n →
    C.PowerConstrained p.P₁ p.P₂ →
    GaussianZ.WeightedInformation.weightedInformation C.law C.X₁ C.Y₁
      (fun ω ↦ p.a⁻¹ • C.X₂ ω) (fun ω ↦ p.a⁻¹ • C.Y₂ ω)
      (Region.contactBeta p p.P₁) ≤
    (n : ℝ) * Region.weightedValue (Region.contactBeta p p.P₁)
      (Region.satoPoint p)

/-- The full priced dual supplies the endpoint-only premise.  This implication
is only an interface check; it does not prove either dual. -/
theorem rawSatoContactBlockDual_of_priced (p : Region.Params)
    (hPriced : RawPricedContactDual p) : RawSatoContactBlockDual p := by
  intro n C P hn hpower
  have h := rawContactBlockDual_of_priced p hPriced p.P₁
    ⟨p.hP₁.le, le_rfl⟩ n C P hn hpower
  rwa [Region.gaussianPoint_privatePower] at h

/-- Fano transports the endpoint finite-block inequality to actual operational
sequences.  All informations and powers remain those of the raw physical code. -/
theorem operational_satoContactUpper_of_blockDual (p : Region.Params)
    (hDual : RawSatoContactBlockDual p) :
    ∀ r ∈ OperationalRegion p,
      Region.weightedValue (Region.contactBeta p p.P₁) r ≤
        Region.weightedValue (Region.contactBeta p p.P₁) (Region.satoPoint p) := by
  intro r hr
  change Nonempty (AchievableGaussianZSequence (toFiniteParams p) r) at hr
  obtain ⟨S⟩ := hr
  have hβ : 0 ≤ Region.contactBeta p p.P₁ :=
    le_trans zero_le_one (one_le_contactBeta p p.hP₁.le)
  apply physical_weightedRate_le_of_blockDual S hβ
  intro n hn
  have h := hDual n (S.codes.code n) (S.physical n) hn (S.codes.power n)
  rw [GaussianZ.WeightedInformation.weightedInformation_inv_smul
    (S.codes.code n).law (S.codes.code n).X₁ (S.codes.code n).Y₁
    (S.codes.code n).X₂ (S.codes.code n).Y₂
    (S.codes.code n).X₂_measurable (S.codes.code n).Y₂_measurable
    (Region.contactBeta p p.P₁) p.ha.ne'] at h
  rw [physical_weightedInformation_eq_code_sum
    (S.codes.code n) (S.physical n) hβ] at h
  exact h

/-- Exact support throughout the closed Sato-facing weight range, including
`λ = 0` and `λ = β_S`.  This instantiates the already verified generic ray
lemma; the only physical inputs are the Sato cut and Sato attainment. -/
theorem sato_support_of_endpoint (p : Region.Params)
    (hpoint : Region.satoPoint p ∈ OperationalRegion p)
    (hupper : ∀ r ∈ OperationalRegion p,
      Region.weightedValue (Region.contactBeta p p.P₁) r ≤
        Region.weightedValue (Region.contactBeta p p.P₁) (Region.satoPoint p))
    {lambda : ℝ} (hlambda0 : 0 ≤ lambda)
    (hlambda : lambda ≤ Region.contactBeta p p.P₁) :
    IsGreatest (Region.weightedValue lambda '' OperationalRegion p)
      (Region.weightedValue lambda (Region.satoPoint p)) := by
  have hbase : GaussianZ.Support.WeightedUpperBound (OperationalRegion p)
      (Region.contactBeta p p.P₁)
      (Region.C₁ p + Region.contactBeta p p.P₁ * Region.R₂star p) := by
    intro r hr
    simpa only [GaussianZ.Support.weightedObjective, Region.weightedValue,
      Region.satoPoint] using hupper r hr
  have hfirst : ∀ r ∈ OperationalRegion p, r.1 ≤ Region.C₁ p := by
    intro r hr
    exact (operational_pointwiseBounds p r hr).2.2.1
  have hendpoint : (Region.C₁ p, Region.R₂star p) ∈ OperationalRegion p := by
    simpa only [Region.satoPoint] using hpoint
  have h := GaussianZ.Support.sato_endpoint_ray_of_upper
    (Region.contactBeta_pos p p.hP₁.le) hbase hfirst hendpoint hlambda0 hlambda
  change IsGreatest (GaussianZ.Support.weightedObjective lambda '' OperationalRegion p)
    (Region.C₁ p + lambda * Region.R₂star p)
  exact h

/-- Finite raw-code form of the closed Sato-facing support threshold.  The only
 attainment premise is the actual operational Sato point. -/
theorem sato_support_of_rawBlockDual (p : Region.Params)
    (hpoint : Region.satoPoint p ∈ OperationalRegion p)
    (hDual : RawSatoContactBlockDual p)
    {lambda : ℝ} (hlambda0 : 0 ≤ lambda)
    (hlambda : lambda ≤ Region.contactBeta p p.P₁) :
    IsGreatest (Region.weightedValue lambda '' OperationalRegion p)
      (Region.weightedValue lambda (Region.satoPoint p)) :=
  sato_support_of_endpoint p hpoint
    (operational_satoContactUpper_of_blockDual p hDual) hlambda0 hlambda

/-- The weight-zero endpoint genuinely admits another maximizer whenever the
Sato point is attainable: operational rate reduction gives `(C₁, 0)`.  This
checks why uniqueness is stated only on the open Sato-facing ray. -/
theorem zero_weight_support_has_other_maximizer (p : Region.Params)
    (hpoint : Region.satoPoint p ∈ OperationalRegion p) :
    IsGreatest (Region.weightedValue 0 '' OperationalRegion p)
        (Region.weightedValue 0 (Region.satoPoint p)) ∧
      ∃ r ∈ OperationalRegion p, r ≠ Region.satoPoint p ∧
        Region.weightedValue 0 r = Region.weightedValue 0 (Region.satoPoint p) := by
  have hden : 0 < 1 + p.a ^ 2 * p.P₁ := by
    have := mul_nonneg (sq_nonneg p.a) p.hP₁.le
    linarith
  have hfraction : 1 < 1 + p.P₂ / (1 + p.a ^ 2 * p.P₁) := by
    have := div_pos p.hP₂ hden
    linarith
  have hR₂ : 0 < Region.R₂star p := by
    unfold Region.R₂star
    exact mul_pos (by norm_num) (Real.log_pos hfraction)
  have hC₁ : 0 ≤ Region.C₁ p := by
    unfold Region.C₁
    exact mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [p.hP₁]))
  have hmem : (Region.C₁ p, 0) ∈ OperationalRegion p :=
    operational_downwardClosed p (Region.satoPoint p) hpoint (Region.C₁ p, 0)
      hC₁ le_rfl le_rfl hR₂.le
  have hne : (Region.C₁ p, 0) ≠ Region.satoPoint p := by
    intro heq
    have hsnd := congrArg Prod.snd heq
    simp only [Region.satoPoint] at hsnd
    linarith
  constructor
  · constructor
    · exact ⟨Region.satoPoint p, hpoint, rfl⟩
    · rintro _ ⟨r, hr, rfl⟩
      have hfirst : r.1 ≤ Region.C₁ p :=
        (operational_pointwiseBounds p r hr).2.2.1
      simpa only [Region.weightedValue, Region.satoPoint, zero_mul, add_zero] using hfirst
  · refine ⟨(Region.C₁ p, 0), hmem, hne, ?_⟩
    simp only [Region.weightedValue, Region.satoPoint, zero_mul, add_zero]

/-- On the open Sato-facing ray the Sato point is the unique maximizer.  At
`lambda = beta_S` the contact cut itself need not have a unique maximizer. -/
theorem sato_maximizer_unique_of_endpoint (p : Region.Params)
    (hupper : ∀ r ∈ OperationalRegion p,
      Region.weightedValue (Region.contactBeta p p.P₁) r ≤
        Region.weightedValue (Region.contactBeta p p.P₁) (Region.satoPoint p))
    {r : Region.RatePair} (hr : r ∈ OperationalRegion p)
    {lambda : ℝ} (hlambda0 : 0 < lambda)
    (hlambda : lambda < Region.contactBeta p p.P₁)
    (heq : Region.weightedValue lambda r =
      Region.weightedValue lambda (Region.satoPoint p)) : r = Region.satoPoint p := by
  have hc := hupper r hr
  have hfirst : r.1 ≤ Region.C₁ p :=
    (operational_pointwiseBounds p r hr).2.2.1
  have hsecondLe : r.2 ≤ Region.R₂star p := by
    have hmul : (Region.contactBeta p p.P₁ - lambda) * r.2 ≤
        (Region.contactBeta p p.P₁ - lambda) * Region.R₂star p := by
      simp only [Region.weightedValue, Region.satoPoint] at hc heq
      nlinarith
    exact le_of_mul_le_mul_left hmul (sub_pos.mpr hlambda)
  have hsecondGe : Region.R₂star p ≤ r.2 := by
    have hmul : lambda * Region.R₂star p ≤ lambda * r.2 := by
      simp only [Region.weightedValue, Region.satoPoint] at heq
      nlinarith
    exact le_of_mul_le_mul_left hmul hlambda0
  have hsecond : r.2 = Region.R₂star p := le_antisymm hsecondLe hsecondGe
  apply Prod.ext
  · simp only [Region.satoPoint]
    simp only [Region.weightedValue, Region.satoPoint, hsecond] at heq
    linarith
  · exact hsecond

/-- Historical `lambdaC` lies in the open Sato-facing ray, so the endpoint raw
finite-code inequality and Sato attainment give the exact critical support. -/
theorem lambdaC_sato_support_of_rawBlockDual (p : Region.Params)
    (hpoint : Region.satoPoint p ∈ OperationalRegion p)
    (hDual : RawSatoContactBlockDual p) :
    IsGreatest
      (Region.weightedValue (Comparison.lambdaC (p.a ^ 2) p.P₁ p.P₂) ''
        OperationalRegion p)
      (Region.weightedValue (Comparison.lambdaC (p.a ^ 2) p.P₁ p.P₂)
        (Region.satoPoint p)) := by
  have ha2 : 0 < p.a ^ 2 := sq_pos_of_pos p.ha
  have ha2lt : p.a ^ 2 < 1 := by
    nlinarith [mul_pos p.ha (sub_pos.mpr p.ha_one)]
  have hlt : Comparison.lambdaC (p.a ^ 2) p.P₁ p.P₂ <
      Region.contactBeta p p.P₁ := by
    rw [OperationalAudit.contactBeta_privatePower_eq_betaS]
    exact Comparison.lambdaC_lt_betaS ha2 ha2lt p.hP₁ p.hP₂
  have hpos : 0 < Comparison.lambdaC (p.a ^ 2) p.P₁ p.P₂ := by
    have := Comparison.one_lt_lambdaC ha2 ha2lt p.hP₁ p.hP₂
    linarith
  exact sato_support_of_rawBlockDual p hpoint hDual hpos.le hlt.le

/-- Critical-maximizer uniqueness requires only the endpoint raw-code cut;
neither Sato attainment nor any other contact is needed for this statement. -/
theorem lambdaC_maximizer_unique_of_rawBlockDual (p : Region.Params)
    (hDual : RawSatoContactBlockDual p)
    {r : Region.RatePair} (hr : r ∈ OperationalRegion p)
    (heq : Region.weightedValue (Comparison.lambdaC (p.a ^ 2) p.P₁ p.P₂) r =
      Region.weightedValue (Comparison.lambdaC (p.a ^ 2) p.P₁ p.P₂)
        (Region.satoPoint p)) : r = Region.satoPoint p := by
  have ha2 : 0 < p.a ^ 2 := sq_pos_of_pos p.ha
  have ha2lt : p.a ^ 2 < 1 := by
    nlinarith [mul_pos p.ha (sub_pos.mpr p.ha_one)]
  have hlt : Comparison.lambdaC (p.a ^ 2) p.P₁ p.P₂ <
      Region.contactBeta p p.P₁ := by
    rw [OperationalAudit.contactBeta_privatePower_eq_betaS]
    exact Comparison.lambdaC_lt_betaS ha2 ha2lt p.hP₁ p.hP₂
  have hpos : 0 < Comparison.lambdaC (p.a ^ 2) p.P₁ p.P₂ := by
    have := Comparison.one_lt_lambdaC ha2 ha2lt p.hP₁ p.hP₂
    linarith
  exact sato_maximizer_unique_of_endpoint p
    (operational_satoContactUpper_of_blockDual p hDual) hr hpos hlt heq

end

end GaussianZ.CriticalSlope.EndpointReduction

#print axioms GaussianZ.CriticalSlope.EndpointReduction.rawSatoContactBlockDual_of_priced
#print axioms GaussianZ.CriticalSlope.EndpointReduction.operational_satoContactUpper_of_blockDual
#print axioms GaussianZ.CriticalSlope.EndpointReduction.sato_support_of_endpoint
#print axioms GaussianZ.CriticalSlope.EndpointReduction.sato_support_of_rawBlockDual
#print axioms GaussianZ.CriticalSlope.EndpointReduction.zero_weight_support_has_other_maximizer
#print axioms GaussianZ.CriticalSlope.EndpointReduction.sato_maximizer_unique_of_endpoint
#print axioms GaussianZ.CriticalSlope.EndpointReduction.lambdaC_sato_support_of_rawBlockDual
#print axioms GaussianZ.CriticalSlope.EndpointReduction.lambdaC_maximizer_unique_of_rawBlockDual
