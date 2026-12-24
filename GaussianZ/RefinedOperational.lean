import GaussianZ.RefinedRawPhysical
import GaussianZ.WeightedSupportReduction
import GaussianZ.QuantizedPowerDiagonal
import GaussianZ.PhysicalEnvelope
import GaussianZ.RegionGeometry
import GaussianZ.CriticalEndpointReduction

/-!
# Operational integration at primed Gaussian--Z contacts

This file contains no old-width, old-margin, or old-contact premise.  The only
analytic input is the explicitly quantified centered-trial bound for refined
references.  All geometric and coding consequences are proved from the actual
raw physical-code bridge and finite-code Gaussian achievability.
-/

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace GaussianZ.PrimedIntegration

open GaussianZ GaussianZ.V11 GaussianZ.FiniteCode
open GaussianZ.FiniteCode.FiniteTwoUserBlockCode
open GaussianZ.OperationalGeometry
open GaussianZ.V11.ExactBoundaryPhysical
open GaussianZ.V11.ExactBoundaryEnvelope
open GaussianZ.RawV11Bridge
open GaussianZ.Region
open GaussianZ.EnlargedCapacity.PowerCondition

/-- Centered-trial optimality at one refined reference and block length. -/
def RefinedCenteredTrialUpper (G : V11.RefinedGeneralReference) (n : ℕ) : Prop :=
  ∀ {U : Type} [MeasurableSpace U] (trial : V11.Trial n U),
    V11.Centered trial → G.trialF trial ≤ G.FG n

/-- The entire analytic input required by the operational wrappers. -/
def UniversalRefinedCenteredTrialUpper : Prop :=
  ∀ (G : V11.RefinedGeneralReference) (n : ℕ), RefinedCenteredTrialUpper G n

/-- Centering decreases the refined priced functional. -/
lemma refined_trialF_le_centeredTrial {n : ℕ} {U : Type} [MeasurableSpace U]
    (G : V11.RefinedGeneralReference) (trial : V11.Trial n U) :
    G.trialF trial ≤ G.trialF trial.centeredTrial := by
  exact trial.F_le_centeredTrial G.β G.N₂ G.lambda₁ G.lambda₂
    G.lambda₁_pos.le G.lambda₂_pos.le
    (V11.Smoothing.trial_outputsFinite trial G.N₂ G.N₂_pos)

/-- A centered-trial bound covers every trial, centered or not. -/
theorem refined_trialUpper_of_centeredTrialUpper {n : ℕ}
    (G : V11.RefinedGeneralReference) (hUpper : RefinedCenteredTrialUpper G n)
    {U : Type} [MeasurableSpace U] (trial : V11.Trial n U) :
    G.trialF trial ≤ G.FG n := by
  exact (refined_trialF_le_centeredTrial G trial).trans
    (hUpper trial.centeredTrial trial.centeredTrial_centered)

/-- Primed feasibility at every private power. -/
def AllPrimedContacts (p : Region.Params) : Prop :=
  ∀ v ∈ Region.privatePowerInterval p, PrimedContact p v

/-- The affine primed condition propagates downwards from any contact. -/
theorem primedContact_of_le {p : Region.Params} {v v₀ : ℝ}
    (hvv₀ : v ≤ v₀) (hContact : PrimedContact p v₀) : PrimedContact p v := by
  exact primed_propagate_privatePower (by linarith) hContact

/-- Sato feasibility gives the complete contact family, endpoints included. -/
theorem allPrimedContacts_of_sato (p : Region.Params)
    (hSato : PrimedContact p p.P₁) : AllPrimedContacts p := by
  intro v hv
  exact primedContact_of_sato_feasible p hv hSato

/-- Actual raw priced bound at one primed contact, from centered-trial
optimality.  The code itself is not assumed centered. -/
theorem rawPriced_primed_contact_le {n : ℕ}
    (p : Region.Params) {v : ℝ} (hv : v ∈ Region.privatePowerInterval p)
    (hContact : PrimedContact p v) (C : FiniteTwoUserBlockCode n)
    (P : GaussianZPhysicalCode C (toFiniteParams p).a)
    (hUpper : RefinedCenteredTrialUpper (contactRefinedGeneralReference p hv hContact) n) :
    GaussianZ.WeightedInformation.weightedInformation C.law C.X₁ C.Y₁
        (fun ω ↦ p.a⁻¹ • C.X₂ ω) (fun ω ↦ p.a⁻¹ • C.Y₂ ω)
        (Region.contactBeta p v) -
      contactLambda₁ p * C.power₁ - contactLambda₂ p v *
        GaussianZ.WeightedInformation.blockPower C.law (fun ω ↦ p.a⁻¹ • C.X₂ ω) ≤
      (n : ℝ) * (Region.weightedValue (Region.contactBeta p v)
          (Region.gaussianPoint p v) -
        contactLambda₁ p * p.P₁ - contactLambda₂ p v * equivalentPower p) := by
  apply rawPriced_refined_contact_le_of_trialUpper p hv hContact C P
  exact refined_trialUpper_of_centeredTrialUpper _ hUpper (codeTrial p.a C)

/-- Expected-total-power consequence at one primed contact. -/
theorem rawContact_primed_contact_le {n : ℕ}
    (p : Region.Params) {v : ℝ} (hv : v ∈ Region.privatePowerInterval p)
    (hContact : PrimedContact p v) (C : FiniteTwoUserBlockCode n)
    (P : GaussianZPhysicalCode C (toFiniteParams p).a)
    (hpower : C.PowerConstrained p.P₁ p.P₂)
    (hUpper : RefinedCenteredTrialUpper (contactRefinedGeneralReference p hv hContact) n) :
    GaussianZ.WeightedInformation.weightedInformation C.law C.X₁ C.Y₁
        (fun ω ↦ p.a⁻¹ • C.X₂ ω) (fun ω ↦ p.a⁻¹ • C.Y₂ ω)
        (Region.contactBeta p v) ≤
      (n : ℝ) * Region.weightedValue (Region.contactBeta p v)
        (Region.gaussianPoint p v) := by
  have h := rawPriced_primed_contact_le p hv hContact C P hUpper
  have h₁ : contactLambda₁ p * C.power₁ ≤ contactLambda₁ p * ((n : ℝ) * p.P₁) :=
    mul_le_mul_of_nonneg_left hpower.1 (contactLambda₁_pos p).le
  have hB₂ : GaussianZ.WeightedInformation.blockPower C.law
      (fun ω ↦ p.a⁻¹ • C.X₂ ω) ≤ (n : ℝ) * equivalentPower p :=
    physical_rescaled_power₂_le C P hpower.2
  have h₂ : contactLambda₂ p v * GaussianZ.WeightedInformation.blockPower C.law
      (fun ω ↦ p.a⁻¹ • C.X₂ ω) ≤
        contactLambda₂ p v * ((n : ℝ) * equivalentPower p) :=
    mul_le_mul_of_nonneg_left hB₂ (contactLambda₂_pos p hv.1).le
  nlinarith

/-- Operational weighted cut at one primed contact. -/
theorem operational_weightedRate_le_of_primedContact
    (p : Region.Params) {v : ℝ} (hv : v ∈ Region.privatePowerInterval p)
    (hContact : PrimedContact p v) (hUpper : UniversalRefinedCenteredTrialUpper)
    {r : Region.RatePair} (hr : r ∈ OperationalRegion p) :
    Region.weightedValue (Region.contactBeta p v) r ≤
      Region.weightedValue (Region.contactBeta p v) (Region.gaussianPoint p v) := by
  change Nonempty (AchievableGaussianZSequence (toFiniteParams p) r) at hr
  obtain ⟨S⟩ := hr
  have hβ : 0 ≤ Region.contactBeta p v :=
    (one_le_contactBeta p hv.1).trans' zero_le_one
  apply physical_weightedRate_le_of_blockDual S hβ
  intro n hn
  have h := rawContact_primed_contact_le p hv hContact
    (S.codes.code n) (S.physical n) (S.codes.power n) (hUpper _ n)
  rw [GaussianZ.WeightedInformation.weightedInformation_inv_smul
    (S.codes.code n).law (S.codes.code n).X₁ (S.codes.code n).Y₁
    (S.codes.code n).X₂ (S.codes.code n).Y₂
    (S.codes.code n).X₂_measurable (S.codes.code n).Y₂_measurable
    (Region.contactBeta p v) p.ha.ne'] at h
  rw [physical_weightedInformation_eq_code_sum (S.codes.code n) (S.physical n) hβ] at h
  exact h

/-- Full raw priced dual from Sato primed feasibility and the refined
centered-trial bound. -/
theorem rawPricedContactDual_of_sato_primed (p : Region.Params)
    (hSato : PrimedContact p p.P₁) (hUpper : UniversalRefinedCenteredTrialUpper) :
    RawPricedContactDual p := by
  intro v hv n C P _hn
  exact rawPriced_primed_contact_le p hv
    (allPrimedContacts_of_sato p hSato v hv) C P (hUpper _ n)

/-- Every operational weighted contact cut from the Sato primed condition. -/
theorem operational_weightedContactUpper_of_sato_primed (p : Region.Params)
    (hSato : PrimedContact p p.P₁) (hUpper : UniversalRefinedCenteredTrialUpper) :
    Region.WeightedContactUpper operationalModel p :=
  OperationalGeometry.WeightedSupportReduction.operational_weightedContactUpper_of_priced
    p (rawPricedContactDual_of_sato_primed p hSato hUpper)

/-- Full fixed-power operational region under the Sato primed condition. -/
theorem operational_full_region_of_sato_primed (p : Region.Params)
    (hSato : PrimedContact p p.P₁) (hUpper : UniversalRefinedCenteredTrialUpper) :
    OperationalRegion p = Region.gaussianSuperpositionRegion p :=
  operational_full_region_reduction_of_priced p
    (GaussianZ.LayeredAchievability.QuantizedPowerDiagonal.gaussianSupportAchievable_quantizedPowerDiagonal p)
    (rawPricedContactDual_of_sato_primed p hSato hUpper)

/-- Normalized Gaussian hypograph form under Sato primed feasibility. -/
theorem operational_eq_GSRegion_of_sato_primed (p : Region.Params)
    (hSato : PrimedContact p p.P₁) (hUpper : UniversalRefinedCenteredTrialUpper) :
    OperationalRegion p = GSRegion p.P₁ (N p.a) (Q p.a p.P₂) := by
  have hN : 0 < N p.a := N_pos p.a p.ha p.ha_one
  have hQ : 0 < Q p.a p.P₂ := Q_pos p.a p.P₂ p.ha p.hP₂
  have hAch : ∀ k ∈ Set.Icc (0 : ℝ) p.P₁,
      GS_point p.P₁ (N p.a) (Q p.a p.P₂) k ∈ OperationalRegion p := by
    intro k hk
    rw [GaussianZ.RegionGeometry.gs_point_eq_gaussianPoint p hk.1]
    exact GaussianZ.LayeredAchievability.QuantizedPowerDiagonal.gaussianSupportAchievable_quantizedPowerDiagonal
      p k hk
  apply capacity_eq_GSRegion_of_contacts
    (OperationalRegion p) p.P₁ (N p.a) (Q p.a p.P₂) p.hP₁.le hN.le hQ
  · intro r hr
    exact ⟨(operational_pointwiseBounds p r hr).1,
      (operational_pointwiseBounds p r hr).2.1⟩
  · intro r hr
    rw [GaussianZ.RegionGeometry.normalized_C₁_eq p,
      GaussianZ.RegionGeometry.normalized_C₂_eq p]
    exact (operational_pointwiseBounds p r hr).2.2
  · intro r s hs hr₁ hr₂ hrs₁ hrs₂
    exact operational_downwardClosed p s hs r hr₁ hr₂ hrs₁ hrs₂
  · exact hAch
  · intro k hk
    apply exactSupport_of_point _ _
      (GS_point p.P₁ (N p.a) (Q p.a p.P₂) k) (hAch k hk)
    intro q hq
    rw [GaussianZ.RegionGeometry.normalized_beta_eq_contactBeta p hk.1,
      GaussianZ.RegionGeometry.gs_point_eq_gaussianPoint p hk.1]
    exact operational_weightedRate_le_of_primedContact p hk
      (allPrimedContacts_of_sato p hSato k hk) hUpper hq

/-- Physical Gaussian-superposition hypograph form under Sato primed
feasibility. -/
theorem operational_physical_region_of_sato_primed (p : Region.Params)
    (hSato : PrimedContact p p.P₁) (hUpper : UniversalRefinedCenteredTrialUpper) :
    OperationalRegion p = PhysicalGSRegion p.a p.P₁ p.P₂ :=
  (operational_eq_GSRegion_of_sato_primed p hSato hUpper).trans
    (GSRegion_eq_physical p.a p.P₁ p.P₂ p.ha p.hP₂.le)

/-- The physical power line (6′) supplies Sato (4′) by the exact conversion. -/
theorem satoPrimed_of_powerLine (p : Region.Params)
    (hLine : GaussianZ.Improvement.StrictEnlargement.enlargedPowerLine p.a p.P₁ p.P₂) :
    PrimedContact p p.P₁ :=
  (primedContact_sato_iff_powerLine p).2 hLine

/-- Full region directly from the displayed physical power line (6′). -/
theorem operational_full_region_of_primedPowerLine (p : Region.Params)
    (hLine : GaussianZ.Improvement.StrictEnlargement.enlargedPowerLine p.a p.P₁ p.P₂)
    (hUpper : UniversalRefinedCenteredTrialUpper) :
    OperationalRegion p = Region.gaussianSuperpositionRegion p :=
  operational_full_region_of_sato_primed p (satoPrimed_of_powerLine p hLine) hUpper

/-- Every nonnegative weighted support value directly from (6′). -/
theorem operational_weightedSupport_of_primedPowerLine (p : Region.Params)
    (hLine : GaussianZ.Improvement.StrictEnlargement.enlargedPowerLine p.a p.P₁ p.P₂)
    (hUpper : UniversalRefinedCenteredTrialUpper)
    {lambda : ℝ} (hlambda0 : 0 ≤ lambda) :
    ∃ y ∈ OperationalRegion p,
      IsGreatest (Region.weightedValue lambda '' OperationalRegion p)
        (Region.weightedValue lambda y) :=
  OperationalGeometry.WeightedSupportReduction.exists_operational_weighted_objective_isGreatest_of_priced
    p (rawPricedContactDual_of_sato_primed p (satoPrimed_of_powerLine p hLine) hUpper)
    (GaussianZ.LayeredAchievability.QuantizedPowerDiagonal.gaussianSupportAchievable_quantizedPowerDiagonal p)
    hlambda0

/-- Exact operational support at a contact, with attainment by an actual
quantized finite-code Gaussian-support sequence. -/
theorem operational_contact_objective_isGreatest_of_primedContact
    (p : Region.Params) {v : ℝ} (hv : v ∈ Region.privatePowerInterval p)
    (hContact : PrimedContact p v) (hUpper : UniversalRefinedCenteredTrialUpper) :
    IsGreatest (Region.weightedValue (Region.contactBeta p v) '' OperationalRegion p)
      (Region.weightedValue (Region.contactBeta p v) (Region.gaussianPoint p v)) := by
  constructor
  · exact ⟨Region.gaussianPoint p v,
      GaussianZ.LayeredAchievability.QuantizedPowerDiagonal.gaussianSupportAchievable_quantizedPowerDiagonal
        p v hv, rfl⟩
  · rintro _ ⟨r, hr, rfl⟩
    exact operational_weightedRate_le_of_primedContact p hv hContact hUpper hr

/-- Explicit contact-range weighted support: the maximizing point is the
Gaussian point whose contact weight is the requested multiplier. -/
theorem operational_contactRange_support_of_sato_primed (p : Region.Params)
    (hSato : PrimedContact p p.P₁) (hUpper : UniversalRefinedCenteredTrialUpper)
    {lambda : ℝ} (hlow : Region.contactBeta p p.P₁ ≤ lambda)
    (hhigh : lambda ≤ Region.contactBeta p 0) :
    ∃ v ∈ Region.privatePowerInterval p,
      IsGreatest (Region.weightedValue lambda '' OperationalRegion p)
        (Region.weightedValue lambda (Region.gaussianPoint p v)) := by
  obtain ⟨v, hv, hbeta⟩ := Region.contactBeta_range p ⟨hlow, hhigh⟩
  subst lambda
  exact ⟨v, hv, operational_contact_objective_isGreatest_of_primedContact
    p hv (allPrimedContacts_of_sato p hSato v hv) hUpper⟩

/-- The Sato-facing closed ray, including multiplier zero. -/
theorem operational_sato_support_of_sato_primed (p : Region.Params)
    (hSato : PrimedContact p p.P₁) (hUpper : UniversalRefinedCenteredTrialUpper)
    {lambda : ℝ} (hlambda0 : 0 ≤ lambda)
    (hlambda : lambda ≤ Region.contactBeta p p.P₁) :
    IsGreatest (Region.weightedValue lambda '' OperationalRegion p)
      (Region.weightedValue lambda (Region.satoPoint p)) := by
  apply GaussianZ.CriticalSlope.EndpointReduction.sato_support_of_endpoint p
  · rw [← Region.gaussianPoint_privatePower]
    exact GaussianZ.LayeredAchievability.QuantizedPowerDiagonal.gaussianSupportAchievable_quantizedPowerDiagonal
      p p.P₁ ⟨p.hP₁.le, le_rfl⟩
  · intro r hr
    have h := operational_weightedRate_le_of_primedContact p
      ⟨p.hP₁.le, le_rfl⟩ hSato hUpper hr
    rwa [Region.gaussianPoint_privatePower] at h
  · exact hlambda0
  · exact hlambda

/-- Costa-facing support from primed feasibility at private power zero. -/
theorem operational_costa_support_of_primedZero (p : Region.Params)
    (hContact : PrimedContact p 0) (hUpper : UniversalRefinedCenteredTrialUpper)
    {lambda : ℝ} (hlambda0 : 0 ≤ lambda)
    (hlow : Region.contactBeta p 0 ≤ lambda) :
    IsGreatest (Region.weightedValue lambda '' OperationalRegion p)
      (Region.weightedValue lambda (Region.costaPoint p)) := by
  have hv : (0 : ℝ) ∈ Region.privatePowerInterval p := ⟨le_rfl, p.hP₁.le⟩
  have hcontact : ∀ r ∈ OperationalRegion p,
      Region.weightedValue (Region.contactBeta p 0) r ≤
        Region.weightedValue (Region.contactBeta p 0) (Region.costaPoint p) := by
    intro r hr
    have h := operational_weightedRate_le_of_primedContact p hv hContact hUpper hr
    rwa [Region.gaussianPoint_zero] at h
  constructor
  · refine ⟨Region.costaPoint p, ?_, rfl⟩
    rw [← Region.gaussianPoint_zero]
    exact GaussianZ.LayeredAchievability.QuantizedPowerDiagonal.gaussianSupportAchievable_quantizedPowerDiagonal
      p 0 hv
  · rintro _ ⟨r, hr, rfl⟩
    have hc := hcontact r hr
    have hsecond : r.2 ≤ Region.C₂ p := (operational_pointwiseBounds p r hr).2.2.2
    by_cases hfirst : Region.R₁star p ≤ r.1
    · have hprod : 0 ≤ (lambda - Region.contactBeta p 0) * (Region.C₂ p - r.2) :=
        mul_nonneg (sub_nonneg.mpr hlow) (sub_nonneg.mpr hsecond)
      dsimp [Region.weightedValue, Region.costaPoint] at hc ⊢
      nlinarith
    · have hfirst' : r.1 ≤ Region.R₁star p := le_of_lt (lt_of_not_ge hfirst)
      exact add_le_add hfirst' (mul_le_mul_of_nonneg_left hsecond hlambda0)

/-- Theorem 2′ in operational support form.  A primed contact at `v₀` gives
attained weighted support for every multiplier at least `β(v₀)`; no feasibility
at larger private powers and no Sato hypothesis is needed. -/
theorem operational_weightedSupport_of_primedContact
    (p : Region.Params) {v₀ : ℝ} (hv₀ : v₀ ∈ Region.privatePowerInterval p)
    (hContact : PrimedContact p v₀) (hUpper : UniversalRefinedCenteredTrialUpper)
    {lambda : ℝ} (hlow : Region.contactBeta p v₀ ≤ lambda) :
    ∃ y ∈ OperationalRegion p,
      IsGreatest (Region.weightedValue lambda '' OperationalRegion p)
        (Region.weightedValue lambda y) := by
  have hlambda0 : 0 ≤ lambda :=
    (zero_le_one.trans (one_le_contactBeta p hv₀.1)).trans hlow
  by_cases hhigh : lambda ≤ Region.contactBeta p 0
  · have hbetaS : Region.contactBeta p p.P₁ ≤ Region.contactBeta p v₀ := by
      by_cases h : v₀ = p.P₁
      · subst v₀
        exact le_rfl
      · exact (GaussianZ.PhysicalEnvelope.contactBeta_strictAntiOn p
          hv₀.1 p.hP₁.le (lt_of_le_of_ne hv₀.2 h)).le
    obtain ⟨v, hv, hbeta⟩ := Region.contactBeta_range p ⟨hbetaS.trans hlow, hhigh⟩
    have hvle : v ≤ v₀ := by
      by_contra h
      have hlt : v₀ < v := lt_of_not_ge h
      have hanti := GaussianZ.PhysicalEnvelope.contactBeta_strictAntiOn p
        hv₀.1 hv.1 hlt
      rw [hbeta] at hanti
      exact (not_lt_of_ge hlow) hanti
    subst lambda
    refine ⟨Region.gaussianPoint p v, ?_, operational_contact_objective_isGreatest_of_primedContact
      p hv (primedContact_of_le hvle hContact) hUpper⟩
    exact GaussianZ.LayeredAchievability.QuantizedPowerDiagonal.gaussianSupportAchievable_quantizedPowerDiagonal
      p v hv
  · have hcosta : Region.contactBeta p 0 ≤ lambda := le_of_lt (lt_of_not_ge hhigh)
    refine ⟨Region.costaPoint p, ?_, operational_costa_support_of_primedZero p
      (primedContact_of_le hv₀.1 hContact) hUpper hlambda0 hcosta⟩
    rw [← Region.gaussianPoint_zero]
    exact GaussianZ.LayeredAchievability.QuantizedPowerDiagonal.gaussianSupportAchievable_quantizedPowerDiagonal
      p 0 ⟨le_rfl, p.hP₁.le⟩

/-- All nonnegative weighted objectives have an explicitly attained operational
maximum under the single Sato primed condition. -/
theorem operational_weightedSupport_of_sato_primed
    (p : Region.Params) (hSato : PrimedContact p p.P₁)
    (hUpper : UniversalRefinedCenteredTrialUpper)
    {lambda : ℝ} (hlambda0 : 0 ≤ lambda) :
    ∃ y ∈ OperationalRegion p,
      IsGreatest (Region.weightedValue lambda '' OperationalRegion p)
        (Region.weightedValue lambda y) := by
  by_cases hlow : lambda ≤ Region.contactBeta p p.P₁
  · refine ⟨Region.satoPoint p, ?_, operational_sato_support_of_sato_primed
      p hSato hUpper hlambda0 hlow⟩
    rw [← Region.gaussianPoint_privatePower]
    exact GaussianZ.LayeredAchievability.QuantizedPowerDiagonal.gaussianSupportAchievable_quantizedPowerDiagonal
      p p.P₁ ⟨p.hP₁.le, le_rfl⟩
  · exact operational_weightedSupport_of_primedContact p ⟨p.hP₁.le, le_rfl⟩
      hSato hUpper (le_of_lt (lt_of_not_ge hlow))

/-- Exact physical-channel strict-enlargement witness `(1/2,1,18)`. -/
def strictParams : Region.Params where
  a := 1 / 2
  P₁ := 1
  P₂ := 18
  ha := by norm_num
  ha_one := by norm_num
  hP₁ := by norm_num
  hP₂ := by norm_num

/-- The physical power line `(6')` is exactly Sato `(4')`. -/
theorem strictParams_sato_primed : PrimedContact strictParams strictParams.P₁ := by
  apply (primedContact_sato_iff_powerLine strictParams).2
  simpa [strictParams] using
    GaussianZ.Improvement.StrictEnlargement.enlargedPowerLine_witness

/-- The same channel point does not satisfy the old simple sufficient line. -/
theorem strictParams_not_oldPowerLine :
    ¬ GaussianZ.Improvement.StrictEnlargement.oldPowerLine
      strictParams.a strictParams.P₁ strictParams.P₂ := by
  simpa [strictParams] using
    GaussianZ.Improvement.StrictEnlargement.not_oldPowerLine_witness

/-- The strict witness violates the actual old complete condition (4), not
merely the convenient old sufficient line (41). -/
theorem strictParams_not_oldCompleteCondition :
    ¬ GaussianZ.Improvement.StrictEnlargement.oldCompleteCondition
      (GaussianZ.Improvement.StrictEnlargement.channelA strictParams.P₁)
      (GaussianZ.Improvement.StrictEnlargement.channelN strictParams.a)
      (GaussianZ.Improvement.StrictEnlargement.channelQ strictParams.a strictParams.P₂) := by
  norm_num [strictParams, GaussianZ.Improvement.StrictEnlargement.channelA,
    GaussianZ.Improvement.StrictEnlargement.channelN,
    GaussianZ.Improvement.StrictEnlargement.channelQ]
  exact GaussianZ.Improvement.StrictEnlargement.not_oldCompleteCondition_witness

/-- The full-region wrapper applies at the strict witness, while the second
component records that this is not an old-power-line consequence. -/
theorem operational_full_region_strict_enlargement_witness
    (hUpper : UniversalRefinedCenteredTrialUpper) :
    OperationalRegion strictParams = Region.gaussianSuperpositionRegion strictParams ∧
      ¬ GaussianZ.Improvement.StrictEnlargement.oldPowerLine
        strictParams.a strictParams.P₁ strictParams.P₂ :=
  ⟨operational_full_region_of_sato_primed strictParams strictParams_sato_primed hUpper,
    strictParams_not_oldPowerLine⟩

/-- Strengthened strict-witness form also excluding the actual old complete
condition (4). -/
theorem operational_full_region_strict_enlargement_witness_with_oldComplete
    (hUpper : UniversalRefinedCenteredTrialUpper) :
    OperationalRegion strictParams = Region.gaussianSuperpositionRegion strictParams ∧
      ¬ GaussianZ.Improvement.StrictEnlargement.oldPowerLine
        strictParams.a strictParams.P₁ strictParams.P₂ ∧
      ¬ GaussianZ.Improvement.StrictEnlargement.oldCompleteCondition
        (GaussianZ.Improvement.StrictEnlargement.channelA strictParams.P₁)
        (GaussianZ.Improvement.StrictEnlargement.channelN strictParams.a)
        (GaussianZ.Improvement.StrictEnlargement.channelQ strictParams.a strictParams.P₂) :=
  ⟨operational_full_region_of_sato_primed strictParams strictParams_sato_primed hUpper,
    strictParams_not_oldPowerLine, strictParams_not_oldCompleteCondition⟩

/-- The all-nonnegative weighted-support theorem also applies at the same
strict-enlargement channel point. -/
theorem operational_weightedSupport_strict_enlargement_witness
    (hUpper : UniversalRefinedCenteredTrialUpper)
    {lambda : ℝ} (hlambda0 : 0 ≤ lambda) :
    ∃ y ∈ OperationalRegion strictParams,
      IsGreatest (Region.weightedValue lambda '' OperationalRegion strictParams)
        (Region.weightedValue lambda y) :=
  operational_weightedSupport_of_sato_primed strictParams strictParams_sato_primed
    hUpper hlambda0

end GaussianZ.PrimedIntegration

#print axioms GaussianZ.PrimedIntegration.refined_trialUpper_of_centeredTrialUpper
#print axioms GaussianZ.PrimedIntegration.rawPriced_primed_contact_le
#print axioms GaussianZ.PrimedIntegration.operational_weightedRate_le_of_primedContact
#print axioms GaussianZ.PrimedIntegration.rawPricedContactDual_of_sato_primed
#print axioms GaussianZ.PrimedIntegration.operational_full_region_of_sato_primed
#print axioms GaussianZ.PrimedIntegration.operational_eq_GSRegion_of_sato_primed
#print axioms GaussianZ.PrimedIntegration.operational_physical_region_of_sato_primed
#print axioms GaussianZ.PrimedIntegration.operational_full_region_of_primedPowerLine
#print axioms GaussianZ.PrimedIntegration.operational_weightedSupport_of_primedPowerLine
#print axioms GaussianZ.PrimedIntegration.operational_contactRange_support_of_sato_primed
#print axioms GaussianZ.PrimedIntegration.operational_sato_support_of_sato_primed
#print axioms GaussianZ.PrimedIntegration.operational_costa_support_of_primedZero
#print axioms GaussianZ.PrimedIntegration.operational_weightedSupport_of_primedContact
#print axioms GaussianZ.PrimedIntegration.operational_weightedSupport_of_sato_primed
#print axioms GaussianZ.PrimedIntegration.strictParams_sato_primed
#print axioms GaussianZ.PrimedIntegration.strictParams_not_oldCompleteCondition
#print axioms GaussianZ.PrimedIntegration.operational_full_region_strict_enlargement_witness
#print axioms GaussianZ.PrimedIntegration.operational_full_region_strict_enlargement_witness_with_oldComplete
#print axioms GaussianZ.PrimedIntegration.operational_weightedSupport_strict_enlargement_witness
