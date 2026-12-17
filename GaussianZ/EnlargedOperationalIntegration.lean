import GaussianZ.GeneralReferencePhysical
import GaussianZ.RegionGeometry
import GaussianZ.QuantizedPowerDiagonal

/-!
# Enlarged-contact operational integration

This module contains only conditional integration. The centered-trial upper
bound and the raw finite-code priced bound remain explicit inputs; neither is
inferred from the scalar contact test. Gaussian support achievability is not
an input: it is supplied by the verified quantized-power diagonal theorem.

The fixed-power region is always `gaussianSuperpositionRegion`, including its
closed convex/time-sharing and downward-closure operations. No old exact
fixed-width threshold occurs in the enlarged theorems.
-/

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace GaussianZ.EnlargedIntegration

open Set Filter Topology
open GaussianZ GaussianZ.V11
open GaussianZ.V11.ExactBoundaryEnvelope
open GaussianZ.V11.ExactBoundaryPhysical
open GaussianZ.RawV11Bridge
open GaussianZ.OperationalGeometry
open GaussianZ.Region

/-- The required enlarged dual input, for arbitrary finite standard-Borel
auxiliaries and centered trials at every blocklength. -/
def CenteredTrialUpper (G : GeneralReference) : Prop :=
  ∀ {n : ℕ} {U : Type} [MeasurableSpace U] (trial : Trial n U),
    Centered trial → G.trialF trial ≤ G.FG n

/-- The centered-trial upper bound at every private-power contact. -/
def PhysicalCenteredTrialUpper (p : Params) : Prop :=
  ∀ (v : ℝ) (hv : v ∈ privatePowerInterval p) (hContact : EnlargedContact p v),
    CenteredTrialUpper (contactGeneralReference p hv hContact)

/-- The complete enlarged threshold is contact feasibility at every private
power, including both endpoints. -/
def AllEnlargedContacts (p : Params) : Prop :=
  ∀ v ∈ privatePowerInterval p, EnlargedContact p v

/-- A Gaussian superposition trial is centered, with no extra law premise. -/
theorem centered_gaussianTrial {n : ℕ} {p₁ p₂ k : ℝ}
    (hk : GaussianFeasible p₁ p₂ k) : Centered (gaussianTrial n p₁ p₂ k) := by
  constructor
  · rw [gaussianTrial_P_X1 hk, mean_isotropicGaussian]
  · change mean (isotropicGaussian (0 : GaussianZ.FiniteCode.Block n) p₂) = 0
    exact mean_isotropicGaussian 0 p₂

/-- A supplied centered-trial upper bound gives the scalar Gaussian support
comparison. This is the enlarged-contact replacement for the first step of
`RegionGeometry.gs_support_le_of_exact_contact`. -/
theorem gs_support_le_of_centeredTrialUpper
    (G : GeneralReference) (hUpper : CenteredTrialUpper G)
    {k : ℝ} (hk₀ : 0 ≤ k) (hkP : k ≤ G.P₁) :
    GS_support G.P₁ G.N₂ G.P₂ k G.β ≤
      GS_support G.P₁ G.N₂ G.P₂ G.P₁P_star G.β := by
  let t := gaussianTrial 1 G.P₁ G.P₂ k
  have hk : GaussianFeasible G.P₁ G.P₂ k :=
    ⟨G.P₁_pos.le, G.P₂_pos.le, hk₀, hkP⟩
  have hUp : G.trialF t ≤ G.FG 1 := hUpper t (centered_gaussianTrial hk)
  have hEval : G.trialF t =
      F_G 1 G.β G.N₂ G.lambda₁ G.lambda₂ G.P₁ G.P₂ k := by
    change F G.β G.N₂ G.lambda₁ G.lambda₂ t = _
    exact gaussianTrial_F_of_entropyFormula (gaussianEntropyFormula 1)
      G.β G.N₂ G.lambda₁ G.lambda₂ G.P₁ G.P₂ k hk G.N₂_pos
  rw [hEval] at hUp
  unfold GeneralReference.FG at hUp
  have hcand := gaussian_obj_eq_support 1 G.P₁ G.N₂ G.P₂ k G.β
    G.lambda₁ G.lambda₂ G.P₁_pos.le G.N₂_pos.le G.P₂_pos.le hk₀
  have href := gaussian_obj_eq_support 1 G.P₁ G.N₂ G.P₂ G.P₁P_star G.β
    G.lambda₁ G.lambda₂ G.P₁_pos.le G.N₂_pos.le G.P₂_pos.le G.private_nonneg
  norm_num only [Nat.cast_one, one_mul] at hcand href
  change GS_support G.P₁ G.N₂ G.P₂ k G.β ≤
    GS_support G.P₁ G.N₂ G.P₂ G.P₁P_star G.β
  linarith

/-- Public-unit form of the Gaussian support comparison at one enlarged
contact. -/
theorem gaussianPoint_weighted_le_of_enlargedContact
    (p : Params) {v : ℝ} (hv : v ∈ privatePowerInterval p)
    (hContact : EnlargedContact p v)
    (hUpper : CenteredTrialUpper (contactGeneralReference p hv hContact))
    {k : ℝ} (hk : k ∈ Set.Icc (0 : ℝ) p.P₁) :
    weightedValue (contactBeta p v) (gaussianPoint p k) ≤
      weightedValue (contactBeta p v) (gaussianPoint p v) := by
  let G := contactGeneralReference p hv hContact
  have h := gs_support_le_of_centeredTrialUpper G hUpper hk.1 hk.2
  change weightedRate
    (Parameters.betaOfPrivatePower (N p.a) (Q p.a p.P₂) v)
    (GS_point p.P₁ (N p.a) (Q p.a p.P₂) k) ≤
    weightedRate
      (Parameters.betaOfPrivatePower (N p.a) (Q p.a p.P₂) v)
      (GS_point p.P₁ (N p.a) (Q p.a p.P₂) v) at h
  rw [GaussianZ.RegionGeometry.normalized_beta_eq_contactBeta p hv.1,
    GaussianZ.RegionGeometry.gs_point_eq_gaussianPoint p hk.1,
    GaussianZ.RegionGeometry.gs_point_eq_gaussianPoint p hv.1] at h
  exact h

/-- Contact half-spaces pass through the closed convex/time-sharing and
nonnegative downward operations in the public region. -/
theorem gaussianSuperpositionRegion_weighted_le_of_enlargedContacts
    (p : Params) (hContacts : AllEnlargedContacts p)
    (hUpper : PhysicalCenteredTrialUpper p)
    {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) p.P₁) {r : Region.RatePair}
    (hr : r ∈ gaussianSuperpositionRegion p) :
    weightedValue (contactBeta p v) r ≤
      weightedValue (contactBeta p v) (gaussianPoint p v) := by
  let β := contactBeta p v
  let W := weightedValue β (gaussianPoint p v)
  let S : Set Region.RatePair := {q | weightedValue β q ≤ W}
  have hβ : 0 ≤ β := (contactBeta_pos p hv.1).le
  have hW : 0 ≤ W := by
    exact add_nonneg (gaussianR₁_nonneg p hv.1 hv.2)
      (mul_nonneg hβ (gaussianR₂_nonneg p hv.1))
  have hconv : Convex ℝ S := by
    intro x hx y hy c d hc hd hcd
    change weightedValue β (c • x + d • y) ≤ W
    change c * x.1 + d * y.1 + β * (c * x.2 + d * y.2) ≤ W
    calc
      c * x.1 + d * y.1 + β * (c * x.2 + d * y.2) =
          c * weightedValue β x + d * weightedValue β y := by
        simp only [weightedValue]
        ring
      _ ≤ c * W + d * W :=
        add_le_add (mul_le_mul_of_nonneg_left hx hc)
          (mul_le_mul_of_nonneg_left hy hd)
      _ = W := by rw [← add_mul, hcd, one_mul]
  have hclosed : IsClosed S := by
    change IsClosed {q : Region.RatePair | q.1 + β * q.2 ≤ W}
    exact isClosed_le
      (continuous_fst.add (continuous_const.mul continuous_snd)) continuous_const
  have hzero : (0 : Region.RatePair) ∈ S := by
    change weightedValue β (0 : Region.RatePair) ≤ W
    simpa [weightedValue] using hW
  have hcurve : gaussianCurve p ⊆ S := by
    rintro q ⟨k, hk, rfl⟩
    exact gaussianPoint_weighted_le_of_enlargedContact p hv
      (hContacts v hv) (hUpper v hv (hContacts v hv)) hk
  have hcore : gaussianCore p ⊆ S :=
    GaussianZ.RegionGeometry.gaussianCore_subset p hconv hclosed hzero hcurve
  obtain ⟨hr₁, hr₂, q, hq, hrq₁, hrq₂⟩ := hr
  have hqS := hcore hq
  change weightedValue β r ≤ W
  calc
    weightedValue β r ≤ weightedValue β q := by
      exact add_le_add hrq₁ (mul_le_mul_of_nonneg_left hrq₂ hβ)
    _ ≤ W := hqS

/-- The public closed convex/downward region is the frozen normalized Gaussian
hypograph when centered-trial optimality is supplied at every enlarged
contact. No legacy fixed-width threshold is used. -/
theorem gaussianSuperpositionRegion_eq_GSRegion_of_enlargedContacts
    (p : Params) (hContacts : AllEnlargedContacts p)
    (hUpper : PhysicalCenteredTrialUpper p) :
    gaussianSuperpositionRegion p = GSRegion p.P₁ (N p.a) (Q p.a p.P₂) := by
  have hN : 0 < N p.a := N_pos p.a p.ha p.ha_one
  have hQ : 0 < Q p.a p.P₂ := Q_pos p.a p.P₂ p.ha p.hP₂
  have hAch : ∀ k ∈ Set.Icc (0 : ℝ) p.P₁,
      GS_point p.P₁ (N p.a) (Q p.a p.P₂) k ∈ gaussianSuperpositionRegion p := by
    intro k hk
    rw [GaussianZ.RegionGeometry.gs_point_eq_gaussianPoint p hk.1]
    apply gaussianCurve_subset_gaussianSuperpositionRegion p
    exact ⟨k, hk, rfl⟩
  apply capacity_eq_GSRegion_of_contacts
    (gaussianSuperpositionRegion p) p.P₁ (N p.a) (Q p.a p.P₂)
    p.hP₁.le hN.le hQ
  · intro r hr
    exact ⟨hr.1, hr.2.1⟩
  · intro r hr
    rw [GaussianZ.RegionGeometry.normalized_C₁_eq p,
      GaussianZ.RegionGeometry.normalized_C₂_eq p]
    exact GaussianZ.RegionGeometry.gaussianSuperpositionRegion_bounds p hr
  · intro r s hs hr₁ hr₂ hrs₁ hrs₂
    exact downwardClosed_gaussianSuperpositionRegion p s hs r hr₁ hr₂ hrs₁ hrs₂
  · exact hAch
  · intro k hk
    apply exactSupport_of_point _ _
      (GS_point p.P₁ (N p.a) (Q p.a p.P₂) k) (hAch k hk)
    intro q hq
    rw [GaussianZ.RegionGeometry.normalized_beta_eq_contactBeta p hk.1,
      GaussianZ.RegionGeometry.gs_point_eq_gaussianPoint p hk.1]
    exact gaussianSuperpositionRegion_weighted_le_of_enlargedContacts
      p hContacts hUpper hk hq

/-- Physical hypograph form of the conditional enlarged-contact geometry. -/
theorem gaussianSuperpositionRegion_eq_physicalGSRegion_of_enlargedContacts
    (p : Params) (hContacts : AllEnlargedContacts p)
    (hUpper : PhysicalCenteredTrialUpper p) :
    gaussianSuperpositionRegion p = PhysicalGSRegion p.a p.P₁ p.P₂ :=
  (gaussianSuperpositionRegion_eq_GSRegion_of_enlargedContacts
    p hContacts hUpper).trans (GSRegion_eq_physical p.a p.P₁ p.P₂ p.ha p.hP₂.le)

/-- The priced inequality for actual raw finite independent-sender physical
codes at one private power. Natural logarithms, Costa rescaling, receiver-two
sender-two power, and the positive-blocklength restriction are unchanged from
`OperationalGeometry.RawPricedContactDual`. -/
def RawPricedContactAt (p : Params) (v : ℝ) : Prop :=
  ∀ (n : ℕ) (C : FiniteCode.FiniteTwoUserBlockCode n)
    (_P : FiniteCode.GaussianZPhysicalCode C (toFiniteParams p).a), 0 < n →
    GaussianZ.WeightedInformation.weightedInformation C.law C.X₁ C.Y₁
      (fun ω ↦ p.a⁻¹ • C.X₂ ω) (fun ω ↦ p.a⁻¹ • C.Y₂ ω) (contactBeta p v) -
      contactLambda₁ p * C.power₁ -
      contactLambda₂ p v * GaussianZ.WeightedInformation.blockPower C.law
        (fun ω ↦ p.a⁻¹ • C.X₂ ω) ≤
      (n : ℝ) * (weightedValue (contactBeta p v) (gaussianPoint p v) -
        contactLambda₁ p * p.P₁ - contactLambda₂ p v * equivalentPower p)

/-- Raw priced block bounds indexed by their enlarged-contact proof. This is
an explicit analytic input, not a consequence of scalar contact feasibility. -/
def EnlargedRawPricedContactDual (p : Params) : Prop :=
  ∀ (v : ℝ) (_hv : v ∈ privatePowerInterval p),
    EnlargedContact p v → RawPricedContactAt p v

/-- Contactwise raw bounds and feasibility at every private power assemble the
existing raw priced interface. -/
theorem rawPricedContactDual_of_enlargedContacts
    (p : Params) (hContacts : AllEnlargedContacts p)
    (hDual : EnlargedRawPricedContactDual p) : RawPricedContactDual p := by
  intro v hv n C P hn
  exact hDual v hv (hContacts v hv) n C P hn

/-- Every operational weighted contact cut, including the endpoint cuts, from
the explicitly supplied raw enlarged block dual. -/
theorem operational_weightedContactUpper_of_enlargedContacts
    (p : Params) (hContacts : AllEnlargedContacts p)
    (hDual : EnlargedRawPricedContactDual p) :
    WeightedContactUpper operationalModel p :=
  operational_weightedContactUpper_of_blockDual p
    (rawContactBlockDual_of_priced p
      (rawPricedContactDual_of_enlargedContacts p hContacts hDual))

/-- Conditional enlarged fixed-power operational region. The only remaining
converse input is the displayed raw priced code bound; achievability is closed
by actual finite-code quantized-power diagonal sequences. -/
theorem operational_full_region_of_enlargedContacts
    (p : Params) (hContacts : AllEnlargedContacts p)
    (hDual : EnlargedRawPricedContactDual p) :
    OperationalRegion p = gaussianSuperpositionRegion p :=
  operational_full_region_reduction_of_priced p
    (GaussianZ.LayeredAchievability.QuantizedPowerDiagonal.gaussianSupportAchievable_quantizedPowerDiagonal p)
    (rawPricedContactDual_of_enlargedContacts p hContacts hDual)

/-- The operational set has exact support at every enlarged contact: the raw
priced dual gives the upper half and direct Gaussian achievability gives
attainment. Hence the physical hypograph follows without a separate
centered-trial or scalar-support premise. -/
theorem operational_eq_GSRegion_of_enlargedContacts
    (p : Params) (hContacts : AllEnlargedContacts p)
    (hDual : EnlargedRawPricedContactDual p) :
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
    exact operational_weightedContactUpper_of_enlargedContacts
      p hContacts hDual k hk q hq

/-- Conditional enlarged physical region, with the raw priced block dual as
its sole remaining analytic input. -/
theorem operational_physical_region_of_enlargedContacts
    (p : Params) (hContacts : AllEnlargedContacts p)
    (hDual : EnlargedRawPricedContactDual p) :
    OperationalRegion p = PhysicalGSRegion p.a p.P₁ p.P₂ :=
  (operational_eq_GSRegion_of_enlargedContacts p hContacts hDual).trans
    (GSRegion_eq_physical p.a p.P₁ p.P₂ p.ha p.hP₂.le)

/-- Costa endpoint achievability is unconditional and uses the actual
finite-code Gaussian-support theorem at private power zero. -/
theorem costa_mem_operationalRegion (p : Params) :
    costaPoint p ∈ OperationalRegion p := by
  rw [← gaussianPoint_zero]
  exact GaussianZ.LayeredAchievability.QuantizedPowerDiagonal.gaussianSupportAchievable_quantizedPowerDiagonal
    p 0 ⟨le_rfl, p.hP₁.le⟩

/-- Sato endpoint achievability at the other private-power endpoint. -/
theorem sato_mem_operationalRegion (p : Params) :
    satoPoint p ∈ OperationalRegion p := by
  rw [← gaussianPoint_privatePower]
  exact GaussianZ.LayeredAchievability.QuantizedPowerDiagonal.gaussianSupportAchievable_quantizedPowerDiagonal
    p p.P₁ ⟨p.hP₁.le, le_rfl⟩

/-- Costa-endpoint operational cut, conditional only on the raw enlarged block
input and complete contact feasibility. -/
theorem costa_contactUpper_of_enlargedContacts
    (p : Params) (hContacts : AllEnlargedContacts p)
    (hDual : EnlargedRawPricedContactDual p)
    {r : Region.RatePair} (hr : r ∈ OperationalRegion p) :
    weightedValue (contactBeta p 0) r ≤
      weightedValue (contactBeta p 0) (gaussianPoint p 0) :=
  operational_weightedContactUpper_of_enlargedContacts p hContacts hDual
    0 ⟨le_rfl, p.hP₁.le⟩ r hr

/-- Sato-endpoint operational cut, with no omitted private-power endpoint. -/
theorem sato_contactUpper_of_enlargedContacts
    (p : Params) (hContacts : AllEnlargedContacts p)
    (hDual : EnlargedRawPricedContactDual p)
    {r : Region.RatePair} (hr : r ∈ OperationalRegion p) :
    weightedValue (contactBeta p p.P₁) r ≤
      weightedValue (contactBeta p p.P₁) (gaussianPoint p p.P₁) :=
  operational_weightedContactUpper_of_enlargedContacts p hContacts hDual
    p.P₁ ⟨p.hP₁.le, le_rfl⟩ r hr

end GaussianZ.EnlargedIntegration

#print axioms GaussianZ.EnlargedIntegration.gs_support_le_of_centeredTrialUpper
#print axioms GaussianZ.EnlargedIntegration.gaussianSuperpositionRegion_eq_physicalGSRegion_of_enlargedContacts
#print axioms GaussianZ.EnlargedIntegration.operational_full_region_of_enlargedContacts
#print axioms GaussianZ.EnlargedIntegration.operational_physical_region_of_enlargedContacts
#print axioms GaussianZ.EnlargedIntegration.costa_mem_operationalRegion
#print axioms GaussianZ.EnlargedIntegration.sato_mem_operationalRegion
