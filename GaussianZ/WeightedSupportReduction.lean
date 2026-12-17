import GaussianZ.OperationalGeometry

/-!
# Raw-code and weighted-support consequences of a priced contact dual

This module keeps the finite-code, Fano and operational-rate steps separate
from the analytic dual. None of the theorems below proves a priced or block
contact dual, and none asserts Gaussian achievability unless it is an explicit
hypothesis. All informations are the KL informations of the actual raw
physical code, with the receiver-two input and output rescaled together.
-/

namespace GaussianZ.OperationalGeometry.WeightedSupportReduction

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory

open GaussianZ.FiniteCode
open GaussianZ.FiniteCode.FiniteTwoUserBlockCode

/-- The rescaled-information block dual is exactly the ordinary real weighted
information bound for the same raw physical code. This equivalence is useful
for checking that a proposed analytic theorem has the intended coding input;
it does not produce either side. -/
theorem rawContactBlockDual_iff_codedInformation (p : GaussianZ.Region.Params) :
    RawContactBlockDual p ↔
      ∀ v ∈ GaussianZ.Region.privatePowerInterval p,
        ∀ (n : ℕ) (C : FiniteTwoUserBlockCode n)
          (_P : GaussianZPhysicalCode C (toFiniteParams p).a), 0 < n →
          C.PowerConstrained p.P₁ p.P₂ →
          C.codedInformation (GaussianZ.Region.contactBeta p v) ≤
            (n : ℝ) * GaussianZ.Region.weightedValue
              (GaussianZ.Region.contactBeta p v) (GaussianZ.Region.gaussianPoint p v) := by
  constructor
  · intro hDual v hv n C P hn hpower
    have h := hDual v hv n C P hn hpower
    rw [GaussianZ.WeightedInformation.weightedInformation_inv_smul
      C.law C.X₁ C.Y₁ C.X₂ C.Y₂ C.X₂_measurable C.Y₂_measurable
      (GaussianZ.Region.contactBeta p v) p.ha.ne'] at h
    rw [physical_weightedInformation_eq_code_sum C P
      (le_trans zero_le_one (one_le_contactBeta p hv.1))] at h
    exact h
  · intro h v hv n C P hn hpower
    rw [GaussianZ.WeightedInformation.weightedInformation_inv_smul
      C.law C.X₁ C.Y₁ C.X₂ C.Y₂ C.X₂_measurable C.Y₂_measurable
      (GaussianZ.Region.contactBeta p v) p.ha.ne']
    rw [physical_weightedInformation_eq_code_sum C P
      (le_trans zero_le_one (one_le_contactBeta p hv.1))]
    exact h v hv n C P hn hpower

/-- A priced contact dual gives the finite-block bound on the actual real
weighted code informations, after the two justified outputs are rescaled back
to the original physical channel. -/
theorem codedInformation_le_of_priced
    (p : GaussianZ.Region.Params) (hPriced : RawPricedContactDual p)
    {v : ℝ} (hv : v ∈ GaussianZ.Region.privatePowerInterval p)
    {n : ℕ} (C : FiniteTwoUserBlockCode n)
    (P : GaussianZPhysicalCode C (toFiniteParams p).a) (hn : 0 < n)
    (hpower : C.PowerConstrained p.P₁ p.P₂) :
    C.codedInformation (GaussianZ.Region.contactBeta p v) ≤
      (n : ℝ) * GaussianZ.Region.weightedValue
        (GaussianZ.Region.contactBeta p v) (GaussianZ.Region.gaussianPoint p v) := by
  exact (rawContactBlockDual_iff_codedInformation p).mp
    (rawContactBlockDual_of_priced p hPriced) v hv n C P hn hpower

/-- The finite raw-code consequence in Fano form: the weighted message rates,
minus the exact Fano remainder, lie below the Gaussian contact value. The
weighted rate pair here is the finite code's actual message-cardinality rate
pair, not a per-letter nominal target. -/
theorem weightedRate_sub_fanoRemainder_le_of_priced
    (p : GaussianZ.Region.Params) (hPriced : RawPricedContactDual p)
    {v : ℝ} (hv : v ∈ GaussianZ.Region.privatePowerInterval p)
    {n : ℕ} (C : FiniteTwoUserBlockCode n)
    (P : GaussianZPhysicalCode C (toFiniteParams p).a) (hn : 0 < n)
    (hpower : C.PowerConstrained p.P₁ p.P₂) :
    weightedRate (GaussianZ.Region.contactBeta p v) C.ratePair -
        C.fanoRemainder (GaussianZ.Region.contactBeta p v) ≤
      GaussianZ.Region.weightedValue
        (GaussianZ.Region.contactBeta p v) (GaussianZ.Region.gaussianPoint p v) := by
  have hnℝ : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  apply (mul_le_mul_iff_of_pos_left hnℝ).mp
  calc
    (n : ℝ) * (weightedRate (GaussianZ.Region.contactBeta p v) C.ratePair -
        C.fanoRemainder (GaussianZ.Region.contactBeta p v)) ≤
        C.codedInformation (GaussianZ.Region.contactBeta p v) :=
      physical_weighted_fano C P
        (le_trans zero_le_one (one_le_contactBeta p hv.1)) hn
    _ ≤ (n : ℝ) * GaussianZ.Region.weightedValue
        (GaussianZ.Region.contactBeta p v) (GaussianZ.Region.gaussianPoint p v) :=
      codedInformation_le_of_priced p hPriced hv C P hn hpower

/-- Direct priced-dual form of the operational contact upper bound. This is
only a conditional reduction: `hPriced` remains an explicit premise and no
achievability of the Gaussian point is used for the upper bound. -/
theorem operational_weightedContactUpper_of_priced
    (p : GaussianZ.Region.Params) (hPriced : RawPricedContactDual p) :
    GaussianZ.Region.WeightedContactUpper operationalModel p :=
  operational_weightedContactUpper_of_blockDual p
    (rawContactBlockDual_of_priced p hPriced)

/-- At each contact, the operational weighted objective is bounded above by
the Gaussian value. If Gaussian support achievability is also supplied, the
same value is attained in the operational region, so it is literally the
greatest value of that objective on the region. -/
theorem operational_contact_objective_isGreatest_of_priced
    (p : GaussianZ.Region.Params) (hPriced : RawPricedContactDual p)
    (hgauss : GaussianZ.Region.GaussianSupportAchievable operationalModel p)
    {v : ℝ} (hv : v ∈ GaussianZ.Region.privatePowerInterval p) :
    IsGreatest
      ((fun r : GaussianZ.Region.RatePair ↦
        GaussianZ.Region.weightedValue (GaussianZ.Region.contactBeta p v) r) ''
          OperationalRegion p)
      (GaussianZ.Region.weightedValue (GaussianZ.Region.contactBeta p v)
        (GaussianZ.Region.gaussianPoint p v)) := by
  constructor
  · exact ⟨GaussianZ.Region.gaussianPoint p v, hgauss v hv, rfl⟩
  · rintro _ ⟨r, hr, rfl⟩
    exact operational_weightedContactUpper_of_priced p hPriced v hv r hr

/-- Once both conditional inputs are supplied, every nonnegative weighted
rate objective has an attained operational upper support value. The upper
bound comes from the finite raw-code/Fano chain; attainment comes separately
from Gaussian support achievability and the proved inner-region reduction. -/
theorem exists_operational_weighted_objective_isGreatest_of_priced
    (p : GaussianZ.Region.Params) (hPriced : RawPricedContactDual p)
    (hgauss : GaussianZ.Region.GaussianSupportAchievable operationalModel p)
    {β : ℝ} (hβ : 0 ≤ β) :
    ∃ y ∈ OperationalRegion p,
      IsGreatest
        ((fun r : GaussianZ.Region.RatePair ↦ GaussianZ.Region.weightedValue β r) ''
          OperationalRegion p)
        (GaussianZ.Region.weightedValue β y) := by
  obtain ⟨y, hyG, hupper⟩ :=
    GaussianZ.Region.exists_gaussianSupport_allNonnegative operationalModel p
      (operational_weightedContactUpper_of_priced p hPriced)
      (operational_pointwiseBounds p) hβ
  have hy : y ∈ OperationalRegion p :=
    operational_inner_region_of_gaussianSupport p hgauss hyG
  refine ⟨y, hy, ?_⟩
  constructor
  · exact ⟨y, hy, rfl⟩
  · rintro _ ⟨r, hr, rfl⟩
    exact hupper r hr

/-- General nonnegative linear objectives, including `(α, β) = (0, β)`,
also have attained operational support values under precisely the same two
hypotheses. This is an objective statement, not an assertion that a weighted
rate pair belongs to the region. -/
theorem exists_operational_linear_objective_isGreatest_of_priced
    (p : GaussianZ.Region.Params) (hPriced : RawPricedContactDual p)
    (hgauss : GaussianZ.Region.GaussianSupportAchievable operationalModel p)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ∃ y ∈ OperationalRegion p,
      IsGreatest
        ((fun r : GaussianZ.Region.RatePair ↦ α * r.1 + β * r.2) ''
          OperationalRegion p)
        (α * y.1 + β * y.2) := by
  obtain ⟨y, hyG, hupper⟩ :=
    GaussianZ.Region.exists_gaussianSupport_scaled operationalModel p
      (operational_weightedContactUpper_of_priced p hPriced)
      (operational_pointwiseBounds p) hα hβ
  have hy : y ∈ OperationalRegion p :=
    operational_inner_region_of_gaussianSupport p hgauss hyG
  refine ⟨y, hy, ?_⟩
  constructor
  · exact ⟨y, hy, rfl⟩
  · rintro _ ⟨r, hr, rfl⟩
    exact hupper r hr

/-- Contact endpoints need no separate limiting argument: the same finite raw
code bound applies at `v = 0` and `v = P₁`, including their respective Gaussian
Costa and Sato points. -/
theorem operational_costa_objective_isGreatest_of_priced
    (p : GaussianZ.Region.Params) (hPriced : RawPricedContactDual p)
    (hgauss : GaussianZ.Region.GaussianSupportAchievable operationalModel p) :
    IsGreatest
      ((fun r : GaussianZ.Region.RatePair ↦
        GaussianZ.Region.weightedValue (GaussianZ.Region.contactBeta p 0) r) ''
          OperationalRegion p)
      (GaussianZ.Region.weightedValue (GaussianZ.Region.contactBeta p 0)
        (GaussianZ.Region.costaPoint p)) := by
  rw [← GaussianZ.Region.gaussianPoint_zero p]
  exact operational_contact_objective_isGreatest_of_priced p hPriced hgauss
    ⟨le_rfl, p.hP₁.le⟩

/-- The Sato endpoint specialization, with the actual endpoint power included
rather than inferred from strict interior compactness. -/
theorem operational_sato_objective_isGreatest_of_priced
    (p : GaussianZ.Region.Params) (hPriced : RawPricedContactDual p)
    (hgauss : GaussianZ.Region.GaussianSupportAchievable operationalModel p) :
    IsGreatest
      ((fun r : GaussianZ.Region.RatePair ↦
        GaussianZ.Region.weightedValue (GaussianZ.Region.contactBeta p p.P₁) r) ''
          OperationalRegion p)
      (GaussianZ.Region.weightedValue (GaussianZ.Region.contactBeta p p.P₁)
        (GaussianZ.Region.satoPoint p)) := by
  rw [← GaussianZ.Region.gaussianPoint_privatePower p]
  exact operational_contact_objective_isGreatest_of_priced p hPriced hgauss
    ⟨p.hP₁.le, le_rfl⟩

end
end GaussianZ.OperationalGeometry.WeightedSupportReduction

#print axioms GaussianZ.OperationalGeometry.WeightedSupportReduction.rawContactBlockDual_iff_codedInformation
#print axioms GaussianZ.OperationalGeometry.WeightedSupportReduction.codedInformation_le_of_priced
#print axioms GaussianZ.OperationalGeometry.WeightedSupportReduction.weightedRate_sub_fanoRemainder_le_of_priced
#print axioms GaussianZ.OperationalGeometry.WeightedSupportReduction.operational_weightedContactUpper_of_priced
#print axioms GaussianZ.OperationalGeometry.WeightedSupportReduction.operational_contact_objective_isGreatest_of_priced
#print axioms GaussianZ.OperationalGeometry.WeightedSupportReduction.exists_operational_weighted_objective_isGreatest_of_priced
#print axioms GaussianZ.OperationalGeometry.WeightedSupportReduction.exists_operational_linear_objective_isGreatest_of_priced
#print axioms GaussianZ.OperationalGeometry.WeightedSupportReduction.operational_costa_objective_isGreatest_of_priced
#print axioms GaussianZ.OperationalGeometry.WeightedSupportReduction.operational_sato_objective_isGreatest_of_priced
