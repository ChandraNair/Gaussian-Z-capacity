import GaussianZ.RefinedRawPhysical

/-!
# Concrete physical witnesses for the primed contact interface

This module lifts the exact scalar strict-enlargement examples to actual
`GaussianZ.Region.Params` and `RawV11Bridge.PrimedContact` hypotheses.  It
also proves that the Sato contact of the rational witness is outside the old
`EnlargedContact`/`CompletePowerCondition` regime.
-/

noncomputable section

namespace GaussianZ.PrimedIntegration

open GaussianZ GaussianZ.V11
open GaussianZ.EnlargedCapacity.PowerCondition
open GaussianZ.Improvement.StrictEnlargement

/-- The rational strict-enlargement channel `(a,P₁,P₂)=(1/2,1,18)`. -/
def rationalWitness : GaussianZ.Region.Params where
  a := 1 / 2
  P₁ := 1
  P₂ := 18
  ha := by norm_num
  ha_one := by norm_num
  hP₁ := by norm_num
  hP₂ := by norm_num

lemma rationalWitness_A : 1 + rationalWitness.P₁ = (2 : ℝ) := by
  norm_num [rationalWitness]

lemma rationalWitness_N :
    GaussianZ.V11.ExactBoundaryPhysical.N rationalWitness.a = (3 : ℝ) := by
  norm_num [rationalWitness, GaussianZ.V11.ExactBoundaryPhysical.N]

lemma rationalWitness_Q :
    GaussianZ.V11.ExactBoundaryPhysical.Q rationalWitness.a rationalWitness.P₂ =
      (72 : ℝ) := by
  norm_num [rationalWitness, GaussianZ.V11.ExactBoundaryPhysical.Q]

/-- The old complete condition and the old optimized-contact predicate are
exactly the same condition at positive parameters. -/
theorem completePowerCondition_iff_newRegion {A N Q : ℝ}
    (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) :
    CompletePowerCondition A N Q ↔
      GaussianZ.V11.OptimizedComparison.NewRegion A N Q := by
  unfold CompletePowerCondition GaussianZ.V11.OptimizedComparison.NewRegion
    GaussianZ.V11.OptimizedComparison.margin GaussianZ.V11.OptimizedComparison.delta
  rw [GaussianZ.V11.ExactBoundary.theta_eq A N Q hA hN hQ]
  unfold GaussianZ.EnlargedCapacity.PowerCondition.w
    GaussianZ.EnlargedCapacity.PowerCondition.delta
    GaussianZ.EnlargedCapacity.PowerCondition.theta
  constructor <;> rintro ⟨hle, h⟩ <;> refine ⟨hle, by linarith⟩

/-- The two scalar presentations of the old complete condition coincide. -/
theorem completePowerCondition_iff_oldComplete (A N Q : ℝ) :
    CompletePowerCondition A N Q ↔ oldCompleteCondition A N Q := by
  rfl

/-- The Sato endpoint of the rational physical channel satisfies the primed
contact premise, via the exact physical `(6')` conversion. -/
theorem rationalWitness_sato_primedContact :
    GaussianZ.RawV11Bridge.PrimedContact rationalWitness rationalWitness.P₁ := by
  apply (GaussianZ.RawV11Bridge.primedContact_sato_iff_powerLine rationalWitness).2
  exact enlargedPowerLine_witness

/-- The same Sato endpoint satisfies the strict form of `(4')`. -/
theorem rationalWitness_sato_strictPrimed :
    StrictPrimedPowerCondition (1 + rationalWitness.P₁)
      (GaussianZ.V11.ExactBoundaryPhysical.N rationalWitness.a)
      (GaussianZ.V11.ExactBoundaryPhysical.Q rationalWitness.a rationalWitness.P₂) := by
  rw [rationalWitness_A, rationalWitness_N, rationalWitness_Q]
  norm_num [StrictPrimedPowerCondition]

/-- Primed feasibility propagates from Sato to every actual private power. -/
theorem rationalWitness_primedContact_of_mem {v : ℝ}
    (hv : v ∈ GaussianZ.Region.privatePowerInterval rationalWitness) :
    GaussianZ.RawV11Bridge.PrimedContact rationalWitness v := by
  exact GaussianZ.RawV11Bridge.primedContact_of_sato_feasible
    rationalWitness hv rationalWitness_sato_primedContact

/-- In particular, the Costa endpoint is primed-feasible as well. -/
theorem rationalWitness_costa_primedContact :
    GaussianZ.RawV11Bridge.PrimedContact rationalWitness 0 := by
  apply rationalWitness_primedContact_of_mem
  exact ⟨le_rfl, by norm_num [rationalWitness]⟩

/-- The rational Sato point violates the original complete power condition. -/
theorem rationalWitness_not_sato_complete :
    ¬ CompletePowerCondition (1 + rationalWitness.P₁)
      (GaussianZ.V11.ExactBoundaryPhysical.N rationalWitness.a)
      (GaussianZ.V11.ExactBoundaryPhysical.Q rationalWitness.a rationalWitness.P₂) := by
  rw [rationalWitness_A, rationalWitness_N, rationalWitness_Q,
    completePowerCondition_iff_oldComplete]
  exact not_oldCompleteCondition_witness

/-- Hence the rational Sato point is outside the actual legacy physical
`EnlargedContact` premise, not merely outside a restatement of it. -/
theorem rationalWitness_not_sato_enlargedContact :
    ¬ GaussianZ.RawV11Bridge.EnlargedContact rationalWitness rationalWitness.P₁ := by
  intro h
  apply rationalWitness_not_sato_complete
  apply (completePowerCondition_iff_newRegion
    (A := 1 + rationalWitness.P₁)
    (N := GaussianZ.V11.ExactBoundaryPhysical.N rationalWitness.a)
    (Q := GaussianZ.V11.ExactBoundaryPhysical.Q rationalWitness.a rationalWitness.P₂)
    (by rw [rationalWitness_A]; norm_num)
    (by rw [rationalWitness_N]; norm_num)
    (by rw [rationalWitness_Q]; norm_num)).2
  exact h

/-- The rational witness is also outside the older exact fixed-width physical
threshold, since that threshold implies the optimized-contact region. -/
theorem rationalWitness_not_old_exactThreshold :
    ¬ GaussianZ.V11.ExactBoundaryPhysical.physicalThreshold
      rationalWitness.a rationalWitness.P₁ ≤ rationalWitness.P₂ := by
  intro h
  apply rationalWitness_not_sato_enlargedContact
  unfold GaussianZ.RawV11Bridge.EnlargedContact
  apply GaussianZ.V11.OptimizedComparison.old_region_subset_new
    (1 + rationalWitness.P₁)
    (GaussianZ.V11.ExactBoundaryPhysical.N rationalWitness.a)
    (GaussianZ.V11.ExactBoundaryPhysical.Q rationalWitness.a rationalWitness.P₂)
    (by rw [rationalWitness_A]; norm_num)
    (by rw [rationalWitness_N]; norm_num)
    (by rw [rationalWitness_Q]; norm_num)
  exact (GaussianZ.V11.ExactBoundaryPhysical.exact_threshold_iff_normalized
    rationalWitness.a rationalWitness.P₁ rationalWitness.P₂ rationalWitness.ha).mp h

lemma rationalWitness_sato_mem :
    rationalWitness.P₁ ∈ GaussianZ.Region.privatePowerInterval rationalWitness := by
  exact ⟨rationalWitness.hP₁.le, le_rfl⟩

/-- Raw finite-code comparison at the strict Sato witness.  The only analytic
premise is the refined trial upper bound; neither old contact condition nor an
old threshold is assumed. -/
theorem rationalWitness_rawPriced_sato_le_of_trialUpper {n : ℕ}
    (C : GaussianZ.FiniteCode.FiniteTwoUserBlockCode n)
    (P : GaussianZ.FiniteCode.GaussianZPhysicalCode C
      (GaussianZ.OperationalGeometry.toFiniteParams rationalWitness).a)
    (hUpper : (GaussianZ.RawV11Bridge.contactRefinedGeneralReference
        rationalWitness rationalWitness_sato_mem rationalWitness_sato_primedContact).trialF
        (GaussianZ.RawV11Bridge.codeTrial rationalWitness.a C) ≤
      (GaussianZ.RawV11Bridge.contactRefinedGeneralReference
        rationalWitness rationalWitness_sato_mem rationalWitness_sato_primedContact).FG n) :
    GaussianZ.WeightedInformation.weightedInformation C.law C.X₁ C.Y₁
        (fun ω ↦ rationalWitness.a⁻¹ • C.X₂ ω)
        (fun ω ↦ rationalWitness.a⁻¹ • C.Y₂ ω)
        (GaussianZ.Region.contactBeta rationalWitness rationalWitness.P₁) -
      GaussianZ.OperationalGeometry.contactLambda₁ rationalWitness * C.power₁ -
      GaussianZ.OperationalGeometry.contactLambda₂ rationalWitness rationalWitness.P₁ *
        GaussianZ.WeightedInformation.blockPower C.law
          (fun ω ↦ rationalWitness.a⁻¹ • C.X₂ ω) ≤
      (n : ℝ) * (GaussianZ.Region.weightedValue
          (GaussianZ.Region.contactBeta rationalWitness rationalWitness.P₁)
          (GaussianZ.Region.gaussianPoint rationalWitness rationalWitness.P₁) -
        GaussianZ.OperationalGeometry.contactLambda₁ rationalWitness * rationalWitness.P₁ -
        GaussianZ.OperationalGeometry.contactLambda₂ rationalWitness rationalWitness.P₁ *
          GaussianZ.OperationalGeometry.equivalentPower rationalWitness) := by
  exact GaussianZ.RawV11Bridge.rawPriced_refined_contact_le_of_trialUpper
    rationalWitness rationalWitness_sato_mem rationalWitness_sato_primedContact C P hUpper

/-- A single package containing both sides of strict enlargement at an actual
physical Sato contact. -/
theorem exists_physical_primed_not_old :
    ∃ p : GaussianZ.Region.Params,
      GaussianZ.RawV11Bridge.PrimedContact p p.P₁ ∧
      ¬ GaussianZ.RawV11Bridge.EnlargedContact p p.P₁ := by
  exact ⟨rationalWitness, rationalWitness_sato_primedContact,
    rationalWitness_not_sato_enlargedContact⟩

/-- The manuscript's strict-enlargement channel, with `a²=1/2`, `P₁=1`,
and `P₂=31`. -/
def manuscriptWitness : GaussianZ.Region.Params where
  a := Real.sqrt (1 / 2)
  P₁ := 1
  P₂ := 31
  ha := Real.sqrt_pos.2 (by norm_num)
  ha_one := by
    have h := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
    simpa using h
  hP₁ := by norm_num
  hP₂ := by norm_num

lemma manuscriptWitness_a_sq : manuscriptWitness.a ^ 2 = (1 / 2 : ℝ) := by
  exact Real.sq_sqrt (by norm_num)

lemma manuscriptWitness_A : 1 + manuscriptWitness.P₁ = (2 : ℝ) := by
  norm_num [manuscriptWitness]

lemma manuscriptWitness_N :
    GaussianZ.V11.ExactBoundaryPhysical.N manuscriptWitness.a = (1 : ℝ) := by
  unfold GaussianZ.V11.ExactBoundaryPhysical.N
  rw [manuscriptWitness_a_sq]
  norm_num

lemma manuscriptWitness_Q :
    GaussianZ.V11.ExactBoundaryPhysical.Q manuscriptWitness.a manuscriptWitness.P₂ =
      (62 : ℝ) := by
  unfold GaussianZ.V11.ExactBoundaryPhysical.Q
  rw [manuscriptWitness_a_sq]
  norm_num [manuscriptWitness]

/-- The physical sufficient line `(6')` holds at the manuscript witness. -/
theorem manuscriptWitness_powerLine :
    enlargedPowerLine manuscriptWitness.a manuscriptWitness.P₁ manuscriptWitness.P₂ := by
  change enlargedPowerLine (Real.sqrt (1 / 2 : ℝ)) 1 31
  unfold enlargedPowerLine
  rw [show (Real.sqrt (1 / 2 : ℝ)) ^ 2 = 1 / 2 from Real.sq_sqrt (by norm_num)]
  norm_num

/-- The manuscript's physical Sato contact satisfies `PrimedContact`. -/
theorem manuscriptWitness_sato_primedContact :
    GaussianZ.RawV11Bridge.PrimedContact manuscriptWitness manuscriptWitness.P₁ := by
  apply (GaussianZ.RawV11Bridge.primedContact_sato_iff_powerLine manuscriptWitness).2
  exact manuscriptWitness_powerLine

/-- The manuscript's Sato contact is strictly inside `(4')`. -/
theorem manuscriptWitness_sato_strictPrimed :
    StrictPrimedPowerCondition (1 + manuscriptWitness.P₁)
      (GaussianZ.V11.ExactBoundaryPhysical.N manuscriptWitness.a)
      (GaussianZ.V11.ExactBoundaryPhysical.Q manuscriptWitness.a manuscriptWitness.P₂) := by
  rw [manuscriptWitness_A, manuscriptWitness_N, manuscriptWitness_Q]
  norm_num [StrictPrimedPowerCondition]

/-- Sato propagation covers every private power of the manuscript channel. -/
theorem manuscriptWitness_primedContact_of_mem {v : ℝ}
    (hv : v ∈ GaussianZ.Region.privatePowerInterval manuscriptWitness) :
    GaussianZ.RawV11Bridge.PrimedContact manuscriptWitness v := by
  exact GaussianZ.RawV11Bridge.primedContact_of_sato_feasible
    manuscriptWitness hv manuscriptWitness_sato_primedContact

/-- The manuscript's Sato contact violates the original complete condition. -/
theorem manuscriptWitness_not_sato_complete :
    ¬ CompletePowerCondition (1 + manuscriptWitness.P₁)
      (GaussianZ.V11.ExactBoundaryPhysical.N manuscriptWitness.a)
      (GaussianZ.V11.ExactBoundaryPhysical.Q manuscriptWitness.a manuscriptWitness.P₂) := by
  rw [manuscriptWitness_A, manuscriptWitness_N, manuscriptWitness_Q,
    completePowerCondition_iff_oldComplete]
  exact not_oldCompleteCondition_manuscript_witness

/-- The manuscript's Sato contact is outside the actual legacy physical
`EnlargedContact` premise. -/
theorem manuscriptWitness_not_sato_enlargedContact :
    ¬ GaussianZ.RawV11Bridge.EnlargedContact manuscriptWitness manuscriptWitness.P₁ := by
  intro h
  apply manuscriptWitness_not_sato_complete
  apply (completePowerCondition_iff_newRegion
    (A := 1 + manuscriptWitness.P₁)
    (N := GaussianZ.V11.ExactBoundaryPhysical.N manuscriptWitness.a)
    (Q := GaussianZ.V11.ExactBoundaryPhysical.Q manuscriptWitness.a manuscriptWitness.P₂)
    (by rw [manuscriptWitness_A]; norm_num)
    (by rw [manuscriptWitness_N]; norm_num)
    (by rw [manuscriptWitness_Q]; norm_num)).2
  exact h

/-- The manuscript witness is outside the older exact fixed-width physical
threshold as well. -/
theorem manuscriptWitness_not_old_exactThreshold :
    ¬ GaussianZ.V11.ExactBoundaryPhysical.physicalThreshold
      manuscriptWitness.a manuscriptWitness.P₁ ≤ manuscriptWitness.P₂ := by
  intro h
  apply manuscriptWitness_not_sato_enlargedContact
  unfold GaussianZ.RawV11Bridge.EnlargedContact
  apply GaussianZ.V11.OptimizedComparison.old_region_subset_new
    (1 + manuscriptWitness.P₁)
    (GaussianZ.V11.ExactBoundaryPhysical.N manuscriptWitness.a)
    (GaussianZ.V11.ExactBoundaryPhysical.Q manuscriptWitness.a manuscriptWitness.P₂)
    (by rw [manuscriptWitness_A]; norm_num)
    (by rw [manuscriptWitness_N]; norm_num)
    (by rw [manuscriptWitness_Q]; norm_num)
  exact (GaussianZ.V11.ExactBoundaryPhysical.exact_threshold_iff_normalized
    manuscriptWitness.a manuscriptWitness.P₁ manuscriptWitness.P₂ manuscriptWitness.ha).mp h

/-- Strict separation at the manuscript's own channel parameters. -/
theorem manuscriptWitness_primed_not_old :
    GaussianZ.RawV11Bridge.PrimedContact manuscriptWitness manuscriptWitness.P₁ ∧
      ¬ GaussianZ.RawV11Bridge.EnlargedContact manuscriptWitness manuscriptWitness.P₁ := by
  exact ⟨manuscriptWitness_sato_primedContact,
    manuscriptWitness_not_sato_enlargedContact⟩

end GaussianZ.PrimedIntegration

#print axioms GaussianZ.PrimedIntegration.rationalWitness_A
#print axioms GaussianZ.PrimedIntegration.rationalWitness_N
#print axioms GaussianZ.PrimedIntegration.rationalWitness_Q
#print axioms GaussianZ.PrimedIntegration.completePowerCondition_iff_newRegion
#print axioms GaussianZ.PrimedIntegration.completePowerCondition_iff_oldComplete
#print axioms GaussianZ.PrimedIntegration.rationalWitness_sato_primedContact
#print axioms GaussianZ.PrimedIntegration.rationalWitness_sato_strictPrimed
#print axioms GaussianZ.PrimedIntegration.rationalWitness_primedContact_of_mem
#print axioms GaussianZ.PrimedIntegration.rationalWitness_costa_primedContact
#print axioms GaussianZ.PrimedIntegration.rationalWitness_not_sato_complete
#print axioms GaussianZ.PrimedIntegration.rationalWitness_not_sato_enlargedContact
#print axioms GaussianZ.PrimedIntegration.rationalWitness_not_old_exactThreshold
#print axioms GaussianZ.PrimedIntegration.rationalWitness_sato_mem
#print axioms GaussianZ.PrimedIntegration.rationalWitness_rawPriced_sato_le_of_trialUpper
#print axioms GaussianZ.PrimedIntegration.exists_physical_primed_not_old
#print axioms GaussianZ.PrimedIntegration.manuscriptWitness_a_sq
#print axioms GaussianZ.PrimedIntegration.manuscriptWitness_A
#print axioms GaussianZ.PrimedIntegration.manuscriptWitness_N
#print axioms GaussianZ.PrimedIntegration.manuscriptWitness_Q
#print axioms GaussianZ.PrimedIntegration.manuscriptWitness_powerLine
#print axioms GaussianZ.PrimedIntegration.manuscriptWitness_sato_primedContact
#print axioms GaussianZ.PrimedIntegration.manuscriptWitness_sato_strictPrimed
#print axioms GaussianZ.PrimedIntegration.manuscriptWitness_primedContact_of_mem
#print axioms GaussianZ.PrimedIntegration.manuscriptWitness_not_sato_complete
#print axioms GaussianZ.PrimedIntegration.manuscriptWitness_not_sato_enlargedContact
#print axioms GaussianZ.PrimedIntegration.manuscriptWitness_not_old_exactThreshold
#print axioms GaussianZ.PrimedIntegration.manuscriptWitness_primed_not_old
