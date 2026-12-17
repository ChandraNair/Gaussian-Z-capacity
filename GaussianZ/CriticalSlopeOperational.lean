import GaussianZ.OperationalGeometry
import GaussianZ.Extensions.Examples

/-!
# Operational critical-slope support and a secant countermodel

The support theorems below concern the actual operational Gaussian-Z region.
Their only coding inputs are the explicitly named `RawPricedContactDual` and
`GaussianSupportAchievable` hypotheses. No virtual cut intersection is treated
as an achievable rate pair. The final section gives a finite countermodel
showing that the two contact cuts and box constraints do not determine the
middle weighted support.
-/

noncomputable section

namespace GaussianZ.CriticalSlope.OperationalAudit

open GaussianZ

/-- The historical Sato contact weight is the region weight at `v = P₁`. -/
theorem contactBeta_privatePower_eq_betaS (p : Region.Params) :
    Region.contactBeta p p.P₁ =
      Comparison.betaS (p.a ^ 2) p.P₁ p.P₂ := by
  unfold Region.contactBeta Comparison.betaS Comparison.beta0 Comparison.s Comparison.B
  have ha : p.a ^ 2 ≠ 0 := (sq_pos_of_pos p.ha).ne'
  have hP₁ : 1 + p.P₁ ≠ 0 := by linarith [p.hP₁]
  have hP₂ : p.P₂ ≠ 0 := p.hP₂.ne'
  field_simp [ha, hP₁, hP₂]
  ring

/-- The frozen contact-stationarity identity, expressed with the actual region
curve and weight. The weight is frozen at `v`; this is not the derivative of
`W(v) = R₁(v) + β(v)R₂(v)`. -/
theorem hasDerivAt_region_contact (p : Region.Params) {v : ℝ} (hv : 0 ≤ v) :
    HasDerivAt
      (fun x => Region.gaussianR₁ p x +
        Region.contactBeta p v * Region.gaussianR₂ p x) 0 v := by
  have hA : 1 + v ≠ 0 := by linarith
  have hQ : 1 + p.P₂ + p.a ^ 2 * p.P₁ ≠ 0 := by
    have hP₂ := p.hP₂
    have hP₁ := p.hP₁
    positivity
  have hB : 1 + p.P₂ + p.a ^ 2 * v ≠ 0 := by
    have hP₂ := p.hP₂
    positivity
  have hD : 1 + p.a ^ 2 * v ≠ 0 := by positivity
  exact Support.hasDerivAt_contact_weightedRate p.a p.P₁ p.P₂ v
    p.ha.ne' p.hP₂.ne' hA hQ hB hD

/-- Strict decrease of the actual region contact weight on all nonnegative
private powers, including both endpoints of every private-power interval. -/
theorem region_contactBeta_strictAntiOn (p : Region.Params) :
    StrictAntiOn (Region.contactBeta p) (Set.Ici 0) := by
  exact Support.contactWeight_strictAntiOn p.ha p.ha_one p.hP₂

/-- The contact-weight image is exactly the closed Sato--Costa interval,
including both endpoints. -/
theorem contactBeta_image_privatePowerInterval (p : Region.Params) :
    Region.contactBeta p '' Region.privatePowerInterval p =
      Set.Icc (Region.contactBeta p p.P₁) (Region.contactBeta p 0) := by
  exact ContinuousOn.image_Icc_of_antitoneOn p.hP₁.le
    (Region.continuousOn_contactBeta p)
    (((region_contactBeta_strictAntiOn p).mono Set.Icc_subset_Ici_self).antitoneOn)

/-- Exact weighted support on the actual operational region at one contact.
Attainment comes from Gaussian superposition coding and the upper bound from
the raw priced finite-block dual; neither is inferred from geometry. -/
theorem exact_contact_support_of_priced (p : Region.Params)
    (hgauss : Region.GaussianSupportAchievable OperationalGeometry.operationalModel p)
    (hPriced : OperationalGeometry.RawPricedContactDual p)
    {v : ℝ} (hv : v ∈ Region.privatePowerInterval p) :
    IsGreatest
      (Region.weightedValue (Region.contactBeta p v) ''
        OperationalGeometry.OperationalRegion p)
      (Region.weightedValue (Region.contactBeta p v) (Region.gaussianPoint p v)) := by
  have hcontact := OperationalGeometry.operational_weightedContactUpper_of_blockDual p
    (OperationalGeometry.rawContactBlockDual_of_priced p hPriced)
  constructor
  · exact ⟨Region.gaussianPoint p v, hgauss v hv, rfl⟩
  · rintro _ ⟨r, hr, rfl⟩
    exact hcontact v hv r hr

/-- At the historical critical multiplier `lambdaC`, the verified contact
inputs put the operational region on the low Sato ray. Thus its exact support
is attained at the actual Sato endpoint, not at the virtual secant point. -/
theorem lambdaC_sato_support_of_priced (p : Region.Params)
    (hgauss : Region.GaussianSupportAchievable OperationalGeometry.operationalModel p)
    (hPriced : OperationalGeometry.RawPricedContactDual p) :
    IsGreatest
      (Region.weightedValue (Comparison.lambdaC (p.a ^ 2) p.P₁ p.P₂) ''
        OperationalGeometry.OperationalRegion p)
      (Region.weightedValue (Comparison.lambdaC (p.a ^ 2) p.P₁ p.P₂)
        (Region.satoPoint p)) := by
  have ha2 : 0 < p.a ^ 2 := sq_pos_of_pos p.ha
  have ha2lt : p.a ^ 2 < 1 := by
    nlinarith [mul_pos p.ha (sub_pos.mpr p.ha_one)]
  have hlt : Comparison.lambdaC (p.a ^ 2) p.P₁ p.P₂ <
      Region.contactBeta p p.P₁ := by
    rw [contactBeta_privatePower_eq_betaS]
    exact Comparison.lambdaC_lt_betaS ha2 ha2lt p.hP₁ p.hP₂
  have hpos : 0 < Comparison.lambdaC (p.a ^ 2) p.P₁ p.P₂ := by
    have := Comparison.one_lt_lambdaC ha2 ha2lt p.hP₁ p.hP₂
    linarith
  have hbase := exact_contact_support_of_priced p hgauss hPriced
    (v := p.P₁) ⟨p.hP₁.le, le_rfl⟩
  rw [Region.gaussianPoint_privatePower] at hbase
  have hpoint : Region.satoPoint p ∈ OperationalGeometry.OperationalRegion p := by
    rw [← Region.gaussianPoint_privatePower]
    exact hgauss p.P₁ ⟨p.hP₁.le, le_rfl⟩
  constructor
  · exact ⟨Region.satoPoint p, hpoint, rfl⟩
  · rintro _ ⟨r, hr, rfl⟩
    have hc := hbase.2 ⟨r, hr, rfl⟩
    have hfirst : r.1 ≤ Region.C₁ p :=
      (OperationalGeometry.operational_pointwiseBounds p r hr).2.2.1
    have hc' := mul_le_mul_of_nonneg_left hc hpos.le
    have hfirst' := mul_le_mul_of_nonneg_left hfirst (sub_nonneg.mpr hlt.le)
    have hmain : Region.contactBeta p p.P₁ *
        Region.weightedValue (Comparison.lambdaC (p.a ^ 2) p.P₁ p.P₂) r ≤
        Region.contactBeta p p.P₁ *
          Region.weightedValue (Comparison.lambdaC (p.a ^ 2) p.P₁ p.P₂)
            (Region.satoPoint p) := by
      simp only [Region.weightedValue, Region.satoPoint] at hc hc' ⊢
      nlinarith
    exact le_of_mul_le_mul_left hmain (Region.contactBeta_pos p p.hP₁.le)

/-- On the strict interior of the low Sato ray, every operational maximizer is
the Sato endpoint. In particular this applies to `lambdaC > 0`. -/
theorem lambdaC_maximizer_unique_of_priced (p : Region.Params)
    (hgauss : Region.GaussianSupportAchievable OperationalGeometry.operationalModel p)
    (hPriced : OperationalGeometry.RawPricedContactDual p)
    {r : ℝ × ℝ} (hr : r ∈ OperationalGeometry.OperationalRegion p)
    (heq : Region.weightedValue (Comparison.lambdaC (p.a ^ 2) p.P₁ p.P₂) r =
      Region.weightedValue (Comparison.lambdaC (p.a ^ 2) p.P₁ p.P₂)
        (Region.satoPoint p)) :
    r = Region.satoPoint p := by
  have ha2 : 0 < p.a ^ 2 := sq_pos_of_pos p.ha
  have ha2lt : p.a ^ 2 < 1 := by
    nlinarith [mul_pos p.ha (sub_pos.mpr p.ha_one)]
  have hlt : Comparison.lambdaC (p.a ^ 2) p.P₁ p.P₂ <
      Region.contactBeta p p.P₁ := by
    rw [contactBeta_privatePower_eq_betaS]
    exact Comparison.lambdaC_lt_betaS ha2 ha2lt p.hP₁ p.hP₂
  have hpos : 0 < Comparison.lambdaC (p.a ^ 2) p.P₁ p.P₂ := by
    have := Comparison.one_lt_lambdaC ha2 ha2lt p.hP₁ p.hP₂
    linarith
  have hbase := exact_contact_support_of_priced p hgauss hPriced
    (v := p.P₁) ⟨p.hP₁.le, le_rfl⟩
  rw [Region.gaussianPoint_privatePower] at hbase
  have hc := hbase.2 ⟨r, hr, rfl⟩
  have hfirst : r.1 ≤ Region.C₁ p :=
    (OperationalGeometry.operational_pointwiseBounds p r hr).2.2.1
  have hsecondLe : r.2 ≤ Region.R₂star p := by
    have hmul : (Region.contactBeta p p.P₁ -
        Comparison.lambdaC (p.a ^ 2) p.P₁ p.P₂) * r.2 ≤
        (Region.contactBeta p p.P₁ -
          Comparison.lambdaC (p.a ^ 2) p.P₁ p.P₂) * Region.R₂star p := by
      simp only [Region.weightedValue, Region.satoPoint] at hc heq
      nlinarith
    exact le_of_mul_le_mul_left hmul (sub_pos.mpr hlt)
  have hsecondGe : Region.R₂star p ≤ r.2 := by
    have hmul : Comparison.lambdaC (p.a ^ 2) p.P₁ p.P₂ * Region.R₂star p ≤
        Comparison.lambdaC (p.a ^ 2) p.P₁ p.P₂ * r.2 := by
      simp only [Region.weightedValue, Region.satoPoint] at heq
      nlinarith
    exact le_of_mul_le_mul_left hmul hpos
  have hsecond : r.2 = Region.R₂star p := le_antisymm hsecondLe hsecondGe
  apply Prod.ext
  · simp only [Region.satoPoint]
    simp only [Region.weightedValue, Region.satoPoint, hsecond] at heq
    linarith
  · exact hsecond

namespace SecantCountermodel

open Polytope

/-- Two genuine rate points on the diagonal segment `R₁ + R₂ = 5`. -/
def twoPointRegion : Set RatePair := {(4, 1), (1, 4)}

/-- The outer polytope with critical and Costa cuts through those points. -/
def testOuter : Set RatePair := outerPolytope 4 4 (1 / 2) 2 (9 / 2) 9

lemma twoPointRegion_subset_testOuter : twoPointRegion ⊆ testOuter := by
  intro r hr
  simp only [twoPointRegion, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl <;>
    norm_num [testOuter, outerPolytope, weighted]

lemma test_secantPoint : secantPoint (1 / 2 : ℝ) 2 (9 / 2) 9 = (3, 3) := by
  norm_num [secantPoint, secantFirst, secantSecond]

/-- The virtual cut intersection is genuinely in the outer polytope and gives
its middle support value `6`. -/
lemma testOuter_middle_support : ExactWeightedSupport testOuter 1 6 := by
  have h := secant_support_outerPolytope
    (C₁ := 4) (C₂ := 4) (lambdaC := 1 / 2) (lambda2 := 2)
    (VSC := 9 / 2) (VC2 := 9) (lambda := 1)
    (by norm_num)
    (by norm_num [secantFirst, secantSecond])
    (by norm_num [secantFirst, secantSecond])
    (by norm_num [secantSecond])
    (by norm_num [secantSecond])
    (by norm_num) (by norm_num)
  norm_num [testOuter, test_secantPoint, weighted] at h ⊢
  exact h

/-- The two physical-looking endpoints have middle support only `5`. -/
lemma twoPointRegion_middle_support : ExactWeightedSupport twoPointRegion 1 5 := by
  constructor
  · refine ⟨(4, 1), ?_, by norm_num [weighted]⟩
    simp [twoPointRegion]
  · rintro _ ⟨r, hr, rfl⟩
    simp only [twoPointRegion, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl <;> norm_num [weighted]

/-- Concrete obstruction to identifying the outer-polytope secant branch with
capacity support: the smaller region obeys all the same outer constraints, but
has a strictly smaller exact middle support. -/
theorem contact_cuts_do_not_determine_middle_support :
    twoPointRegion ⊆ testOuter ∧
      ExactWeightedSupport twoPointRegion 1 5 ∧
      ExactWeightedSupport testOuter 1 6 ∧ (5 : ℝ) < 6 := by
  exact ⟨twoPointRegion_subset_testOuter, twoPointRegion_middle_support,
    testOuter_middle_support, by norm_num⟩

/-- A closed convex downward-closed subregion with the same box and contact
bounds. The sum cut makes its unit-weight support strictly smaller than the
virtual secant support. -/
def diagonalRegion : Set RatePair :=
  {r | 0 ≤ r.1 ∧ 0 ≤ r.2 ∧ r.1 ≤ 4 ∧ r.2 ≤ 4 ∧ r.1 + r.2 ≤ 5}

lemma origin_mem_diagonalRegion : (0 : RatePair) ∈ diagonalRegion := by
  norm_num [diagonalRegion]

lemma diagonalRegion_downwardClosed : Region.DownwardClosed diagonalRegion := by
  intro q hq r hr₁ hr₂ hrq₁ hrq₂
  exact ⟨hr₁, hr₂, hrq₁.trans hq.2.2.1, hrq₂.trans hq.2.2.2.1,
    by linarith [hrq₁, hrq₂, hq.2.2.2.2]⟩

lemma diagonalRegion_convex : Convex ℝ diagonalRegion := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hx₁, hx₂, hxC₁, hxC₂, hxsum⟩
  rcases hy with ⟨hy₁, hy₂, hyC₁, hyC₂, hysum⟩
  change 0 ≤ a * x.1 + b * y.1 ∧ 0 ≤ a * x.2 + b * y.2 ∧
    a * x.1 + b * y.1 ≤ 4 ∧ a * x.2 + b * y.2 ≤ 4 ∧
      (a * x.1 + b * y.1) + (a * x.2 + b * y.2) ≤ 5
  refine ⟨add_nonneg (mul_nonneg ha hx₁) (mul_nonneg hb hy₁),
    add_nonneg (mul_nonneg ha hx₂) (mul_nonneg hb hy₂), ?_, ?_, ?_⟩
  · calc
      a * x.1 + b * y.1 ≤ a * 4 + b * 4 :=
        add_le_add (mul_le_mul_of_nonneg_left hxC₁ ha)
          (mul_le_mul_of_nonneg_left hyC₁ hb)
      _ = 4 := by nlinarith
  · calc
      a * x.2 + b * y.2 ≤ a * 4 + b * 4 :=
        add_le_add (mul_le_mul_of_nonneg_left hxC₂ ha)
          (mul_le_mul_of_nonneg_left hyC₂ hb)
      _ = 4 := by nlinarith
  · have hboundA := mul_le_mul_of_nonneg_left hxsum ha
    have hboundB := mul_le_mul_of_nonneg_left hysum hb
    nlinarith

lemma diagonalRegion_isClosed : IsClosed diagonalRegion := by
  have h₁ : IsClosed {r : RatePair | 0 ≤ r.1} :=
    isClosed_le continuous_const continuous_fst
  have h₂ : IsClosed {r : RatePair | 0 ≤ r.2} :=
    isClosed_le continuous_const continuous_snd
  have h₃ : IsClosed {r : RatePair | r.1 ≤ 4} :=
    isClosed_le continuous_fst continuous_const
  have h₄ : IsClosed {r : RatePair | r.2 ≤ 4} :=
    isClosed_le continuous_snd continuous_const
  have h₅ : IsClosed {r : RatePair | r.1 + r.2 ≤ 5} :=
    isClosed_le (continuous_fst.add continuous_snd) continuous_const
  exact h₁.inter (h₂.inter (h₃.inter (h₄.inter h₅)))

lemma diagonalRegion_subset_testOuter : diagonalRegion ⊆ testOuter := by
  intro r hr
  rcases hr with ⟨hr₁, hr₂, hrC₁, hrC₂, hrsum⟩
  refine ⟨hr₁, hr₂, hrC₁, hrC₂, ?_, ?_⟩
  · simp only [weighted]
    nlinarith
  · simp only [weighted]
    nlinarith

lemma diagonalRegion_middle_support : ExactWeightedSupport diagonalRegion 1 5 := by
  constructor
  · refine ⟨(4, 1), ?_, by norm_num [weighted]⟩
    norm_num [diagonalRegion]
  · rintro _ ⟨r, hr, rfl⟩
    have hrsum := hr.2.2.2.2
    simp only [weighted, one_mul]
    exact hrsum

/-- Even closedness, convexity, downward closure and the origin do not turn the
virtual secant value into a support value determined by the outer cuts. -/
theorem operational_geometry_does_not_determine_middle_support :
    IsClosed diagonalRegion ∧ Convex ℝ diagonalRegion ∧
      Region.DownwardClosed diagonalRegion ∧ (0 : RatePair) ∈ diagonalRegion ∧
      diagonalRegion ⊆ testOuter ∧
      ExactWeightedSupport diagonalRegion 1 5 ∧
      ExactWeightedSupport testOuter 1 6 ∧ (5 : ℝ) < 6 := by
  exact ⟨diagonalRegion_isClosed, diagonalRegion_convex,
    diagonalRegion_downwardClosed, origin_mem_diagonalRegion,
    diagonalRegion_subset_testOuter, diagonalRegion_middle_support,
    testOuter_middle_support, by norm_num⟩

end SecantCountermodel
end GaussianZ.CriticalSlope.OperationalAudit

#print axioms GaussianZ.CriticalSlope.OperationalAudit.contactBeta_privatePower_eq_betaS
#print axioms GaussianZ.CriticalSlope.OperationalAudit.hasDerivAt_region_contact
#print axioms GaussianZ.CriticalSlope.OperationalAudit.region_contactBeta_strictAntiOn
#print axioms GaussianZ.CriticalSlope.OperationalAudit.contactBeta_image_privatePowerInterval
#print axioms GaussianZ.CriticalSlope.OperationalAudit.exact_contact_support_of_priced
#print axioms GaussianZ.CriticalSlope.OperationalAudit.lambdaC_sato_support_of_priced
#print axioms GaussianZ.CriticalSlope.OperationalAudit.lambdaC_maximizer_unique_of_priced
#print axioms GaussianZ.CriticalSlope.OperationalAudit.SecantCountermodel.testOuter_middle_support
#print axioms GaussianZ.CriticalSlope.OperationalAudit.SecantCountermodel.contact_cuts_do_not_determine_middle_support
#print axioms GaussianZ.CriticalSlope.OperationalAudit.SecantCountermodel.operational_geometry_does_not_determine_middle_support
