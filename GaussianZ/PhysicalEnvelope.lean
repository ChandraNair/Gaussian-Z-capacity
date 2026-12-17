import GaussianZ.OperationalGeometry
import GaussianZ.Analysis.Support
import GaussianZ.Extensions.Support

/-!
# Raw physical power-envelope contact reductions

This module connects the scalar affine-support argument to actual raw
Gaussian-Z finite-block codes. The analytic input is exactly
`RawPricedContactDual`; the lower equality input is an explicit raw Gaussian
contact trial with the displayed powers and weighted information. No coding
theorem, residual bound, compactness assertion, or attainable supremum is
introduced. The upper concave envelope is described by its least-concave-
majorant universal property, so no choice of an `sInf` construction is needed.
-/

namespace GaussianZ.PhysicalEnvelope

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory

open GaussianZ.FiniteCode
open GaussianZ.FiniteCode.FiniteTwoUserBlockCode
open GaussianZ.OperationalGeometry

abbrev Params := GaussianZ.Region.Params
abbrev Budget := ℝ × ℝ

/-- The nonnegative power-budget quadrant, with the same semantics as the
rate orthant already used by the region development. -/
abbrev budgetOrthant : Set Budget := GaussianZ.Region.rateOrthant

/-! ## Exact parameter, monotonicity, and derivative bridges -/

lemma contactPrice1_eq (p : Params) :
    GaussianZ.Contact.price1 p.a p.P₁ p.P₂ = contactLambda₁ p := by
  simp only [GaussianZ.Contact.price1, contactLambda₁, equivalentPower,
    GaussianZ.Contact.normalizedPower,
    GaussianZ.WeightedInformation.normalizedPower, one_div, inv_pow]

lemma contactPrice2_eq (p : Params) (v : ℝ) :
    GaussianZ.Contact.price2 p.a p.P₁ p.P₂ v = contactLambda₂ p v := by
  simp only [GaussianZ.Contact.price2, contactLambda₂, contactLambda₁,
    equivalentPower, GaussianZ.Contact.normalizedPower,
    GaussianZ.WeightedInformation.normalizedPower,
    GaussianZ.Contact.weight, GaussianZ.Region.contactBeta, one_div, inv_pow]

lemma gaussianSupport_eq_weightedValue (p : Params) {v : ℝ} (hv : 0 ≤ v) :
    GaussianZ.Contact.gaussianSupport p.a p.P₁ p.P₂ v =
      GaussianZ.Region.weightedValue (GaussianZ.Region.contactBeta p v)
        (GaussianZ.Region.gaussianPoint p v) := by
  exact (GaussianZ.Contact.weighted_rate_eq_gaussianSupport
    p.ha p.hP₁ p.hP₂ hv).symm

lemma contactGaussianPricedValue_eq (p : Params) {v : ℝ} (hv : 0 ≤ v) :
    GaussianZ.Contact.gaussianPricedValue p.a p.P₁ p.P₂ v =
      GaussianZ.Region.weightedValue (GaussianZ.Region.contactBeta p v)
          (GaussianZ.Region.gaussianPoint p v) -
        contactLambda₁ p * p.P₁ - contactLambda₂ p v * equivalentPower p := by
  rw [GaussianZ.Contact.gaussianPricedValue, gaussianSupport_eq_weightedValue p hv,
    contactPrice1_eq, contactPrice2_eq]
  rfl

/-- The contact weight is strictly decreasing on all nonnegative private
powers, in particular at both interval endpoints. -/
theorem contactBeta_strictAntiOn (p : Params) :
    StrictAntiOn (GaussianZ.Region.contactBeta p) (Set.Ici 0) := by
  exact GaussianZ.Support.contactWeight_strictAntiOn p.ha p.ha_one p.hP₂

/-- The image of the whole private-power interval is exactly the closed
Sato--Costa support-weight interval, not merely a one-sided IVT inclusion. -/
theorem contactBeta_image_Icc (p : Params) :
    GaussianZ.Region.contactBeta p '' Set.Icc 0 p.P₁ =
      Set.Icc (GaussianZ.Region.contactBeta p p.P₁)
        (GaussianZ.Region.contactBeta p 0) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨v, hv, rfl⟩
    have hleft : GaussianZ.Region.contactBeta p p.P₁ ≤
        GaussianZ.Region.contactBeta p v := by
      by_cases h : v = p.P₁
      · subst v; exact le_rfl
      · exact (contactBeta_strictAntiOn p hv.1 p.hP₁.le
          (lt_of_le_of_ne hv.2 h)).le
    have hright : GaussianZ.Region.contactBeta p v ≤
        GaussianZ.Region.contactBeta p 0 := by
      by_cases h : 0 = v
      · subst v; exact le_rfl
      · exact (contactBeta_strictAntiOn p (by simp) hv.1
          (lt_of_le_of_ne hv.1 h)).le
    exact ⟨hleft, hright⟩
  · exact GaussianZ.Region.contactBeta_range p

/-- Frozen `eq:derivativecontact`, with the weight frozen at the contact and
all denominators discharged from `0 ≤ v` and the physical parameter fields. -/
theorem hasDerivAt_gaussian_contactWeightedValue (p : Params) {v : ℝ}
    (hv : 0 ≤ v) :
    HasDerivAt
      (fun x ↦ GaussianZ.Region.weightedValue (GaussianZ.Region.contactBeta p v)
        (GaussianZ.Region.gaussianPoint p x)) 0 v := by
  apply GaussianZ.Support.hasDerivAt_contact_weightedRate
  · exact p.ha.ne'
  · exact p.hP₂.ne'
  · positivity
  · have ha2 : 0 < p.a ^ 2 := sq_pos_of_pos p.ha
    have hprod : 0 < p.a ^ 2 * p.P₁ := mul_pos ha2 p.hP₁
    exact ne_of_gt (by linarith [p.hP₂])
  · have ha2 : 0 ≤ p.a ^ 2 := sq_nonneg p.a
    have hprod : 0 ≤ p.a ^ 2 * v := mul_nonneg ha2 hv
    exact ne_of_gt (by linarith [p.hP₂])
  · have ha2 : 0 ≤ p.a ^ 2 := sq_nonneg p.a
    have hprod : 0 ≤ p.a ^ 2 * v := mul_nonneg ha2 hv
    exact ne_of_gt (by linarith)

/-! ## Actual raw finite-block trials and their power envelope -/

/-- An admissible raw trial consists of both an actual finite code and its
physical Gaussian-Z realization. Its sender sources, noises, channel laws,
and expected block powers therefore retain their original meanings. -/
abbrev RawTrial (p : Params) (n : ℕ) :=
  Σ C : FiniteTwoUserBlockCode n, GaussianZPhysicalCode C p.a

/-- Actual weighted mutual information after Costa's simultaneous rescaling. -/
noncomputable def rawValue (p : Params) (v : ℝ) {n : ℕ} (t : RawTrial p n) : ℝ :=
  GaussianZ.WeightedInformation.weightedInformation t.1.law t.1.X₁ t.1.Y₁
    (fun ω ↦ p.a⁻¹ • t.1.X₂ ω) (fun ω ↦ p.a⁻¹ • t.1.Y₂ ω)
    (GaussianZ.Region.contactBeta p v)

/-- First expected total-block input power. -/
noncomputable def rawPowerOne {p : Params} {n : ℕ} (t : RawTrial p n) : ℝ :=
  t.1.power₁

/-- Second expected total-block power in the equivalent channel's units. -/
noncomputable def rawPowerTwo (p : Params) {n : ℕ} (t : RawTrial p n) : ℝ :=
  GaussianZ.WeightedInformation.blockPower t.1.law (fun ω ↦ p.a⁻¹ • t.1.X₂ ω)

/-- Total-power value envelope of all genuine raw physical trials. -/
noncomputable def rawPowerEnvelope (p : Params) (v : ℝ) (n : ℕ) (q : Budget) : ℝ :=
  GaussianZ.Support.powerEnvelope (rawValue p v (n := n))
    (rawPowerOne (p := p) (n := n)) (rawPowerTwo p (n := n)) q.1 q.2

/-- Zero-power physical trial, useful for feasibility at every nonnegative
power budget. -/
noncomputable def zeroRawTrial (p : Params) (n : ℕ) : RawTrial p n :=
  ⟨gaussianSingletonCode n, gaussianSingletonPhysicalCode n p.a⟩

@[simp] lemma rawPowerOne_zeroRawTrial (p : Params) (n : ℕ) :
    rawPowerOne (zeroRawTrial p n) = 0 := by
  exact gaussianSingletonCode_power₁ n

@[simp] lemma rawPowerTwo_zeroRawTrial (p : Params) (n : ℕ) :
    rawPowerTwo p (zeroRawTrial p n) = 0 := by
  unfold rawPowerTwo zeroRawTrial
  rw [GaussianZ.WeightedInformation.blockPower_inv_smul]
  change GaussianZ.WeightedInformation.normalizedPower p.a
    (GaussianZ.WeightedInformation.blockPower (gaussianSingletonCode n).law
      (gaussianSingletonCode n).X₂) = 0
  rw [show GaussianZ.WeightedInformation.blockPower (gaussianSingletonCode n).law
    (gaussianSingletonCode n).X₂ = 0 from gaussianSingletonCode_power₂ n]
  simp [GaussianZ.WeightedInformation.normalizedPower]

lemma rawPowerOne_nonneg {p : Params} {n : ℕ} (t : RawTrial p n) :
    0 ≤ rawPowerOne t := by
  exact t.1.power₁_nonneg

lemma rawPowerTwo_nonneg (p : Params) {n : ℕ} (t : RawTrial p n) :
    0 ≤ rawPowerTwo p t := by
  exact integral_nonneg fun ω ↦ sq_nonneg ‖p.a⁻¹ • t.1.X₂ ω‖

@[simp] lemma rawValue_zeroBlock (p : Params) (v : ℝ) (t : RawTrial p 0) :
    rawValue p v t = 0 := by
  exact rescaled_weightedInformation_zeroBlock t.1 p.a
    (GaussianZ.Region.contactBeta p v)

/-- The exact raw priced premise, translated to the contact-module notation. -/
lemma raw_priced_of_positive_block (p : Params)
    (hPriced : RawPricedContactDual p) {v : ℝ}
    (hv : v ∈ GaussianZ.Region.privatePowerInterval p) {n : ℕ} (hn : 0 < n)
    (t : RawTrial p n) :
    rawValue p v t - GaussianZ.Contact.price1 p.a p.P₁ p.P₂ * rawPowerOne t -
        GaussianZ.Contact.price2 p.a p.P₁ p.P₂ v * rawPowerTwo p t ≤
      (n : ℝ) * GaussianZ.Contact.gaussianPricedValue p.a p.P₁ p.P₂ v := by
  have h := hPriced v hv n t.1 t.2 hn
  simpa only [rawValue, rawPowerOne, rawPowerTwo, contactPrice1_eq,
    contactPrice2_eq, contactGaussianPricedValue_eq p hv.1] using h

/-- At blocklength zero the actual rescaled weighted information is zero; the
priced inequality follows from power and price nonnegativity, not a rate-limit
or infinity convention. -/
lemma raw_priced_zeroBlock (p : Params) {v : ℝ}
    (hv : v ∈ GaussianZ.Region.privatePowerInterval p) (t : RawTrial p 0) :
    rawValue p v t - GaussianZ.Contact.price1 p.a p.P₁ p.P₂ * rawPowerOne t -
        GaussianZ.Contact.price2 p.a p.P₁ p.P₂ v * rawPowerTwo p t ≤
      (0 : ℕ) * GaussianZ.Contact.gaussianPricedValue p.a p.P₁ p.P₂ v := by
  rw [rawValue_zeroBlock]
  have hp₁ := rawPowerOne_nonneg t
  have hp₂ := rawPowerTwo_nonneg p t
  have hl₁ := (GaussianZ.Contact.price1_pos p.ha p.hP₁ p.hP₂).le
  have hl₂ := (GaussianZ.Contact.price2_pos p.ha p.ha_one p.hP₁ p.hP₂ hv.1).le
  simp only [Nat.cast_zero, zero_mul]
  nlinarith [mul_nonneg hl₁ hp₁, mul_nonneg hl₂ hp₂]

lemma raw_priced (p : Params) (hPriced : RawPricedContactDual p) {v : ℝ}
    (hv : v ∈ GaussianZ.Region.privatePowerInterval p) {n : ℕ}
    (t : RawTrial p n) :
    rawValue p v t - GaussianZ.Contact.price1 p.a p.P₁ p.P₂ * rawPowerOne t -
        GaussianZ.Contact.price2 p.a p.P₁ p.P₂ v * rawPowerTwo p t ≤
      (n : ℝ) * GaussianZ.Contact.gaussianPricedValue p.a p.P₁ p.P₂ v := by
  cases n with
  | zero => exact raw_priced_zeroBlock p hv t
  | succ n => exact raw_priced_of_positive_block p hPriced hv (Nat.succ_pos n) t

/-! ## Global affine, Legendre-dual, and upper-concave-envelope contact -/

/-- `U` is the least concave majorant of `V` on the nonnegative power
quadrant. This is the universal property of UCE; it does not presume that a
particular conditional-supremum construction is closed or concave. -/
def IsUpperConcaveEnvelope (V U : Budget → ℝ) : Prop :=
  ConcaveOn ℝ budgetOrthant U ∧
    (∀ q ∈ budgetOrthant, V q ≤ U q) ∧
      (∀ W : Budget → ℝ, ConcaveOn ℝ budgetOrthant W →
        (∀ q ∈ budgetOrthant, V q ≤ W q) →
          ∀ q ∈ budgetOrthant, U q ≤ W q)

/-- The finite-block support/Legendre dual over nonnegative total powers. -/
noncomputable def powerSupportDual (V : Budget → ℝ) (l : Budget) : ℝ :=
  sSup ((fun q ↦ V q - l.1 * q.1 - l.2 * q.2) '' budgetOrthant)

lemma concaveOn_affine (C : ℝ) (l : Budget) :
    ConcaveOn ℝ budgetOrthant (fun q ↦ C + l.1 * q.1 + l.2 * q.2) := by
  refine ⟨GaussianZ.Region.convex_rateOrthant, ?_⟩
  intro x hx y hy a b ha hb hab
  have hbval : b = 1 - a := by linarith
  subst b
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  apply le_of_eq
  ring

/-- An affine majorant plus one exact contact determines the support dual.
Only elementary conditional-supremum nonemptiness and boundedness are used. -/
theorem powerSupportDual_eq_of_affine_contact {V : Budget → ℝ}
    (l q₀ : Budget) (C : ℝ) (hq₀ : q₀ ∈ budgetOrthant)
    (hupper : ∀ q ∈ budgetOrthant, V q ≤ C + l.1 * q.1 + l.2 * q.2)
    (hcontact : V q₀ = C + l.1 * q₀.1 + l.2 * q₀.2) :
    powerSupportDual V l = C := by
  let S : Set ℝ := (fun q ↦ V q - l.1 * q.1 - l.2 * q.2) '' budgetOrthant
  change sSup S = C
  have hS_nonempty : S.Nonempty := by
    exact ⟨V q₀ - l.1 * q₀.1 - l.2 * q₀.2, q₀, hq₀, rfl⟩
  have hS_upper : ∀ y ∈ S, y ≤ C := by
    rintro y ⟨q, hq, rfl⟩
    have h := hupper q hq
    dsimp
    linarith
  have hS_bdd : BddAbove S := ⟨C, hS_upper⟩
  apply le_antisymm
  · exact csSup_le hS_nonempty hS_upper
  · have hmem : V q₀ - l.1 * q₀.1 - l.2 * q₀.2 ∈ S := ⟨q₀, hq₀, rfl⟩
    have hle := le_csSup hS_bdd hmem
    rw [hcontact] at hle
    have heq : C + l.1 * q₀.1 + l.2 * q₀.2 -
        l.1 * q₀.1 - l.2 * q₀.2 = C := by ring
    rw [heq] at hle
    exact hle

/-- At a point where `V` meets an affine concave majorant, its least concave
majorant has exactly the same value. No compactness or attainment is used. -/
theorem upperConcaveEnvelope_eq_contact {V U : Budget → ℝ}
    (hU : IsUpperConcaveEnvelope V U) (A : Budget → ℝ)
    (hA : ConcaveOn ℝ budgetOrthant A) {q₀ : Budget} (hq₀ : q₀ ∈ budgetOrthant)
    (hupper : ∀ q ∈ budgetOrthant, V q ≤ A q) (hcontact : V q₀ = A q₀) :
    U q₀ = V q₀ := by
  apply le_antisymm
  · have hle := hU.2.2 A hA hupper q₀ hq₀
    rwa [← hcontact] at hle
  · exact hU.2.1 q₀ hq₀

/-- A genuine finite-block Gaussian trial attaining the contact powers and
weighted information. This is intentionally stronger than, and not derived
from, asymptotic operational support-point achievability. -/
def IsGaussianContactTrial (p : Params) (v : ℝ) {n : ℕ} (t : RawTrial p n) : Prop :=
  rawPowerOne t = (n : ℝ) * p.P₁ ∧
    rawPowerTwo p t = (n : ℝ) * equivalentPower p ∧
      rawValue p v t = (n : ℝ) * GaussianZ.Contact.gaussianSupport p.a p.P₁ p.P₂ v

lemma zeroRawTrial_isGaussianContactTrial (p : Params) (v : ℝ) :
    IsGaussianContactTrial p v (zeroRawTrial p 0) := by
  refine ⟨by simp, by simp, ?_⟩
  simp [rawValue_zeroBlock]

lemma contactBudget_mem (p : Params) (n : ℕ) :
    ((n : ℝ) * p.P₁, (n : ℝ) * equivalentPower p) ∈ budgetOrthant := by
  constructor
  · exact mul_nonneg (Nat.cast_nonneg n) p.hP₁.le
  · exact mul_nonneg (Nat.cast_nonneg n) (equivalentPower_pos p).le

/-- Frozen `eq:affinesupport` for the actual raw physical power envelope. -/
theorem rawPowerEnvelope_le_contact_affine (p : Params)
    (hPriced : RawPricedContactDual p) {v : ℝ}
    (hv : v ∈ GaussianZ.Region.privatePowerInterval p) (n : ℕ)
    (q : Budget) (hq : q ∈ budgetOrthant) :
    rawPowerEnvelope p v n q ≤
      (n : ℝ) * GaussianZ.Contact.gaussianSupport p.a p.P₁ p.P₂ v +
        GaussianZ.Contact.price1 p.a p.P₁ p.P₂ * (q.1 - (n : ℝ) * p.P₁) +
        GaussianZ.Contact.price2 p.a p.P₁ p.P₂ v *
          (q.2 - (n : ℝ) * GaussianZ.Contact.normalizedPower p.a p.P₂) := by
  unfold rawPowerEnvelope
  apply GaussianZ.Support.powerEnvelope_le_contact_affine
    (n := (n : ℝ)) p.ha p.ha_one p.hP₁ p.hP₂ hv.1
  · refine ⟨zeroRawTrial p n, ?_, ?_⟩
    · simpa using hq.1
    · simpa using hq.2
  · intro t
    exact raw_priced p hPriced hv t

/-- With an explicit raw Gaussian trial, the value envelope itself has exact
contact at the normalized physical powers. -/
theorem rawPowerEnvelope_eq_contact_of_trial (p : Params)
    (hPriced : RawPricedContactDual p) {v : ℝ}
    (hv : v ∈ GaussianZ.Region.privatePowerInterval p) {n : ℕ}
    (t : RawTrial p n) (ht : IsGaussianContactTrial p v t) :
    rawPowerEnvelope p v n ((n : ℝ) * p.P₁, (n : ℝ) * equivalentPower p) =
      (n : ℝ) * GaussianZ.Contact.gaussianSupport p.a p.P₁ p.P₂ v := by
  unfold rawPowerEnvelope
  apply GaussianZ.Support.powerEnvelope_eq_contact_of_witness
    (n := (n : ℝ)) t p.ha p.ha_one p.hP₁ p.hP₂ hv.1
  · intro s
    exact raw_priced p hPriced hv s
  · exact ht.1
  · exact ht.2.1
  · exact ht.2.2

/-- Affine upper bound with the priced intercept `n Φ_G` already exposed. -/
lemma rawPowerEnvelope_le_priced_affine (p : Params)
    (hPriced : RawPricedContactDual p) {v : ℝ}
    (hv : v ∈ GaussianZ.Region.privatePowerInterval p) (n : ℕ)
    (q : Budget) (hq : q ∈ budgetOrthant) :
    rawPowerEnvelope p v n q ≤
      (n : ℝ) * GaussianZ.Contact.gaussianPricedValue p.a p.P₁ p.P₂ v +
        GaussianZ.Contact.price1 p.a p.P₁ p.P₂ * q.1 +
        GaussianZ.Contact.price2 p.a p.P₁ p.P₂ v * q.2 := by
  calc
    rawPowerEnvelope p v n q ≤
        (n : ℝ) * GaussianZ.Contact.gaussianSupport p.a p.P₁ p.P₂ v +
          GaussianZ.Contact.price1 p.a p.P₁ p.P₂ * (q.1 - (n : ℝ) * p.P₁) +
          GaussianZ.Contact.price2 p.a p.P₁ p.P₂ v *
            (q.2 - (n : ℝ) * GaussianZ.Contact.normalizedPower p.a p.P₂) :=
      rawPowerEnvelope_le_contact_affine p hPriced hv n q hq
    _ = (n : ℝ) * GaussianZ.Contact.gaussianPricedValue p.a p.P₁ p.P₂ v +
        GaussianZ.Contact.price1 p.a p.P₁ p.P₂ * q.1 +
        GaussianZ.Contact.price2 p.a p.P₁ p.P₂ v * q.2 := by
      unfold GaussianZ.Contact.gaussianPricedValue
      ring

lemma rawPowerEnvelope_contact_priced_affine (p : Params)
    (hPriced : RawPricedContactDual p) {v : ℝ}
    (hv : v ∈ GaussianZ.Region.privatePowerInterval p) {n : ℕ}
    (t : RawTrial p n) (ht : IsGaussianContactTrial p v t) :
    rawPowerEnvelope p v n ((n : ℝ) * p.P₁, (n : ℝ) * equivalentPower p) =
      (n : ℝ) * GaussianZ.Contact.gaussianPricedValue p.a p.P₁ p.P₂ v +
        GaussianZ.Contact.price1 p.a p.P₁ p.P₂ * ((n : ℝ) * p.P₁) +
        GaussianZ.Contact.price2 p.a p.P₁ p.P₂ v *
          ((n : ℝ) * equivalentPower p) := by
  rw [rawPowerEnvelope_eq_contact_of_trial p hPriced hv t ht]
  unfold GaussianZ.Contact.gaussianPricedValue equivalentPower
  unfold GaussianZ.Contact.normalizedPower
    GaussianZ.WeightedInformation.normalizedPower
  ring

/-- Frozen `eq:UCEcontact`, dual part: the raw physical Legendre/support dual
at the contact prices is exactly `n Φ_G`, including blocklength zero. -/
theorem rawPowerSupportDual_eq_contact (p : Params)
    (hPriced : RawPricedContactDual p) {v : ℝ}
    (hv : v ∈ GaussianZ.Region.privatePowerInterval p) {n : ℕ}
    (t : RawTrial p n) (ht : IsGaussianContactTrial p v t) :
    powerSupportDual (rawPowerEnvelope p v n)
        (GaussianZ.Contact.price1 p.a p.P₁ p.P₂,
          GaussianZ.Contact.price2 p.a p.P₁ p.P₂ v) =
      (n : ℝ) * GaussianZ.Contact.gaussianPricedValue p.a p.P₁ p.P₂ v := by
  apply powerSupportDual_eq_of_affine_contact
    (q₀ := ((n : ℝ) * p.P₁, (n : ℝ) * equivalentPower p))
  · exact contactBudget_mem p n
  · intro q hq
    exact rawPowerEnvelope_le_priced_affine p hPriced hv n q hq
  · exact rawPowerEnvelope_contact_priced_affine p hPriced hv t ht

/-- Frozen `eq:UCEcontact`, UCE part: any function with the least-concave-
majorant universal property has exact contact, and the underlying raw power
envelope has the same displayed value. -/
theorem raw_upperConcaveEnvelope_eq_contact (p : Params)
    (hPriced : RawPricedContactDual p) {v : ℝ}
    (hv : v ∈ GaussianZ.Region.privatePowerInterval p) {n : ℕ}
    {U : Budget → ℝ} (hU : IsUpperConcaveEnvelope (rawPowerEnvelope p v n) U)
    (t : RawTrial p n) (ht : IsGaussianContactTrial p v t) :
    U ((n : ℝ) * p.P₁, (n : ℝ) * equivalentPower p) =
        (n : ℝ) * GaussianZ.Contact.gaussianSupport p.a p.P₁ p.P₂ v ∧
      rawPowerEnvelope p v n ((n : ℝ) * p.P₁, (n : ℝ) * equivalentPower p) =
        (n : ℝ) * GaussianZ.Contact.gaussianSupport p.a p.P₁ p.P₂ v := by
  have hV := rawPowerEnvelope_eq_contact_of_trial p hPriced hv t ht
  refine ⟨?_, hV⟩
  have hcontact : U ((n : ℝ) * p.P₁, (n : ℝ) * equivalentPower p) =
      rawPowerEnvelope p v n ((n : ℝ) * p.P₁, (n : ℝ) * equivalentPower p) := by
    apply upperConcaveEnvelope_eq_contact hU
      (fun q ↦ (n : ℝ) * GaussianZ.Contact.gaussianPricedValue p.a p.P₁ p.P₂ v +
        GaussianZ.Contact.price1 p.a p.P₁ p.P₂ * q.1 +
        GaussianZ.Contact.price2 p.a p.P₁ p.P₂ v * q.2)
      (concaveOn_affine
        ((n : ℝ) * GaussianZ.Contact.gaussianPricedValue p.a p.P₁ p.P₂ v)
        (GaussianZ.Contact.price1 p.a p.P₁ p.P₂,
          GaussianZ.Contact.price2 p.a p.P₁ p.P₂ v))
      (contactBudget_mem p n)
    · intro q hq
      exact rawPowerEnvelope_le_priced_affine p hPriced hv n q hq
    · exact rawPowerEnvelope_contact_priced_affine p hPriced hv t ht
  exact hcontact.trans hV

end

end GaussianZ.PhysicalEnvelope

#print axioms GaussianZ.PhysicalEnvelope.contactPrice1_eq
#print axioms GaussianZ.PhysicalEnvelope.contactPrice2_eq
#print axioms GaussianZ.PhysicalEnvelope.gaussianSupport_eq_weightedValue
#print axioms GaussianZ.PhysicalEnvelope.contactGaussianPricedValue_eq
#print axioms GaussianZ.PhysicalEnvelope.contactBeta_strictAntiOn
#print axioms GaussianZ.PhysicalEnvelope.contactBeta_image_Icc
#print axioms GaussianZ.PhysicalEnvelope.hasDerivAt_gaussian_contactWeightedValue
#print axioms GaussianZ.PhysicalEnvelope.raw_priced_of_positive_block
#print axioms GaussianZ.PhysicalEnvelope.raw_priced_zeroBlock
#print axioms GaussianZ.PhysicalEnvelope.raw_priced

#print axioms GaussianZ.PhysicalEnvelope.IsUpperConcaveEnvelope
#print axioms GaussianZ.PhysicalEnvelope.powerSupportDual
#print axioms GaussianZ.PhysicalEnvelope.concaveOn_affine
#print axioms GaussianZ.PhysicalEnvelope.powerSupportDual_eq_of_affine_contact
#print axioms GaussianZ.PhysicalEnvelope.upperConcaveEnvelope_eq_contact
#print axioms GaussianZ.PhysicalEnvelope.IsGaussianContactTrial
#print axioms GaussianZ.PhysicalEnvelope.zeroRawTrial_isGaussianContactTrial
#print axioms GaussianZ.PhysicalEnvelope.contactBudget_mem
#print axioms GaussianZ.PhysicalEnvelope.rawPowerEnvelope_le_contact_affine
#print axioms GaussianZ.PhysicalEnvelope.rawPowerEnvelope_eq_contact_of_trial
#print axioms GaussianZ.PhysicalEnvelope.rawPowerEnvelope_le_priced_affine
#print axioms GaussianZ.PhysicalEnvelope.rawPowerEnvelope_contact_priced_affine
#print axioms GaussianZ.PhysicalEnvelope.rawPowerSupportDual_eq_contact
#print axioms GaussianZ.PhysicalEnvelope.raw_upperConcaveEnvelope_eq_contact
