import GaussianZ.V11.Theorem
import GaussianZ.V11.ExactBoundaryPhysical
import GaussianZ.V11.Model
import GaussianZ.V11.Parameters
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! # Operational support-envelope implications
The priced objective in Model is not a formal definition of capacity.
This module states the missing Fano and Gaussian-achievability premises
explicitly, then proves their weighted-support and rate-set consequences. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace GaussianZ.V11.ExactBoundaryEnvelope

abbrev RatePair := ℝ × ℝ

def GS_R1 (P₁ N Q k : ℝ) : ℝ :=
  Real.log ((k+1)*(P₁+1+N+Q)/(k+1+N+Q)) / 2

def GS_R2 (N Q k : ℝ) : ℝ :=
  Real.log ((k+1+N+Q)/(k+1+N)) / 2

def GS_point (P₁ N Q k : ℝ) : RatePair := (GS_R1 P₁ N Q k, GS_R2 N Q k)
def C₁ (P₁ : ℝ) : ℝ := Real.log (P₁+1)/2
def C₂ (N Q : ℝ) : ℝ := Real.log ((1+N+Q)/(1+N))/2
def weightedRate (β : ℝ) (r : RatePair) : ℝ := r.1+β*r.2
def GS_support (P₁ N Q k β : ℝ) : ℝ := weightedRate β (GS_point P₁ N Q k)
def weightedValues (cap : Set RatePair) (β : ℝ) : Set ℝ := weightedRate β '' cap

/-- IsGreatest records both the upper bound and existence of the maximum. -/
def ExactWeightedSupport (cap : Set RatePair) (β s : ℝ) : Prop :=
  IsGreatest (weightedValues cap β) s

theorem exactSupport_of_point (cap : Set RatePair) (β : ℝ) (r : RatePair)
    (hAch : r ∈ cap) (hUpper : ∀ q ∈ cap, weightedRate β q ≤ weightedRate β r) :
    ExactWeightedSupport cap β (weightedRate β r) := by
  refine ⟨⟨r,hAch,rfl⟩,?_⟩
  rintro s ⟨q,hq,rfl⟩
  exact hUpper q hq

theorem upper_of_exactSupport {cap : Set RatePair} {β s : ℝ}
    (h : ExactWeightedSupport cap β s) (r : RatePair) (hr : r ∈ cap) :
    weightedRate β r ≤ s := h.2 ⟨r,hr,rfl⟩

/-- Gaussian objective plus physical power charges, minus the entropy of the
unit first noise, is exactly n times the weighted Gaussian support. -/
theorem gaussian_obj_eq_support (n : ℕ) (P₁ N Q k β price₁ price₂ : ℝ)
    (hP₁ : 0 ≤ P₁) (hN : 0 ≤ N) (hQ : 0 ≤ Q) (hk : 0 ≤ k) :
    F_G n β N price₁ price₂ P₁ Q k + price₁*(n:ℝ)*P₁ + price₂*(n:ℝ)*Q -
      gaussianEntropy n 1 = (n:ℝ)*GS_support P₁ N Q k β := by
  let L : ℝ := 2*Real.pi*Real.exp 1
  have hL : 0 < L := by dsimp [L]; positivity
  have hA : 0 < k+1 := by linarith
  have hV : 0 < P₁+1+N+Q := by linarith
  have hB : 0 < k+1+N := by linarith
  have hW : 0 < k+1+N+Q := by linarith
  have hr1 : Real.log ((k+1)*(P₁+1+N+Q)/(k+1+N+Q)) =
      Real.log (k+1)+Real.log (P₁+1+N+Q)-Real.log (k+1+N+Q) := by
    rw [Real.log_div (mul_ne_zero hA.ne' hV.ne') hW.ne', Real.log_mul hA.ne' hV.ne']
  have hr2 : Real.log ((k+1+N+Q)/(k+1+N)) =
      Real.log (k+1+N+Q)-Real.log (k+1+N) := Real.log_div hW.ne' hB.ne'
  unfold F_G gaussianEntropy GS_support weightedRate GS_point GS_R1 GS_R2
  change (n:ℝ)*Real.log (L*(P₁+1+N+Q))/2 +
    (β-1)*((n:ℝ)*Real.log (L*(k+1+N+Q))/2) +
    (n:ℝ)*Real.log (L*(k+1))/2 - β*((n:ℝ)*Real.log (L*(k+1+N))/2) -
    price₁*(n:ℝ)*P₁-price₂*(n:ℝ)*Q + price₁*(n:ℝ)*P₁+price₂*(n:ℝ)*Q-
    (n:ℝ)*Real.log (L*1)/2 = (n:ℝ)*(_+β*_)
  rw [mul_one, Real.log_mul hL.ne' hV.ne', Real.log_mul hL.ne' hW.ne',
    Real.log_mul hL.ne' hA.ne', Real.log_mul hL.ne' hB.ne', hr1, hr2]
  ring

/-- All-blocklength pointwise consequence of a priced-dual converse. -/
def PricedConverse (P₁ N Q k β price₁ price₂ : ℝ) : Prop :=
  ∀ (n : ℕ) {U : Type} [MeasurableSpace U] (t : Trial n U),
    F β N price₁ price₂ t ≤ F_G n β N price₁ price₂ P₁ Q k

/-- The missing operational Fano implication for an actual normalized channel
trial at arbitrarily small positive error. This is not assumed by Trial or D. -/
def FanoBridge (cap : Set RatePair) (P₁ N Q β price₁ price₂ : ℝ) : Prop :=
  ∀ r ∈ cap, ∀ ε : ℝ, 0 < ε →
    ∃ n : ℕ, 0 < n ∧ ∃ (U : Type) (mU : MeasurableSpace U) (t : @Trial n U mU),
      secondMoment (@Trial.P_X1 n U mU t) ≤ (n:ℝ)*P₁ ∧
      secondMoment t.P_X2 ≤ (n:ℝ)*Q ∧
      (n:ℝ)*(weightedRate β r-ε) ≤
        @F n U mU β N price₁ price₂ t +
          price₁*secondMoment (@Trial.P_X1 n U mU t) + price₂*secondMoment t.P_X2 -
          gaussianEntropy n 1

theorem upper_of_pricedConverse (cap : Set RatePair) (P₁ N Q k β price₁ price₂ : ℝ)
    (hP₁ : 0 ≤ P₁) (hN : 0 ≤ N) (hQ : 0 ≤ Q) (hk : 0 ≤ k)
    (hprice₁ : 0 ≤ price₁) (hprice₂ : 0 ≤ price₂)
    (hConv : PricedConverse P₁ N Q k β price₁ price₂)
    (hFano : FanoBridge cap P₁ N Q β price₁ price₂) :
    ∀ r ∈ cap, weightedRate β r ≤ GS_support P₁ N Q k β := by
  intro r hr
  have hε : ∀ ε : ℝ, 0 < ε → weightedRate β r-ε ≤ GS_support P₁ N Q k β := by
    intro ε hεpos
    obtain ⟨n,hn,U,mU,t,hP,hQ',hcode⟩ := hFano r hr ε hεpos
    let := mU
    have hnreal : 0 < (n:ℝ) := by exact_mod_cast hn
    have hF := hConv n t
    have hp₁ := mul_le_mul_of_nonneg_left hP hprice₁
    have hp₂ := mul_le_mul_of_nonneg_left hQ' hprice₂
    have hNorm := gaussian_obj_eq_support n P₁ N Q k β price₁ price₂ hP₁ hN hQ hk
    have hmul : (n:ℝ)*(weightedRate β r-ε) ≤ (n:ℝ)*GS_support P₁ N Q k β := by
      rw [← hNorm]
      linarith
    exact (mul_le_mul_iff_right₀ hnreal).mp hmul
  by_contra! h
  have hp : 0 < (weightedRate β r-GS_support P₁ N Q k β)/2 := by linarith
  linarith [hε _ hp]

theorem exact_support_of_pricedConverse (cap : Set RatePair) (P₁ N Q k β price₁ price₂ : ℝ)
    (hP₁ : 0 ≤ P₁) (hN : 0 ≤ N) (hQ : 0 ≤ Q) (hk : 0 ≤ k)
    (hp₁ : 0 ≤ price₁) (hp₂ : 0 ≤ price₂)
    (hConv : PricedConverse P₁ N Q k β price₁ price₂)
    (hFano : FanoBridge cap P₁ N Q β price₁ price₂)
    (hAch : GS_point P₁ N Q k ∈ cap) :
    ExactWeightedSupport cap β (GS_support P₁ N Q k β) :=
  exactSupport_of_point cap β _ hAch
    (upper_of_pricedConverse cap P₁ N Q k β price₁ price₂ hP₁ hN hQ hk hp₁ hp₂ hConv hFano)

/-- Costa-facing endpoint ray, from one exact supporting contact. -/
theorem costa_support_ray {cap : Set RatePair} {r : RatePair} {βC β : ℝ}
    (hAch : r ∈ cap) (hBound : ∀ q ∈ cap, q.2 ≤ r.2)
    (hContact : ExactWeightedSupport cap βC (weightedRate βC r)) (hβ : βC ≤ β) :
    ExactWeightedSupport cap β (weightedRate β r) := by
  apply exactSupport_of_point cap β r hAch
  intro q hq
  have h1 := upper_of_exactSupport hContact q hq
  have h2 := hBound q hq
  unfold weightedRate at h1 ⊢
  nlinarith [mul_nonneg (sub_nonneg.mpr hβ) (sub_nonneg.mpr h2)]

/-- Sato-facing endpoint ray, including the zero weight. -/
theorem sato_support_ray {cap : Set RatePair} {r : RatePair} {βS β : ℝ}
    (hAch : r ∈ cap) (hBound : ∀ q ∈ cap, q.1 ≤ r.1)
    (hContact : ExactWeightedSupport cap βS (weightedRate βS r))
    (hβS : 0 < βS) (hβ₀ : 0 ≤ β) (hβ : β ≤ βS) :
    ExactWeightedSupport cap β (weightedRate β r) := by
  apply exactSupport_of_point cap β r hAch
  intro q hq
  have h1 := upper_of_exactSupport hContact q hq
  have h2 := hBound q hq
  unfold weightedRate at h1 ⊢
  apply (mul_le_mul_iff_right₀ hβS).mp
  nlinarith [mul_nonneg (sub_nonneg.mpr hβ) (sub_nonneg.mpr h2),
    mul_nonneg hβ₀ (sub_nonneg.mpr h1)]

/-- Downward closure of the one-parameter physical-power Gaussian curve. -/
def GSRegion (P₁ N Q : ℝ) : Set RatePair :=
  {r | 0 ≤ r.1 ∧ 0 ≤ r.2 ∧ ∃ k ∈ Icc (0:ℝ) P₁,
    r.1 ≤ GS_R1 P₁ N Q k ∧ r.2 ≤ GS_R2 N Q k}

def DownwardClosed (cap : Set RatePair) : Prop :=
  ∀ r s : RatePair, s ∈ cap → 0 ≤ r.1 → 0 ≤ r.2 →
    r.1 ≤ s.1 → r.2 ≤ s.2 → r ∈ cap

def SupportEnvelope (P₁ N Q : ℝ) : Set RatePair :=
  {r | 0 ≤ r.1 ∧ 0 ≤ r.2 ∧ r.1 ≤ C₁ P₁ ∧ r.2 ≤ C₂ N Q ∧
    ∀ k ∈ Icc (0:ℝ) P₁,
      weightedRate (Parameters.betaOfPrivatePower N Q k) r ≤
        GS_support P₁ N Q k (Parameters.betaOfPrivatePower N Q k)}

theorem GS_R1_sato (P₁ N Q : ℝ) (hP₁ : 0 ≤ P₁) (hN : 0 ≤ N) (hQ : 0 ≤ Q) :
    GS_R1 P₁ N Q P₁ = C₁ P₁ := by
  unfold GS_R1 C₁
  rw [show (P₁+1)*(P₁+1+N+Q)/(P₁+1+N+Q)=P₁+1 by
    field_simp [show P₁+1+N+Q ≠ 0 by linarith]]

theorem GS_R2_costa (N Q : ℝ) : GS_R2 N Q 0 = C₂ N Q := by
  simp [GS_R2,C₂]

/-- Invert R₂ explicitly to cover the whole interval of heights on the curve. -/
theorem GS_R2_interval_surj (P₁ N Q y : ℝ) (hP₁ : 0 ≤ P₁) (hN : 0 ≤ N) (hQ : 0 < Q)
    (hlo : GS_R2 N Q P₁ ≤ y) (hhi : y ≤ GS_R2 N Q 0) :
    ∃ k ∈ Icc (0:ℝ) P₁, GS_R2 N Q k = y := by
  have hB₁ : 0 < P₁+1+N := by linarith
  have hB₀ : 0 < (1:ℝ)+N := by linarith
  have hratio₁ : 1 < (P₁+1+N+Q)/(P₁+1+N) := by
    apply (lt_div_iff₀ hB₁).mpr
    linarith
  have hR₁ : 0 < (P₁+1+N+Q)/(P₁+1+N) := by linarith
  have hy : 0 < y := by
    have h := Real.log_pos hratio₁
    unfold GS_R2 at hlo
    linarith
  let x := Real.exp (2*y)
  have hx : 1 < x := by
    dsimp [x]
    rw [← Real.exp_zero]
    apply Real.exp_lt_exp.mpr
    linarith
  have hx' : 0 < x-1 := sub_pos.mpr hx
  have hxlo : (P₁+1+N+Q)/(P₁+1+N) ≤ x := by
    rw [← Real.exp_log hR₁]
    apply Real.exp_le_exp.mpr
    unfold GS_R2 at hlo
    linarith
  have hxhi : x ≤ (1+N+Q)/(1+N) := by
    have hR : 0 < (1+N+Q)/(1+N) := div_pos (by linarith) hB₀
    rw [← Real.exp_log hR]
    apply Real.exp_le_exp.mpr
    unfold GS_R2 at hhi
    simp only [zero_add] at hhi
    linarith
  let k := Q/(x-1)-1-N
  have hk₀ : 0 ≤ k := by
    have h := (le_div_iff₀ hB₀).mp hxhi
    have h' : 1+N ≤ Q/(x-1) := by
      apply (le_div_iff₀ hx').mpr
      linarith
    dsimp [k]
    linarith
  have hk₁ : k ≤ P₁ := by
    have h := (div_le_iff₀ hB₁).mp hxlo
    have h' : Q/(x-1) ≤ P₁+1+N := by
      apply (div_le_iff₀ hx').mpr
      linarith
    dsimp [k]
    linarith
  have hB : k+1+N = Q/(x-1) := by dsimp [k]; ring
  have hratio : (k+1+N+Q)/(k+1+N) = x := by
    apply (div_eq_iff (show k+1+N ≠ 0 by linarith)).mpr
    rw [hB]
    field_simp [hx'.ne']
    ring
  refine ⟨k,⟨hk₀,hk₁⟩,?_⟩
  unfold GS_R2
  rw [hratio,show x=Real.exp (2*y) by rfl,Real.log_exp]
  ring

/-- Every point satisfying all contact support lines and individual bounds
is in the downward Gaussian region. This is purely geometric. -/
theorem supportEnvelope_subset_GSRegion (P₁ N Q : ℝ)
    (hP₁ : 0 ≤ P₁) (hN : 0 ≤ N) (hQ : 0 < Q) :
    SupportEnvelope P₁ N Q ⊆ GSRegion P₁ N Q := by
  intro r hr
  rcases hr with ⟨h1,h2,hC1,hC2,hContact⟩
  refine ⟨h1,h2,?_⟩
  by_cases hs : r.2 ≤ GS_R2 N Q P₁
  · refine ⟨P₁,⟨hP₁,le_rfl⟩,?_,hs⟩
    rw [GS_R1_sato P₁ N Q hP₁ hN hQ.le]
    exact hC1
  · obtain ⟨k,hk,hR₂⟩ := GS_R2_interval_surj P₁ N Q r.2 hP₁ hN hQ
      (le_of_lt (lt_of_not_ge hs)) (by rw [GS_R2_costa]; exact hC2)
    refine ⟨k,hk,?_,hR₂.ge⟩
    have h := hContact k hk
    change r.1 + Parameters.betaOfPrivatePower N Q k*r.2 ≤
      GS_R1 P₁ N Q k+Parameters.betaOfPrivatePower N Q k*GS_R2 N Q k at h
    rw [hR₂] at h
    linarith

/-- Region equality given an independently supplied operational set,
all contacts achievable and exact, and ordinary individual capacity bounds
and downward closure. -/
theorem capacity_eq_GSRegion_of_contacts (cap : Set RatePair) (P₁ N Q : ℝ)
    (hP₁ : 0 ≤ P₁) (hN : 0 ≤ N) (hQ : 0 < Q)
    (hNonneg : ∀ r ∈ cap, 0 ≤ r.1 ∧ 0 ≤ r.2)
    (hCaps : ∀ r ∈ cap, r.1 ≤ C₁ P₁ ∧ r.2 ≤ C₂ N Q)
    (hDown : DownwardClosed cap)
    (hAch : ∀ k ∈ Icc (0:ℝ) P₁, GS_point P₁ N Q k ∈ cap)
    (hSupp : ∀ k ∈ Icc (0:ℝ) P₁,
      ExactWeightedSupport cap (Parameters.betaOfPrivatePower N Q k)
        (GS_support P₁ N Q k (Parameters.betaOfPrivatePower N Q k))) :
    cap = GSRegion P₁ N Q := by
  apply le_antisymm
  · apply Subset.trans _ (supportEnvelope_subset_GSRegion P₁ N Q hP₁ hN hQ)
    intro r hr
    exact ⟨(hNonneg r hr).1,(hNonneg r hr).2,(hCaps r hr).1,(hCaps r hr).2,
      fun k hk => upper_of_exactSupport (hSupp k hk) r hr⟩
  · intro r hr
    obtain ⟨h1,h2,k,hk,hR1,hR2⟩ := hr
    exact hDown r (GS_point P₁ N Q k) (hAch k hk) h1 h2 hR1 hR2

end GaussianZ.V11.ExactBoundaryEnvelope

namespace GaussianZ.V11

/-- The actual pointwise priced converse at an exact-threshold contact,
with no analytic or coding hypothesis. -/
theorem trialUpper_exact (R : Reference) {n : ℕ} {U : Type} [MeasurableSpace U]
    (t : Trial n U) : trialF R t ≤ R.FG n :=
  trialUpper R (analyticObligations_of_reproduction R n
    (reproductionCertificates_of_OUContraction R n (ouContraction n))) t

namespace ExactBoundaryEnvelope

/-- An unconditional weighted Gaussian support bound for every actual
measure-theoretic trial meeting the physical power constraints, prior to
any operational code/Fano bridge. -/
theorem trial_weighted_support_exact (R : Reference) {n : ℕ} {U : Type} [MeasurableSpace U]
    (t : Trial n U) (hP₁ : secondMoment t.P_X1 ≤ (n:ℝ)*R.P₁)
    (hP₂ : secondMoment t.P_X2 ≤ (n:ℝ)*R.P₂) :
    trialF R t + R.lambda₁*secondMoment t.P_X1 + R.lambda₂*secondMoment t.P_X2 -
      gaussianEntropy n 1 ≤ (n:ℝ)*GS_support R.P₁ R.N₂ R.P₂ R.P₁P_star R.β := by
  have hF := trialUpper_exact R t
  have h₁ := mul_le_mul_of_nonneg_left hP₁ R.lambda₁_nonneg
  have h₂ := mul_le_mul_of_nonneg_left hP₂ R.lambda₂_nonneg
  have h := gaussian_obj_eq_support n R.P₁ R.N₂ R.P₂ R.P₁P_star R.β R.lambda₁ R.lambda₂
    R.P₁_pos.le R.N₂_pos.le R.P₂_pos.le R.private_nonneg
  unfold Reference.FG at hF
  rw [← h]
  linarith

/-- Normalized supporting prices used in the contact theorem. -/
def contactPrice₁ (P₁ N Q : ℝ) : ℝ := 1/(2*(P₁+1+N+Q))
def contactPrice₂ (P₁ N Q k : ℝ) : ℝ :=
  (1/(P₁+1+N+Q)+(Parameters.betaOfPrivatePower N Q k-1)/(1+k+N+Q))/2

/-- Single-contact support equality, conditional only on the operational Fano
bridge for this contact and its Gaussian achievability. -/
theorem exact_contact_support (cap : Set RatePair) (P₁ N Q k : ℝ)
    (hP₁ : 0 < P₁) (hN : 0 < N) (hQ : 0 < Q) (hk : 0 ≤ k) (hkP : k ≤ P₁)
    (hExact : ExactBoundary.T (1+k) N ≤ Q)
    (hFano : FanoBridge cap P₁ N Q (Parameters.betaOfPrivatePower N Q k)
      (contactPrice₁ P₁ N Q) (contactPrice₂ P₁ N Q k))
    (hAch : GS_point P₁ N Q k ∈ cap) :
    ExactWeightedSupport cap (Parameters.betaOfPrivatePower N Q k)
      (GS_support P₁ N Q k (Parameters.betaOfPrivatePower N Q k)) := by
  let R : Reference := ⟨P₁,Q,N,k,hP₁,hQ,hN,hk,hkP,hExact⟩
  have hConv : PricedConverse R.P₁ R.N₂ R.P₂ R.P₁P_star R.β R.lambda₁ R.lambda₂ := by
    intro n U mU t
    exact trialUpper_exact R t
  exact exact_support_of_pricedConverse cap R.P₁ R.N₂ R.P₂ R.P₁P_star R.β
    R.lambda₁ R.lambda₂ hP₁.le hN.le hQ.le hk R.lambda₁_nonneg R.lambda₂_nonneg
    hConv hFano hAch

/-- The explicit missing operational theorem premises for the full capacity
region claim: nonnegativity, individual capacity bounds, downward closure,
Gaussian achievability, and the weighted Fano bound for each contact. -/
structure OperationalBridge (cap : Set RatePair) (P₁ N Q : ℝ) : Prop where
  nonnegative : ∀ r ∈ cap, 0 ≤ r.1 ∧ 0 ≤ r.2
  individualBounds : ∀ r ∈ cap, r.1 ≤ C₁ P₁ ∧ r.2 ≤ C₂ N Q
  downward : DownwardClosed cap
  gaussianAchievable : ∀ k ∈ Icc (0:ℝ) P₁, GS_point P₁ N Q k ∈ cap
  fano : ∀ k ∈ Icc (0:ℝ) P₁, FanoBridge cap P₁ N Q
    (Parameters.betaOfPrivatePower N Q k) (contactPrice₁ P₁ N Q) (contactPrice₂ P₁ N Q k)

/-- The exact new normalized threshold implies the full Gaussian support
envelope provided the companion operational theorem has been established. -/
theorem capacity_eq_gs_of_exact_threshold (cap : Set RatePair) (P₁ N Q : ℝ)
    (hP₁ : 0 < P₁) (hN : 0 < N) (hQ : 0 < Q)
    (hExact : ExactBoundary.T (1+P₁) N ≤ Q)
    (hOps : OperationalBridge cap P₁ N Q) : cap = GSRegion P₁ N Q := by
  apply capacity_eq_GSRegion_of_contacts cap P₁ N Q hP₁.le hN.le hQ
    hOps.nonnegative hOps.individualBounds hOps.downward hOps.gaussianAchievable
  intro k hk
  exact exact_contact_support cap P₁ N Q k hP₁ hN hQ hk.1 hk.2
    (ExactBoundary.threshold_le_of_contact P₁ k N Q hk.1 hk.2 hN hExact)
    (hOps.fano k hk) (hOps.gaussianAchievable k hk)

/-- The simpler sufficient line is an immediate corollary. -/
theorem capacity_eq_gs_of_simple_threshold (cap : Set RatePair) (P₁ N Q : ℝ)
    (hP₁ : 0 < P₁) (hN : 0 < N) (hQ : 0 < Q)
    (hSimple : 62*(1+P₁)+6*N ≤ Q)
    (hOps : OperationalBridge cap P₁ N Q) : cap = GSRegion P₁ N Q :=
  capacity_eq_gs_of_exact_threshold cap P₁ N Q hP₁ hN hQ
    (le_trans (ExactBoundary.T_lt_line (1+P₁) N (by linarith) hN).le hSimple) hOps

end ExactBoundaryEnvelope
end GaussianZ.V11

namespace GaussianZ.V11.ExactBoundaryEnvelope
open ExactBoundaryPhysical

/-- Exactly the two rates printed in the note in unnormalized channel units. -/
def physicalGS_R1 (a P₁ P₂ k : ℝ) : ℝ :=
  Real.log ((1+k)*(1+P₂+a^2*P₁)/(1+P₂+a^2*k))/2

def physicalGS_R2 (a P₂ k : ℝ) : ℝ :=
  Real.log ((1+P₂+a^2*k)/(1+a^2*k))/2

def PhysicalGSRegion (a P₁ P₂ : ℝ) : Set RatePair :=
  {r | 0 ≤ r.1 ∧ 0 ≤ r.2 ∧ ∃ k ∈ Icc (0:ℝ) P₁,
    r.1 ≤ physicalGS_R1 a P₁ P₂ k ∧ r.2 ≤ physicalGS_R2 a P₂ k}

theorem scale_variance (a P₂ k : ℝ) (ha : 0 < a) :
    a^2*(k+1+N a+Q a P₂) = 1+P₂+a^2*k := by
  rw [N_eq_ratio a ha]
  unfold Q
  field_simp [ha.ne']
  ring

theorem GS_R1_eq_physical (a P₁ P₂ k : ℝ) (ha : 0 < a)
    (hP₂ : 0 ≤ P₂) (hk : 0 ≤ k) :
    GS_R1 P₁ (N a) (Q a P₂) k = physicalGS_R1 a P₁ P₂ k := by
  have hW := scale_variance a P₂ k ha
  have hV := scale_variance a P₂ P₁ ha
  have hWne : k+1+N a+Q a P₂ ≠ 0 := by
    intro h
    rw [h,mul_zero] at hW
    nlinarith [mul_nonneg (sq_nonneg a) hk]
  unfold GS_R1 physicalGS_R1
  apply congrArg (fun x : ℝ => Real.log x/2)
  rw [← hV,← hW]
  field_simp [ha.ne',hWne]
  ring

theorem GS_R2_eq_physical (a P₂ k : ℝ) (ha : 0 < a) (hk : 0 ≤ k) :
    GS_R2 (N a) (Q a P₂) k = physicalGS_R2 a P₂ k := by
  have hW := scale_variance a P₂ k ha
  have hB : a^2*(k+1+N a) = 1+a^2*k := by
    rw [N_eq_ratio a ha]
    field_simp [ha.ne']
    ring
  have hBne : k+1+N a ≠ 0 := by
    intro h
    rw [h,mul_zero] at hB
    nlinarith [mul_nonneg (sq_nonneg a) hk]
  unfold GS_R2 physicalGS_R2
  apply congrArg (fun x : ℝ => Real.log x/2)
  rw [← hW,← hB]
  field_simp [ha.ne',hBne]

theorem GSRegion_eq_physical (a P₁ P₂ : ℝ) (ha : 0 < a) (hP₂ : 0 ≤ P₂) :
    GSRegion P₁ (N a) (Q a P₂) = PhysicalGSRegion a P₁ P₂ := by
  ext r
  constructor
  · rintro ⟨h1,h2,k,hk,hR1,hR2⟩
    exact ⟨h1,h2,k,hk,by rwa [GS_R1_eq_physical a P₁ P₂ k ha hP₂ hk.1] at hR1,
      by rwa [GS_R2_eq_physical a P₂ k ha hk.1] at hR2⟩
  · rintro ⟨h1,h2,k,hk,hR1,hR2⟩
    exact ⟨h1,h2,k,hk,by rwa [GS_R1_eq_physical a P₁ P₂ k ha hP₂ hk.1],
      by rwa [GS_R2_eq_physical a P₂ k ha hk.1]⟩

/-- Section 3, Eq. (exactfull), in the physical channel notation, with the
operational bridge stated explicitly. This does not assert that the bridge
itself has been formalized. -/
theorem capacity_eq_gs_of_physical_exact_threshold (cap : Set RatePair) (a P₁ P₂ : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂)
    (hExact : a^2*ExactBoundary.T (1+P₁) (a^(-2:ℤ)-1) ≤ P₂)
    (hOps : OperationalBridge cap P₁ (N a) (Q a P₂)) :
    cap = PhysicalGSRegion a P₁ P₂ := by
  have hN := N_pos a ha ha1
  have hQ := Q_pos a P₂ ha hP₂
  have hT : physicalThreshold a P₁ ≤ P₂ := by
    simpa only [physicalThreshold,N_eq_zpow] using hExact
  exact (capacity_eq_gs_of_exact_threshold cap P₁ (N a) (Q a P₂) hP₁ hN hQ
    ((exact_threshold_iff_normalized a P₁ P₂ ha).mp hT) hOps).trans
    (GSRegion_eq_physical a P₁ P₂ ha hP₂.le)

/-- Section 3, Eq. (simplefull), again with the separate operational bridge. -/
theorem capacity_eq_gs_of_physical_simple_threshold (cap : Set RatePair) (a P₁ P₂ : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂)
    (hSimple : 6+56*a^2+62*a^2*P₁ ≤ P₂)
    (hOps : OperationalBridge cap P₁ (N a) (Q a P₂)) :
    cap = PhysicalGSRegion a P₁ P₂ :=
  capacity_eq_gs_of_physical_exact_threshold cap a P₁ P₂ ha ha1 hP₁ hP₂
    (exact_threshold_of_simple a P₁ P₂ ha ha1 hP₁.le hSimple) hOps

end GaussianZ.V11.ExactBoundaryEnvelope
