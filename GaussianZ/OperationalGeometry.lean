import GaussianZ.Diagonal
import GaussianZ.TimeShareSequences
import GaussianZ.OperationalEndpoints
import GaussianZ.ReceiverTwoAWGN
import GaussianZ.Extensions.Region

/-!
# Operational Gaussian-Z region geometry

The achievable predicate below is inhabited by an actual sequence of finite
Gaussian-Z physical codes.  The geometric arguments use only the proved
physical time-sharing and endpoint constructions.  No coding or block-dual
assumption is introduced.
-/

namespace GaussianZ.OperationalGeometry

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory

open GaussianZ.FiniteCode
open GaussianZ.FiniteCode.FiniteTwoUserBlockCode

/-- Convert the geometric parameter record to the operationally identical
finite-code parameter record. -/
def toFiniteParams (p : GaussianZ.Region.Params) :
    GaussianZ.FiniteCode.GaussianZParameters where
  a := p.a
  P₁ := p.P₁
  P₂ := p.P₂
  ha := p.ha
  ha_one := p.ha_one
  hP₁ := p.hP₁
  hP₂ := p.hP₂

/-- The actual operational achievable relation, not an arbitrary coding
interface. -/
def OperationalAchievable (p : GaussianZ.Region.Params) (r : ℝ × ℝ) : Prop :=
  Nonempty (AchievableGaussianZSequence (toFiniteParams p) r)

/-- The geometric `CodingModel` is instantiated by actual physical code
sequences. -/
def operationalModel : GaussianZ.Region.CodingModel where
  Achievable := OperationalAchievable

abbrev OperationalRegion (p : GaussianZ.Region.Params) : Set (ℝ × ℝ) :=
  GaussianZ.Region.region operationalModel p

/-- Both single-user bounds and nonnegativity hold for the same physical
sequence and expected total-block power budgets. -/
theorem operational_pointwiseBounds (p : GaussianZ.Region.Params) :
    GaussianZ.Region.AchievablePointwiseBounds operationalModel p := by
  intro r hr
  change Nonempty (AchievableGaussianZSequence (toFiniteParams p) r) at hr
  obtain ⟨S⟩ := hr
  have h := GaussianZ.ReceiverTwoAWGN.physical_pointwise_awgn_bounds S
  exact ⟨S.codes.rate₁_nonneg, S.codes.rate₂_nonneg, h.1, h.2⟩

/-- The explicitly constructed singleton sequence inhabits the origin. -/
theorem operational_zero_mem (p : GaussianZ.Region.Params) :
    (0 : ℝ × ℝ) ∈ OperationalRegion p := by
  exact ⟨gaussianSingletonSequence (toFiniteParams p)⟩

/-- Operational time sharing proves convexity at every real convex weight. -/
theorem operational_convex (p : GaussianZ.Region.Params) :
    Convex ℝ (OperationalRegion p) := by
  intro r hr s hs a b ha hb hab
  change Nonempty (AchievableGaussianZSequence (toFiniteParams p) r) at hr
  change Nonempty (AchievableGaussianZSequence (toFiniteParams p) s) at hs
  obtain ⟨S⟩ := hr
  obtain ⟨T⟩ := hs
  have ha1 : a ≤ 1 := by linarith
  have hb_eq : b = 1 - a := by linarith
  subst b
  let U := GaussianZ.FiniteCode.TimeSharing.timeShareSequence S T a ha ha1
  have hrate : GaussianZ.FiniteCode.TimeSharing.timeShareRate a r s = a • r + (1 - a) • s := by
    ext <;> simp [GaussianZ.FiniteCode.TimeSharing.timeShareRate]
  change Nonempty (AchievableGaussianZSequence (toFiniteParams p) (a • r + (1 - a) • s))
  rw [← hrate]
  exact ⟨U⟩

/-- Reducing only the first asymptotic rate is achieved by time sharing the
original sequence with its first-message-zeroing transformation. -/
theorem operational_firstRate_reduction {p : GaussianZ.Region.Params}
    {q : ℝ × ℝ} (S : AchievableGaussianZSequence (toFiniteParams p) q)
    {r₁ : ℝ} (hr₀ : 0 ≤ r₁) (hrq : r₁ ≤ q.1) :
    Nonempty (AchievableGaussianZSequence (toFiniteParams p) (r₁, q.2)) := by
  by_cases hq : q.1 = 0
  · have hr : r₁ = 0 := le_antisymm (by simpa [hq] using hrq) hr₀
    subst r₁
    exact ⟨S.zeroFirst⟩
  · have hqpos : 0 < q.1 := lt_of_le_of_ne S.codes.rate₁_nonneg (Ne.symm hq)
    let θ := r₁ / q.1
    have hθ₀ : 0 ≤ θ := div_nonneg hr₀ hqpos.le
    have hθ₁ : θ ≤ 1 := (div_le_one hqpos).2 hrq
    let U := GaussianZ.FiniteCode.TimeSharing.timeShareSequence S S.zeroFirst θ hθ₀ hθ₁
    have hrate : GaussianZ.FiniteCode.TimeSharing.timeShareRate θ q (0, q.2) = (r₁, q.2) := by
      ext <;> simp [GaussianZ.FiniteCode.TimeSharing.timeShareRate, θ, hq] <;> ring
    rw [← hrate]
    exact ⟨U⟩

/-- The analogous independent reduction of only the second rate. -/
theorem operational_secondRate_reduction {p : GaussianZ.Region.Params}
    {q : ℝ × ℝ} (S : AchievableGaussianZSequence (toFiniteParams p) q)
    {r₂ : ℝ} (hr₀ : 0 ≤ r₂) (hrq : r₂ ≤ q.2) :
    Nonempty (AchievableGaussianZSequence (toFiniteParams p) (q.1, r₂)) := by
  by_cases hq : q.2 = 0
  · have hr : r₂ = 0 := le_antisymm (by simpa [hq] using hrq) hr₀
    subst r₂
    exact ⟨S.zeroSecond⟩
  · have hqpos : 0 < q.2 := lt_of_le_of_ne S.codes.rate₂_nonneg (Ne.symm hq)
    let θ := r₂ / q.2
    have hθ₀ : 0 ≤ θ := div_nonneg hr₀ hqpos.le
    have hθ₁ : θ ≤ 1 := (div_le_one hqpos).2 hrq
    let U := GaussianZ.FiniteCode.TimeSharing.timeShareSequence S S.zeroSecond θ hθ₀ hθ₁
    have hrate : GaussianZ.FiniteCode.TimeSharing.timeShareRate θ q (q.1, 0) = (q.1, r₂) := by
      ext <;> simp [GaussianZ.FiniteCode.TimeSharing.timeShareRate, θ, hq] <;> ring
    rw [← hrate]
    exact ⟨U⟩

/-- The operational region is downward closed inside the nonnegative rate
orthant, with each coordinate reduced independently. -/
theorem operational_downwardClosed (p : GaussianZ.Region.Params) :
    GaussianZ.Region.DownwardClosed (OperationalRegion p) := by
  intro q hq r hr₁ hr₂ hrq₁ hrq₂
  change Nonempty (AchievableGaussianZSequence (toFiniteParams p) q) at hq
  obtain ⟨S⟩ := hq
  obtain ⟨T⟩ := operational_firstRate_reduction S hr₁ hrq₁
  exact operational_secondRate_reduction T hr₂ hrq₂

/-- The operational region is topologically closed.  Given achievable rate
pairs converging to a target, the diagonal lemma selects one code at each
blocklength so that rates and both errors converge correctly.  Power is
preserved exactly at each selected finite block. -/
theorem operational_isClosed (p : GaussianZ.Region.Params) :
    IsClosed (OperationalRegion p) := by
  apply isClosed_of_closure_subset
  intro r hr
  obtain ⟨rseq, hmem, hlim⟩ := mem_closure_iff_seq_limit.mp hr
  change ∀ j, Nonempty (AchievableGaussianZSequence (toFiniteParams p) (rseq j)) at hmem
  let S : ∀ j, AchievableGaussianZSequence (toFiniteParams p) (rseq j) :=
    fun j ↦ Classical.choice (hmem j)
  let x : ℕ → (ℝ × ℝ) × (ℝ × ℝ) := fun j ↦ (rseq j, (0, 0))
  let A : ℕ → ℕ → (ℝ × ℝ) × (ℝ × ℝ) := fun j n ↦
    (((S j).codes.code n).ratePair,
      (((S j).codes.code n).error₁, ((S j).codes.code n).error₂))
  have hx : Tendsto x atTop (nhds (r, (0, 0))) := by
    change Tendsto (fun j ↦ (rseq j, (0 : ℝ × ℝ))) atTop (nhds (r, (0, 0)))
    exact hlim.prodMk_nhds
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ × ℝ)) atTop (nhds (0, 0)))
  have hA : ∀ j, Tendsto (A j) atTop (nhds (x j)) := by
    intro j
    simpa [A, x] using (S j).codes.ratePair_tendsto.prodMk_nhds
      ((S j).codes.error₁_tendsto.prodMk_nhds (S j).codes.error₂_tendsto)
  obtain ⟨k, _hk_top, hdiag⟩ := exists_tendsto_diagonal x (r, (0, 0)) A hx hA
  have hrate₁ : Tendsto (fun n ↦ ((S (k n)).codes.code n).rate₁) atTop (nhds r.1) := by
    have h := (continuous_fst.tendsto r).comp
      ((continuous_fst.tendsto (r, (0, 0))).comp hdiag)
    simpa [A, Function.comp_def, ratePair] using h
  have hrate₂ : Tendsto (fun n ↦ ((S (k n)).codes.code n).rate₂) atTop (nhds r.2) := by
    have h := (continuous_snd.tendsto r).comp
      ((continuous_fst.tendsto (r, (0, 0))).comp hdiag)
    simpa [A, Function.comp_def, ratePair] using h
  have herr₁ : Tendsto (fun n ↦ ((S (k n)).codes.code n).error₁) atTop (nhds 0) := by
    have h := (continuous_fst.tendsto (0 : ℝ × ℝ)).comp
      ((continuous_snd.tendsto (r, (0, 0))).comp hdiag)
    simpa [A, Function.comp_def] using h
  have herr₂ : Tendsto (fun n ↦ ((S (k n)).codes.code n).error₂) atTop (nhds 0) := by
    have h := (continuous_snd.tendsto (0 : ℝ × ℝ)).comp
      ((continuous_snd.tendsto (r, (0, 0))).comp hdiag)
    simpa [A, Function.comp_def] using h
  let U : AchievableGaussianZSequence (toFiniteParams p) r :=
    { codes :=
        { code := fun n ↦ (S (k n)).codes.code n
          power := fun n ↦ (S (k n)).codes.power n
          rate₁_tendsto := hrate₁
          rate₂_tendsto := hrate₂
          error₁_tendsto := herr₁
          error₂_tendsto := herr₂ }
      physical := fun n ↦ (S (k n)).physical n }
  exact ⟨U⟩

/-- Weighted finite-block Fano with both receiver Markov fields and both MI
finiteness bounds derived from the raw physical realization, rather than from
the corresponding stored fields of `FiniteTwoUserBlockCode`. -/
theorem physical_weighted_fano {n : ℕ} (C : FiniteTwoUserBlockCode n)
    {a : ℝ} (P : GaussianZPhysicalCode C a) {β : ℝ} (hβ : 0 ≤ β)
    (hn : 0 < n) :
    (n : ℝ) * (weightedRate β C.ratePair - C.fanoRemainder β) ≤
      C.codedInformation β := by
  have h₁ := GaussianZ.ReceiverTwoAWGN.physical_fano₁ C P
  have h₂ := GaussianZ.ReceiverTwoAWGN.physical_fano₂ C P
  have h₂' := mul_le_mul_of_nonneg_left h₂ hβ
  have hadd := add_le_add h₁ h₂'
  have hnℝ : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hL : Real.log C.M₁ + β * Real.log C.M₂ ≤
      C.codedInformation β +
        (Real.binEntropy C.error₁ + β * Real.binEntropy C.error₂) +
        C.error₁ * Real.log C.M₁ + β * C.error₂ * Real.log C.M₂ := by
    dsimp [codedInformation] at *
    linarith
  have hdiv := (div_le_div_iff_of_pos_right hnℝ).2 hL
  have hrate : (Real.log C.M₁ + β * Real.log C.M₂) / (n : ℝ) =
      weightedRate β C.ratePair := by
    simp only [weightedRate, ratePair, rate₁, rate₂]
    ring
  have hrem : (C.codedInformation β +
        (Real.binEntropy C.error₁ + β * Real.binEntropy C.error₂) +
        C.error₁ * Real.log C.M₁ + β * C.error₂ * Real.log C.M₂) / (n : ℝ) =
      C.codedInformation β / (n : ℝ) + C.fanoRemainder β := by
    simp only [fanoRemainder, rate₁, rate₂]
    field_simp
    ring
  rw [hrate, hrem] at hdiv
  have hmul := mul_le_mul_of_nonneg_left hdiv hnℝ.le
  rw [mul_add] at hmul
  have hcancel : (n : ℝ) * (C.codedInformation β / (n : ℝ)) =
      C.codedInformation β := by field_simp
  rw [hcancel] at hmul
  calc
    (n : ℝ) * (weightedRate β C.ratePair - C.fanoRemainder β) =
        (n : ℝ) * weightedRate β C.ratePair - (n : ℝ) * C.fanoRemainder β := by ring
    _ ≤ C.codedInformation β := by linarith

/-- Physical finite-information bridge.  The second-output finiteness proof is
the original-output shifted-AWGN argument, not the stored code field. -/
theorem physical_weightedInformation_eq_code_sum {n : ℕ}
    (C : FiniteTwoUserBlockCode n) {a : ℝ} (P : GaussianZPhysicalCode C a)
    {β : ℝ} (hβ : 0 ≤ β) :
    GaussianZ.WeightedInformation.weightedInformation
      C.law C.X₁ C.Y₁ C.X₂ C.Y₂ β = C.information₁ + β * C.information₂ := by
  exact GaussianZ.WeightedInformation.weightedInformation_eq
    C.law C.X₁ C.Y₁ C.X₂ C.Y₂ hβ
    (GaussianZ.PhysicalCoding.physical_information₁_ne_top C P)
    (GaussianZ.OriginalInformation.physical_information₂_ne_top C P)

/-- Raw sender-pair independence gives constant-auxiliary admissibility after
Costa rescaling; no within-sender message/private-randomness independence is
added. -/
theorem physical_constantAuxAdmissible {n : ℕ} (C : FiniteTwoUserBlockCode n)
    {a : ℝ} (_P : GaussianZPhysicalCode C a) (u : Unit) :
    GaussianZ.WeightedInformation.ConstantAuxAdmissible C.law u C.X₁ C.X₂ a :=
  GaussianZ.WeightedInformation.constantAuxAdmissible_of_indepFun
    C.law u C.X₁ C.X₂ a C.independent_inputs C.integrable_X₁ C.integrable_X₂

/-- The expected total-block second power budget transports exactly to the
normalized Costa budget. -/
theorem physical_rescaled_power₂_le {n : ℕ} (C : FiniteTwoUserBlockCode n)
    {a P₂ : ℝ} (_P : GaussianZPhysicalCode C a)
    (hpower : C.power₂ ≤ (n : ℝ) * P₂) :
    GaussianZ.WeightedInformation.blockPower C.law (fun ω ↦ a⁻¹ • C.X₂ ω) ≤
      (n : ℝ) * GaussianZ.WeightedInformation.normalizedPower a P₂ :=
  GaussianZ.WeightedInformation.blockPower_inv_smul_le
    C.law C.X₂ a P₂ n hpower

/-- The raw physical version of the limiting weighted-Fano statement. -/
theorem physical_weighted_fano_asymptotic {p : GaussianZParameters} {r : ℝ × ℝ}
    (S : AchievableGaussianZSequence p r) {β : ℝ} (hβ : 0 ≤ β) :
    Tendsto (S.codes.approximationError β) atTop (nhds 0) ∧
      ∀ n : ℕ, 0 < n →
        (n : ℝ) * (weightedRate β r - S.codes.approximationError β n) ≤
          (S.codes.code n).codedInformation β := by
  refine ⟨S.codes.approximationError_tendsto β, ?_⟩
  intro n hn
  have h := physical_weighted_fano (S.codes.code n) (S.physical n) hβ hn
  convert h using 1 <;> simp only [AchievableCodeSequence.approximationError] <;> ring

/-- Limiting weighted support from a finite-block bound on the actual codes,
with physical Fano replacing all stored Markov/finiteness dependencies. -/
theorem physical_weightedRate_le_of_blockDual {p : GaussianZParameters} {r : ℝ × ℝ}
    (S : AchievableGaussianZSequence p r) {β W : ℝ} (hβ : 0 ≤ β)
    (hDual : ∀ n : ℕ, 0 < n →
      (S.codes.code n).codedInformation β ≤ (n : ℝ) * W) :
    weightedRate β r ≤ W := by
  have hlim : Tendsto (fun n ↦ weightedRate β r - S.codes.approximationError β n)
      atTop (nhds (weightedRate β r)) := by
    simpa using tendsto_const_nhds.sub (S.codes.approximationError_tendsto β)
  apply le_of_tendsto hlim
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hnℝ : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  apply (mul_le_mul_iff_of_pos_left hnℝ).1
  exact ((physical_weighted_fano_asymptotic S hβ).2 n hn).trans (hDual n hn)

/-- Costa's normalized second-user power `q = P₂/a²`. -/
abbrev equivalentPower (p : GaussianZ.Region.Params) : ℝ :=
  GaussianZ.WeightedInformation.normalizedPower p.a p.P₂

/-- First normalized power price in frozen `eq:prices`. -/
def contactLambda₁ (p : GaussianZ.Region.Params) : ℝ :=
  1 / (2 * (p.P₁ + (p.a⁻¹) ^ 2 + equivalentPower p))

/-- Second normalized power price in frozen `eq:prices`, pricing the rescaled
second input rather than its traditional power. -/
def contactLambda₂ (p : GaussianZ.Region.Params) (v : ℝ) : ℝ :=
  contactLambda₁ p + (GaussianZ.Region.contactBeta p v - 1) /
    (2 * (v + (p.a⁻¹) ^ 2 + equivalentPower p))

lemma equivalentPower_pos (p : GaussianZ.Region.Params) : 0 < equivalentPower p := by
  unfold equivalentPower GaussianZ.WeightedInformation.normalizedPower
  exact div_pos p.hP₂ (sq_pos_of_pos p.ha)

lemma contactLambda₁_pos (p : GaussianZ.Region.Params) : 0 < contactLambda₁ p := by
  have hq := equivalentPower_pos p
  have ha : 0 < (p.a⁻¹) ^ 2 := sq_pos_of_pos (inv_pos.mpr p.ha)
  unfold contactLambda₁
  exact div_pos zero_lt_one (mul_pos (by norm_num) (by linarith [p.hP₁]))

/-- The exact finite-block priced dual needed from frozen `thm:main`, after
constant auxiliary and Costa rescaling.  It quantifies over actual raw
physical codes, but does not impose their expected power budgets: those are
used only in the derivation of the unpriced code consequence. -/
def RawPricedContactDual (p : GaussianZ.Region.Params) : Prop :=
  ∀ v ∈ GaussianZ.Region.privatePowerInterval p,
    ∀ (n : ℕ) (C : FiniteTwoUserBlockCode n)
      (_P : GaussianZPhysicalCode C (toFiniteParams p).a), 0 < n →
      GaussianZ.WeightedInformation.weightedInformation C.law C.X₁ C.Y₁
        (fun ω ↦ p.a⁻¹ • C.X₂ ω) (fun ω ↦ p.a⁻¹ • C.Y₂ ω)
        (GaussianZ.Region.contactBeta p v) -
        contactLambda₁ p * C.power₁ -
        contactLambda₂ p v * GaussianZ.WeightedInformation.blockPower C.law
          (fun ω ↦ p.a⁻¹ • C.X₂ ω) ≤
        (n : ℝ) * (GaussianZ.Region.weightedValue
          (GaussianZ.Region.contactBeta p v) (GaussianZ.Region.gaussianPoint p v) -
          contactLambda₁ p * p.P₁ - contactLambda₂ p v * equivalentPower p)

/-- At an individual contact, the only coding-side premise in this reduction
is the displayed finite-block inequality for the same raw code, physical
Gaussian-Z realization, expected total-block power budgets, and contact weight.
It is deliberately a hypothesis of the reduction theorem below, not a proved
block-dual assertion. -/
def RawContactBlockDual (p : GaussianZ.Region.Params) : Prop :=
  ∀ v ∈ GaussianZ.Region.privatePowerInterval p,
    ∀ (n : ℕ) (C : FiniteTwoUserBlockCode n)
      (_P : GaussianZPhysicalCode C (toFiniteParams p).a), 0 < n →
      C.PowerConstrained p.P₁ p.P₂ →
      GaussianZ.WeightedInformation.weightedInformation C.law C.X₁ C.Y₁
        (fun ω ↦ p.a⁻¹ • C.X₂ ω) (fun ω ↦ p.a⁻¹ • C.Y₂ ω)
        (GaussianZ.Region.contactBeta p v) ≤
        (n : ℝ) * GaussianZ.Region.weightedValue
          (GaussianZ.Region.contactBeta p v) (GaussianZ.Region.gaussianPoint p v)

/-- Every contact weight in the Sato--Costa range is at least one. -/
theorem one_le_contactBeta (p : GaussianZ.Region.Params) {v : ℝ} (hv : 0 ≤ v) :
    1 ≤ GaussianZ.Region.contactBeta p v := by
  have ha2 : 0 < p.a ^ 2 := sq_pos_of_pos p.ha
  have ha2lt : p.a ^ 2 < 1 := by nlinarith [mul_pos p.ha (sub_pos.mpr p.ha_one)]
  have hden : 0 < p.a ^ 2 * (1 + v) * p.P₂ :=
    mul_pos (mul_pos ha2 (by linarith)) p.hP₂
  rw [GaussianZ.Region.contactBeta, le_div_iff₀ hden]
  have hav : 0 ≤ p.a ^ 2 * v := mul_nonneg ha2.le hv
  nlinarith [mul_pos ha2 p.hP₂, mul_nonneg hav (sub_nonneg.mpr ha2lt.le)]

lemma contactLambda₂_pos (p : GaussianZ.Region.Params) {v : ℝ} (hv : 0 ≤ v) :
    0 < contactLambda₂ p v := by
  have hq := equivalentPower_pos p
  have ha : 0 < (p.a⁻¹) ^ 2 := sq_pos_of_pos (inv_pos.mpr p.ha)
  have hden : 0 < 2 * (v + (p.a⁻¹) ^ 2 + equivalentPower p) := by positivity
  have hβ := one_le_contactBeta p hv
  unfold contactLambda₂
  exact add_pos_of_pos_of_nonneg (contactLambda₁_pos p)
    (div_nonneg (sub_nonneg.mpr hβ) hden.le)

/-- The source priced block dual implies its unpriced code contact bound.
This is exactly the expected-power step in `cor:code`; it uses no pathwise or
fiberwise power estimate. -/
theorem rawContactBlockDual_of_priced
    (p : GaussianZ.Region.Params) (hPriced : RawPricedContactDual p) :
    RawContactBlockDual p := by
  intro v hv n C P hn hpower
  let I := GaussianZ.WeightedInformation.weightedInformation C.law C.X₁ C.Y₁
    (fun ω ↦ p.a⁻¹ • C.X₂ ω) (fun ω ↦ p.a⁻¹ • C.Y₂ ω)
    (GaussianZ.Region.contactBeta p v)
  let B₂ := GaussianZ.WeightedInformation.blockPower C.law (fun ω ↦ p.a⁻¹ • C.X₂ ω)
  let W := GaussianZ.Region.weightedValue
    (GaussianZ.Region.contactBeta p v) (GaussianZ.Region.gaussianPoint p v)
  let l₁ := contactLambda₁ p
  let l₂ := contactLambda₂ p v
  have h := hPriced v hv n C P hn
  change I - l₁ * C.power₁ - l₂ * B₂ ≤
    (n : ℝ) * (W - l₁ * p.P₁ - l₂ * equivalentPower p) at h
  change I ≤ (n : ℝ) * W
  have h₁ : l₁ * C.power₁ ≤ l₁ * ((n : ℝ) * p.P₁) :=
    mul_le_mul_of_nonneg_left hpower.1 (contactLambda₁_pos p).le
  have hB₂ : B₂ ≤ (n : ℝ) * equivalentPower p :=
    physical_rescaled_power₂_le C P hpower.2
  have h₂ : l₂ * B₂ ≤ l₂ * ((n : ℝ) * equivalentPower p) :=
    mul_le_mul_of_nonneg_left hB₂ (contactLambda₂_pos p hv.1).le
  nlinarith

/-- The exact finite-block contact inequality yields all limiting weighted
contact bounds for actual operational sequences.  This is a reduction, not a
proof of `RawContactBlockDual`. -/
theorem operational_weightedContactUpper_of_blockDual
    (p : GaussianZ.Region.Params) (hDual : RawContactBlockDual p) :
    GaussianZ.Region.WeightedContactUpper operationalModel p := by
  intro v hv r hr
  change Nonempty (AchievableGaussianZSequence (toFiniteParams p) r) at hr
  obtain ⟨S⟩ := hr
  have hβ : 0 ≤ GaussianZ.Region.contactBeta p v :=
    le_trans zero_le_one (one_le_contactBeta p hv.1)
  apply physical_weightedRate_le_of_blockDual S hβ
  intro n hn
  have h := hDual v hv n (S.codes.code n) (S.physical n) hn (S.codes.power n)
  rw [GaussianZ.WeightedInformation.weightedInformation_inv_smul
    (S.codes.code n).law (S.codes.code n).X₁ (S.codes.code n).Y₁
    (S.codes.code n).X₂ (S.codes.code n).Y₂
    (S.codes.code n).X₂_measurable (S.codes.code n).Y₂_measurable
    (GaussianZ.Region.contactBeta p v) p.ha.ne'] at h
  rw [physical_weightedInformation_eq_code_sum (S.codes.code n) (S.physical n) hβ] at h
  exact h

/-- Conditional full outer-region geometry: once the exact raw finite-block
contact inequalities are supplied, closed convex separation and the proved
physical pointwise bounds put every operationally achievable pair in the
Gaussian-superposition region. -/
theorem operational_outer_region_of_blockDual
    (p : GaussianZ.Region.Params) (hDual : RawContactBlockDual p) :
    OperationalRegion p ⊆ GaussianZ.Region.gaussianSuperpositionRegion p := by
  exact GaussianZ.Region.region_subset_gaussianSuperpositionRegion
    operationalModel p (operational_weightedContactUpper_of_blockDual p hDual)
    (operational_pointwiseBounds p)

/-- The inner geometric implication needs only actual achievability of the
Gaussian support points.  Closedness, convexity, the origin, and independent
rate reduction are no longer premises: they were proved above for physical
sequences. -/
theorem operational_inner_region_of_gaussianSupport
    (p : GaussianZ.Region.Params)
    (hgauss : GaussianZ.Region.GaussianSupportAchievable operationalModel p) :
    GaussianZ.Region.gaussianSuperpositionRegion p ⊆ OperationalRegion p := by
  exact GaussianZ.Region.gaussianSuperpositionRegion_subset_region
    operationalModel p hgauss (operational_isClosed p) (operational_convex p)
    (operational_zero_mem p) (operational_downwardClosed p)

/-- Exact two-gap reduction of the full-region statement.  Neither `hgauss`
nor `hDual` is proved here; they are respectively the positive-rate operational
base and the analytic block dual on the same raw physical trials. -/
theorem operational_full_region_reduction
    (p : GaussianZ.Region.Params)
    (hgauss : GaussianZ.Region.GaussianSupportAchievable operationalModel p)
    (hDual : RawContactBlockDual p) :
    OperationalRegion p = GaussianZ.Region.gaussianSuperpositionRegion p := by
  apply Set.Subset.antisymm
  · exact operational_outer_region_of_blockDual p hDual
  · exact operational_inner_region_of_gaussianSupport p hgauss

/-- Full-region reduction with the analytic premise in its original priced
form, rather than assuming its unpriced consequence. -/
theorem operational_full_region_reduction_of_priced
    (p : GaussianZ.Region.Params)
    (hgauss : GaussianZ.Region.GaussianSupportAchievable operationalModel p)
    (hPriced : RawPricedContactDual p) :
    OperationalRegion p = GaussianZ.Region.gaussianSuperpositionRegion p :=
  operational_full_region_reduction p hgauss (rawContactBlockDual_of_priced p hPriced)

/-- Zero-dimensional information degenerates correctly, including after an
arbitrary scalar rescaling.  No blocklength normalization is used. -/
theorem rescaled_weightedInformation_zeroBlock
    (C : FiniteTwoUserBlockCode 0) (a β : ℝ) :
    GaussianZ.WeightedInformation.weightedInformation C.law C.X₁ C.Y₁
      (fun ω ↦ a⁻¹ • C.X₂ ω) (fun ω ↦ a⁻¹ • C.Y₂ ω) β = 0 := by
  have hX₁ : C.X₁ = fun _ ↦ (0 : GaussianZ.FiniteCode.Block 0) := by
    funext ω
    exact Subsingleton.elim _ _
  have hY₁ : C.Y₁ = fun _ ↦ (0 : GaussianZ.FiniteCode.Block 0) := by
    funext ω
    exact Subsingleton.elim _ _
  have hX₂ : (fun ω ↦ a⁻¹ • C.X₂ ω) = fun _ ↦ (0 : GaussianZ.FiniteCode.Block 0) := by
    funext ω
    exact Subsingleton.elim _ _
  have hY₂ : (fun ω ↦ a⁻¹ • C.Y₂ ω) = fun _ ↦ (0 : GaussianZ.FiniteCode.Block 0) := by
    funext ω
    exact Subsingleton.elim _ _
  have hI₁ : GaussianZ.WeightedInformation.mi C.law C.X₁ C.Y₁ = 0 := by
    change mutualInformation C.law C.X₁ C.Y₁ = 0
    rw [hX₁, hY₁, mutualInformation_const]
  have hI₂ : GaussianZ.WeightedInformation.mi C.law
      (fun ω ↦ a⁻¹ • C.X₂ ω) (fun ω ↦ a⁻¹ • C.Y₂ ω) = 0 := by
    change mutualInformation C.law
      (fun ω ↦ a⁻¹ • C.X₂ ω) (fun ω ↦ a⁻¹ • C.Y₂ ω) = 0
    rw [hX₂, hY₂, mutualInformation_const]
  simp [GaussianZ.WeightedInformation.weightedInformation,
    GaussianZ.WeightedInformation.weightedInformationENN, hI₁, hI₂]

end

end GaussianZ.OperationalGeometry

#print axioms GaussianZ.OperationalGeometry.operational_pointwiseBounds
#print axioms GaussianZ.OperationalGeometry.operational_zero_mem
#print axioms GaussianZ.OperationalGeometry.operational_convex
#print axioms GaussianZ.OperationalGeometry.operational_firstRate_reduction
#print axioms GaussianZ.OperationalGeometry.operational_secondRate_reduction
#print axioms GaussianZ.OperationalGeometry.operational_downwardClosed
#print axioms GaussianZ.OperationalGeometry.operational_isClosed
#print axioms GaussianZ.OperationalGeometry.physical_weighted_fano
#print axioms GaussianZ.OperationalGeometry.physical_weightedInformation_eq_code_sum
#print axioms GaussianZ.OperationalGeometry.physical_constantAuxAdmissible
#print axioms GaussianZ.OperationalGeometry.physical_rescaled_power₂_le
#print axioms GaussianZ.OperationalGeometry.physical_weighted_fano_asymptotic
#print axioms GaussianZ.OperationalGeometry.physical_weightedRate_le_of_blockDual
#print axioms GaussianZ.OperationalGeometry.one_le_contactBeta
#print axioms GaussianZ.OperationalGeometry.contactLambda₁_pos
#print axioms GaussianZ.OperationalGeometry.contactLambda₂_pos
#print axioms GaussianZ.OperationalGeometry.rawContactBlockDual_of_priced
#print axioms GaussianZ.OperationalGeometry.operational_weightedContactUpper_of_blockDual
#print axioms GaussianZ.OperationalGeometry.operational_outer_region_of_blockDual
#print axioms GaussianZ.OperationalGeometry.operational_inner_region_of_gaussianSupport
#print axioms GaussianZ.OperationalGeometry.operational_full_region_reduction
#print axioms GaussianZ.OperationalGeometry.operational_full_region_reduction_of_priced
#print axioms GaussianZ.OperationalGeometry.rescaled_weightedInformation_zeroBlock
