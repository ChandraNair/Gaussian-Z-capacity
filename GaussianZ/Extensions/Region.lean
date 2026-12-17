import Mathlib

/-!
# Full-region geometric transfer with explicit model hypotheses

This is the sound geometric component of the frozen full-region argument.
Unlike the rejected bare interface, every achievability, contact, pointwise,
closedness, convexity, zero and downward-closure assumption refers to the same
represented model. There is no `BlockDualBound`, numerical fake-Fano sequence,
external coding axiom, or claim that the scalar contact thresholds establish
those physical hypotheses.

Source: `gaussian_z_power_envelope.tex`, equations (2.1)--(2.4) and the proof
of Corollary 2.5; checked against `gaussian_z_extensions.tex`, Section 3 only
at the geometric boundary (the threshold algebra itself is in `Contact.lean`).
-/

namespace GaussianZ.Region

noncomputable section

open Filter Set Topology Pointwise

structure Params where
  a : ℝ
  P₁ : ℝ
  P₂ : ℝ
  ha : 0 < a
  ha_one : a < 1
  hP₁ : 0 < P₁
  hP₂ : 0 < P₂

abbrev RatePair : Type := ℝ × ℝ

def gaussianR₁ (p : Params) (v : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log
    (((1 + v) * (1 + p.P₂ + p.a ^ 2 * p.P₁)) /
      (1 + p.P₂ + p.a ^ 2 * v))

def gaussianR₂ (p : Params) (v : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log
    ((1 + p.P₂ + p.a ^ 2 * v) / (1 + p.a ^ 2 * v))

def gaussianPoint (p : Params) (v : ℝ) : RatePair :=
  (gaussianR₁ p v, gaussianR₂ p v)

def contactBeta (p : Params) (v : ℝ) : ℝ :=
  ((1 + p.a ^ 2 * v) * (p.P₂ + 1 - p.a ^ 2)) /
    (p.a ^ 2 * (1 + v) * p.P₂)

def weightedValue (β : ℝ) (r : RatePair) : ℝ := r.1 + β * r.2

structure CodingModel where
  Achievable : Params → RatePair → Prop

def region (M : CodingModel) (p : Params) : Set RatePair :=
  {r | M.Achievable p r}

def gaussianCurve (p : Params) : Set RatePair :=
  gaussianPoint p '' Set.Icc 0 p.P₁

def gaussianSuperpositionRegion (p : Params) : Set RatePair :=
  {r | 0 ≤ r.1 ∧ 0 ≤ r.2 ∧
    ∃ q ∈ closure (convexHull ℝ (insert (0 : RatePair) (gaussianCurve p))),
      r.1 ≤ q.1 ∧ r.2 ≤ q.2}
def privatePowerInterval (p : Params) : Set ℝ := Set.Icc 0 p.P₁
/-- The nonnegative rate orthant. -/
def rateOrthant : Set RatePair := {r | 0 ≤ r.1 ∧ 0 ≤ r.2}

/-- The closed convex hull before Minkowski downward closure. -/
def gaussianCore (p : Params) : Set RatePair :=
  closure (convexHull ℝ (insert (0 : RatePair) (gaussianCurve p)))

/-- Set-notation form of frozen source equation (2.4). -/
def gaussianMinkowskiRegion (p : Params) : Set RatePair :=
  (gaussianCore p - rateOrthant) ∩ rateOrthant

/-- Pointwise single-user capacities. -/
def C₁ (p : Params) : ℝ := (1 / 2 : ℝ) * Real.log (1 + p.P₁)
def C₂ (p : Params) : ℝ := (1 / 2 : ℝ) * Real.log (1 + p.P₂)

/-- First rate at the Costa endpoint. -/
def R₁star (p : Params) : ℝ :=
  (1 / 2 : ℝ) * Real.log (1 + p.a ^ 2 * p.P₁ / (1 + p.P₂))

/-- Second rate at the Sato endpoint. -/
def R₂star (p : Params) : ℝ :=
  (1 / 2 : ℝ) * Real.log (1 + p.P₂ / (1 + p.a ^ 2 * p.P₁))

def costaPoint (p : Params) : RatePair := (R₁star p, C₂ p)
def satoPoint (p : Params) : RatePair := (C₁ p, R₂star p)

/-- Downward closure within the nonnegative rate orthant. -/
def DownwardClosed (C : Set RatePair) : Prop :=
  ∀ q ∈ C, ∀ r : RatePair, 0 ≤ r.1 → 0 ≤ r.2 →
    r.1 ≤ q.1 → r.2 ≤ q.2 → r ∈ C

lemma gaussianR₁_nonneg (p : Params) {v : ℝ} (hv₀ : 0 ≤ v)
    (hv₁ : v ≤ p.P₁) : 0 ≤ gaussianR₁ p v := by
  have ha₂ : 0 < p.a ^ 2 := sq_pos_of_pos p.ha
  have hAv : 0 ≤ p.a ^ 2 * v := mul_nonneg ha₂.le hv₀
  have hD : 0 < 1 + p.P₂ + p.a ^ 2 * p.P₁ := by
    nlinarith [mul_pos ha₂ p.hP₁, p.hP₂]
  have hB : 0 < 1 + p.P₂ + p.a ^ 2 * v := by linarith [p.hP₂]
  have hDB : 1 + p.P₂ + p.a ^ 2 * v ≤ 1 + p.P₂ + p.a ^ 2 * p.P₁ := by
    nlinarith [mul_nonneg ha₂.le (sub_nonneg.mpr hv₁)]
  have hfrac : 1 ≤ ((1 + v) * (1 + p.P₂ + p.a ^ 2 * p.P₁)) /
      (1 + p.P₂ + p.a ^ 2 * v) := by
    apply (le_div_iff₀ hB).2
    nlinarith [mul_nonneg hv₀ hD.le]
  exact mul_nonneg (by norm_num) (Real.log_nonneg hfrac)

lemma gaussianR₂_nonneg (p : Params) {v : ℝ} (hv₀ : 0 ≤ v) :
    0 ≤ gaussianR₂ p v := by
  have ha₂ : 0 < p.a ^ 2 := sq_pos_of_pos p.ha
  have hAv : 0 ≤ p.a ^ 2 * v := mul_nonneg ha₂.le hv₀
  have hE : 0 < 1 + p.a ^ 2 * v := by linarith
  have hfrac : 1 ≤ (1 + p.P₂ + p.a ^ 2 * v) / (1 + p.a ^ 2 * v) := by
    apply (le_div_iff₀ hE).2
    linarith [p.hP₂]
  exact mul_nonneg (by norm_num) (Real.log_nonneg hfrac)

lemma gaussianPoint_privatePower (p : Params) :
    gaussianPoint p p.P₁ = satoPoint p := by
  have ha₂ : 0 < p.a ^ 2 := sq_pos_of_pos p.ha
  have hprod : 0 < p.a ^ 2 * p.P₁ := mul_pos ha₂ p.hP₁
  have hD : 1 + p.P₂ + p.a ^ 2 * p.P₁ ≠ 0 := ne_of_gt (by linarith [p.hP₂])
  have hE : 1 + p.a ^ 2 * p.P₁ ≠ 0 := ne_of_gt (by linarith)
  have hR₁ : gaussianR₁ p p.P₁ = C₁ p := by
    unfold gaussianR₁ C₁
    have hfrac :
        ((1 + p.P₁) * (1 + p.P₂ + p.a ^ 2 * p.P₁)) /
          (1 + p.P₂ + p.a ^ 2 * p.P₁) = 1 + p.P₁ := by
      exact mul_div_cancel_right₀ (1 + p.P₁) hD
    rw [hfrac]
  have hR₂ : gaussianR₂ p p.P₁ = R₂star p := by
    unfold gaussianR₂ R₂star
    congr 2
    field_simp
    ring
  simp only [gaussianPoint, satoPoint, hR₁, hR₂]

lemma gaussianPoint_zero (p : Params) : gaussianPoint p 0 = costaPoint p := by
  have ha₂ : 0 < p.a ^ 2 := sq_pos_of_pos p.ha
  have hD : 1 + p.P₂ ≠ 0 := ne_of_gt (by linarith [p.hP₂])
  have hR₁ : gaussianR₁ p 0 = R₁star p := by
    unfold gaussianR₁ R₁star
    have hprod : 0 < p.a ^ 2 * p.P₁ := mul_pos ha₂ p.hP₁
    norm_num only [add_zero, mul_zero, one_mul, zero_mul]
    congr 2
    field_simp
  have hR₂ : gaussianR₂ p 0 = C₂ p := by
    unfold gaussianR₂ C₂
    norm_num
  simp only [gaussianPoint, costaPoint, hR₁, hR₂]

lemma gaussianCurve_subset_gaussianSuperpositionRegion (p : Params) :
    gaussianCurve p ⊆ gaussianSuperpositionRegion p := by
  rintro r ⟨v, hv, rfl⟩
  refine ⟨gaussianR₁_nonneg p hv.1 hv.2, gaussianR₂_nonneg p hv.1,
    gaussianPoint p v, ?_, le_rfl, le_rfl⟩
  apply subset_closure
  apply subset_convexHull ℝ
  exact Set.mem_insert_of_mem _ ⟨v, hv, rfl⟩

lemma continuousOn_gaussianPoint (p : Params) :
    ContinuousOn (gaussianPoint p) (Set.Icc 0 p.P₁) := by
  apply ContinuousOn.prodMk
  · unfold gaussianR₁
    apply ContinuousOn.const_mul
    apply ContinuousOn.log
    · apply ContinuousOn.div
      · fun_prop
      · fun_prop
      · intro v hv
        have hv0 : 0 ≤ v := hv.1
        have ha2 : 0 ≤ p.a ^ 2 := sq_nonneg p.a
        have hAv : 0 ≤ p.a ^ 2 * v := mul_nonneg ha2 hv0
        have hpos : 0 < 1 + p.P₂ + p.a ^ 2 * v := by linarith [p.hP₂]
        exact ne_of_gt hpos
    · intro v hv
      have hv0 : 0 ≤ v := hv.1
      have ha2 : 0 ≤ p.a ^ 2 := sq_nonneg p.a
      have hAv : 0 ≤ p.a ^ 2 * v := mul_nonneg ha2 hv0
      have hAP : 0 ≤ p.a ^ 2 * p.P₁ := mul_nonneg ha2 p.hP₁.le
      have hnum : 0 < (1 + v) * (1 + p.P₂ + p.a ^ 2 * p.P₁) := by
        apply mul_pos (by linarith)
        linarith [p.hP₂]
      have hden : 0 < 1 + p.P₂ + p.a ^ 2 * v := by linarith [p.hP₂]
      exact ne_of_gt (div_pos hnum hden)
  · unfold gaussianR₂
    apply ContinuousOn.const_mul
    apply ContinuousOn.log
    · apply ContinuousOn.div
      · fun_prop
      · fun_prop
      · intro v hv
        have hv0 : 0 ≤ v := hv.1
        have ha2 : 0 ≤ p.a ^ 2 := sq_nonneg p.a
        have hAv : 0 ≤ p.a ^ 2 * v := mul_nonneg ha2 hv0
        have hpos : 0 < 1 + p.a ^ 2 * v := by linarith
        exact ne_of_gt hpos
    · intro v hv
      have hv0 : 0 ≤ v := hv.1
      have ha2 : 0 ≤ p.a ^ 2 := sq_nonneg p.a
      have hAv : 0 ≤ p.a ^ 2 * v := mul_nonneg ha2 hv0
      have hnum : 0 < 1 + p.P₂ + p.a ^ 2 * v := by linarith [p.hP₂]
      have hden : 0 < 1 + p.a ^ 2 * v := by linarith
      exact ne_of_gt (div_pos hnum hden)

lemma isCompact_gaussianCurve (p : Params) : IsCompact (gaussianCurve p) := by
  exact isCompact_Icc.image_of_continuousOn (continuousOn_gaussianPoint p)

/-- In finite dimension the closed convex hull of this compact curve and zero
is compact. This avoids adding closedness of the source region as an axiom. -/
lemma isCompact_gaussianCore (p : Params) : IsCompact (gaussianCore p) := by
  apply isCompact_iff_totallyBounded_isComplete.mpr
  constructor
  · rw [gaussianCore, totallyBounded_closure]
    apply TotallyBounded.convexHull
    have hc : IsCompact (insert (0 : RatePair) (gaussianCurve p)) := by
      rw [insert_eq]
      exact isCompact_singleton.union (isCompact_gaussianCurve p)
    exact hc.totallyBounded
  · exact isClosed_closure.isComplete

lemma isClosed_rateOrthant : IsClosed rateOrthant := by
  exact (isClosed_le continuous_const continuous_fst).inter
    (isClosed_le continuous_const continuous_snd)

lemma convex_rateOrthant : Convex ℝ rateOrthant := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hx₁, hx₂⟩
  rcases hy with ⟨hy₁, hy₂⟩
  constructor
  · change 0 ≤ a * x.1 + b * y.1
    exact add_nonneg (mul_nonneg ha hx₁) (mul_nonneg hb hy₁)
  · change 0 ≤ a * x.2 + b * y.2
    exact add_nonneg (mul_nonneg ha hx₂) (mul_nonneg hb hy₂)

lemma gaussianSuperpositionRegion_eq_minkowski (p : Params) :
    gaussianSuperpositionRegion p = gaussianMinkowskiRegion p := by
  ext r
  simp only [gaussianSuperpositionRegion, gaussianMinkowskiRegion, gaussianCore,
    rateOrthant, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_sub]
  constructor
  · rintro ⟨hr₁, hr₂, q, hq, hrq₁, hrq₂⟩
    refine ⟨⟨q, hq, q - r, ⟨?_, ?_⟩, ?_⟩, hr₁, hr₂⟩
    · change 0 ≤ q.1 - r.1
      linarith
    · change 0 ≤ q.2 - r.2
      linarith
    · ext <;> simp
  · rintro ⟨⟨q, hq, s, ⟨hs₁, hs₂⟩, hqr⟩, hr₁, hr₂⟩
    subst r
    refine ⟨hr₁, hr₂, q, hq, ?_, ?_⟩
    · change q.1 - s.1 ≤ q.1
      linarith
    · change q.2 - s.2 ≤ q.2
      linarith

lemma isClosed_gaussianSuperpositionRegion (p : Params) :
    IsClosed (gaussianSuperpositionRegion p) := by
  rw [gaussianSuperpositionRegion_eq_minkowski, gaussianMinkowskiRegion]
  apply IsClosed.inter _ isClosed_rateOrthant
  have hsum : IsClosed (gaussianCore p + -rateOrthant) :=
    isClosed_rateOrthant.neg.add_left_of_isCompact (isCompact_gaussianCore p)
  convert hsum using 1
  ext r
  constructor
  · rintro ⟨q, hq, s, hs, hqr⟩
    refine ⟨q, hq, -s, ?_, ?_⟩
    · simpa using hs
    · simpa [sub_eq_add_neg] using hqr
  · rintro ⟨q, hq, s, hs, hqr⟩
    refine ⟨q, hq, -s, ?_, ?_⟩
    · simpa using hs
    · simpa [sub_eq_add_neg] using hqr

lemma convex_gaussianSuperpositionRegion (p : Params) :
    Convex ℝ (gaussianSuperpositionRegion p) := by
  rw [gaussianSuperpositionRegion_eq_minkowski, gaussianMinkowskiRegion,
    gaussianCore]
  exact ((convex_convexHull ℝ _).closure.sub convex_rateOrthant).inter
    convex_rateOrthant

lemma downwardClosed_gaussianSuperpositionRegion (p : Params) :
    DownwardClosed (gaussianSuperpositionRegion p) := by
  rintro q ⟨hq₁, hq₂, z, hz, hqz₁, hqz₂⟩ r hr₁ hr₂ hrq₁ hrq₂
  exact ⟨hr₁, hr₂, z, hz, hrq₁.trans hqz₁, hrq₂.trans hqz₂⟩


lemma contactBeta_pos (p : Params) {v : ℝ} (hv : 0 ≤ v) :
    0 < contactBeta p v := by
  have ha2pos : 0 < p.a ^ 2 := sq_pos_of_pos p.ha
  have ha2lt : p.a ^ 2 < 1 := by
    nlinarith [mul_pos p.ha (sub_pos.mpr p.ha_one)]
  have hk : 0 < p.P₂ + 1 - p.a ^ 2 := by linarith [p.hP₂]
  have hprod : 0 ≤ p.a ^ 2 * v := mul_nonneg ha2pos.le hv
  have hfirst : 0 < 1 + p.a ^ 2 * v := by linarith
  have hden : 0 < p.a ^ 2 * (1 + v) * p.P₂ :=
    mul_pos (mul_pos ha2pos (by linarith)) p.hP₂
  unfold contactBeta
  exact div_pos (mul_pos hfirst hk) hden

lemma continuousOn_contactBeta (p : Params) :
    ContinuousOn (contactBeta p) (Set.Icc 0 p.P₁) := by
  apply ContinuousOn.div
  · fun_prop
  · fun_prop
  · intro v hv
    have hv0 : 0 ≤ v := hv.1
    have ha2 : 0 < p.a ^ 2 := sq_pos_of_pos p.ha
    have hden : 0 < p.a ^ 2 * (1 + v) * p.P₂ :=
      mul_pos (mul_pos ha2 (by linarith)) p.hP₂
    exact ne_of_gt hden

/-- Only continuity and the intermediate-value theorem are needed here;
no weighted/capacity inference from polynomial thresholds is involved. -/
lemma contactBeta_range (p : Params) :
    Set.Icc (contactBeta p p.P₁) (contactBeta p 0) ⊆
      contactBeta p '' Set.Icc 0 p.P₁ :=
  intermediate_value_Icc' p.hP₁.le (continuousOn_contactBeta p)

/-- Exact source contact inequalities, stated after the coding/Fano interface.
This is the geometric input needed by corollary `fullregion`; unlike the root
`BlockDualBound`, it does not quantify over arbitrary scalar sequences. -/
def WeightedContactUpper (M : CodingModel) (p : Params) : Prop :=
  ∀ v ∈ privatePowerInterval p, ∀ r ∈ region M p,
    weightedValue (contactBeta p v) r ≤
      weightedValue (contactBeta p v) (gaussianPoint p v)

/-- Point-to-point bounds and rate nonnegativity on the same fixed model. -/
def AchievablePointwiseBounds (M : CodingModel) (p : Params) : Prop :=
  ∀ r : RatePair, M.Achievable p r →
    0 ≤ r.1 ∧ 0 ≤ r.2 ∧ r.1 ≤ C₁ p ∧ r.2 ≤ C₂ p

lemma sato_mem_gaussianSuperpositionRegion (p : Params) :
    satoPoint p ∈ gaussianSuperpositionRegion p := by
  rw [← gaussianPoint_privatePower p]
  apply gaussianCurve_subset_gaussianSuperpositionRegion p
  exact ⟨p.P₁, ⟨p.hP₁.le, le_rfl⟩, rfl⟩

lemma costa_mem_gaussianSuperpositionRegion (p : Params) :
    costaPoint p ∈ gaussianSuperpositionRegion p := by
  rw [← gaussianPoint_zero p]
  apply gaussianCurve_subset_gaussianSuperpositionRegion p
  exact ⟨0, ⟨le_rfl, p.hP₁.le⟩, rfl⟩

lemma exists_gaussianSupport_contactRange (M : CodingModel) (p : Params)
    (hcontact : WeightedContactUpper M p) {lambda : ℝ}
    (hlow : contactBeta p p.P₁ ≤ lambda) (hhigh : lambda ≤ contactBeta p 0) :
    ∃ y ∈ gaussianSuperpositionRegion p, ∀ r ∈ region M p,
      weightedValue lambda r ≤ weightedValue lambda y := by
  obtain ⟨v, hv, hbeta⟩ := contactBeta_range p ⟨hlow, hhigh⟩
  subst lambda
  refine ⟨gaussianPoint p v, ?_, ?_⟩
  · apply gaussianCurve_subset_gaussianSuperpositionRegion p
    exact ⟨v, hv, rfl⟩
  · intro r hr
    exact hcontact v hv r hr

/-- Frozen lines 351--357, including the two cases around `R₂*`. -/
lemma exists_gaussianSupport_satoRay (M : CodingModel) (p : Params)
    (hcontact : WeightedContactUpper M p) (hpoint : AchievablePointwiseBounds M p)
    {lambda : ℝ} (hlambda : 0 ≤ lambda)
    (hhigh : lambda ≤ contactBeta p p.P₁) :
    ∃ y ∈ gaussianSuperpositionRegion p, ∀ r ∈ region M p,
      weightedValue lambda r ≤ weightedValue lambda y := by
  refine ⟨satoPoint p, sato_mem_gaussianSuperpositionRegion p, ?_⟩
  intro r hr
  have hc := hcontact p.P₁ ⟨p.hP₁.le, le_rfl⟩ r hr
  rw [gaussianPoint_privatePower] at hc
  have hfirst : r.1 ≤ C₁ p := (hpoint r hr).2.2.1
  by_cases hsecond : R₂star p ≤ r.2
  · have hprod : 0 ≤ (contactBeta p p.P₁ - lambda) * (r.2 - R₂star p) :=
      mul_nonneg (sub_nonneg.mpr hhigh) (sub_nonneg.mpr hsecond)
    dsimp [weightedValue, satoPoint] at hc ⊢
    nlinarith
  · have hsecond' : r.2 ≤ R₂star p := le_of_lt (lt_of_not_ge hsecond)
    dsimp [weightedValue, satoPoint]
    exact add_le_add hfirst (mul_le_mul_of_nonneg_left hsecond' hlambda)

/-- Frozen lines 357--363, including the two cases around `R₁*`. -/
lemma exists_gaussianSupport_costaRay (M : CodingModel) (p : Params)
    (hcontact : WeightedContactUpper M p) (hpoint : AchievablePointwiseBounds M p)
    {lambda : ℝ} (hlambda : 0 ≤ lambda)
    (hlow : contactBeta p 0 ≤ lambda) :
    ∃ y ∈ gaussianSuperpositionRegion p, ∀ r ∈ region M p,
      weightedValue lambda r ≤ weightedValue lambda y := by
  refine ⟨costaPoint p, costa_mem_gaussianSuperpositionRegion p, ?_⟩
  intro r hr
  have hc := hcontact 0 ⟨le_rfl, p.hP₁.le⟩ r hr
  rw [gaussianPoint_zero] at hc
  have hsecond : r.2 ≤ C₂ p := (hpoint r hr).2.2.2
  by_cases hfirst : R₁star p ≤ r.1
  · have hprod : 0 ≤ (lambda - contactBeta p 0) * (C₂ p - r.2) :=
      mul_nonneg (sub_nonneg.mpr hlow) (sub_nonneg.mpr hsecond)
    dsimp [weightedValue, costaPoint] at hc ⊢
    nlinarith
  · have hfirst' : r.1 ≤ R₁star p := le_of_lt (lt_of_not_ge hfirst)
    dsimp [weightedValue, costaPoint]
    exact add_le_add hfirst' (mul_le_mul_of_nonneg_left hsecond hlambda)

lemma exists_gaussianSupport_allNonnegative (M : CodingModel) (p : Params)
    (hcontact : WeightedContactUpper M p) (hpoint : AchievablePointwiseBounds M p)
    {lambda : ℝ} (hlambda : 0 ≤ lambda) :
    ∃ y ∈ gaussianSuperpositionRegion p, ∀ r ∈ region M p,
      weightedValue lambda r ≤ weightedValue lambda y := by
  by_cases hlow : lambda ≤ contactBeta p p.P₁
  · exact exists_gaussianSupport_satoRay M p hcontact hpoint hlambda hlow
  by_cases hhigh : contactBeta p 0 ≤ lambda
  · exact exists_gaussianSupport_costaRay M p hcontact hpoint hlambda hhigh
  exact exists_gaussianSupport_contactRange M p hcontact
    (le_of_lt (lt_of_not_ge hlow)) (le_of_lt (lt_of_not_ge hhigh))

/-- Homogeneous nonnegative directions reduce to `R₁ + lambda R₂`, with the
pure second-rate direction supplied by the Costa corner. -/
lemma exists_gaussianSupport_scaled (M : CodingModel) (p : Params)
    (hcontact : WeightedContactUpper M p) (hpoint : AchievablePointwiseBounds M p)
    {alpha beta : ℝ} (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta) :
    ∃ y ∈ gaussianSuperpositionRegion p, ∀ r ∈ region M p,
      alpha * r.1 + beta * r.2 ≤ alpha * y.1 + beta * y.2 := by
  by_cases ha : alpha = 0
  · subst alpha
    refine ⟨costaPoint p, costa_mem_gaussianSuperpositionRegion p, ?_⟩
    intro r hr
    have hsecond : r.2 ≤ C₂ p := (hpoint r hr).2.2.2
    simpa [costaPoint] using mul_le_mul_of_nonneg_left hsecond hbeta
  · have hapos : 0 < alpha := lt_of_le_of_ne halpha (Ne.symm ha)
    obtain ⟨y, hy, hunit⟩ := exists_gaussianSupport_allNonnegative M p hcontact hpoint
      (div_nonneg hbeta halpha)
    refine ⟨y, hy, ?_⟩
    intro r hr
    have hs := mul_le_mul_of_nonneg_left (hunit r hr) halpha
    calc
      alpha * r.1 + beta * r.2 = alpha * weightedValue (beta / alpha) r := by
        dsimp [weightedValue]
        field_simp
      _ ≤ alpha * weightedValue (beta / alpha) y := hs
      _ = alpha * y.1 + beta * y.2 := by
        dsimp [weightedValue]
        field_simp


/-- Closed-convex separation reduces the full outer inclusion to the
nonnegative contact/corner inequalities. Negative coordinates of a separating
functional are handled by independent rate reduction in the Gaussian region. -/
lemma region_subset_gaussianSuperpositionRegion (M : CodingModel) (p : Params)
    (hcontact : WeightedContactUpper M p) (hpoint : AchievablePointwiseBounds M p) :
    region M p ⊆ gaussianSuperpositionRegion p := by
  intro x hx
  rw [← iInter_halfSpaces_eq (convex_gaussianSuperpositionRegion p)
    (isClosed_gaussianSuperpositionRegion p)]
  simp only [Set.mem_iInter, Set.mem_ofPred_eq]
  intro f
  let a : ℝ := f (1, 0)
  let b : ℝ := f (0, 1)
  let alpha : ℝ := max a 0
  let beta : ℝ := max b 0
  have hf (r : RatePair) : f r = r.1 * a + r.2 * b := by
    calc
      f r = f (r.1 • (1, 0) + r.2 • (0, 1)) := by
        congr 1
        ext <;> simp
      _ = r.1 • f (1, 0) + r.2 • f (0, 1) := by
        rw [map_add, map_smul, map_smul]
      _ = r.1 * a + r.2 * b := by simp [a, b]
  obtain ⟨y, hy, hsupport⟩ := exists_gaussianSupport_scaled M p hcontact hpoint
    (alpha := alpha) (beta := beta) (le_max_right _ _) (le_max_right _ _)
  let y' : RatePair := (if 0 ≤ a then y.1 else 0, if 0 ≤ b then y.2 else 0)
  have hy' : y' ∈ gaussianSuperpositionRegion p := by
    apply downwardClosed_gaussianSuperpositionRegion p y hy
    · dsimp [y']
      by_cases ha : 0 ≤ a <;> simp [ha, hy.1]
    · dsimp [y']
      by_cases hb : 0 ≤ b <;> simp [hb, hy.2.1]
    · dsimp [y']
      by_cases ha : 0 ≤ a <;> simp [ha, hy.1]
    · dsimp [y']
      by_cases hb : 0 ≤ b <;> simp [hb, hy.2.1]
  refine ⟨y', hy', ?_⟩
  have hx₁ : 0 ≤ x.1 := (hpoint x hx).1
  have hx₂ : 0 ≤ x.2 := (hpoint x hx).2.1
  have hfx : f x ≤ alpha * x.1 + beta * x.2 := by
    rw [hf]
    have hα := mul_le_mul_of_nonneg_right (le_max_left a 0) hx₁
    have hβ := mul_le_mul_of_nonneg_right (le_max_left b 0) hx₂
    dsimp [alpha, beta]
    nlinarith
  have hxy := hfx.trans (hsupport x hx)
  have hyobj : f y' = alpha * y.1 + beta * y.2 := by
    rw [hf]
    by_cases ha : 0 ≤ a
    · by_cases hb : 0 ≤ b
      · simp [y', alpha, beta, ha, hb, mul_comm]
      · have hb' : b ≤ 0 := le_of_not_ge hb
        simp [y', alpha, beta, ha, hb, hb', mul_comm]
    · have ha' : a ≤ 0 := le_of_not_ge ha
      by_cases hb : 0 ≤ b
      · simp [y', alpha, beta, ha, hb, ha', mul_comm]
      · have hb' : b ≤ 0 := le_of_not_ge hb
        simp [y', alpha, beta, ha, hb, ha', hb', mul_comm]
  rw [hyobj]
  exact hxy

/-- Gaussian support-point achievability on one fixed model, rather than an
assertion about every `CodingModel`. -/
def GaussianSupportAchievable (M : CodingModel) (p : Params) : Prop :=
  ∀ v ∈ privatePowerInterval p, M.Achievable p (gaussianPoint p v)

/-- Source superposition, time sharing, and independent rate reduction. The
last four hypotheses are operational facts about the represented coding model
and are not derivable from a bare `Achievable` predicate. -/
lemma gaussianSuperpositionRegion_subset_region (M : CodingModel) (p : Params)
    (hgauss : GaussianSupportAchievable M p)
    (hclosed : IsClosed (region M p)) (hconvex : Convex ℝ (region M p))
    (hzero : (0 : RatePair) ∈ region M p) (hdown : DownwardClosed (region M p)) :
    gaussianSuperpositionRegion p ⊆ region M p := by
  have hinsert : insert (0 : RatePair) (gaussianCurve p) ⊆ region M p := by
    intro r hr
    rcases hr with rfl | hr
    · exact hzero
    · obtain ⟨v, hv, rfl⟩ := hr
      exact hgauss v hv
  have hconv : convexHull ℝ (insert (0 : RatePair) (gaussianCurve p)) ⊆
      region M p := convexHull_min hinsert hconvex
  have hclo : closure (convexHull ℝ (insert (0 : RatePair) (gaussianCurve p))) ⊆
      region M p := closure_minimal hconv hclosed
  rintro r ⟨hr₁, hr₂, q, hq, hrq₁, hrq₂⟩
  exact hdown q (hclo hq) r hr₁ hr₂ hrq₁ hrq₂

/-- Geometric full-region transfer. A genuine coding development must establish
`WeightedContactUpper` from actual coded information and channel laws; this
geometric theorem does not discharge that premise. -/
theorem full_region_of_weighted_contacts (M : CodingModel) (p : Params)
    (hgauss : GaussianSupportAchievable M p)
    (hcontact : WeightedContactUpper M p) (hpoint : AchievablePointwiseBounds M p)
    (hclosed : IsClosed (region M p)) (hconvex : Convex ℝ (region M p))
    (hzero : (0 : RatePair) ∈ region M p) (hdown : DownwardClosed (region M p)) :
    region M p = gaussianSuperpositionRegion p := by
  apply Set.Subset.antisymm
  · exact region_subset_gaussianSuperpositionRegion M p hcontact hpoint
  · exact gaussianSuperpositionRegion_subset_region M p hgauss hclosed hconvex hzero hdown

end
end GaussianZ.Region

#print axioms GaussianZ.Region.isCompact_gaussianCore
#print axioms GaussianZ.Region.isClosed_gaussianSuperpositionRegion
#print axioms GaussianZ.Region.convex_gaussianSuperpositionRegion
#print axioms GaussianZ.Region.exists_gaussianSupport_allNonnegative
#print axioms GaussianZ.Region.region_subset_gaussianSuperpositionRegion
#print axioms GaussianZ.Region.full_region_of_weighted_contacts
