import Mathlib

/-!
# Scalar Gaussian support formulas and endpoint rays

The first part proves rate/contact algebra and conditional support geometry.
`ExactWeightedSupport` always includes an explicit upper bound and attainment;
no global capacity predicate is asserted. The `GaussianZ.Extensions` part
contains source-faithful scalar consequences of explicitly supplied Sato,
lower-budget, time-sharing and individual-contact hypotheses. Those hypotheses
are local assumptions of the theorems, not verified coding theorems.

Sources: `gaussian_z_power_envelope.tex`, Corollaries 2.4--2.5, and
`gaussian_z_extensions.tex`, Sections 4--6. External Sato/GNN facts are not
proved here; only their stated scalar consequences under explicit hypotheses.
-/

noncomputable section

namespace GaussianZ.Support

abbrev RatePair := ℝ × ℝ

/-- The single-user capacity expression, in nats per channel use. -/
noncomputable def singleUserRate (P : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (1 + P)

/-- First user's rate at the Costa endpoint in the manuscript. -/
noncomputable def costaFirstRate (a P₁ P₂ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (1 + a ^ 2 * P₁ / (1 + P₂))

/-- Second user's rate at the Sato endpoint in the manuscript. -/
noncomputable def satoSecondRate (a P₁ P₂ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (1 + P₂ / (1 + a ^ 2 * P₁))

/-- The Costa endpoint `(R₁*, C₂)`. -/
noncomputable def costaEndpoint (a P₁ P₂ : ℝ) : RatePair :=
  (costaFirstRate a P₁ P₂, singleUserRate P₂)

/-- The Sato endpoint `(C₁, R₂*)`. -/
noncomputable def satoEndpoint (a P₁ P₂ : ℝ) : RatePair :=
  (singleUserRate P₁, satoSecondRate a P₁ P₂)

/-- The linear functional whose support is being evaluated. -/
def weightedObjective (β : ℝ) (r : RatePair) : ℝ :=
  r.1 + β * r.2

/-- All values taken by the `β`-weighted objective on a rate region. -/
def weightedValues (C : Set RatePair) (β : ℝ) : Set ℝ :=
  weightedObjective β '' C

/-- A one-sided weighted converse on the region; unlike exact support, this
makes no attainment assertion. -/
def WeightedUpperBound (C : Set RatePair) (β v : ℝ) : Prop :=
  ∀ r ∈ C, weightedObjective β r ≤ v

/-- Exact weighted support: attainment in the region and the matching bound. -/
def ExactWeightedSupport (C : Set RatePair) (β v : ℝ) : Prop :=
  IsGreatest (weightedValues C β) v

lemma ExactWeightedSupport.mem {C : Set RatePair} {β v : ℝ}
    (h : ExactWeightedSupport C β v) : v ∈ weightedValues C β :=
  h.1

lemma ExactWeightedSupport.le {C : Set RatePair} {β v x : ℝ}
    (h : ExactWeightedSupport C β v) (hx : x ∈ weightedValues C β) : x ≤ v :=
  h.2 hx

lemma ExactWeightedSupport.weighted_le {C : Set RatePair} {β v : ℝ}
    (h : ExactWeightedSupport C β v) {r : RatePair} (hr : r ∈ C) :
    weightedObjective β r ≤ v :=
  h.le ⟨r, hr, rfl⟩

lemma ExactWeightedSupport.upperBound {C : Set RatePair} {β v : ℝ}
    (h : ExactWeightedSupport C β v) : WeightedUpperBound C β v :=
  fun _ hr => h.weighted_le hr

/-- The upper-bound half of the Costa ray, starting from only the one-sided
converse at the base contact. -/
theorem costa_ray_upper_of_upper {C : Set RatePair} {βC β R₁star C₂ : ℝ}
    (hbase : WeightedUpperBound C βC (R₁star + βC * C₂))
    (hsecond : ∀ r ∈ C, r.2 ≤ C₂)
    (hβ : βC ≤ β) {r : RatePair} (hr : r ∈ C) :
    weightedObjective β r ≤ R₁star + β * C₂ := by
  have hc := hbase r hr
  have hprod : 0 ≤ (β - βC) * (C₂ - r.2) :=
    mul_nonneg (sub_nonneg.mpr hβ) (sub_nonneg.mpr (hsecond r hr))
  dsimp [weightedObjective] at hc ⊢
  nlinarith

/-- The upper-bound half of the Costa ray, starting from exact base support. -/
theorem costa_ray_upper {C : Set RatePair} {βC β R₁star C₂ : ℝ}
    (hbase : ExactWeightedSupport C βC (R₁star + βC * C₂))
    (hsecond : ∀ r ∈ C, r.2 ≤ C₂)
    (hβ : βC ≤ β) {r : RatePair} (hr : r ∈ C) :
    weightedObjective β r ≤ R₁star + β * C₂ :=
  costa_ray_upper_of_upper hbase.upperBound hsecond hβ hr

/-- A Costa-contact converse and achievability of the endpoint give exact
weighted support on the whole ray `β ≥ βC`. -/
theorem costa_endpoint_ray_of_upper {C : Set RatePair} {βC β R₁star C₂ : ℝ}
    (hbase : WeightedUpperBound C βC (R₁star + βC * C₂))
    (hsecond : ∀ r ∈ C, r.2 ≤ C₂)
    (hendpoint : (R₁star, C₂) ∈ C)
    (hβ : βC ≤ β) :
    ExactWeightedSupport C β (R₁star + β * C₂) := by
  constructor
  · exact ⟨(R₁star, C₂), hendpoint, rfl⟩
  · intro x hx
    obtain ⟨r, hr, rfl⟩ := hx
    exact costa_ray_upper_of_upper hbase hsecond hβ hr

/-- Exact support at the Costa contact propagates to every larger weight. -/
theorem costa_endpoint_ray {C : Set RatePair} {βC β R₁star C₂ : ℝ}
    (hbase : ExactWeightedSupport C βC (R₁star + βC * C₂))
    (hsecond : ∀ r ∈ C, r.2 ≤ C₂)
    (hendpoint : (R₁star, C₂) ∈ C)
    (hβ : βC ≤ β) :
    ExactWeightedSupport C β (R₁star + β * C₂) :=
  costa_endpoint_ray_of_upper hbase.upperBound hsecond hendpoint hβ

/-- The upper-bound half of the Sato ray, starting from only a one-sided base
converse. If `0 ≤ β ≤ βS`, then `βS * (r₁ + β r₂)` is the sum of `β` times the
certified `βS`-objective and `βS - β` times `r₁`. Bounding these two terms and
dividing by `βS > 0` gives the claim. -/
theorem sato_ray_upper_of_upper {C : Set RatePair} {βS β C₁ R₂star : ℝ}
    (hβS : 0 < βS)
    (hbase : WeightedUpperBound C βS (C₁ + βS * R₂star))
    (hfirst : ∀ r ∈ C, r.1 ≤ C₁)
    (hβ0 : 0 ≤ β) (hβ : β ≤ βS) {r : RatePair} (hr : r ∈ C) :
    weightedObjective β r ≤ C₁ + β * R₂star := by
  have hc := hbase r hr
  have h₁ := hfirst r hr
  have hc' := mul_le_mul_of_nonneg_left hc hβ0
  have h₁' := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hβ)
  have hmain :
      βS * weightedObjective β r ≤ βS * (C₁ + β * R₂star) := by
    dsimp [weightedObjective] at hc hc' ⊢
    nlinarith
  exact le_of_mul_le_mul_left hmain hβS

/-- The upper-bound half of the Sato ray, starting from exact base support. -/
theorem sato_ray_upper {C : Set RatePair} {βS β C₁ R₂star : ℝ}
    (hβS : 0 < βS)
    (hbase : ExactWeightedSupport C βS (C₁ + βS * R₂star))
    (hfirst : ∀ r ∈ C, r.1 ≤ C₁)
    (hβ0 : 0 ≤ β) (hβ : β ≤ βS) {r : RatePair} (hr : r ∈ C) :
    weightedObjective β r ≤ C₁ + β * R₂star :=
  sato_ray_upper_of_upper hβS hbase.upperBound hfirst hβ0 hβ hr

/-- A Sato-contact converse and achievability of the endpoint give exact
weighted support for every `0 ≤ β ≤ βS`. -/
theorem sato_endpoint_ray_of_upper {C : Set RatePair} {βS β C₁ R₂star : ℝ}
    (hβS : 0 < βS)
    (hbase : WeightedUpperBound C βS (C₁ + βS * R₂star))
    (hfirst : ∀ r ∈ C, r.1 ≤ C₁)
    (hendpoint : (C₁, R₂star) ∈ C)
    (hβ0 : 0 ≤ β) (hβ : β ≤ βS) :
    ExactWeightedSupport C β (C₁ + β * R₂star) := by
  constructor
  · exact ⟨(C₁, R₂star), hendpoint, rfl⟩
  · intro x hx
    obtain ⟨r, hr, rfl⟩ := hx
    exact sato_ray_upper_of_upper hβS hbase hfirst hβ0 hβ hr

/-- Exact support at the Sato contact propagates to every nonnegative smaller
weight. The stated theorem includes `β = 0`; the manuscript's positive-weight
statement is an immediate specialization. -/
theorem sato_endpoint_ray {C : Set RatePair} {βS β C₁ R₂star : ℝ}
    (hβS : 0 < βS)
    (hbase : ExactWeightedSupport C βS (C₁ + βS * R₂star))
    (hfirst : ∀ r ∈ C, r.1 ≤ C₁)
    (hendpoint : (C₁, R₂star) ∈ C)
    (hβ0 : 0 ≤ β) (hβ : β ≤ βS) :
    ExactWeightedSupport C β (C₁ + β * R₂star) :=
  sato_endpoint_ray_of_upper hβS hbase.upperBound hfirst hendpoint hβ0 hβ

/-- Positive-weight form matching the Sato-ray statement in the manuscript. -/
theorem sato_endpoint_ray_pos {C : Set RatePair} {βS β C₁ R₂star : ℝ}
    (hβS : 0 < βS)
    (hbase : ExactWeightedSupport C βS (C₁ + βS * R₂star))
    (hfirst : ∀ r ∈ C, r.1 ≤ C₁)
    (hendpoint : (C₁, R₂star) ∈ C)
    (hβ0 : 0 < β) (hβ : β ≤ βS) :
    ExactWeightedSupport C β (C₁ + β * R₂star) :=
  sato_endpoint_ray hβS hbase hfirst hendpoint hβ0.le hβ

/-- Costa ray with the actual logarithmic Gaussian Z endpoint rates. -/
theorem costa_endpoint_ray_log {C : Set RatePair} {a P₁ P₂ βC β : ℝ}
    (hbase : ExactWeightedSupport C βC
      (weightedObjective βC (costaEndpoint a P₁ P₂)))
    (hsecond : ∀ r ∈ C, r.2 ≤ (costaEndpoint a P₁ P₂).2)
    (hendpoint : costaEndpoint a P₁ P₂ ∈ C)
    (hβ : βC ≤ β) :
    ExactWeightedSupport C β (weightedObjective β (costaEndpoint a P₁ P₂)) :=
  costa_endpoint_ray hbase hsecond hendpoint hβ

/-- Sato ray with the actual logarithmic Gaussian Z endpoint rates. -/
theorem sato_endpoint_ray_log {C : Set RatePair} {a P₁ P₂ βS β : ℝ}
    (hβS : 0 < βS)
    (hbase : ExactWeightedSupport C βS
      (weightedObjective βS (satoEndpoint a P₁ P₂)))
    (hfirst : ∀ r ∈ C, r.1 ≤ (satoEndpoint a P₁ P₂).1)
    (hendpoint : satoEndpoint a P₁ P₂ ∈ C)
    (hβ0 : 0 ≤ β) (hβ : β ≤ βS) :
    ExactWeightedSupport C β (weightedObjective β (satoEndpoint a P₁ P₂)) :=
  sato_endpoint_ray hβS hbase hfirst hendpoint hβ0 hβ

def gaussianCapacity (P : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (1 + P)

/-- The first user's Gaussian-superposition support rate. -/
def supportRate1 (a P1 P2 v : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log
    (((1 + v) * (1 + P2 + a ^ 2 * P1)) / (1 + P2 + a ^ 2 * v))

/-- The second user's Gaussian-superposition support rate. -/
def supportRate2 (a P2 v : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log ((1 + P2 + a ^ 2 * v) / (1 + a ^ 2 * v))

/-- The cloud-decoding contribution to `supportRate1`. -/
def cloudRate (a P1 P2 v : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log ((1 + P2 + a ^ 2 * P1) / (1 + P2 + a ^ 2 * v))

/-- The Sato--Costa contact weight, in traditional power units. -/
def contactWeight (a P2 v : ℝ) : ℝ :=
  ((1 + a ^ 2 * v) * (P2 + 1 - a ^ 2)) / (a ^ 2 * (1 + v) * P2)

/-- The first rate at the Costa endpoint `v = 0`. -/
def costaRate1 (a P1 P2 : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (1 + (a ^ 2 * P1) / (1 + P2))

/-- The second rate at the Sato endpoint `v = P1`. -/
def satoRate2 (a P1 P2 : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (1 + P2 / (1 + a ^ 2 * P1))

/-- Gaussian weighted value with an arbitrary scalar weight. -/
def weightedRateValue (β a P1 P2 v : ℝ) : ℝ :=
  supportRate1 a P1 P2 v + β * supportRate2 a P2 v

/-- Gaussian weighted value at the contact weight determined by `v`. -/
def contactWeightedValue (a P1 P2 v : ℝ) : ℝ :=
  weightedRateValue (contactWeight a P2 v) a P1 P2 v

@[simp] theorem gaussianCapacity_zero : gaussianCapacity 0 = 0 := by
  simp [gaussianCapacity]

lemma gaussianCapacity_nonneg {P : ℝ} (hP : 0 ≤ P) : 0 ≤ gaussianCapacity P := by
  have hlog : 0 ≤ Real.log (1 + P) := Real.log_nonneg (by linarith)
  unfold gaussianCapacity
  linarith

lemma gaussianCapacity_pos {P : ℝ} (hP : 0 < P) : 0 < gaussianCapacity P := by
  have hlog : 0 < Real.log (1 + P) := Real.log_pos (by linarith)
  unfold gaussianCapacity
  linarith

lemma gaussianCapacity_strictMonoOn : StrictMonoOn gaussianCapacity (Set.Ici 0) := by
  intro x hx y hy hxy
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  have hxpos : 0 < 1 + x := lt_of_lt_of_le zero_lt_one (by linarith)
  have hlog : Real.log (1 + x) < Real.log (1 + y) :=
    Real.log_lt_log hxpos (by linarith)
  unfold gaussianCapacity
  linarith

lemma gaussianCapacity_div {P D : ℝ} (hD : D ≠ 0) :
    gaussianCapacity (P / D) = (1 / 2 : ℝ) * Real.log ((D + P) / D) := by
  unfold gaussianCapacity
  congr 2
  field_simp

lemma supportRate2_eq_capacity_div {a P2 v : ℝ} (hD : 1 + a ^ 2 * v ≠ 0) :
    supportRate2 a P2 v = gaussianCapacity (P2 / (1 + a ^ 2 * v)) := by
  rw [gaussianCapacity_div hD]
  unfold supportRate2
  congr 3
  ring

lemma supportRate1_add_cloud {a P1 P2 v : ℝ}
    (hA : 1 + v ≠ 0) (hQ : 1 + P2 + a ^ 2 * P1 ≠ 0)
    (hB : 1 + P2 + a ^ 2 * v ≠ 0) :
    supportRate1 a P1 P2 v = gaussianCapacity v + cloudRate a P1 P2 v := by
  unfold supportRate1 gaussianCapacity cloudRate
  rw [Real.log_div (mul_ne_zero hA hQ) hB, Real.log_mul hA hQ,
    Real.log_div hQ hB]
  ring

lemma supportRate1_sato {a P1 P2 : ℝ} (hQ : 1 + P2 + a ^ 2 * P1 ≠ 0) :
    supportRate1 a P1 P2 P1 = gaussianCapacity P1 := by
  unfold supportRate1 gaussianCapacity
  congr 3
  exact mul_div_cancel_right₀ (1 + P1) hQ

lemma supportRate2_sato {a P1 P2 : ℝ} (hD : 1 + a ^ 2 * P1 ≠ 0) :
    supportRate2 a P2 P1 = satoRate2 a P1 P2 := by
  unfold supportRate2 satoRate2
  congr 3
  field_simp [hD]
  ring

lemma supportRate1_costa {a P1 P2 : ℝ} (hP2 : 1 + P2 ≠ 0) :
    supportRate1 a P1 P2 0 = costaRate1 a P1 P2 := by
  unfold supportRate1 costaRate1
  congr 3
  field_simp [hP2]
  ring

lemma supportRate2_costa {a P2 : ℝ} :
    supportRate2 a P2 0 = gaussianCapacity P2 := by
  simp [supportRate2, gaussianCapacity]

lemma supportRate2_nonneg {a P2 v : ℝ} (hP2 : 0 ≤ P2) (hv : 0 ≤ v) :
    0 ≤ supportRate2 a P2 v := by
  have hD : 0 < 1 + a ^ 2 * v := by positivity
  have hratio : 1 ≤ (1 + P2 + a ^ 2 * v) / (1 + a ^ 2 * v) := by
    rw [le_div_iff₀ hD]
    nlinarith
  have hlog := Real.log_nonneg hratio
  unfold supportRate2
  linarith

lemma supportRate2_pos {a P2 v : ℝ} (hP2 : 0 < P2) (hv : 0 ≤ v) :
    0 < supportRate2 a P2 v := by
  have hD : 0 < 1 + a ^ 2 * v := by positivity
  have hratio : 1 < (1 + P2 + a ^ 2 * v) / (1 + a ^ 2 * v) := by
    rw [lt_div_iff₀ hD]
    nlinarith
  have hlog := Real.log_pos hratio
  unfold supportRate2
  linarith

lemma cloudRate_nonneg {a P1 P2 v : ℝ}
    (hP2 : 0 ≤ P2) (hv : 0 ≤ v) (hvp : v ≤ P1) :
    0 ≤ cloudRate a P1 P2 v := by
  have hB : 0 < 1 + P2 + a ^ 2 * v := by positivity
  have hvpow : a ^ 2 * v ≤ a ^ 2 * P1 := mul_le_mul_of_nonneg_left hvp (sq_nonneg a)
  have hratio : 1 ≤ (1 + P2 + a ^ 2 * P1) / (1 + P2 + a ^ 2 * v) := by
    rw [le_div_iff₀ hB]
    nlinarith
  have hlog := Real.log_nonneg hratio
  unfold cloudRate
  linarith

lemma supportRate1_nonneg {a P1 P2 v : ℝ}
    (hP2 : 0 ≤ P2) (hv : 0 ≤ v) (hvp : v ≤ P1) :
    0 ≤ supportRate1 a P1 P2 v := by
  have hP1 : 0 ≤ P1 := hv.trans hvp
  have hA : 1 + v ≠ 0 := by positivity
  have hQ : 1 + P2 + a ^ 2 * P1 ≠ 0 := by positivity
  have hB : 1 + P2 + a ^ 2 * v ≠ 0 := by positivity
  rw [supportRate1_add_cloud hA hQ hB]
  exact add_nonneg (gaussianCapacity_nonneg hv) (cloudRate_nonneg hP2 hv hvp)

/-- The exact logarithmic expansion of the Gaussian contact value used in
both the source manuscript and the lower-budget affine-penalty formula. -/
theorem contactWeightedValue_log_expansion {a P1 P2 v : ℝ}
    (hA : 1 + v ≠ 0) (hQ : 1 + P2 + a ^ 2 * P1 ≠ 0)
    (hB : 1 + P2 + a ^ 2 * v ≠ 0) (hD : 1 + a ^ 2 * v ≠ 0) :
    contactWeightedValue a P1 P2 v =
      (1 / 2 : ℝ) *
        (Real.log (1 + P2 + a ^ 2 * P1) +
          (contactWeight a P2 v - 1) * Real.log (1 + P2 + a ^ 2 * v) +
          Real.log (1 + v) - contactWeight a P2 v * Real.log (1 + a ^ 2 * v)) := by
  unfold contactWeightedValue weightedRateValue supportRate1 supportRate2
  rw [Real.log_div (mul_ne_zero hA hQ) hB, Real.log_mul hA hQ,
    Real.log_div hB hD]
  ring

/-- Conversion between the traditional and Costa-equivalent power units. -/
theorem contactWeight_eq_normalized {a P2 v : ℝ}
    (ha : a ≠ 0) (hP2 : P2 ≠ 0) (hA : 1 + v ≠ 0) :
    contactWeight a P2 v =
      ((v + 1 / a ^ 2) / (1 + v)) *
        (1 + (1 / a ^ 2 - 1) / (P2 / a ^ 2)) := by
  unfold contactWeight
  field_simp
  ring

/-- The source manuscript's first contact identity. -/
theorem contactWeight_sub_one_normalized {a P2 v : ℝ}
    (ha : a ≠ 0) (hP2 : P2 ≠ 0) (hA : 1 + v ≠ 0) :
    contactWeight a P2 v - 1 =
      ((1 / a ^ 2 - 1) * (v + 1 / a ^ 2 + P2 / a ^ 2)) /
        ((1 + v) * (P2 / a ^ 2)) := by
  unfold contactWeight
  field_simp
  ring

/-- The source manuscript's second normalized contact identity. -/
theorem contactWeight_div_contact_identity {a P2 v : ℝ}
    (ha : a ≠ 0) (hP2 : P2 ≠ 0) (hA : 1 + v ≠ 0)
    (hV : v + 1 / a ^ 2 ≠ 0) (hW : v + 1 / a ^ 2 + P2 / a ^ 2 ≠ 0) :
    contactWeight a P2 v / (v + 1 / a ^ 2) =
      1 / (1 + v) + (contactWeight a P2 v - 1) / (v + 1 / a ^ 2 + P2 / a ^ 2) := by
  rw [contactWeight_sub_one_normalized ha hP2 hA,
    contactWeight_eq_normalized ha hP2 hA]
  have hQ : P2 / a ^ 2 ≠ 0 := div_ne_zero hP2 (pow_ne_zero 2 ha)
  have hD : v * a ^ 2 + 1 ≠ 0 := by
    have h := mul_ne_zero hV (pow_ne_zero 2 ha)
    convert h using 1
    field_simp [pow_ne_zero 2 ha]
  have hB : v * a ^ 2 + 1 + P2 ≠ 0 := by
    have h := mul_ne_zero hW (pow_ne_zero 2 ha)
    convert h using 1
    field_simp [pow_ne_zero 2 ha]
  field_simp [hA, hV, hW, hQ, hD, hB]

/-- A traditional-power form of `contactWeight - 1`, convenient for signs. -/
theorem contactWeight_sub_one_traditional {a P2 v : ℝ}
    (ha : a ≠ 0) (hP2 : P2 ≠ 0) (hA : 1 + v ≠ 0) :
    contactWeight a P2 v - 1 =
      ((1 - a ^ 2) * (1 + a ^ 2 * v + P2)) /
        (a ^ 2 * (1 + v) * P2) := by
  unfold contactWeight
  field_simp [ha, hP2, hA]
  ring

lemma one_lt_contactWeight {a P2 v : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hP2 : 0 < P2) (hv : 0 ≤ v) :
    1 < contactWeight a P2 v := by
  have ha2 : a ^ 2 < 1 := by nlinarith [sq_pos_of_pos ha0]
  have hden : 0 < a ^ 2 * (1 + v) * P2 := by positivity
  rw [← sub_pos]
  rw [contactWeight_sub_one_traditional ha0.ne' hP2.ne' (by positivity : 1 + v ≠ 0)]
  exact div_pos (by positivity) hden

lemma contactWeight_pos {a P2 v : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hP2 : 0 < P2) (hv : 0 ≤ v) :
    0 < contactWeight a P2 v := by
  linarith [one_lt_contactWeight ha0 ha1 hP2 hv]

/-- The contact weight decreases strictly with private power. -/
theorem contactWeight_strictAntiOn {a P2 : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hP2 : 0 < P2) :
    StrictAntiOn (contactWeight a P2) (Set.Ici 0) := by
  intro v hv w hw hvw
  change 0 ≤ v at hv
  change 0 ≤ w at hw
  have ha2 : a ^ 2 < 1 := by nlinarith [sq_pos_of_pos ha0]
  have hprod : 0 < (1 - a ^ 2) * (w - v) :=
    mul_pos (by linarith) (by linarith)
  have hratio : (1 + a ^ 2 * w) / (1 + w) < (1 + a ^ 2 * v) / (1 + v) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hfactor : 0 < (P2 + 1 - a ^ 2) / (a ^ 2 * P2) :=
    div_pos (by nlinarith) (by positivity)
  have hrewrite (x : ℝ) (hx : 0 ≤ x) :
      contactWeight a P2 x =
        ((P2 + 1 - a ^ 2) / (a ^ 2 * P2)) * ((1 + a ^ 2 * x) / (1 + x)) := by
    unfold contactWeight
    have hax : 1 + x ≠ 0 := by positivity
    field_simp [ha0.ne', hP2.ne', hax]
  rw [hrewrite w hw, hrewrite v hv]
  exact mul_lt_mul_of_pos_left hratio hfactor

/-- The frozen-weight stationarity identity behind
`R₁'(v) + β(v) R₂'(v) = 0`. -/
theorem contact_stationarity_identity {a P2 v : ℝ}
    (ha : a ≠ 0) (hP2 : P2 ≠ 0) (hA : 1 + v ≠ 0)
    (hB : 1 + P2 + a ^ 2 * v ≠ 0) (hD : 1 + a ^ 2 * v ≠ 0) :
    1 / (1 + v) + (contactWeight a P2 v - 1) * (a ^ 2 / (1 + P2 + a ^ 2 * v)) -
      contactWeight a P2 v * (a ^ 2 / (1 + a ^ 2 * v)) = 0 := by
  have hB' : 1 + P2 + v * a ^ 2 ≠ 0 := by
    convert hB using 1
    ring
  have hD' : 1 + v * a ^ 2 ≠ 0 := by
    convert hD using 1
    ring
  unfold contactWeight
  field_simp [ha, hP2, hA, hB, hD, hB', hD']
  ring

lemma hasDerivAt_supportRate1 (a P1 P2 v : ℝ)
    (hA : 1 + v ≠ 0) (hQ : 1 + P2 + a ^ 2 * P1 ≠ 0)
    (hB : 1 + P2 + a ^ 2 * v ≠ 0) :
    HasDerivAt (supportRate1 a P1 P2)
      ((1 / 2 : ℝ) * (1 / (1 + v) - a ^ 2 / (1 + P2 + a ^ 2 * v))) v := by
  have hf : HasDerivAt (fun x : ℝ => (1 + x) * (1 + P2 + a ^ 2 * P1))
      (1 + P2 + a ^ 2 * P1) v := by
    simpa using ((hasDerivAt_id v).const_add 1).mul_const (1 + P2 + a ^ 2 * P1)
  have hg : HasDerivAt (fun x : ℝ => 1 + P2 + a ^ 2 * x) (a ^ 2) v := by
    simpa using ((hasDerivAt_id v).const_mul (a ^ 2)).const_add (1 + P2)
  have hmain := (hf.div hg hB).log (div_ne_zero (mul_ne_zero hA hQ) hB) |>.const_mul
    (1 / 2 : ℝ)
  simp only [Pi.div_apply] at hmain
  unfold supportRate1
  convert hmain using 1
  have hB' : 1 + P2 + v * a ^ 2 ≠ 0 := by
    convert hB using 1
    ring
  field_simp [hA, hQ, hB, hB']

lemma hasDerivAt_supportRate2 (a P2 v : ℝ)
    (hB : 1 + P2 + a ^ 2 * v ≠ 0) (hD : 1 + a ^ 2 * v ≠ 0) :
    HasDerivAt (supportRate2 a P2)
      ((1 / 2 : ℝ) * (a ^ 2 / (1 + P2 + a ^ 2 * v) - a ^ 2 / (1 + a ^ 2 * v))) v := by
  have hf : HasDerivAt (fun x : ℝ => 1 + P2 + a ^ 2 * x) (a ^ 2) v := by
    simpa using ((hasDerivAt_id v).const_mul (a ^ 2)).const_add (1 + P2)
  have hg : HasDerivAt (fun x : ℝ => 1 + a ^ 2 * x) (a ^ 2) v := by
    simpa using ((hasDerivAt_id v).const_mul (a ^ 2)).const_add 1
  have hmain := (hf.div hg hD).log (div_ne_zero hB hD) |>.const_mul (1 / 2 : ℝ)
  simp only [Pi.div_apply] at hmain
  unfold supportRate2
  convert hmain using 1
  have hB' : 1 + P2 + v * a ^ 2 ≠ 0 := by
    convert hB using 1
    ring
  have hD' : 1 + v * a ^ 2 ≠ 0 := by
    convert hD using 1
    ring
  field_simp [hB, hD, hB', hD']

/-- The source derivative contact relation, with the weight frozen at the
contact. This is a calculus theorem, not an assumption of Gaussian optimality. -/
theorem hasDerivAt_contact_weightedRate (a P1 P2 v : ℝ)
    (ha : a ≠ 0) (hP2 : P2 ≠ 0) (hA : 1 + v ≠ 0)
    (hQ : 1 + P2 + a ^ 2 * P1 ≠ 0)
    (hB : 1 + P2 + a ^ 2 * v ≠ 0) (hD : 1 + a ^ 2 * v ≠ 0) :
    HasDerivAt
      (fun x => supportRate1 a P1 P2 x + contactWeight a P2 v * supportRate2 a P2 x)
      0 v := by
  have h1 := hasDerivAt_supportRate1 a P1 P2 v hA hQ hB
  have h2 := (hasDerivAt_supportRate2 a P2 v hB hD).const_mul (contactWeight a P2 v)
  have hsum := h1.add h2
  convert hsum using 1
  have hstat := contact_stationarity_identity ha hP2 hA hB hD
  linear_combination (-1 / 2 : ℝ) * hstat


end GaussianZ.Support

namespace GaussianZ.Extensions

open scoped BigOperators
open Set

abbrev RatePair := ℝ × ℝ

/-- A pair of input power budgets. -/
abbrev Budget := ℝ × ℝ

/-- The weighted sum attached to a rate pair. -/
def weighted (β : ℝ) (r : RatePair) : ℝ := r.1 + β * r.2

/-- Exact weighted support, including both the upper bound and attainment. -/
def HasWeightedSupport (C : Set RatePair) (β value : ℝ) : Prop :=
  IsGreatest (weighted β '' C) value

lemma hasWeightedSupport_upper {C : Set RatePair} {β value : ℝ}
    (h : HasWeightedSupport C β value) {r : RatePair} (hr : r ∈ C) :
    weighted β r ≤ value :=
  h.2 ⟨r, hr, rfl⟩

lemma hasWeightedSupport_attained {C : Set RatePair} {β value : ℝ}
    (h : HasWeightedSupport C β value) :
    ∃ r ∈ C, weighted β r = value := by
  rcases h.1 with ⟨r, hr, hrv⟩
  exact ⟨r, hr, hrv⟩

/-- The two point-to-point logarithmic capacities, in nats. -/
def c1 (p : ℝ) : ℝ := (1 / 2 : ℝ) * Real.log (1 + p)
def c2 (q : ℝ) : ℝ := (1 / 2 : ℝ) * Real.log (1 + q)

/-- Costa's first-user rate. -/
def costaR1 (a2 p q : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (1 + a2 * p / (1 + q))

/-- Sato's second-user rate. -/
def satoR2 (a2 p q : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (1 + q / (1 + a2 * p))

/-- The independent Gaussian Sato endpoint. -/
def satoPoint (a2 p q : ℝ) : RatePair := (c1 p, satoR2 a2 p q)

/-- The independent Gaussian Costa endpoint. -/
def costaPoint (a2 p q : ℝ) : RatePair := (costaR1 a2 p q, c2 q)

/-- Exact support at a Costa contact extends to the whole higher-weight ray. -/
lemma costa_endpoint_ray {C : Set RatePair} {a2 p q βc β : ℝ}
    (hβ : βc ≤ β) (hpoint : costaPoint a2 p q ∈ C)
    (hcontact : ∀ r ∈ C, weighted βc r ≤ weighted βc (costaPoint a2 p q))
    (hsecond : ∀ r ∈ C, r.2 ≤ c2 q) :
    HasWeightedSupport C β (weighted β (costaPoint a2 p q)) := by
  constructor
  · exact ⟨costaPoint a2 p q, hpoint, rfl⟩
  · rintro _ ⟨r, hr, rfl⟩
    have hc := hcontact r hr
    have h2 := hsecond r hr
    simp only [weighted, costaPoint] at hc ⊢
    nlinarith [mul_nonneg (sub_nonneg.mpr hβ) (sub_nonneg.mpr h2)]

/-! ## The shifted-exponential curve used at the Sato endpoint -/

/-- `A(r)` in the Sato--Kramer outer curve. -/
def satoAmplitude (K r : ℝ) : ℝ := K * Real.exp (-2 * r)

/-- Argument of the logarithm in the Sato--Kramer outer curve. -/
def satoCurveArg (K N r : ℝ) : ℝ := satoAmplitude K r - N

/-- Half-log shifted-exponential curve. -/
def satoCurve (K N r : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (satoCurveArg K N r)

/-- Explicit first derivative wherever the logarithm argument is positive. -/
def satoCurveDeriv (K N r : ℝ) : ℝ :=
  -satoAmplitude K r / satoCurveArg K N r

/-- Explicit second derivative wherever the logarithm argument is positive. -/
def satoCurveSecond (K N r : ℝ) : ℝ :=
  -2 * satoAmplitude K r * N / (satoCurveArg K N r) ^ 2

lemma hasDerivAt_satoAmplitude (K r : ℝ) :
    HasDerivAt (satoAmplitude K) (-2 * satoAmplitude K r) r := by
  have hmul : HasDerivAt (fun x : ℝ => -2 * x) (-2) r := by
    simpa using (hasDerivAt_id r).const_mul (-2 : ℝ)
  have hexp := hmul.exp
  have hK := hexp.const_mul K
  convert hK using 1
  · funext y
    simp [satoAmplitude]
  · simp [satoAmplitude]
    ring

lemma hasDerivAt_satoCurveArg (K N r : ℝ) :
    HasDerivAt (satoCurveArg K N) (-2 * satoAmplitude K r) r := by
  change HasDerivAt (fun x => satoAmplitude K x - N) _ r
  convert (hasDerivAt_satoAmplitude K r).sub_const N using 1

lemma hasDerivAt_satoCurve (K N r : ℝ) (hpos : 0 < satoCurveArg K N r) :
    HasDerivAt (satoCurve K N) (satoCurveDeriv K N r) r := by
  have hlog := (hasDerivAt_satoCurveArg K N r).log hpos.ne'
  have hhalf := hlog.const_mul (1 / 2 : ℝ)
  convert hhalf using 1
  · rfl
  · simp only [satoCurveDeriv, satoCurveArg, satoAmplitude]
    field_simp

lemma hasDerivAt_satoCurveDeriv (K N r : ℝ) (hpos : 0 < satoCurveArg K N r) :
    HasDerivAt (satoCurveDeriv K N) (satoCurveSecond K N r) r := by
  have hnum := (hasDerivAt_satoAmplitude K r).neg
  have hden := hasDerivAt_satoCurveArg K N r
  have hdiv := hnum.div hden hpos.ne'
  have hne : satoAmplitude K r - N ≠ 0 := by
    simpa only [satoCurveArg] using hpos.ne'
  convert hdiv using 1
  · rfl
  · simp only [satoCurveSecond, satoCurveArg, Pi.neg_apply]
    field_simp [hne]
    ring


/-- On every convex subset of the positive logarithm domain, the Sato curve is
strictly concave.  The proof uses the displayed second derivative, not an
unproved global concavity hypothesis. -/
lemma strictConcaveOn_satoCurve (K N : ℝ) {D : Set ℝ} (hD : Convex ℝ D)
    (hDpos : ∀ x ∈ D, 0 < satoCurveArg K N x) (hN : 0 < N) :
    StrictConcaveOn ℝ D (satoCurve K N) := by
  apply strictConcaveOn_of_deriv2_neg hD
  · intro x hx
    exact (hasDerivAt_satoCurve K N x (hDpos x hx)).continuousAt.continuousWithinAt
  · intro x hx
    have hpos : 0 < satoCurveArg K N x := hDpos x (interior_subset hx)
    have heq : deriv (satoCurve K N) =ᶠ[nhds x] satoCurveDeriv K N := by
      filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
      exact (hasDerivAt_satoCurve K N y (hDpos y hy)).deriv
    have hsecond : HasDerivAt (deriv (satoCurve K N))
        (satoCurveSecond K N x) x :=
      (hasDerivAt_satoCurveDeriv K N x hpos).congr_of_eventuallyEq heq
    rw [show deriv^[2] (satoCurve K N) x = deriv (deriv (satoCurve K N)) x by rfl,
      hsecond.deriv]
    have hA : 0 < satoAmplitude K x := by
      dsimp [satoCurveArg] at hpos
      linarith
    rw [satoCurveSecond]
    have hnum : -2 * satoAmplitude K x * N < 0 := by
      nlinarith [mul_pos hA hN]
    exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos hpos)


/-! ## Traditional Sato parameters and exact endpoint algebra -/

/-- `K = P₁ + a⁻²(1+P₂)`. -/
def satoK (b p q : ℝ) : ℝ := p + b * (1 + q)

/-- Sato-facing critical weight `β₀ = (P₁+a⁻²)/(1+P₁)`. -/
def satoBeta0 (b p : ℝ) : ℝ := (p + b) / (1 + p)

/-- The stronger manuscript contact weight at `v=P₁`. -/
def satoBetaS (a2 b p q : ℝ) : ℝ :=
  satoBeta0 b p * (1 + (1 - a2) / q)

lemma satoK_pos {b p q : ℝ} (hb : 0 < b) (hp : 0 ≤ p) (hq : 0 < q) :
    0 < satoK b p q := by
  dsimp [satoK]
  positivity

lemma exp_neg_two_satoR2 {a2 p q : ℝ} (ha : 0 < a2) (hp : 0 ≤ p)
    (hq : 0 < q) :
    Real.exp (-2 * satoR2 a2 p q) =
      (1 + a2 * p) / (1 + q + a2 * p) := by
  have hE : 0 < 1 + a2 * p := by positivity
  have hD : 0 < 1 + q + a2 * p := by positivity
  have harg : 1 + q / (1 + a2 * p) =
      (1 + q + a2 * p) / (1 + a2 * p) := by
    field_simp
    ring
  have hlog : -2 * satoR2 a2 p q =
      Real.log ((1 + a2 * p) / (1 + q + a2 * p)) := by
    rw [satoR2, harg]
    calc
      -2 * ((1 / 2 : ℝ) * Real.log
        ((1 + q + a2 * p) / (1 + a2 * p))) =
          -Real.log ((1 + q + a2 * p) / (1 + a2 * p)) := by ring
      _ = Real.log (((1 + q + a2 * p) / (1 + a2 * p))⁻¹) :=
        (Real.log_inv _).symm
      _ = Real.log ((1 + a2 * p) / (1 + q + a2 * p)) := by
        congr 1
        field_simp
  rw [hlog, Real.exp_log (div_pos hE hD)]

lemma satoAmplitude_at_endpoint {a2 b p q : ℝ} (ha : 0 < a2)
    (hp : 0 ≤ p) (hq : 0 < q) (hab : a2 * b = 1) :
    satoAmplitude (satoK b p q) (satoR2 a2 p q) = p + b := by
  rw [satoAmplitude, exp_neg_two_satoR2 ha hp hq, satoK]
  have hb : b = 1 / a2 := by field_simp [ha.ne']; nlinarith [hab]
  rw [hb]
  have hE : 1 + a2 * p ≠ 0 := by positivity
  have hD : 1 + q + a2 * p ≠ 0 := by positivity
  field_simp [ha.ne']
  ring

lemma satoCurveArg_at_endpoint {a2 b p q : ℝ} (ha : 0 < a2)
    (hp : 0 ≤ p) (hq : 0 < q) (hab : a2 * b = 1) :
    satoCurveArg (satoK b p q) (b - 1) (satoR2 a2 p q) = 1 + p := by
  rw [satoCurveArg, satoAmplitude_at_endpoint ha hp hq hab]
  ring

lemma satoCurve_at_endpoint {a2 b p q : ℝ} (ha : 0 < a2)
    (hp : 0 ≤ p) (hq : 0 < q) (hab : a2 * b = 1) :
    satoCurve (satoK b p q) (b - 1) (satoR2 a2 p q) = c1 p := by
  rw [satoCurve, satoCurveArg_at_endpoint ha hp hq hab, c1]

lemma satoCurveDeriv_at_endpoint {a2 b p q : ℝ} (ha : 0 < a2)
    (hp : 0 ≤ p) (hq : 0 < q) (hab : a2 * b = 1) :
    satoCurveDeriv (satoK b p q) (b - 1) (satoR2 a2 p q) =
      -satoBeta0 b p := by
  rw [satoCurveDeriv, satoAmplitude_at_endpoint ha hp hq hab,
    satoCurveArg_at_endpoint ha hp hq hab, satoBeta0]
  ring

lemma exp_neg_two_c2 {q : ℝ} (hq : 0 < q) :
    Real.exp (-2 * c2 q) = 1 / (1 + q) := by
  have hq1 : 0 < 1 + q := by positivity
  rw [c2]
  calc
    Real.exp (-2 * ((1 / 2 : ℝ) * Real.log (1 + q))) =
        Real.exp (Real.log ((1 + q)⁻¹)) := by
      congr 1
      rw [Real.log_inv]
      ring
    _ = (1 + q)⁻¹ := Real.exp_log (inv_pos.mpr hq1)
    _ = 1 / (1 + q) := by ring

lemma satoCurveArg_at_c2 {b p q : ℝ} (hq : 0 < q) :
    satoCurveArg (satoK b p q) (b - 1) (c2 q) = 1 + p / (1 + q) := by
  rw [satoCurveArg, satoAmplitude, exp_neg_two_c2 hq, satoK]
  have hq1 : 1 + q ≠ 0 := by positivity
  field_simp
  ring

lemma satoCurveArg_pos_on_interval {a2 b p q r : ℝ} (_ha : 0 < a2)
    (hb : 0 < b) (hp : 0 ≤ p) (hq : 0 < q)
    (hr : r ∈ Icc (satoR2 a2 p q) (c2 q)) :
    0 < satoCurveArg (satoK b p q) (b - 1) r := by
  have hexp : Real.exp (-2 * c2 q) ≤ Real.exp (-2 * r) :=
    Real.exp_le_exp.mpr (by linarith [hr.2])
  have hK := (satoK_pos hb hp hq).le
  have hmul := mul_le_mul_of_nonneg_left hexp hK
  rw [← satoAmplitude] at hmul
  rw [← satoAmplitude] at hmul
  have hbase : 0 < satoCurveArg (satoK b p q) (b - 1) (c2 q) := by
    rw [satoCurveArg_at_c2 hq]
    positivity
  dsimp [satoCurveArg]
  dsimp [satoCurveArg] at hbase
  linarith

lemma satoR2_le_c2 {a2 p q : ℝ} (ha : 0 < a2) (hp : 0 ≤ p) (hq : 0 < q) :
    satoR2 a2 p q ≤ c2 q := by
  have hE : 0 < 1 + a2 * p := by positivity
  have hdiv : q / (1 + a2 * p) ≤ q := by
    rw [div_le_iff₀ hE]
    nlinarith [mul_nonneg ha.le hp]
  have hlog : Real.log (1 + q / (1 + a2 * p)) ≤ Real.log (1 + q) :=
    Real.log_le_log (by positivity) (by linarith)
  dsimp [satoR2, c2]
  linarith

lemma satoBeta0_lt_satoBetaS {a2 b p q : ℝ} (_ha : 0 < a2)
    (ha1 : a2 < 1) (hb : 0 < b) (hp : 0 ≤ p) (hq : 0 < q) :
    satoBeta0 b p < satoBetaS a2 b p q := by
  have hb0 : 0 < satoBeta0 b p := by
    dsimp [satoBeta0]
    positivity
  have hfactor : 1 < 1 + (1 - a2) / q := by
    have : 0 < (1 - a2) / q := div_pos (by linarith) hq
    linarith
  exact lt_mul_of_one_lt_right hb0 hfactor


lemma one_lt_reciprocal_gain {a2 b : ℝ} (ha : 0 < a2) (ha1 : a2 < 1)
    (hab : a2 * b = 1) : 1 < b := by
  have hb : b = 1 / a2 := by
    field_simp [ha.ne']
    nlinarith [hab]
  rw [hb, lt_div_iff₀ ha]
  nlinarith

/-- Strict concavity on precisely the manuscript's Sato interval. -/
lemma strictConcaveOn_satoCurve_interval {a2 b p q : ℝ} (ha : 0 < a2)
    (ha1 : a2 < 1) (hb : 0 < b) (hp : 0 ≤ p) (hq : 0 < q)
    (hab : a2 * b = 1) :
    StrictConcaveOn ℝ (Icc (satoR2 a2 p q) (c2 q))
      (satoCurve (satoK b p q) (b - 1)) := by
  apply strictConcaveOn_satoCurve _ _ (convex_Icc _ _)
  · intro r hr
    exact satoCurveArg_pos_on_interval ha hb hp hq hr
  · have := one_lt_reciprocal_gain ha ha1 hab
    linarith

/-- Strict tangent bound to the right of the Sato endpoint. -/
lemma satoCurve_lt_tangent {a2 b p q r : ℝ} (ha : 0 < a2)
    (ha1 : a2 < 1) (hb : 0 < b) (hp : 0 ≤ p) (hq : 0 < q)
    (hab : a2 * b = 1) (hr : r ∈ Icc (satoR2 a2 p q) (c2 q))
    (hlt : satoR2 a2 p q < r) :
    satoCurve (satoK b p q) (b - 1) r <
      c1 p - satoBeta0 b p * (r - satoR2 a2 p q) := by
  have hpos : 0 < satoCurveArg (satoK b p q) (b - 1) (satoR2 a2 p q) := by
    rw [satoCurveArg_at_endpoint ha hp hq hab]
    positivity
  have hderiv := hasDerivAt_satoCurve (satoK b p q) (b - 1)
    (satoR2 a2 p q) hpos
  have hslope := StrictConcaveOn.slope_lt_of_hasDerivAt
    (strictConcaveOn_satoCurve_interval ha ha1 hb hp hq hab)
    (left_mem_Icc.mpr (satoR2_le_c2 ha hp hq)) hr hlt hderiv
  rw [slope_def_field, satoCurve_at_endpoint ha hp hq hab,
    satoCurveDeriv_at_endpoint ha hp hq hab] at hslope
  have hstep := (div_lt_iff₀ (sub_pos.mpr hlt)).mp hslope
  linarith

/-- Non-strict tangent bound on the full Sato interval. -/
lemma satoCurve_le_tangent {a2 b p q r : ℝ} (ha : 0 < a2)
    (ha1 : a2 < 1) (hb : 0 < b) (hp : 0 ≤ p) (hq : 0 < q)
    (hab : a2 * b = 1) (hr : r ∈ Icc (satoR2 a2 p q) (c2 q)) :
    satoCurve (satoK b p q) (b - 1) r ≤
      c1 p - satoBeta0 b p * (r - satoR2 a2 p q) := by
  rcases eq_or_lt_of_le hr.1 with heq | hlt
  · rw [← heq, satoCurve_at_endpoint ha hp hq hab]
    simp
  · exact (satoCurve_lt_tangent ha ha1 hb hp hq hab hr hlt).le

/-- Source-facing outer-curve hypotheses for an achievable region `C`.  These
are kept as hypotheses so that no statement is made about an arbitrary set
without the classical Sato--Kramer and point-to-point bounds. -/
def SatoOuterInput (C : Set RatePair) (a2 b p q : ℝ) : Prop :=
  (∀ r ∈ C, r.1 ≤ c1 p) ∧
  (∀ r ∈ C, r.2 ≤ c2 q) ∧
  (∀ r ∈ C, satoR2 a2 p q ≤ r.2 →
    r.1 ≤ satoCurve (satoK b p q) (b - 1) r.2)

lemma sato_weighted_upper {C : Set RatePair} {a2 b p q β : ℝ}
    (ha : 0 < a2) (ha1 : a2 < 1) (hb : 0 < b) (hp : 0 ≤ p) (hq : 0 < q)
    (hab : a2 * b = 1) (hinput : SatoOuterInput C a2 b p q)
    (hβ0 : 0 ≤ β) (hβ : β ≤ satoBeta0 b p) {r : RatePair} (hr : r ∈ C) :
    weighted β r ≤ weighted β (satoPoint a2 p q) := by
  rcases le_or_gt r.2 (satoR2 a2 p q) with hlow | hhigh
  · have h1 := hinput.1 r hr
    have hmul := mul_le_mul_of_nonneg_left hlow hβ0
    simp only [weighted, satoPoint]
    linarith
  · have hrI : r.2 ∈ Icc (satoR2 a2 p q) (c2 q) :=
      ⟨hhigh.le, hinput.2.1 r hr⟩
    have hcurve := hinput.2.2 r hr hhigh.le
    have htangent := satoCurve_le_tangent ha ha1 hb hp hq hab hrI
    have hmul : 0 ≤ (satoBeta0 b p - β) * (r.2 - satoR2 a2 p q) :=
      mul_nonneg (sub_nonneg.mpr hβ) (sub_nonneg.mpr hhigh.le)
    simp only [weighted, satoPoint]
    nlinarith

/-- Exact independent Sato-facing weighted support.  Attainment is a separate
Gaussian achievability input (`hpoint`), not inferred from the outer curve. -/
theorem sato_weighted_support {C : Set RatePair} {a2 b p q β : ℝ}
    (ha : 0 < a2) (ha1 : a2 < 1) (hb : 0 < b) (hp : 0 ≤ p) (hq : 0 < q)
    (hab : a2 * b = 1) (hinput : SatoOuterInput C a2 b p q)
    (hpoint : satoPoint a2 p q ∈ C) (hβ0 : 0 ≤ β)
    (hβ : β ≤ satoBeta0 b p) :
    HasWeightedSupport C β (weighted β (satoPoint a2 p q)) := by
  constructor
  · exact ⟨satoPoint a2 p q, hpoint, rfl⟩
  · rintro _ ⟨r, hr, rfl⟩
    exact sato_weighted_upper ha ha1 hb hp hq hab hinput hβ0 hβ hr

/-- For positive settled weights, every maximizing rate pair is the Sato
endpoint. -/
theorem sato_weighted_maximizer_unique {C : Set RatePair} {a2 b p q β : ℝ}
    (ha : 0 < a2) (ha1 : a2 < 1) (hb : 0 < b) (hp : 0 ≤ p) (hq : 0 < q)
    (hab : a2 * b = 1) (hinput : SatoOuterInput C a2 b p q)
    (hβpos : 0 < β) (hβ : β ≤ satoBeta0 b p) {r : RatePair} (hr : r ∈ C)
    (heq : weighted β r = weighted β (satoPoint a2 p q)) :
    r = satoPoint a2 p q := by
  have hr2ub := hinput.2.1 r hr
  have hr1ub := hinput.1 r hr
  by_cases hlow : r.2 < satoR2 a2 p q
  · have hmul : β * r.2 < β * satoR2 a2 p q :=
      mul_lt_mul_of_pos_left hlow hβpos
    simp only [weighted, satoPoint] at heq
    linarith
  · have hlow' : satoR2 a2 p q ≤ r.2 := le_of_not_gt hlow
    have hcurve := hinput.2.2 r hr hlow'
    by_cases hend : r.2 = satoR2 a2 p q
    · rw [hend, satoCurve_at_endpoint ha hp hq hab] at hcurve
      apply Prod.ext
      · simp only [satoPoint]
        simp only [weighted, satoPoint, hend] at heq
        linarith
      · exact hend
    · have hhigh : satoR2 a2 p q < r.2 := lt_of_le_of_ne hlow' (Ne.symm hend)
      have hrI : r.2 ∈ Icc (satoR2 a2 p q) (c2 q) := ⟨hlow', hr2ub⟩
      have htangent := satoCurve_lt_tangent ha ha1 hb hp hq hab hrI hhigh
      have hmul : 0 ≤ (satoBeta0 b p - β) * (r.2 - satoR2 a2 p q) :=
        mul_nonneg (sub_nonneg.mpr hβ) (sub_nonneg.mpr hhigh.le)
      simp only [weighted, satoPoint] at heq
      nlinarith



/-! ## Lower-budget affine penalty -/

/-- Affine contact weight at private power `v`. -/
def contactWeight (a2 b v q : ℝ) : ℝ :=
  (v + b) / (1 + v) * (1 + (1 - a2) / q)

/-- Total equivalent-output variance at a budget. -/
def totalVariance (a2 p q : ℝ) : ℝ := 1 + q + a2 * p

/-- Equivalent-output variance with private power `v`. -/
def cloudVariance (a2 v q : ℝ) : ℝ := 1 + q + a2 * v

/-- Private-layer variance with private power `v`. -/
def privateVariance (a2 v : ℝ) : ℝ := 1 + a2 * v

/-- Gaussian weighted support at a high-budget contact, in nats. -/
def contactValue (a2 b q1 q2 v : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (Real.log (1 + v) + Real.log (totalVariance a2 q1 q2) +
    (contactWeight a2 b v q2 - 1) * Real.log (cloudVariance a2 v q2) -
    contactWeight a2 b v q2 * Real.log (privateVariance a2 v))

/-- First traditional power price. -/
def powerPrice1 (a2 q1 q2 : ℝ) : ℝ :=
  a2 / (2 * totalVariance a2 q1 q2)

/-- Second traditional power price. -/
def powerPrice2 (a2 b q1 q2 v : ℝ) : ℝ :=
  1 / (2 * totalVariance a2 q1 q2) +
    (contactWeight a2 b v q2 - 1) / (2 * cloudVariance a2 v q2)

/-! ## Power-price conversions -/

/-- First normalized price in Costa's equivalent degraded channel. -/
def normalizedLambda1 (a2 b q1 q2 : ℝ) : ℝ :=
  1 / (2 * (q1 + b + q2 / a2))

/-- Second normalized price, pricing `P₂' = P₂/a²`, not `P₂`. -/
def normalizedLambda2 (a2 b q1 q2 v : ℝ) : ℝ :=
  1 / (2 * (q1 + b + q2 / a2)) +
    (contactWeight a2 b v q2 - 1) / (2 * (v + b + q2 / a2))

lemma totalVariance_degraded {a2 b q1 q2 : ℝ} (ha : 0 < a2)
    (hab : a2 * b = 1) :
    totalVariance a2 q1 q2 = a2 * (q1 + b + q2 / a2) := by
  have hb : b = 1 / a2 := by
    field_simp [ha.ne']
    nlinarith [hab]
  rw [totalVariance, hb]
  field_simp [ha.ne']
  ring

lemma cloudVariance_degraded {a2 b v q2 : ℝ} (ha : 0 < a2)
    (hab : a2 * b = 1) :
    cloudVariance a2 v q2 = a2 * (v + b + q2 / a2) := by
  have hb : b = 1 / a2 := by
    field_simp [ha.ne']
    nlinarith [hab]
  rw [cloudVariance, hb]
  field_simp [ha.ne']
  ring

lemma contactWeight_degraded {a2 b v q2 : ℝ} (ha : 0 < a2) (hq : 0 < q2)
    (hab : a2 * b = 1) :
    contactWeight a2 b v q2 =
      (v + b) / (1 + v) * (1 + (b - 1) / (q2 / a2)) := by
  have hb : b = 1 / a2 := by
    field_simp [ha.ne']
    nlinarith [hab]
  rw [contactWeight, hb]
  field_simp [ha.ne', hq.ne']

lemma powerPrice1_eq_normalizedLambda1 {a2 b q1 q2 : ℝ}
    (ha : 0 < a2) (hq1 : 0 ≤ q1) (hq2 : 0 < q2) (hab : a2 * b = 1) :
    normalizedLambda1 a2 b q1 q2 = powerPrice1 a2 q1 q2 := by
  have hden := totalVariance_degraded (q1 := q1) (q2 := q2) ha hab
  have hA : 0 < totalVariance a2 q1 q2 := by
    dsimp [totalVariance]
    positivity
  have hdeg : 0 < q1 + b + q2 / a2 := by
    have hab' : 0 < a2 * b := by rw [hab]; norm_num
    have hb : 0 < b := (mul_pos_iff_of_pos_left ha).mp hab'
    positivity
  rw [normalizedLambda1, powerPrice1, hden]
  have ha2 : a2 ≠ 0 := ha.ne'
  have hdeg0 : q1 + b + q2 / a2 ≠ 0 := hdeg.ne'
  field_simp

lemma normalizedLambda2_div_eq_powerPrice2 {a2 b q1 q2 v : ℝ}
    (ha : 0 < a2) (hq1 : 0 ≤ q1) (hv : 0 ≤ v) (hq2 : 0 < q2)
    (hab : a2 * b = 1) :
    normalizedLambda2 a2 b q1 q2 v / a2 = powerPrice2 a2 b q1 q2 v := by
  have hA : 0 < totalVariance a2 q1 q2 := by
    dsimp [totalVariance]
    positivity
  have hB : 0 < cloudVariance a2 v q2 := by
    dsimp [cloudVariance]
    positivity
  have hDA : q1 + b + q2 / a2 ≠ 0 := by
    have hb : 0 < b := by
      have : 0 < a2 * b := by rw [hab]; norm_num
      exact (mul_pos_iff_of_pos_left ha).mp this
    positivity
  have hDB : v + b + q2 / a2 ≠ 0 := by
    have hb : 0 < b := by
      have : 0 < a2 * b := by rw [hab]; norm_num
      exact (mul_pos_iff_of_pos_left ha).mp this
    positivity
  have hdenA := totalVariance_degraded (q1 := q1) (q2 := q2) ha hab
  have hdenB := cloudVariance_degraded (a2 := a2) (b := b) (v := v) (q2 := q2) ha hab
  rw [normalizedLambda2, powerPrice2, add_div, hdenA, hdenB]
  field_simp [ha.ne', hDA, hDB]

lemma normalized_prices_traditional_conversion {a2 b q1 q2 v p1 p2 : ℝ}
    (ha : 0 < a2) (hq1 : 0 ≤ q1) (hv : 0 ≤ v) (hq2 : 0 < q2)
    (hab : a2 * b = 1) :
    normalizedLambda1 a2 b q1 q2 * (q1 - p1) +
      normalizedLambda2 a2 b q1 q2 v * ((q2 - p2) / a2) =
    powerPrice1 a2 q1 q2 * (q1 - p1) +
      powerPrice2 a2 b q1 q2 v * (q2 - p2) := by
  rw [powerPrice1_eq_normalizedLambda1 ha hq1 hq2 hab]
  have h2 := normalizedLambda2_div_eq_powerPrice2
    (a2 := a2) (b := b) (q1 := q1) (q2 := q2) (v := v) ha hq1 hv hq2 hab
  rw [← h2]
  field_simp [ha.ne']

/-- `h(x)=(x-1-log x)/2`, the scalar Gaussian output-variance penalty. -/
def budgetH (x : ℝ) : ℝ := (1 / 2 : ℝ) * (x - 1 - Real.log x)

lemma budgetH_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ budgetH x := by
  have hlog := Real.log_le_sub_one_of_pos hx
  dsimp [budgetH]
  linarith

lemma budgetH_pos {x : ℝ} (hx : 0 < x) (hx1 : x ≠ 1) : 0 < budgetH x := by
  have hlog := Real.log_lt_sub_one_of_pos hx hx1
  dsimp [budgetH]
  linarith


lemma strictConvexOn_budgetH : StrictConvexOn ℝ (Ioi 0) budgetH := by
  refine ⟨convex_Ioi 0, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have hlog := strictConcaveOn_log_Ioi.2 hx hy hxy ha hb hab
  simp only [smul_eq_mul] at hlog ⊢
  dsimp [budgetH]
  nlinarith

/-- Strict two-point inequality for the scalar output penalty. -/
lemma budgetH_chord_gap {x τ : ℝ} (hx : 0 < x) (hx1 : x ≠ 1)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    budgetH (τ + (1 - τ) * x) < (1 - τ) * budgetH x := by
  have h := strictConvexOn_budgetH.2 (show (1 : ℝ) ∈ Ioi 0 by norm_num)
    hx (Ne.symm hx1) hτ0 (sub_pos.mpr hτ1) (by ring)
  have hone : budgetH 1 = 0 := by norm_num [budgetH]
  simpa only [smul_eq_mul, mul_one, hone, mul_zero, add_zero, zero_add] using h

/-- The manuscript's `δ_{Q|P}` after removing irrelevant blocklength factors. -/
def outputPenalty (AQ AP : ℝ) : ℝ := budgetH (AP / AQ)

lemma outputPenalty_eq (AQ AP : ℝ) (hAQ : AQ ≠ 0) (hAP : AP ≠ 0) :
    outputPenalty AQ AP =
      (1 / 2 : ℝ) * (Real.log (AQ / AP) + AP / AQ - 1) := by
  rw [outputPenalty, budgetH, Real.log_div hAP hAQ, Real.log_div hAQ hAP]
  ring

lemma outputPenalty_nonneg {AQ AP : ℝ} (hAQ : 0 < AQ) (hAP : 0 < AP) :
    0 ≤ outputPenalty AQ AP := by
  exact budgetH_nonneg (div_pos hAP hAQ)

lemma outputPenalty_pos {AQ AP : ℝ} (hAQ : 0 < AQ) (hAP : 0 < AP)
    (hne : AP ≠ AQ) : 0 < outputPenalty AQ AP := by
  apply budgetH_pos (div_pos hAP hAQ)
  exact fun h => hne ((div_eq_one_iff_eq hAQ.ne').mp h)

/-- The positive strict gap behind the manuscript's two-point chord
obstruction: `δ_τ < (1-τ) δ_E`. -/
lemma outputPenalty_chord_gap {AQ AE τ : ℝ} (hAQ : 0 < AQ) (hAE : 0 < AE)
    (hne : AE ≠ AQ) (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    outputPenalty AQ (τ * AQ + (1 - τ) * AE) <
      (1 - τ) * outputPenalty AQ AE := by
  have hx : 0 < AE / AQ := div_pos hAE hAQ
  have hx1 : AE / AQ ≠ 1 := fun h => hne ((div_eq_one_iff_eq hAQ.ne').mp h)
  have hgap := budgetH_chord_gap hx hx1 hτ0 hτ1
  change budgetH ((τ * AQ + (1 - τ) * AE) / AQ) <
    (1 - τ) * budgetH (AE / AQ)
  have hid : (τ * AQ + (1 - τ) * AE) / AQ = τ + (1 - τ) * (AE / AQ) := by
    field_simp
  rw [hid]
  exact hgap

/-- The output penalty decreases as the actual second moment increases toward
its high-budget maximizer. -/
lemma outputPenalty_anti {AQ s t : ℝ} (hAQ : 0 < AQ) (hs : 0 < s)
    (hst : s ≤ t) (ht : t ≤ AQ) :
    outputPenalty AQ t ≤ outputPenalty AQ s := by
  have ht0 : 0 < t := hs.trans_le hst
  have hratio : 0 < s / t := div_pos hs ht0
  have hlog := Real.log_le_sub_one_of_pos hratio
  have hlogs : Real.log (s / t) = Real.log s - Real.log t :=
    Real.log_div hs.ne' ht0.ne'
  have hlogt : Real.log (t / s) = Real.log t - Real.log s :=
    Real.log_div ht0.ne' hs.ne'
  have hscale : (t - s) / AQ ≤ (t - s) / t :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr hst) ht0 ht
  have hid : 1 - s / t = (t - s) / t := by
    field_simp
  have hdelta : outputPenalty AQ s - outputPenalty AQ t =
      (1 / 2 : ℝ) * ((s - t) / AQ + Real.log (t / s)) := by
    rw [outputPenalty_eq AQ s hAQ.ne' hs.ne',
      outputPenalty_eq AQ t hAQ.ne' ht0.ne', hlogt,
      Real.log_div hAQ.ne' hs.ne', Real.log_div hAQ.ne' ht0.ne']
    ring
  have hlog' : 1 - s / t ≤ Real.log (t / s) := by
    rw [hlogt]
    rw [hlogs] at hlog
    linarith
  have hscaled : (t - s) / AQ ≤ Real.log (t / s) := by
    calc
      (t - s) / AQ ≤ (t - s) / t := hscale
      _ = 1 - s / t := hid.symm
      _ ≤ Real.log (t / s) := hlog'
  have hsum : 0 ≤ (s - t) / AQ + Real.log (t / s) := by
    have hid2 : (s - t) / AQ = -((t - s) / AQ) := by ring
    rw [hid2]
    linarith
  have hdiff : 0 ≤ outputPenalty AQ s - outputPenalty AQ t := by
    rw [hdelta]
    positivity
  linarith

/-- Exact priced-deficit input for the lower-budget argument.  `s` is the
actual equivalent-output second moment.  This packages only the companion
high-contact calculation and Gaussian maximum-entropy comparison. -/
def LowerBudgetAffineInput (C : Set RatePair) (a2 b q1 q2 v p1 p2 : ℝ) : Prop :=
  ∀ r ∈ C, ∃ s : ℝ, 0 < s ∧ s ≤ totalVariance a2 p1 p2 ∧
    weighted (contactWeight a2 b v q2) r ≤
      contactValue a2 b q1 q2 v -
      powerPrice1 a2 q1 q2 * (q1 - p1) -
      powerPrice2 a2 b q1 q2 v * (q2 - p2) -
      outputPenalty (totalVariance a2 q1 q2) s

/-- Sharpened lower-budget affine outer bound.  The new step is the proved
monotonicity of `outputPenalty`, not an additional source assumption. -/
theorem lower_budget_affine_outer {C : Set RatePair}
    {a2 b q1 q2 v p1 p2 : ℝ}
    (hAQ : 0 < totalVariance a2 q1 q2)
    (hbudget : totalVariance a2 p1 p2 ≤ totalVariance a2 q1 q2)
    (hinput : LowerBudgetAffineInput C a2 b q1 q2 v p1 p2)
    {r : RatePair} (hr : r ∈ C) :
    weighted (contactWeight a2 b v q2) r ≤
      contactValue a2 b q1 q2 v -
      powerPrice1 a2 q1 q2 * (q1 - p1) -
      powerPrice2 a2 b q1 q2 v * (q2 - p2) -
      outputPenalty (totalVariance a2 q1 q2) (totalVariance a2 p1 p2) := by
  rcases hinput r hr with ⟨s, hs, hsP, hbound⟩
  have hmono := outputPenalty_anti hAQ hs hsP hbudget
  linarith

/-- The unsharpened affine bound, obtained by dropping the certified
nonnegative output penalty. -/
theorem lower_budget_affine_outer_without_delta {C : Set RatePair}
    {a2 b q1 q2 v p1 p2 : ℝ}
    (hAP : 0 < totalVariance a2 p1 p2)
    (hAQ : 0 < totalVariance a2 q1 q2)
    (hbudget : totalVariance a2 p1 p2 ≤ totalVariance a2 q1 q2)
    (hinput : LowerBudgetAffineInput C a2 b q1 q2 v p1 p2)
    {r : RatePair} (hr : r ∈ C) :
    weighted (contactWeight a2 b v q2) r ≤
      contactValue a2 b q1 q2 v -
      powerPrice1 a2 q1 q2 * (q1 - p1) -
      powerPrice2 a2 b q1 q2 v * (q2 - p2) := by
  have h := lower_budget_affine_outer hAQ hbudget hinput hr
  have hδ := outputPenalty_nonneg hAQ hAP
  linarith

/-! ## Two-mode power control -/

/-- Standard two-mode power-control achievability interface.  Componentwise
budget domination permits the corresponding convex combination of rates. -/
def TwoModeTimeSharing (C : Budget → Set RatePair) : Prop :=
  ∀ (Q E P : Budget) (τ : ℝ) (rQ rE : RatePair),
    0 ≤ τ → τ ≤ 1 → rQ ∈ C Q → rE ∈ C E →
    τ • Q + (1 - τ) • E ≤ P →
    τ • rQ + (1 - τ) • rE ∈ C P

lemma weighted_affine (β τ : ℝ) (rQ rE : RatePair) :
    weighted β (τ • rQ + (1 - τ) • rE) =
      τ * weighted β rQ + (1 - τ) * weighted β rE := by
  simp [weighted]
  ring

/-- Any certified two-mode mixture gives the weighted-sum inner bound. -/
theorem two_mode_power_control_inner {C : Budget → Set RatePair}
    (hts : TwoModeTimeSharing C) {Q E P : Budget} {τ β wQ wE : ℝ}
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    {rQ rE : RatePair} (hrQ : rQ ∈ C Q) (hrE : rE ∈ C E)
    (hQ : wQ ≤ weighted β rQ) (hE : wE ≤ weighted β rE)
    (hbudget : τ • Q + (1 - τ) • E ≤ P) :
    ∃ r ∈ C P, τ * wQ + (1 - τ) * wE ≤ weighted β r := by
  refine ⟨τ • rQ + (1 - τ) • rE, hts Q E P τ rQ rE hτ0 hτ1 hrQ hrE hbudget, ?_⟩
  rw [weighted_affine]
  have hQ' := mul_le_mul_of_nonneg_left hQ hτ0
  have hE' := mul_le_mul_of_nonneg_left hE (sub_nonneg.mpr hτ1)
  linarith

/-- The high-budget/user-1-alone chord from the manuscript. -/
theorem high_off_power_control_inner {C : Budget → Set RatePair}
    (hts : TwoModeTimeSharing C) {p q2 p2 τ β wQ : ℝ}
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) {rQ : RatePair}
    (hrQ : rQ ∈ C (p, q2)) (hQ : wQ ≤ weighted β rQ)
    (hoff : (c1 p, 0) ∈ C (p, 0)) (hτq : τ * q2 = p2) :
    ∃ r ∈ C (p, p2), τ * wQ + (1 - τ) * c1 p ≤ weighted β r := by
  have hb : τ • ((p, q2) : Budget) + (1 - τ) • ((p, 0) : Budget) = (p, p2) := by
    apply Prod.ext
    · simp
      ring
    · simpa using hτq
  have hzero : c1 p ≤ weighted β (c1 p, 0) := by
    simp [weighted]
  have hbudget : τ • ((p, q2) : Budget) + (1 - τ) • ((p, 0) : Budget) ≤ (p, p2) :=
    hb.le
  simpa [add_mul, mul_add, add_assoc] using
    (two_mode_power_control_inner hts hτ0 hτ1 hrQ hoff hQ hzero hbudget)


/-! ## The concrete Costa example -/

/-- The Costa-contact data needed by the ray argument.  The middle conjunct is
the individual-contact conclusion to be supplied by the residual certificate;
it is deliberately not assumed as a global capacity-region formula. -/
def CostaContactInput (C : Set RatePair) (a2 p q βc : ℝ) : Prop :=
  costaPoint a2 p q ∈ C ∧
  (∀ r ∈ C, weighted βc r ≤ weighted βc (costaPoint a2 p q)) ∧
  (∀ r ∈ C, r.2 ≤ c2 q)

lemma costa_support_of_contact {C : Set RatePair} {a2 p q βc : ℝ}
    (h : CostaContactInput C a2 p q βc) :
    HasWeightedSupport C βc (weighted βc (costaPoint a2 p q)) := by
  constructor
  · exact ⟨costaPoint a2 p q, h.1, rfl⟩
  · rintro _ ⟨r, hr, rfl⟩
    exact h.2.1 r hr

lemma costa_ray_of_contactInput {C : Set RatePair} {a2 p q βc β : ℝ}
    (h : CostaContactInput C a2 p q βc) (hβ : βc ≤ β) :
    HasWeightedSupport C β (weighted β (costaPoint a2 p q)) :=
  costa_endpoint_ray hβ h.1 h.2.1 h.2.2

/-- The checked Costa contact weight in the numerical example. -/
lemma costa_example_weight : contactWeight (1 / 2 : ℝ) 2 0 (65 / 2 : ℝ) =
    132 / 65 := by
  norm_num [contactWeight]

/-- Exact logarithmic coordinates of the numerical Costa point. -/
lemma costa_example_point :
    costaPoint (1 / 2 : ℝ) (1 / 5 : ℝ) (65 / 2 : ℝ) =
      ((1 / 2 : ℝ) * Real.log (336 / 335),
        (1 / 2 : ℝ) * Real.log (67 / 2)) := by
  norm_num [costaPoint, costaR1, c2]

/-- The rational arithmetic for the example's intermediate residual test. -/
lemma costa_example_F8 :
    let A : ℝ := 1
    let N : ℝ := 1
    let Q : ℝ := 65
    let θ : ℝ := 65 / 132
    let B : ℝ := 4 * N * (1 - θ) - 67
    4 * (8 : ℝ) ^ 2 + B * 8 + 4 * A * Q = -124 / 33 := by
  norm_num

/-- Conditional exact support formula on the example's endpoint ray. The
physical `CostaContactInput` remains an explicit hypothesis; no old or improved
full-region threshold, and no unconditional capacity evaluation, is used. -/
theorem costa_example_support_ray {C : Set RatePair} {β : ℝ}
    (h : CostaContactInput C (1 / 2 : ℝ) (1 / 5 : ℝ) (65 / 2 : ℝ) (132 / 65))
    (hβ : 132 / 65 ≤ β) :
    HasWeightedSupport C β
      ((1 / 2 : ℝ) * Real.log (336 / 335) +
        β * ((1 / 2 : ℝ) * Real.log (67 / 2))) := by
  have hr := costa_ray_of_contactInput h hβ
  rw [costa_example_point] at hr
  simpa [weighted] using hr


end GaussianZ.Extensions

#print axioms GaussianZ.Support.costa_endpoint_ray
#print axioms GaussianZ.Support.sato_endpoint_ray
#print axioms GaussianZ.Support.contactWeightedValue_log_expansion
#print axioms GaussianZ.Support.contactWeight_strictAntiOn
#print axioms GaussianZ.Support.hasDerivAt_contact_weightedRate
#print axioms GaussianZ.Extensions.sato_weighted_support
#print axioms GaussianZ.Extensions.lower_budget_affine_outer
#print axioms GaussianZ.Extensions.two_mode_power_control_inner
#print axioms GaussianZ.Extensions.costa_example_support_ray
#print axioms GaussianZ.Extensions.outputPenalty_chord_gap
