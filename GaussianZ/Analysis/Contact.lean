import Mathlib

/-!
# Gaussian contact parameters and exact priced deficit

This file imports only Mathlib. The scalar definitions are reviewed from
frozen `gaussian_z_power_envelope.tex` (SHA-256
`8f6bf920e1ca4075fd8d6f76c15f76cb84655f5942a3a724d4beda7bb0627b4a`),
equations `eq:supportrates`, `eq:betak`, `eq:prices`, `eq:WG`, and
`prop:deficit`.

The last part is deliberately an *algebraic consequence of four explicitly
supplied Gaussian cross-entropy identities*. It does not claim to construct
the output measures or to prove their differential-entropy/KL finiteness.
The actual scalar Gaussian cross-entropy theorem is available in the earlier
checked artifact `smxg1c8n7/m4/GaussianCrossEntropy.lean`. This module does
not claim the full vector conditional measure identity or its finiteness.
-/

namespace GaussianZ.Contact

noncomputable section

open scoped BigOperators

/-- Costa's normalized second-input power `normalizedPower=P₂/a²`. -/
def normalizedPower (a P₂ : ℝ) : ℝ := P₂ / a ^ 2

/-- The extra degraded-channel noise `N₂=a⁻²-1`. -/
def extraNoise (a : ℝ) : ℝ := 1 / a ^ 2 - 1

/-- The traditional Sato--Costa contact weight, frozen `eq:betak`. -/
def weight (a P₂ v : ℝ) : ℝ :=
  ((1 + a ^ 2 * v) * (P₂ + 1 - a ^ 2)) /
    (a ^ 2 * (1 + v) * P₂)

/-- The same contact weight in the normalized degraded coordinates. -/
def degradedWeight (a P₂ v : ℝ) : ℝ :=
  ((v + 1 / a ^ 2) / (1 + v)) *
    (1 + extraNoise a / normalizedPower a P₂)

/-- Frozen normalized first power price: `2λ₁=1/T`. -/
def price1 (a P₁ P₂ : ℝ) : ℝ :=
  1 / (2 * (P₁ + 1 / a ^ 2 + normalizedPower a P₂))

/-- Frozen normalized second power price, pricing `normalizedPower=P₂/a²`. -/
def price2 (a P₁ P₂ v : ℝ) : ℝ :=
  1 / (2 * (P₁ + 1 / a ^ 2 + normalizedPower a P₂)) +
    (weight a P₂ v - 1) / (2 * (v + 1 / a ^ 2 + normalizedPower a P₂))

/-- First Gaussian-superposition support rate, frozen `eq:supportrates`. -/
def rate1 (a P₁ P₂ v : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log
    (((1 + v) * (1 + P₂ + a ^ 2 * P₁)) /
      (1 + P₂ + a ^ 2 * v))

/-- Second Gaussian-superposition support rate, frozen `eq:supportrates`. -/
def rate2 (a P₂ v : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log
    ((1 + P₂ + a ^ 2 * v) / (1 + a ^ 2 * v))

/-- The exact normalized Gaussian support value `W_G`, frozen `eq:WG`. -/
def gaussianSupport (a P₁ P₂ v : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (Real.log (P₁ + 1 / a ^ 2 + normalizedPower a P₂) +
      (weight a P₂ v - 1) *
        Real.log (v + 1 / a ^ 2 + normalizedPower a P₂) +
      Real.log (1 + v) -
      weight a P₂ v * Real.log (v + 1 / a ^ 2))

/-- Scalar priced value of the physical Gaussian contact. -/
def gaussianPricedValue (a P₁ P₂ v : ℝ) : ℝ :=
  gaussianSupport a P₁ P₂ v - price1 a P₁ P₂ * P₁ - price2 a P₁ P₂ v * normalizedPower a P₂

/-- Frozen threshold in normalized degraded coordinates. -/
def normalizedThreshold (a P₁ P₂ : ℝ) : Prop :=
  normalizedPower a P₂ ≥ 63 * (P₁ + 1) + 7 * extraNoise a

/-- Frozen threshold exactly as printed in `eq:threshold`. -/
def traditionalThreshold (a P₁ P₂ : ℝ) : Prop :=
  P₂ ≥ 7 + 56 * a ^ 2 + 63 * a ^ 2 * P₁

/-- The traditional and normalized thresholds are algebraically identical for
nonzero cross-gain. -/
theorem normalizedThreshold_iff_traditional {a P₁ P₂ : ℝ} (ha : a ≠ 0) :
    normalizedThreshold a P₁ P₂ ↔ traditionalThreshold a P₁ P₂ := by
  have hb : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have hid : (63 * (P₁ + 1) + 7 * (1 / a ^ 2 - 1)) * a ^ 2 =
      63 * a ^ 2 * P₁ + 56 * a ^ 2 + 7 := by
    field_simp [ha]
    ring
  unfold normalizedThreshold traditionalThreshold normalizedPower extraNoise
  constructor
  · intro h
    have h' := (le_div_iff₀ hb).mp h
    rw [hid] at h'
    nlinarith
  · intro h
    apply (le_div_iff₀ hb).mpr
    rw [hid]
    nlinarith

/-- Differential entropy of `γ_{sI_n}` in nats. This expression is valid for
`s>0`; positivity is kept at the use sites rather than hidden in the definition. -/
def entropy (n s : ℝ) : ℝ :=
  (n / 2) * (Real.log (2 * Real.pi) + 1 + Real.log s)

lemma normalizedPower_pos {a P₂ : ℝ} (ha : 0 < a) (hP₂ : 0 < P₂) : 0 < normalizedPower a P₂ :=
  div_pos hP₂ (sq_pos_of_pos ha)

lemma extraNoise_pos {a : ℝ} (ha : 0 < a) (ha1 : a < 1) : 0 < extraNoise a := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
  have ha2lt : a ^ 2 < 1 := by nlinarith [sq_pos_of_pos ha]
  have hb : 1 < 1 / a ^ 2 := by
    rw [lt_div_iff₀ ha2]
    nlinarith
  exact sub_pos.mpr hb

lemma weight_eq_degradedWeight {a P₂ v : ℝ}
    (ha : a ≠ 0) (hP₂ : P₂ ≠ 0) (hv : 1 + v ≠ 0) :
    weight a P₂ v = degradedWeight a P₂ v := by
  unfold weight degradedWeight normalizedPower extraNoise
  field_simp
  ring

/-- Frozen first identity in `eq:contactidentities`. -/
theorem weight_sub_one {a P₂ v : ℝ}
    (ha : a ≠ 0) (hP₂ : P₂ ≠ 0) (hv : 1 + v ≠ 0) :
    weight a P₂ v - 1 =
      extraNoise a * (v + 1 / a ^ 2 + normalizedPower a P₂) / ((1 + v) * normalizedPower a P₂) := by
  rw [weight_eq_degradedWeight ha hP₂ hv]
  unfold degradedWeight normalizedPower extraNoise
  field_simp
  ring

/-- Frozen second identity in `eq:contactidentities`. -/
theorem weight_precision_identity {a P₂ v : ℝ}
    (ha : a ≠ 0) (hP₂ : P₂ ≠ 0) (hv : 1 + v ≠ 0)
    (hV : v + 1 / a ^ 2 ≠ 0)
    (hB : v + 1 / a ^ 2 + normalizedPower a P₂ ≠ 0) :
    weight a P₂ v / (v + 1 / a ^ 2) =
      1 / (1 + v) +
        (weight a P₂ v - 1) / (v + 1 / a ^ 2 + normalizedPower a P₂) := by
  have hnormalizedPower : normalizedPower a P₂ ≠ 0 := div_ne_zero hP₂ (pow_ne_zero 2 ha)
  have hβV : weight a P₂ v / (v + 1 / a ^ 2) =
      (1 + extraNoise a / normalizedPower a P₂) / (1 + v) := by
    rw [weight_eq_degradedWeight ha hP₂ hv]
    unfold degradedWeight
    calc
      ((v + 1 / a ^ 2) / (1 + v) * (1 + extraNoise a / normalizedPower a P₂)) /
          (v + 1 / a ^ 2) =
          ((v + 1 / a ^ 2) / (v + 1 / a ^ 2)) *
            ((1 + extraNoise a / normalizedPower a P₂) / (1 + v)) := by ring
      _ = (1 + extraNoise a / normalizedPower a P₂) / (1 + v) := by rw [div_self hV, one_mul]
  have hβB : (weight a P₂ v - 1) /
      (v + 1 / a ^ 2 + normalizedPower a P₂) = extraNoise a / ((1 + v) * normalizedPower a P₂) := by
    rw [weight_sub_one ha hP₂ hv]
    calc
      extraNoise a * (v + 1 / a ^ 2 + normalizedPower a P₂) / ((1 + v) * normalizedPower a P₂) /
          (v + 1 / a ^ 2 + normalizedPower a P₂) =
          ((v + 1 / a ^ 2 + normalizedPower a P₂) /
            (v + 1 / a ^ 2 + normalizedPower a P₂)) * (extraNoise a / ((1 + v) * normalizedPower a P₂)) := by ring
      _ = extraNoise a / ((1 + v) * normalizedPower a P₂) := by rw [div_self hB, one_mul]
  rw [hβV, hβB, add_div, div_div]
  ring

lemma one_lt_weight {a P₂ v : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hP₂ : 0 < P₂) (hv : 0 ≤ v) :
    1 < weight a P₂ v := by
  have hextraNoise := extraNoise_pos ha ha1
  have hnormalizedPower := normalizedPower_pos ha hP₂
  rw [← sub_pos, weight_sub_one ha.ne' hP₂.ne' (by positivity)]
  exact div_pos (mul_pos hextraNoise (by positivity)) (by positivity)

lemma price1_pos {a P₁ P₂ : ℝ}
    (ha : 0 < a) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) :
    0 < price1 a P₁ P₂ := by
  have hb : 0 < 1 / a ^ 2 := one_div_pos.mpr (sq_pos_of_pos ha)
  have hnormalizedPower := normalizedPower_pos ha hP₂
  unfold price1
  positivity

lemma price2_pos {a P₁ P₂ v : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂)
    (hv : 0 ≤ v) : 0 < price2 a P₁ P₂ v := by
  have hb : 0 < 1 / a ^ 2 := one_div_pos.mpr (sq_pos_of_pos ha)
  have hnormalizedPower := normalizedPower_pos ha hP₂
  have hβ := one_lt_weight ha ha1 hP₂ hv
  have hlambdaFirst := price1_pos ha hP₁ hP₂
  unfold price2 price1 at *
  have hsecond : 0 ≤ (weight a P₂ v - 1) /
      (2 * (v + 1 / a ^ 2 + normalizedPower a P₂)) := by positivity
  linarith

lemma rate1_eq_normalized {a P₁ P₂ v : ℝ}
    (ha : a ≠ 0) (hP₂ : P₂ ≠ 0) (hv : 1 + v ≠ 0)
    (hT : P₁ + 1 / a ^ 2 + normalizedPower a P₂ ≠ 0)
    (hB : v + 1 / a ^ 2 + normalizedPower a P₂ ≠ 0) :
    rate1 a P₁ P₂ v =
      (1 / 2 : ℝ) * Real.log
        (((1 + v) * (P₁ + 1 / a ^ 2 + normalizedPower a P₂)) /
          (v + 1 / a ^ 2 + normalizedPower a P₂)) := by
  unfold rate1
  congr 2
  unfold normalizedPower
  field_simp
  ring

lemma rate2_eq_normalized {a P₂ v : ℝ}
    (ha : a ≠ 0) (hP₂ : P₂ ≠ 0)
    (hB : v + 1 / a ^ 2 + normalizedPower a P₂ ≠ 0)
    (hV : v + 1 / a ^ 2 ≠ 0) :
    rate2 a P₂ v =
      (1 / 2 : ℝ) * Real.log
        ((v + 1 / a ^ 2 + normalizedPower a P₂) / (v + 1 / a ^ 2)) := by
  unfold rate2
  congr 2
  unfold normalizedPower
  field_simp
  ring

/-- Exact unpriced Gaussian identity: no additional constant or sign term. -/
theorem weighted_rate_eq_gaussianSupport {a P₁ P₂ v : ℝ}
    (ha : 0 < a) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hv : 0 ≤ v) :
    rate1 a P₁ P₂ v + weight a P₂ v * rate2 a P₂ v =
      gaussianSupport a P₁ P₂ v := by
  have hnormalizedPower := normalizedPower_pos ha hP₂
  have hb : 0 < 1 / a ^ 2 := one_div_pos.mpr (sq_pos_of_pos ha)
  have hT : P₁ + 1 / a ^ 2 + normalizedPower a P₂ ≠ 0 := by positivity
  have hB : v + 1 / a ^ 2 + normalizedPower a P₂ ≠ 0 := by positivity
  have hV : v + 1 / a ^ 2 ≠ 0 := by positivity
  have hA : 1 + v ≠ 0 := by positivity
  rw [rate1_eq_normalized ha.ne' hP₂.ne' hA hT hB,
    rate2_eq_normalized ha.ne' hP₂.ne' hB hV]
  unfold gaussianSupport
  rw [Real.log_div (mul_ne_zero hA hT) hB, Real.log_mul hA hT,
    Real.log_div hB hV]
  ring

/-- The Gaussian entropy expression in `eq:Hdef` is exactly `n W_G`, including
all `log(2πe)` constants and the `-h(γ_{I_n})` term. -/
theorem entropy_combination {a P₁ P₂ v n : ℝ} :
    entropy n (P₁ + 1 / a ^ 2 + normalizedPower a P₂) +
        (weight a P₂ v - 1) *
          entropy n (v + 1 / a ^ 2 + normalizedPower a P₂) +
        entropy n (1 + v) -
        weight a P₂ v * entropy n (v + 1 / a ^ 2) -
        entropy n 1 = n * gaussianSupport a P₁ P₂ v := by
  simp only [entropy, gaussianSupport, Real.log_one, add_zero]
  ring

/-- The residual appearing statewise in frozen `eq:gammadef`; here the first
three arguments after `β` are the already `U`-averaged finite KL divergences. -/
def residual (β D₁ D₂ Dhat : ℝ) : ℝ :=
  D₁ + (β - 1) * D₂ - β * Dhat

/--
Exact priced-deficit algebra. The variables `h0,h2,h1,hh` are respectively
`h(Y₂')`, `h(Y₂'|U)`, `h(Y₁|U)`, and `h(Ŷ₁|U)`. The hypotheses `h0_ce`,
`h2_ce`, `h1_ce`, and `hh_ce` are precisely the four Gaussian cross-entropy
identities, with total block powers `p₁,p₂` and conditional centered power
`r=E‖X₁-m_U‖²`. No residual nonnegativity or desired final bound is assumed.
-/
theorem exact_priced_deficit_of_crossEntropy
    {a P₁ P₂ v β n p₁ p₂ r : ℝ}
    {h0 h2 h1 hh D0 D1 D2 Dhat : ℝ}
    (ha : 0 < a) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hv : 0 ≤ v)
    (hβ : β = weight a P₂ v)
    (h0_ce : h0 =
      entropy n (P₁ + 1 / a ^ 2 + normalizedPower a P₂) +
        (p₁ + p₂ - n * (P₁ + normalizedPower a P₂)) /
          (2 * (P₁ + 1 / a ^ 2 + normalizedPower a P₂)) - D0)
    (h2_ce : h2 =
      entropy n (v + 1 / a ^ 2 + normalizedPower a P₂) +
        (r + p₂ - n * (v + normalizedPower a P₂)) /
          (2 * (v + 1 / a ^ 2 + normalizedPower a P₂)) - D2)
    (h1_ce : h1 = entropy n (1 + v) +
        (r - n * v) / (2 * (1 + v)) - D1)
    (hh_ce : hh = entropy n (v + 1 / a ^ 2) +
        (r - n * v) / (2 * (v + 1 / a ^ 2)) - Dhat) :
    h0 + (β - 1) * h2 + h1 - β * hh - entropy n 1 -
        price1 a P₁ P₂ * p₁ - price2 a P₁ P₂ v * p₂ -
        n * gaussianPricedValue a P₁ P₂ v =
      -D0 - residual β D1 D2 Dhat := by
  have hb : 0 < 1 / a ^ 2 := one_div_pos.mpr (sq_pos_of_pos ha)
  have hnormalizedPower := normalizedPower_pos ha hP₂
  have hT : 0 < P₁ + 1 / a ^ 2 + normalizedPower a P₂ := by positivity
  have hB : 0 < v + 1 / a ^ 2 + normalizedPower a P₂ := by positivity
  have hV : 0 < v + 1 / a ^ 2 := by positivity
  have hA : 0 < 1 + v := by linarith
  have hprec := weight_precision_identity ha.ne' hP₂.ne' hA.ne' hV.ne' hB.ne'
  subst β
  have hprice1 : 1 / (2 * (P₁ + 1 / a ^ 2 + normalizedPower a P₂)) -
      price1 a P₁ P₂ = 0 := by
    unfold price1
    ring
  have hprice2 : 1 / (2 * (P₁ + 1 / a ^ 2 + normalizedPower a P₂)) +
      (weight a P₂ v - 1) / (2 * (v + 1 / a ^ 2 + normalizedPower a P₂)) -
      price2 a P₁ P₂ v = 0 := by
    unfold price2
    ring
  have hprivate : 1 / (2 * (1 + v)) +
      (weight a P₂ v - 1) / (2 * (v + 1 / a ^ 2 + normalizedPower a P₂)) -
      weight a P₂ v / (2 * (v + 1 / a ^ 2)) = 0 := by
    have h := congrArg (fun x : ℝ => x / 2) (sub_eq_zero.mpr hprec.symm)
    simpa only [sub_div, add_div, div_div, zero_div, mul_comm] using h
  rw [h0_ce, h2_ce, h1_ce, hh_ce]
  unfold gaussianPricedValue residual
  have hGauss := entropy_combination (a := a) (P₁ := P₁)
    (P₂ := P₂) (v := v) (n := n)
  linear_combination hGauss +
    (p₁ - n * P₁) * hprice1 + (p₂ - n * normalizedPower a P₂) * hprice2 +
    (r - n * v) * hprivate

/-- The exact identity immediately retains the negative unconditional-output
KL. Dropping it requires separate nonnegativity of both residual and `D0`. -/
theorem priced_deficit_le_neg_D0
    {a P₁ P₂ v n p₁ p₂ r : ℝ}
    {h0 h2 h1 hh D0 D1 D2 Dhat : ℝ}
    (ha : 0 < a) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hv : 0 ≤ v)
    (h0_ce : h0 =
      entropy n (P₁ + 1 / a ^ 2 + normalizedPower a P₂) +
        (p₁ + p₂ - n * (P₁ + normalizedPower a P₂)) /
          (2 * (P₁ + 1 / a ^ 2 + normalizedPower a P₂)) - D0)
    (h2_ce : h2 =
      entropy n (v + 1 / a ^ 2 + normalizedPower a P₂) +
        (r + p₂ - n * (v + normalizedPower a P₂)) /
          (2 * (v + 1 / a ^ 2 + normalizedPower a P₂)) - D2)
    (h1_ce : h1 = entropy n (1 + v) +
        (r - n * v) / (2 * (1 + v)) - D1)
    (hh_ce : hh = entropy n (v + 1 / a ^ 2) +
        (r - n * v) / (2 * (v + 1 / a ^ 2)) - Dhat)
    (hres : 0 ≤ residual (weight a P₂ v) D1 D2 Dhat) :
    h0 + (weight a P₂ v - 1) * h2 + h1 -
        weight a P₂ v * hh - entropy n 1 -
        price1 a P₁ P₂ * p₁ - price2 a P₁ P₂ v * p₂ -
        n * gaussianPricedValue a P₁ P₂ v ≤ -D0 := by
  have h := (exact_priced_deficit_of_crossEntropy
    (β := weight a P₂ v) ha hP₁ hP₂ hv rfl h0_ce h2_ce h1_ce hh_ce)
  rw [h]
  linarith

#print axioms GaussianZ.Contact.rate1_eq_normalized
#print axioms GaussianZ.Contact.rate2_eq_normalized
#print axioms GaussianZ.Contact.normalizedThreshold_iff_traditional
#print axioms GaussianZ.Contact.normalizedPower_pos
#print axioms GaussianZ.Contact.extraNoise_pos
#print axioms GaussianZ.Contact.weight_eq_degradedWeight
#print axioms GaussianZ.Contact.one_lt_weight
#print axioms GaussianZ.Contact.price1_pos
#print axioms GaussianZ.Contact.price2_pos
#print axioms GaussianZ.Contact.weight_sub_one
#print axioms GaussianZ.Contact.weight_precision_identity
#print axioms GaussianZ.Contact.weighted_rate_eq_gaussianSupport
#print axioms GaussianZ.Contact.entropy_combination
#print axioms GaussianZ.Contact.exact_priced_deficit_of_crossEntropy
#print axioms GaussianZ.Contact.priced_deficit_le_neg_D0

end
end GaussianZ.Contact
