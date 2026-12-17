import Mathlib

/-!
# Independent audit of the Gaussian contact and exact priced deficit

This file does not import either project Lean file. The scalar definitions are
copied from frozen `gaussian_z_power_envelope.tex` (SHA-256
`8f6bf920e1ca4075fd8d6f76c15f76cb84655f5942a3a724d4beda7bb0627b4a`),
equations `eq:supportrates`, `eq:betak`, `eq:prices`, `eq:WG`, and
`prop:deficit`.

The last part is deliberately an *algebraic consequence of four explicitly
supplied Gaussian cross-entropy identities*. It does not claim to construct
the output measures or to prove their differential-entropy/KL finiteness.
Those measure-theoretic steps are proved by direct integration in the
accompanying mathematical report, but are not yet formalized here.
-/

namespace GaussianZ.GaussianDeficitAudit

noncomputable section

open scoped BigOperators

/-- Costa's normalized second-input power `Q=P₂/a²`. -/
def Q (a P₂ : ℝ) : ℝ := P₂ / a ^ 2

/-- The extra degraded-channel noise `N₂=a⁻²-1`. -/
def N (a : ℝ) : ℝ := 1 / a ^ 2 - 1

/-- The traditional Sato--Costa contact weight, frozen `eq:betak`. -/
def contactBeta (a P₂ v : ℝ) : ℝ :=
  ((1 + a ^ 2 * v) * (P₂ + 1 - a ^ 2)) /
    (a ^ 2 * (1 + v) * P₂)

/-- The same contact weight in the normalized degraded coordinates. -/
def normalizedBeta (a P₂ v : ℝ) : ℝ :=
  ((v + 1 / a ^ 2) / (1 + v)) *
    (1 + N a / Q a P₂)

/-- Frozen normalized first power price: `2λ₁=1/T`. -/
def lambda1 (a P₁ P₂ : ℝ) : ℝ :=
  1 / (2 * (P₁ + 1 / a ^ 2 + Q a P₂))

/-- Frozen normalized second power price, pricing `Q=P₂/a²`. -/
def lambda2 (a P₁ P₂ v : ℝ) : ℝ :=
  1 / (2 * (P₁ + 1 / a ^ 2 + Q a P₂)) +
    (contactBeta a P₂ v - 1) / (2 * (v + 1 / a ^ 2 + Q a P₂))

/-- First Gaussian-superposition support rate, frozen `eq:supportrates`. -/
def supportR1 (a P₁ P₂ v : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log
    (((1 + v) * (1 + P₂ + a ^ 2 * P₁)) /
      (1 + P₂ + a ^ 2 * v))

/-- Second Gaussian-superposition support rate, frozen `eq:supportrates`. -/
def supportR2 (a P₂ v : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log
    ((1 + P₂ + a ^ 2 * v) / (1 + a ^ 2 * v))

/-- The exact normalized Gaussian support value `W_G`, frozen `eq:WG`. -/
def WG (a P₁ P₂ v : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (Real.log (P₁ + 1 / a ^ 2 + Q a P₂) +
      (contactBeta a P₂ v - 1) *
        Real.log (v + 1 / a ^ 2 + Q a P₂) +
      Real.log (1 + v) -
      contactBeta a P₂ v * Real.log (v + 1 / a ^ 2))

/-- Scalar priced value of the physical Gaussian contact. -/
def PhiG (a P₁ P₂ v : ℝ) : ℝ :=
  WG a P₁ P₂ v - lambda1 a P₁ P₂ * P₁ - lambda2 a P₁ P₂ v * Q a P₂

/-- Differential entropy of `γ_{sI_n}` in nats. This expression is valid for
`s>0`; positivity is kept at the use sites rather than hidden in the definition. -/
def gaussianEntropy (n s : ℝ) : ℝ :=
  (n / 2) * (Real.log (2 * Real.pi) + 1 + Real.log s)

lemma Q_pos {a P₂ : ℝ} (ha : 0 < a) (hP₂ : 0 < P₂) : 0 < Q a P₂ :=
  div_pos hP₂ (sq_pos_of_pos ha)

lemma N_pos {a : ℝ} (ha : 0 < a) (ha1 : a < 1) : 0 < N a := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
  have ha2lt : a ^ 2 < 1 := by nlinarith [sq_pos_of_pos ha]
  have hb : 1 < 1 / a ^ 2 := by
    rw [lt_div_iff₀ ha2]
    nlinarith
  exact sub_pos.mpr hb

lemma contactBeta_eq_normalized {a P₂ v : ℝ}
    (ha : a ≠ 0) (hP₂ : P₂ ≠ 0) (hv : 1 + v ≠ 0) :
    contactBeta a P₂ v = normalizedBeta a P₂ v := by
  unfold contactBeta normalizedBeta Q N
  field_simp
  ring

/-- Frozen first identity in `eq:contactidentities`. -/
theorem contactBeta_sub_one {a P₂ v : ℝ}
    (ha : a ≠ 0) (hP₂ : P₂ ≠ 0) (hv : 1 + v ≠ 0) :
    contactBeta a P₂ v - 1 =
      N a * (v + 1 / a ^ 2 + Q a P₂) / ((1 + v) * Q a P₂) := by
  rw [contactBeta_eq_normalized ha hP₂ hv]
  unfold normalizedBeta Q N
  field_simp
  ring

/-- Frozen second identity in `eq:contactidentities`. -/
theorem contactBeta_precision_identity {a P₂ v : ℝ}
    (ha : a ≠ 0) (hP₂ : P₂ ≠ 0) (hv : 1 + v ≠ 0)
    (hV : v + 1 / a ^ 2 ≠ 0)
    (hB : v + 1 / a ^ 2 + Q a P₂ ≠ 0) :
    contactBeta a P₂ v / (v + 1 / a ^ 2) =
      1 / (1 + v) +
        (contactBeta a P₂ v - 1) / (v + 1 / a ^ 2 + Q a P₂) := by
  have hQ : Q a P₂ ≠ 0 := div_ne_zero hP₂ (pow_ne_zero 2 ha)
  have hβV : contactBeta a P₂ v / (v + 1 / a ^ 2) =
      (1 + N a / Q a P₂) / (1 + v) := by
    rw [contactBeta_eq_normalized ha hP₂ hv]
    unfold normalizedBeta
    calc
      ((v + 1 / a ^ 2) / (1 + v) * (1 + N a / Q a P₂)) /
          (v + 1 / a ^ 2) =
          ((v + 1 / a ^ 2) / (v + 1 / a ^ 2)) *
            ((1 + N a / Q a P₂) / (1 + v)) := by ring
      _ = (1 + N a / Q a P₂) / (1 + v) := by rw [div_self hV, one_mul]
  have hβB : (contactBeta a P₂ v - 1) /
      (v + 1 / a ^ 2 + Q a P₂) = N a / ((1 + v) * Q a P₂) := by
    rw [contactBeta_sub_one ha hP₂ hv]
    calc
      N a * (v + 1 / a ^ 2 + Q a P₂) / ((1 + v) * Q a P₂) /
          (v + 1 / a ^ 2 + Q a P₂) =
          ((v + 1 / a ^ 2 + Q a P₂) /
            (v + 1 / a ^ 2 + Q a P₂)) * (N a / ((1 + v) * Q a P₂)) := by ring
      _ = N a / ((1 + v) * Q a P₂) := by rw [div_self hB, one_mul]
  rw [hβV, hβB, add_div, div_div]
  ring

lemma one_lt_contactBeta {a P₂ v : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hP₂ : 0 < P₂) (hv : 0 ≤ v) :
    1 < contactBeta a P₂ v := by
  have hN := N_pos ha ha1
  have hQ := Q_pos ha hP₂
  rw [← sub_pos, contactBeta_sub_one ha.ne' hP₂.ne' (by positivity)]
  exact div_pos (mul_pos hN (by positivity)) (by positivity)

lemma lambda1_pos {a P₁ P₂ : ℝ}
    (ha : 0 < a) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) :
    0 < lambda1 a P₁ P₂ := by
  have hb : 0 < 1 / a ^ 2 := one_div_pos.mpr (sq_pos_of_pos ha)
  have hQ := Q_pos ha hP₂
  unfold lambda1
  positivity

lemma lambda2_pos {a P₁ P₂ v : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂)
    (hv : 0 ≤ v) : 0 < lambda2 a P₁ P₂ v := by
  have hb : 0 < 1 / a ^ 2 := one_div_pos.mpr (sq_pos_of_pos ha)
  have hQ := Q_pos ha hP₂
  have hβ := one_lt_contactBeta ha ha1 hP₂ hv
  have hlambdaFirst := lambda1_pos ha hP₁ hP₂
  unfold lambda2 lambda1 at *
  have hsecond : 0 ≤ (contactBeta a P₂ v - 1) /
      (2 * (v + 1 / a ^ 2 + Q a P₂)) := by positivity
  linarith

lemma supportR1_eq_normalized {a P₁ P₂ v : ℝ}
    (ha : a ≠ 0) (hP₂ : P₂ ≠ 0) (hv : 1 + v ≠ 0)
    (hT : P₁ + 1 / a ^ 2 + Q a P₂ ≠ 0)
    (hB : v + 1 / a ^ 2 + Q a P₂ ≠ 0) :
    supportR1 a P₁ P₂ v =
      (1 / 2 : ℝ) * Real.log
        (((1 + v) * (P₁ + 1 / a ^ 2 + Q a P₂)) /
          (v + 1 / a ^ 2 + Q a P₂)) := by
  unfold supportR1
  congr 2
  unfold Q
  field_simp
  ring

lemma supportR2_eq_normalized {a P₂ v : ℝ}
    (ha : a ≠ 0) (hP₂ : P₂ ≠ 0)
    (hB : v + 1 / a ^ 2 + Q a P₂ ≠ 0)
    (hV : v + 1 / a ^ 2 ≠ 0) :
    supportR2 a P₂ v =
      (1 / 2 : ℝ) * Real.log
        ((v + 1 / a ^ 2 + Q a P₂) / (v + 1 / a ^ 2)) := by
  unfold supportR2
  congr 2
  unfold Q
  field_simp
  ring

/-- Exact unpriced Gaussian identity: no additional constant or sign term. -/
theorem weighted_support_eq_WG {a P₁ P₂ v : ℝ}
    (ha : 0 < a) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hv : 0 ≤ v) :
    supportR1 a P₁ P₂ v + contactBeta a P₂ v * supportR2 a P₂ v =
      WG a P₁ P₂ v := by
  have hQ := Q_pos ha hP₂
  have hb : 0 < 1 / a ^ 2 := one_div_pos.mpr (sq_pos_of_pos ha)
  have hT : P₁ + 1 / a ^ 2 + Q a P₂ ≠ 0 := by positivity
  have hB : v + 1 / a ^ 2 + Q a P₂ ≠ 0 := by positivity
  have hV : v + 1 / a ^ 2 ≠ 0 := by positivity
  have hA : 1 + v ≠ 0 := by positivity
  rw [supportR1_eq_normalized ha.ne' hP₂.ne' hA hT hB,
    supportR2_eq_normalized ha.ne' hP₂.ne' hB hV]
  unfold WG
  rw [Real.log_div (mul_ne_zero hA hT) hB, Real.log_mul hA hT,
    Real.log_div hB hV]
  ring

/-- The Gaussian entropy expression in `eq:Hdef` is exactly `n W_G`, including
all `log(2πe)` constants and the `-h(γ_{I_n})` term. -/
theorem gaussian_entropy_combination {a P₁ P₂ v n : ℝ} :
    gaussianEntropy n (P₁ + 1 / a ^ 2 + Q a P₂) +
        (contactBeta a P₂ v - 1) *
          gaussianEntropy n (v + 1 / a ^ 2 + Q a P₂) +
        gaussianEntropy n (1 + v) -
        contactBeta a P₂ v * gaussianEntropy n (v + 1 / a ^ 2) -
        gaussianEntropy n 1 = n * WG a P₁ P₂ v := by
  simp only [gaussianEntropy, WG, Real.log_one, add_zero]
  ring

/-- The residual appearing statewise in frozen `eq:gammadef`; here the first
three arguments after `β` are the already `U`-averaged finite KL divergences. -/
def averagedResidual (β D₁ D₂ Dhat : ℝ) : ℝ :=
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
    (hβ : β = contactBeta a P₂ v)
    (h0_ce : h0 =
      gaussianEntropy n (P₁ + 1 / a ^ 2 + Q a P₂) +
        (p₁ + p₂ - n * (P₁ + Q a P₂)) /
          (2 * (P₁ + 1 / a ^ 2 + Q a P₂)) - D0)
    (h2_ce : h2 =
      gaussianEntropy n (v + 1 / a ^ 2 + Q a P₂) +
        (r + p₂ - n * (v + Q a P₂)) /
          (2 * (v + 1 / a ^ 2 + Q a P₂)) - D2)
    (h1_ce : h1 = gaussianEntropy n (1 + v) +
        (r - n * v) / (2 * (1 + v)) - D1)
    (hh_ce : hh = gaussianEntropy n (v + 1 / a ^ 2) +
        (r - n * v) / (2 * (v + 1 / a ^ 2)) - Dhat) :
    h0 + (β - 1) * h2 + h1 - β * hh - gaussianEntropy n 1 -
        lambda1 a P₁ P₂ * p₁ - lambda2 a P₁ P₂ v * p₂ -
        n * PhiG a P₁ P₂ v =
      -D0 - averagedResidual β D1 D2 Dhat := by
  have hb : 0 < 1 / a ^ 2 := one_div_pos.mpr (sq_pos_of_pos ha)
  have hQ := Q_pos ha hP₂
  have hT : 0 < P₁ + 1 / a ^ 2 + Q a P₂ := by positivity
  have hB : 0 < v + 1 / a ^ 2 + Q a P₂ := by positivity
  have hV : 0 < v + 1 / a ^ 2 := by positivity
  have hA : 0 < 1 + v := by linarith
  have hprec := contactBeta_precision_identity ha.ne' hP₂.ne' hA.ne' hV.ne' hB.ne'
  subst β
  have hprice1 : 1 / (2 * (P₁ + 1 / a ^ 2 + Q a P₂)) -
      lambda1 a P₁ P₂ = 0 := by
    unfold lambda1
    ring
  have hprice2 : 1 / (2 * (P₁ + 1 / a ^ 2 + Q a P₂)) +
      (contactBeta a P₂ v - 1) / (2 * (v + 1 / a ^ 2 + Q a P₂)) -
      lambda2 a P₁ P₂ v = 0 := by
    unfold lambda2
    ring
  have hprivate : 1 / (2 * (1 + v)) +
      (contactBeta a P₂ v - 1) / (2 * (v + 1 / a ^ 2 + Q a P₂)) -
      contactBeta a P₂ v / (2 * (v + 1 / a ^ 2)) = 0 := by
    have h := congrArg (fun x : ℝ => x / 2) (sub_eq_zero.mpr hprec.symm)
    simpa only [sub_div, add_div, div_div, zero_div, mul_comm] using h
  rw [h0_ce, h2_ce, h1_ce, hh_ce]
  unfold PhiG averagedResidual
  have hGauss := gaussian_entropy_combination (a := a) (P₁ := P₁)
    (P₂ := P₂) (v := v) (n := n)
  linear_combination hGauss +
    (p₁ - n * P₁) * hprice1 + (p₂ - n * Q a P₂) * hprice2 +
    (r - n * v) * hprivate

/-- The exact identity immediately retains the negative unconditional-output
KL. Dropping it requires separate nonnegativity of both residual and `D0`. -/
theorem priced_deficit_le_neg_D0
    {a P₁ P₂ v n p₁ p₂ r : ℝ}
    {h0 h2 h1 hh D0 D1 D2 Dhat : ℝ}
    (ha : 0 < a) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hv : 0 ≤ v)
    (h0_ce : h0 =
      gaussianEntropy n (P₁ + 1 / a ^ 2 + Q a P₂) +
        (p₁ + p₂ - n * (P₁ + Q a P₂)) /
          (2 * (P₁ + 1 / a ^ 2 + Q a P₂)) - D0)
    (h2_ce : h2 =
      gaussianEntropy n (v + 1 / a ^ 2 + Q a P₂) +
        (r + p₂ - n * (v + Q a P₂)) /
          (2 * (v + 1 / a ^ 2 + Q a P₂)) - D2)
    (h1_ce : h1 = gaussianEntropy n (1 + v) +
        (r - n * v) / (2 * (1 + v)) - D1)
    (hh_ce : hh = gaussianEntropy n (v + 1 / a ^ 2) +
        (r - n * v) / (2 * (v + 1 / a ^ 2)) - Dhat)
    (hres : 0 ≤ averagedResidual (contactBeta a P₂ v) D1 D2 Dhat) :
    h0 + (contactBeta a P₂ v - 1) * h2 + h1 -
        contactBeta a P₂ v * hh - gaussianEntropy n 1 -
        lambda1 a P₁ P₂ * p₁ - lambda2 a P₁ P₂ v * p₂ -
        n * PhiG a P₁ P₂ v ≤ -D0 := by
  have h := (exact_priced_deficit_of_crossEntropy
    (β := contactBeta a P₂ v) ha hP₁ hP₂ hv rfl h0_ce h2_ce h1_ce hh_ce)
  rw [h]
  linarith

#print axioms GaussianZ.GaussianDeficitAudit.lambda1_pos
#print axioms GaussianZ.GaussianDeficitAudit.lambda2_pos
#print axioms GaussianZ.GaussianDeficitAudit.contactBeta_sub_one
#print axioms GaussianZ.GaussianDeficitAudit.contactBeta_precision_identity
#print axioms GaussianZ.GaussianDeficitAudit.weighted_support_eq_WG
#print axioms GaussianZ.GaussianDeficitAudit.gaussian_entropy_combination
#print axioms GaussianZ.GaussianDeficitAudit.exact_priced_deficit_of_crossEntropy
#print axioms GaussianZ.GaussianDeficitAudit.priced_deficit_le_neg_D0

end
end GaussianZ.GaussianDeficitAudit
