import GaussianZ.RefinedScalarCertificate
import GaussianZ.V11.Main
import GaussianZ.ParameterDomain
import GaussianZ.PosteriorReplica

/-!
# Parameters at an arbitrary-width/primed Gaussian–Z contact

`RefinedGeneralReference` has the same physical parameters and power prices as
`GeneralReference`, but its replica width and information parameter come from
`ScalarCertificate`.  It deliberately has no old complete-contact field and no
width-polynomial hypothesis.
-/

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace GaussianZ.V11

/-- Physical normalized powers at a contact equipped with the refined scalar
certificate. -/
structure RefinedGeneralReference where
  P₁ : ℝ
  P₂ : ℝ
  N₂ : ℝ
  P₁P_star : ℝ
  P₁_pos : 0 < P₁
  P₂_pos : 0 < P₂
  N₂_pos : 0 < N₂
  private_nonneg : 0 ≤ P₁P_star
  private_le : P₁P_star ≤ P₁
  certificate : EnlargedCapacity.ScalarCertificate (1 + P₁P_star) N₂ P₂

namespace RefinedGeneralReference

/-- First conditional variance. -/
def a (G : RefinedGeneralReference) : ℝ := 1 + G.P₁P_star
/-- Intermediate conditional variance. -/
def b (G : RefinedGeneralReference) : ℝ := G.a + G.N₂
/-- Late conditional variance. -/
def C (G : RefinedGeneralReference) : ℝ := G.b + G.P₂
/-- Unconditional late-output variance at full first-sender power. -/
def V (G : RefinedGeneralReference) : ℝ := G.P₁ + 1 + G.N₂ + G.P₂
/-- Sato–Costa contact weight. -/
def β (G : RefinedGeneralReference) : ℝ := G.b / G.a * (1 + G.N₂ / G.P₂)
/-- Reciprocal contact weight. -/
def θ (G : RefinedGeneralReference) : ℝ := 1 / G.β
/-- Complementary contact weight. -/
def δ (G : RefinedGeneralReference) : ℝ := 1 - G.θ
/-- Arbitrary admissible replica width. -/
def ell (G : RefinedGeneralReference) : ℝ := G.certificate.ell
/-- Replica-information parameter. -/
def s (G : RefinedGeneralReference) : ℝ := G.certificate.s
/-- First physical total-power price. -/
def lambda₁ (G : RefinedGeneralReference) : ℝ := 1 / (2 * G.V)
/-- Second physical total-power price. -/
def lambda₂ (G : RefinedGeneralReference) : ℝ := (1 / G.V + (G.β - 1) / G.C) / 2

/-- Gaussian reference value. -/
def FG (G : RefinedGeneralReference) (n : ℕ) : ℝ :=
  F_G n G.β G.N₂ G.lambda₁ G.lambda₂ G.P₁ G.P₂ G.P₁P_star

/-- The priced functional on an actual block trial. -/
def trialF {n : ℕ} {U : Type} [MeasurableSpace U]
    (G : RefinedGeneralReference) (trial : Trial n U) : ℝ :=
  F G.β G.N₂ G.lambda₁ G.lambda₂ trial

/-- Statewise divergences to the three contact Gaussians. -/
def D₁ {n : ℕ} {U : Type} [MeasurableSpace U]
    (G : RefinedGeneralReference) (trial : Trial n U) (u : U) : ℝ :=
  KLReal (trial.P_Y1_given_U u)
    (isotropicGaussian (mean (trial.P_X1_given_U u)) G.a)

def D_T {n : ℕ} {U : Type} [MeasurableSpace U]
    (G : RefinedGeneralReference) (trial : Trial n U) (u : U) : ℝ :=
  KLReal (trial.P_T_given_U G.N₂ u)
    (isotropicGaussian (mean (trial.P_X1_given_U u)) G.b)

def D₂ {n : ℕ} {U : Type} [MeasurableSpace U]
    (G : RefinedGeneralReference) (trial : Trial n U) (u : U) : ℝ :=
  KLReal (trial.P_Y2_given_U G.N₂ u)
    (isotropicGaussian (mean (trial.P_X1_given_U u)) G.C)

def D₂₀ {n : ℕ} {U : Type} [MeasurableSpace U]
    (G : RefinedGeneralReference) (trial : Trial n U) : ℝ :=
  KLReal (trial.P_Y2 G.N₂) (isotropicGaussian 0 G.V)

lemma a_pos (G : RefinedGeneralReference) : 0 < G.a := G.certificate.A_pos
lemma b_pos (G : RefinedGeneralReference) : 0 < G.b := by
  unfold b
  linarith [G.a_pos, G.N₂_pos]
lemma C_pos (G : RefinedGeneralReference) : 0 < G.C := by
  unfold C
  linarith [G.b_pos, G.P₂_pos]
lemma V_pos (G : RefinedGeneralReference) : 0 < G.V := by
  unfold V
  linarith [G.P₁_pos, G.N₂_pos, G.P₂_pos]
lemma a_le (G : RefinedGeneralReference) : G.a ≤ G.P₁ + 1 := by
  unfold a
  linarith [G.private_le]
lemma ell_pos (G : RefinedGeneralReference) : 0 < G.ell := G.certificate.ell_pos
lemma a_le_ell (G : RefinedGeneralReference) : G.a ≤ G.ell := G.certificate.A_le_ell
lemma s_nonneg (G : RefinedGeneralReference) : 0 ≤ G.s := G.certificate.s_nonneg

lemma beta_eq_exactBoundary (G : RefinedGeneralReference) :
    G.β = ExactBoundary.beta G.a G.N₂ G.P₂ := rfl

lemma beta_gt_one (G : RefinedGeneralReference) : 1 < G.β := by
  rw [beta_eq_exactBoundary]
  exact NewContact.ParameterAudit.beta_gt_one G.a G.N₂ G.P₂
    G.a_pos G.N₂_pos G.P₂_pos

lemma beta_pos (G : RefinedGeneralReference) : 0 < G.β := by linarith [G.beta_gt_one]
lemma beta_ge_one (G : RefinedGeneralReference) : 1 ≤ G.β := G.beta_gt_one.le

lemma theta_eq_exactBoundary (G : RefinedGeneralReference) :
    G.θ = ExactBoundary.theta G.a G.N₂ G.P₂ := by
  unfold θ ExactBoundary.theta
  rw [beta_eq_exactBoundary]

lemma theta_eq_enlarged (G : RefinedGeneralReference) :
    G.θ = EnlargedFrontier.theta G.a G.N₂ G.P₂ := by
  rw [theta_eq_exactBoundary, ExactBoundary.theta_eq G.a G.N₂ G.P₂
    G.a_pos G.N₂_pos G.P₂_pos]
  rfl

lemma theta_pos (G : RefinedGeneralReference) : 0 < G.θ := by
  unfold θ
  positivity [G.beta_pos]

lemma theta_lt_one (G : RefinedGeneralReference) : G.θ < 1 := by
  rw [theta_eq_enlarged]
  exact EnlargedFrontier.theta_lt_one G.a G.N₂ G.P₂ G.a_pos G.N₂_pos G.P₂_pos

lemma theta_add_delta (G : RefinedGeneralReference) : G.θ + G.δ = 1 := by
  unfold δ
  ring

lemma delta_pos (G : RefinedGeneralReference) : 0 < G.δ := by
  unfold δ
  linarith [G.theta_lt_one]

lemma beta_mul_theta (G : RefinedGeneralReference) : G.β * G.θ = 1 := by
  unfold θ
  field_simp [G.beta_pos.ne']

lemma beta_mul_delta (G : RefinedGeneralReference) : G.β * G.δ = G.β - 1 := by
  unfold δ
  rw [mul_sub, beta_mul_theta, mul_one]

lemma beta_sub_one (G : RefinedGeneralReference) :
    G.β - 1 = G.N₂ * G.C / (G.a * G.P₂) := by
  rw [beta_eq_exactBoundary]
  exact NewContact.ParameterAudit.beta_sub_one_eq G.a G.N₂ G.P₂
    G.a_pos G.N₂_pos G.P₂_pos

lemma contact_relation (G : RefinedGeneralReference) :
    G.N₂ * G.C * G.θ / G.δ = G.a * G.P₂ := by
  have h := NewContact.ParameterAudit.contact_relation G.a G.N₂ G.P₂
    G.a_pos G.N₂_pos G.P₂_pos
  rw [← theta_eq_exactBoundary] at h
  exact h

lemma beta_ge_smoothing_ratio (G : RefinedGeneralReference) :
    1 + G.N₂ / G.a ≤ G.β := by
  have h : G.b / G.a = 1 + G.N₂ / G.a := by
    unfold b
    rw [add_div, div_self G.a_pos.ne']
  unfold β
  rw [h]
  have h₀ : 0 ≤ G.N₂ / G.a := div_nonneg G.N₂_pos.le G.a_pos.le
  have h₁ : 0 ≤ G.N₂ / G.P₂ := div_nonneg G.N₂_pos.le G.P₂_pos.le
  nlinarith [mul_nonneg h₀ h₁]

/-- Supporting hyperplane identity for the physical power prices. -/
lemma supporting_weight (G : RefinedGeneralReference) :
    G.β / G.b = 1 / G.a + (G.β - 1) / G.C :=
  Algebra.supporting_weight_identity G.a G.N₂ G.P₂ G.b G.C G.β
    G.a_pos G.N₂_pos G.P₂_pos rfl rfl rfl

lemma lambda₁_pos (G : RefinedGeneralReference) : 0 < G.lambda₁ := by
  unfold lambda₁
  positivity [G.V_pos]

lemma lambda₂_pos (G : RefinedGeneralReference) : 0 < G.lambda₂ := by
  have h₁ : 0 < 1 / G.V := one_div_pos.mpr G.V_pos
  have h₂ : 0 < (G.β - 1) / G.C := div_pos (sub_pos.mpr G.beta_gt_one) G.C_pos
  unfold lambda₂
  linarith

lemma two_mul_lambda₁ (G : RefinedGeneralReference) : 2 * G.lambda₁ = 1 / G.V := by
  unfold lambda₁
  ring

lemma two_mul_lambda₂ (G : RefinedGeneralReference) :
    2 * G.lambda₂ = 1 / G.V + (G.β - 1) / G.C := by
  unfold lambda₂
  ring

lemma s_le_delta (G : RefinedGeneralReference) : G.s ≤ G.δ := by
  unfold δ s
  rw [G.theta_eq_enlarged]
  exact G.certificate.s_le_delta

lemma rotationGate (G : RefinedGeneralReference) :
    (1 + G.s) * (1 + G.N₂ / G.P₂) ≤
      (1 + 5 * G.N₂ / (2 * G.ell + 3 * G.a)) ^ ((2 : ℝ) / 5) :=
  G.certificate.rotationGate

lemma quadratic_nonneg (G : RefinedGeneralReference) (t : ℝ) :
    0 ≤ EnlargedCapacity.replicaB G.a G.N₂ G.C G.θ G.δ G.ell G.s t := by
  have h := G.certificate.quadratic_nonneg t
  change 0 ≤ EnlargedCapacity.replicaB G.a G.N₂ (G.a + G.N₂ + G.P₂) G.θ (1 - G.θ) G.ell G.s t
  rw [G.theta_eq_enlarged]
  exact h

/-- The explicit Gaussian reference tensorizes exactly. -/
lemma block_reference (G : RefinedGeneralReference) (n : ℕ) :
    G.FG n = (n : ℝ) * G.FG 1 := by
  unfold FG F_G gaussianEntropy
  push_cast
  ring

end RefinedGeneralReference

end GaussianZ.V11

#print axioms GaussianZ.V11.RefinedGeneralReference.supporting_weight
#print axioms GaussianZ.V11.RefinedGeneralReference.quadratic_nonneg
#print axioms GaussianZ.V11.RefinedGeneralReference.rotationGate
