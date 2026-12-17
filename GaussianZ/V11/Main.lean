import GaussianZ.V11.Model
import GaussianZ.V11.Algebra
import GaussianZ.V11.Parameters
import GaussianZ.V11.ExactBoundary
import GaussianZ.V11.ExactBoundaryOU
import GaussianZ.V11.ExactPosteriorParameters
import GaussianZ.V11.Mixture
import GaussianZ.V11.GaussianTrial

/-!
# Top-level target and analytic proof obligations

The statement is the December 4 Gaussian-Z theorem at arbitrary blocklength.
The structures below specify the remaining analytic obligations on the actual
probability measures. They are arguments of the reduction theorem, not axioms.
-/

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace GaussianZ.V11

/-- Physical powers (not the trial powers), and the optimal Gaussian
private power `P₁P_star = P₁P*` parametrizing the closed weight interval. -/
structure Reference where
  P₁ : ℝ
  P₂ : ℝ
  N₂ : ℝ
  P₁P_star : ℝ
  P₁_pos : 0 < P₁
  P₂_pos : 0 < P₂
  N₂_pos : 0 < N₂
  private_nonneg : 0 ≤ P₁P_star
  private_le : P₁P_star ≤ P₁
  contact_power : ExactBoundary.T (1 + P₁P_star) N₂ ≤ P₂

namespace Reference

def a (R : Reference) : ℝ := 1 + R.P₁P_star
def b (R : Reference) : ℝ := R.a + R.N₂
def C (R : Reference) : ℝ := R.b + R.P₂
def V (R : Reference) : ℝ := R.P₁ + 1 + R.N₂ + R.P₂
def β (R : Reference) : ℝ := R.b / R.a * (1 + R.N₂ / R.P₂)
def lambda₁ (R : Reference) : ℝ := 1 / (2 * R.V)
def lambda₂ (R : Reference) : ℝ := (1 / R.V + (R.β - 1) / R.C) / 2

def FG (R : Reference) (n : ℕ) : ℝ :=
  F_G n R.β R.N₂ R.lambda₁ R.lambda₂ R.P₁ R.P₂ R.P₁P_star

theorem a_pos (R : Reference) : 0 < R.a := by
  unfold a; linarith [R.private_nonneg]
theorem b_pos (R : Reference) : 0 < R.b := by
  unfold b; linarith [R.a_pos, R.N₂_pos]
theorem C_pos (R : Reference) : 0 < R.C := by
  unfold C; linarith [R.b_pos, R.P₂_pos]
theorem beta_ge_one (R : Reference) : 1 ≤ R.β := by
  have h₁ : 1 ≤ R.b / R.a := (le_div_iff₀ R.a_pos).2 (by unfold b; linarith [R.N₂_pos])
  have h₂ : 1 ≤ 1 + R.N₂ / R.P₂ := by linarith [div_nonneg R.N₂_pos.le R.P₂_pos.le]
  unfold β
  nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
theorem supporting_weight (R : Reference) : R.β / R.b = 1 / R.a + (R.β - 1) / R.C :=
  Algebra.supporting_weight_identity R.a R.N₂ R.P₂ R.b R.C R.β R.a_pos R.N₂_pos R.P₂_pos rfl rfl rfl

theorem a_le (R : Reference) : R.a ≤ R.P₁ + 1 := by
  unfold a; linarith [R.private_le]

theorem beta_ge_smoothing_ratio (R : Reference) : 1 + R.N₂ / R.a ≤ R.β := by
  have h : R.b / R.a = 1 + R.N₂ / R.a := by
    unfold b
    rw [add_div, div_self (ne_of_gt R.a_pos)]
  unfold β
  rw [h]
  have h₀ : 0 ≤ R.N₂ / R.a := div_nonneg R.N₂_pos.le R.a_pos.le
  have h₁ : 0 ≤ R.N₂ / R.P₂ := div_nonneg R.N₂_pos.le R.P₂_pos.le
  nlinarith [mul_nonneg h₀ h₁]

/-- The exact generalized intermediate condition at this contact. -/
theorem intermediateCondition (R : Reference) :
    ExactPosterior.IntermediateCondition (8*R.a) R.C (1/R.β) (R.N₂/(8*R.a)) := by
  have h := (ExactBoundary.intermediate_iff R.a R.N₂ R.P₂
    R.a_pos R.N₂_pos R.P₂_pos).2 R.contact_power
  unfold ExactPosterior.IntermediateCondition
  change 4 * (R.N₂/(8*R.a)) * ((8*R.a)*(1-ExactBoundary.theta R.a R.N₂ R.P₂)^2 +
    (R.a+R.N₂+R.P₂)*ExactBoundary.theta R.a R.N₂ R.P₂) ≤
    (1-ExactBoundary.theta R.a R.N₂ R.P₂)*(R.a+R.N₂+R.P₂-4*(8*R.a))
  convert h using 1 <;> ring

/-- The exact boundary guarantees the strengthened OU estimate, without
the older conservative power condition. -/
theorem rotationBound (R : Reference) : R.β * (R.a / R.b) ^ ((11 : ℝ) / 10) ≤ 1 :=
  ExactBoundary.rotation_coefficient_of_sixty_and_six R.a R.N₂ R.P₂ R.β
    R.a_pos R.N₂_pos R.P₂_pos
    ((ExactBoundary.threshold_gt_60A R.a R.N₂ R.a_pos R.N₂_pos).le.trans R.contact_power)
    ((ExactBoundary.threshold_gt_6N R.a R.N₂ R.a_pos R.N₂_pos).le.trans R.contact_power)
    rfl

/-- The block Gaussian reference value factors exactly into n independent
scalar values. This is an identity of the explicit Gaussian objective. -/
theorem block_reference (R : Reference) (n : ℕ) : R.FG n = (n : ℝ) * R.FG 1 := by
  unfold FG F_G gaussianEntropy
  push_cast
  ring

end Reference

/-- The model's B_w is identical to the actual integral functional whose
properties are established in Mixture.lean. -/
theorem B_w_eq_mixture {n : ℕ} (w : ℝ) (ν : Measure (Block n)) : B_w w ν = Mixture.B ν w := by
  unfold B_w Mixture.B Mixture.kernel
  rw [integral_neg]

variable {n : ℕ} {U : Type} [MeasurableSpace U]

/-- Real-valued divergences in equation (2); finiteness is required below. -/
def D₁ (R : Reference) (trial : Trial n U) (u : U) : ℝ :=
  KLReal (trial.P_Y1_given_U u) (isotropicGaussian (mean (trial.P_X1_given_U u)) R.a)
def D_T (R : Reference) (trial : Trial n U) (u : U) : ℝ :=
  KLReal (trial.P_T_given_U R.N₂ u) (isotropicGaussian (mean (trial.P_X1_given_U u)) R.b)
def D₂ (R : Reference) (trial : Trial n U) (u : U) : ℝ :=
  KLReal (trial.P_Y2_given_U R.N₂ u) (isotropicGaussian (mean (trial.P_X1_given_U u)) R.C)
def D₂₀ (R : Reference) (trial : Trial n U) : ℝ :=
  KLReal (trial.P_Y2 R.N₂) (isotropicGaussian 0 R.V)

def Centered (trial : Trial n U) : Prop := mean trial.P_X1 = 0 ∧ mean trial.P_X2 = 0

def trialF (R : Reference) (trial : Trial n U) : ℝ := F R.β R.N₂ R.lambda₁ R.lambda₂ trial

/-- A reproduction distribution and its reverse (Y₁ | Q) kernel. Its existence
with the certificates below is the analytic work of Parts 2 and 3. -/
structure Reproduction (n : ℕ) where
  ν : Measure (Block n)
  prob : IsProbabilityMeasure ν
  κ : Kernel (Block n) (Block n)
  markov : IsMarkovKernel κ
attribute [instance] Reproduction.prob Reproduction.markov

namespace Reproduction

def κT (Q : Reproduction n) (R : Reference) : Kernel (Block n) (Block n) :=
  addIndependent Q.κ (isotropicGaussian 0 R.N₂)
def κ₂ (Q : Reproduction n) (R : Reference) (P_X2 : Measure (Block n)) : Kernel (Block n) (Block n) :=
  addIndependent (Q.κT R) P_X2

def averagedDiv (Q : Reproduction n) (κ : Kernel (Block n) (Block n)) (v : ℝ) : ℝ :=
  ∫ q, KLReal (κ q) (isotropicGaussian q v) ∂Q.ν

def IQ (Q : Reproduction n) (κ : Kernel (Block n) (Block n)) : ℝ :=
  (mutualInformation (Q.ν.compProd κ)).toReal

end Reproduction

/-- The analytic facts (7),(8),(19),(20) associated with a single original
conditional state u. They refer to actual KL and mutual information of the
reproduction distribution, not independently selectable real numbers. -/
structure ReproductionCertificate (R : Reference) (trial : Trial n U) (u : U)
    (Q : Reproduction n) : Prop where
  finitePower : HasFiniteSecondMoment Q.ν
  finiteIQ₁ : mutualInformation (Q.ν.compProd Q.κ) ≠ ⊤
  finiteIQT : mutualInformation (Q.ν.compProd (Q.κT R)) ≠ ⊤
  finiteIQ₂ : mutualInformation (Q.ν.compProd (Q.κ₂ R trial.P_X2)) ≠ ⊤
  finiteComponentKL : ∀ᵐ q ∂Q.ν,
    KL (Q.κ q) (isotropicGaussian q R.a) ≠ ⊤ ∧
    KL (Q.κT R q) (isotropicGaussian q R.b) ≠ ⊤ ∧
    KL (Q.κ₂ R trial.P_X2 q) (isotropicGaussian q R.C) ≠ ⊤
  marginal₁ : Q.ν.bind ⇑Q.κ = trial.P_Y1_given_U u
  marginalT : Q.ν.bind ⇑(Q.κT R) = trial.P_T_given_U R.N₂ u
  marginal₂ : Q.ν.bind ⇑(Q.κ₂ R trial.P_X2) = trial.P_Y2_given_U R.N₂ u
  eq₁ : D₁ R trial u = Q.averagedDiv Q.κ R.a + varianceTrace Q.ν / (2 * R.a) - Q.IQ Q.κ
  eqT : D_T R trial u = Q.averagedDiv (Q.κT R) R.b + varianceTrace Q.ν / (2 * R.b) - Q.IQ (Q.κT R)
  eq₂ : D₂ R trial u = Q.averagedDiv (Q.κ₂ R trial.P_X2) R.C + varianceTrace Q.ν / (2 * R.C) - Q.IQ (Q.κ₂ R trial.P_X2)
  rotation : R.β * Q.averagedDiv (Q.κT R) R.b ≤ Q.averagedDiv Q.κ R.a
  posterior : Q.IQ Q.κ + (R.β - 1) * B_w R.C Q.ν ≤ R.β * Q.IQ (Q.κT R)
  mixture : Q.IQ (Q.κ₂ R trial.P_X2) - Q.averagedDiv (Q.κ₂ R trial.P_X2) R.C ≤ B_w R.C Q.ν

/-- This implication is the complete reassembly of Parts 2 and 3 at a fixed
state, with the analytic comparisons and chain-rule identities as hypotheses. -/
theorem localComparison (R : Reference) (trial : Trial n U) (u : U)
    (Q : Reproduction n) (h : ReproductionCertificate R trial u Q) :
    R.β * D_T R trial u ≤ D₁ R trial u + (R.β - 1) * D₂ R trial u := by
  have hr := Algebra.reassembly_identity R.β R.a R.b R.C (varianceTrace Q.ν)
    (D₁ R trial u) (D_T R trial u) (D₂ R trial u)
    (Q.averagedDiv Q.κ R.a) (Q.averagedDiv (Q.κT R) R.b) (Q.averagedDiv (Q.κ₂ R trial.P_X2) R.C)
    (Q.IQ Q.κ) (Q.IQ (Q.κT R)) (Q.IQ (Q.κ₂ R trial.P_X2))
    R.a_pos R.b_pos R.C_pos R.supporting_weight h.eq₁ h.eqT h.eq₂
  exact Algebra.weighted_divergence_le R.β (D₁ R trial u) (D_T R trial u) (D₂ R trial u)
    (Q.averagedDiv Q.κ R.a) (Q.averagedDiv (Q.κT R) R.b) (Q.averagedDiv (Q.κ₂ R trial.P_X2) R.C)
    (Q.IQ Q.κ) (Q.IQ (Q.κT R)) (Q.IQ (Q.κ₂ R trial.P_X2)) (B_w R.C Q.ν)
    R.beta_ge_one hr h.rotation h.posterior h.mixture

/-- Remaining analytic obligations on every admissible (possibly non-Gaussian)
trial. In the completed proof these fields must be proved, not postulated.
The last field is the positive-variance vector Gaussian entropy formula;
GaussianTrial.lean derives actual realization from that formula. -/
structure AnalyticObligations (R : Reference) (n : ℕ) : Prop where
  outputs_finite : ∀ {U : Type} [MeasurableSpace U] (trial : Trial n U), trial.OutputsFinite R.N₂
  divergences_finite : ∀ {U : Type} [MeasurableSpace U] (trial : Trial n U), Centered trial →
    KL (trial.P_Y2 R.N₂) (isotropicGaussian 0 R.V) ≠ ⊤ ∧
      (∀ᵐ u ∂trial.P_U,
        KL (trial.P_Y1_given_U u) (isotropicGaussian (mean (trial.P_X1_given_U u)) R.a) ≠ ⊤ ∧
        KL (trial.P_T_given_U R.N₂ u) (isotropicGaussian (mean (trial.P_X1_given_U u)) R.b) ≠ ⊤ ∧
        KL (trial.P_Y2_given_U R.N₂ u) (isotropicGaussian (mean (trial.P_X1_given_U u)) R.C) ≠ ⊤)
  center : ∀ (U : Type) (mU : MeasurableSpace U) (trial : @Trial n U mU),
    ∃ centered : @Trial n U mU, @Centered n U mU centered ∧
      @trialF n U mU R trial ≤ @trialF n U mU R centered
  divergence : ∀ {U : Type} [MeasurableSpace U] (trial : Trial n U), Centered trial →
    trial.OutputsFinite R.N₂ ∧
    Integrable (D₁ R trial) trial.P_U ∧ Integrable (D_T R trial) trial.P_U ∧
    Integrable (D₂ R trial) trial.P_U ∧
    trialF R trial - R.FG n = -D₂₀ R trial +
      R.β * (∫ u, D_T R trial u ∂trial.P_U) - (∫ u, D₁ R trial u ∂trial.P_U) -
      (R.β - 1) * (∫ u, D₂ R trial u ∂trial.P_U)
  reproduction : ∀ {U : Type} [MeasurableSpace U] (trial : Trial n U), Centered trial →
    ∀ᵐ u ∂trial.P_U, ∃ Q : Reproduction n, ReproductionCertificate R trial u Q
  gaussian_entropy_formula : GaussianEntropyFormula n

/-- Pointwise upper bound, conditional on the analytic lemmas. No measurable
selection of Q across the states u is needed. -/
theorem trialUpper (R : Reference) (h : AnalyticObligations R n) (trial : Trial n U) :
    trialF R trial ≤ R.FG n := by
  obtain ⟨centered, hc, hcenter⟩ := h.center U _ trial
  obtain ⟨_, hD₁, hDT, hD₂, hdiv⟩ := h.divergence centered hc
  have hpoint : ∀ᵐ u ∂centered.P_U,
      R.β * D_T R centered u ≤ D₁ R centered u + (R.β - 1) * D₂ R centered u := by
    filter_upwards [h.reproduction centered hc] with u hu
    obtain ⟨Q, hQ⟩ := hu
    exact localComparison R centered u Q hQ
  have havg := Algebra.averaged_weighted_divergence_le centered.P_U R.β
    (D₁ R centered) (D_T R centered) (D₂ R centered) hD₁ hDT hD₂ hpoint
  exact hcenter.trans (Algebra.priced_objective_le (trialF R centered) (R.FG n) R.β
    (D₂₀ R centered) (∫ u, D₁ R centered u ∂centered.P_U)
    (∫ u, D_T R centered u ∂centered.P_U) (∫ u, D₂ R centered u ∂centered.P_U)
    hdiv ENNReal.toReal_nonneg havg)

/-- The eventual unconditional target: equality of the unrestricted and
Gaussian duals with the physical Gaussian objective (any blocklength). -/
def GaussianOptimality (R : Reference) (n : ℕ) : Prop :=
  D n R.β R.N₂ R.lambda₁ R.lambda₂ = R.FG n ∧
  D_G n R.β R.N₂ R.lambda₁ R.lambda₂ = R.FG n

/-- Verified top-level reduction. This is NOT the unconditional Gaussian-Z
result: it makes explicit the analytic work still required. -/
theorem gaussianOptimality_of_analyticObligations (R : Reference) (n : ℕ)
    (h : AnalyticObligations R n) : GaussianOptimality R n := by
  have hmem : R.FG n ∈ gaussianValues n R.β R.N₂ R.lambda₁ R.lambda₂ := by
    exact ⟨R.P₁, R.P₂, R.P₁P_star,
      ⟨R.P₁_pos.le, R.P₂_pos.le, R.private_nonneg, R.private_le⟩, rfl⟩
  have hupper : ∀ x ∈ trialValues n R.β R.N₂ R.lambda₁ R.lambda₂, x ≤ R.FG n := by
    intro x hx
    obtain ⟨U, mU, trial, rfl⟩ := hx
    exact @trialUpper n U mU R h trial
  exact Algebra.dual_eq_of_maximum _ _ _ hmem
    (gaussianValues_subset_trialValues_of_entropyFormula n h.gaussian_entropy_formula R.β R.N₂
      R.lambda₁ R.lambda₂ R.N₂_pos) hupper

end GaussianZ.V11
