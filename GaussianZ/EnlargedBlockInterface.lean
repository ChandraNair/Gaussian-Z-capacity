import GaussianZ.OptimizedRotation
import GaussianZ.OptimizedComparison
import GaussianZ.PosteriorReplica
import GaussianZ.Extensions.Contact

/-!
# Enlarged-contact block interface

This module separates the scalar geometry needed at one block contact from the
legacy fixed-width `V11.Reference.contact_power` hypothesis. Here `A` is the
private-output variance `1 + P₁P_star`, `N` is the physical extra noise `N₂`,
and `Q` is the physical normalized second-sender power `P₂'`. No output law is
replaced by a Gaussian law.

`ReceiverAnalyticCertificate` isolates the five remaining genuinely analytic
F/L/C inputs on the actual posterior-replica measures. Its geometric width
obligation is proved by `Certificate.receiver_width`.

Nothing here asserts a raw priced dual, optimality, or a capacity-region
identity. Those still require the analytic receiver inputs and the other
block-assembly obligations.
-/

noncomputable section

namespace GaussianZ.EnlargedBlock

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal
open GaussianZ GaussianZ.V11

/-- Contact weight, in the same physical variables as `V11.Reference.β`. -/
def beta (A N Q : ℝ) : ℝ := (A + N) / A * (1 + N / Q)

/-- Reciprocal contact weight in cleared-rational form. -/
def theta (A N Q : ℝ) : ℝ := EnlargedFrontier.theta A N Q

/-- Complementary contact weight. -/
def delta (A N Q : ℝ) : ℝ := 1 - theta A N Q

/-- Physical total conditional late variance. -/
def w (A N Q : ℝ) : ℝ := A + N + Q

/-- Optimized block width, in the same variance units as the manuscript. -/
def width (A Q : ℝ) : ℝ := Real.sqrt (A * Q)

/-- The full optimized contact margin. -/
def contactMargin (A N Q : ℝ) : ℝ :=
  w A N Q - 4 * N * delta A N Q - 8 * width A Q

/-- Width polynomial obtained from the posterior-receiver comparison. -/
def widthQuad (A N Q ell : ℝ) : ℝ := EnlargedFrontier.quad A N Q ell

/-- Enlarged feasible contact: there is no legacy exact-threshold field. -/
structure Certificate where
  A : ℝ
  N : ℝ
  Q : ℝ
  A_pos : 0 < A
  N_pos : 0 < N
  Q_pos : 0 < Q
  power_restriction : A ≤ Q
  margin_nonneg : 0 ≤ contactMargin A N Q

/-- The margin here is definitionally the already audited optimized margin,
with its two standard theta normalizations identified. -/
lemma contactMargin_eq_optimized (A N Q : ℝ) (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) :
    contactMargin A N Q = V11.OptimizedComparison.margin A N Q := by
  unfold contactMargin w delta theta width V11.OptimizedComparison.margin V11.OptimizedComparison.delta
  rw [ExactBoundary.theta_eq A N Q hA hN hQ]
  rfl

namespace Certificate

/-- Constructor from the public optimized scalar region; no old exact-boundary
hypothesis is needed. -/
def ofNewRegion (A N Q : ℝ) (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q)
    (h : V11.OptimizedComparison.NewRegion A N Q) : Certificate where
  A := A
  N := N
  Q := Q
  A_pos := hA
  N_pos := hN
  Q_pos := hQ
  power_restriction := h.1
  margin_nonneg := by
    rw [contactMargin_eq_optimized A N Q hA hN hQ]
    exact h.2

variable (B : Certificate)

lemma toNewRegion : V11.OptimizedComparison.NewRegion B.A B.N B.Q := by
  refine ⟨B.power_restriction, ?_⟩
  rw [← contactMargin_eq_optimized B.A B.N B.Q B.A_pos B.N_pos B.Q_pos]
  exact B.margin_nonneg

variable (B : Certificate)

/-- The private conditional variance plus the physical extra noise. -/
def b : ℝ := B.A + B.N

/-- The intermediate-to-late output variance. -/
def C : ℝ := w B.A B.N B.Q

/-- The selected positive block width. -/
def ell : ℝ := width B.A B.Q

lemma w_pos : 0 < w B.A B.N B.Q := by
  unfold w
  linarith [B.A_pos, B.N_pos, B.Q_pos]

lemma b_pos : 0 < B.b := by
  unfold b
  linarith [B.A_pos, B.N_pos]

lemma ell_pos : 0 < B.ell := by
  unfold ell width
  exact Real.sqrt_pos.2 (mul_pos B.A_pos B.Q_pos)

lemma ell_sq : B.ell ^ 2 = B.A * B.Q := by
  unfold ell width
  exact Real.sq_sqrt (mul_nonneg B.A_pos.le B.Q_pos.le)

lemma A_le_ell : B.A ≤ B.ell := by
  have hsA : Real.sqrt (B.A * B.A) = B.A := by
    rw [show B.A * B.A = B.A ^ 2 by ring, Real.sqrt_sq B.A_pos.le]
  unfold ell width
  calc
    B.A = Real.sqrt (B.A * B.A) := hsA.symm
    _ ≤ Real.sqrt (B.A * B.Q) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left B.power_restriction B.A_pos.le)

lemma rotation_proxy_ge_one : 1 ≤ B.ell / B.A :=
  (one_le_div B.A_pos).2 B.A_le_ell

lemma theta_pos : 0 < theta B.A B.N B.Q := by
  exact EnlargedFrontier.theta_pos B.A B.N B.Q B.A_pos B.N_pos B.Q_pos

lemma theta_lt_one : theta B.A B.N B.Q < 1 := by
  exact EnlargedFrontier.theta_lt_one B.A B.N B.Q B.A_pos B.N_pos B.Q_pos

lemma delta_pos : 0 < delta B.A B.N B.Q := by
  exact sub_pos.mpr B.theta_lt_one

lemma theta_add_delta : theta B.A B.N B.Q + delta B.A B.N B.Q = 1 := by
  unfold delta
  ring

lemma theta_eq_exactBoundary :
    theta B.A B.N B.Q = ExactBoundary.theta B.A B.N B.Q := by
  rw [ExactBoundary.theta_eq B.A B.N B.Q B.A_pos B.N_pos B.Q_pos]
  rfl

lemma beta_eq_contactBeta :
    beta B.A B.N B.Q = OptimizedRotation.contactBeta B.A B.N B.Q := by
  unfold beta OptimizedRotation.contactBeta
  field_simp [B.A_pos.ne', B.Q_pos.ne']

lemma beta_mul_theta : beta B.A B.N B.Q * theta B.A B.N B.Q = 1 := by
  have hS : B.A + B.N ≠ 0 := ne_of_gt (add_pos B.A_pos B.N_pos)
  have hT : B.Q + B.N ≠ 0 := ne_of_gt (add_pos B.Q_pos B.N_pos)
  unfold beta theta EnlargedFrontier.theta
  field_simp [B.A_pos.ne', B.Q_pos.ne', hS, hT]

lemma theta_eq_inv_beta :
    theta B.A B.N B.Q = (beta B.A B.N B.Q)⁻¹ := by
  have hS : B.A + B.N ≠ 0 := ne_of_gt (add_pos B.A_pos B.N_pos)
  have hT : B.Q + B.N ≠ 0 := ne_of_gt (add_pos B.Q_pos B.N_pos)
  unfold beta theta EnlargedFrontier.theta
  field_simp [B.A_pos.ne', B.Q_pos.ne', hS, hT]

lemma beta_pos : 0 < beta B.A B.N B.Q := by
  unfold beta
  exact mul_pos (div_pos (add_pos B.A_pos B.N_pos) B.A_pos)
    (by have h := div_pos B.N_pos B.Q_pos; linarith)

lemma beta_sub_one :
    beta B.A B.N B.Q - 1 = B.N * w B.A B.N B.Q / (B.A * B.Q) := by
  unfold beta w
  field_simp [B.A_pos.ne', B.Q_pos.ne']
  ring

lemma beta_gt_one : 1 < beta B.A B.N B.Q := by
  have hp : 0 < B.N * w B.A B.N B.Q / (B.A * B.Q) :=
    div_pos (mul_pos B.N_pos B.w_pos) (mul_pos B.A_pos B.Q_pos)
  have h := B.beta_sub_one
  linarith

lemma beta_mul_delta :
    beta B.A B.N B.Q * delta B.A B.N B.Q = beta B.A B.N B.Q - 1 := by
  unfold delta
  rw [mul_sub, B.beta_mul_theta, mul_one]

/-- The supporting-price identity used by the block reassembly. -/
lemma supporting_price :
    beta B.A B.N B.Q / B.b = 1 / B.A + (beta B.A B.N B.Q - 1) / B.C := by
  unfold beta b C w
  have hb : B.A + B.N ≠ 0 := ne_of_gt (add_pos B.A_pos B.N_pos)
  have hw : B.A + B.N + B.Q ≠ 0 := ne_of_gt B.w_pos
  field_simp [B.A_pos.ne', B.Q_pos.ne', hb, hw]
  ring

/-- Equivalent two-price form, with no factor or normalization hidden. -/
lemma supporting_price_halves :
    beta B.A B.N B.Q / (2 * B.b) =
      1 / (2 * B.A) + (beta B.A B.N B.Q - 1) / (2 * B.C) := by
  have h := congrArg (fun x : ℝ ↦ x / 2) B.supporting_price
  convert h using 1 <;> ring

lemma contact_relation :
    B.N * w B.A B.N B.Q * theta B.A B.N B.Q =
      delta B.A B.N B.Q * B.A * B.Q := by
  exact EnlargedFrontier.contact_identity B.A B.N B.Q B.A_pos B.N_pos B.Q_pos

lemma contact_ratio :
    B.N * w B.A B.N B.Q * theta B.A B.N B.Q / delta B.A B.N B.Q = B.A * B.Q := by
  rw [div_eq_iff B.delta_pos.ne']
  simpa only [mul_assoc, mul_comm, mul_left_comm] using B.contact_relation

lemma margin_iff_width_slack :
    0 ≤ contactMargin B.A B.N B.Q ↔
      8 * Real.sqrt (B.A * B.Q) ≤
        EnlargedFrontier.w B.A B.N B.Q -
          4 * B.N * (1 - EnlargedFrontier.theta B.A B.N B.Q) := by
  unfold contactMargin w delta theta width EnlargedFrontier.w
  constructor <;> intro h <;> linarith

lemma enlarged_condition :
    B.A ≤ B.Q ∧
      8 * Real.sqrt (B.A * B.Q) ≤
        EnlargedFrontier.w B.A B.N B.Q -
          4 * B.N * (1 - EnlargedFrontier.theta B.A B.N B.Q) :=
  ⟨B.power_restriction, B.margin_iff_width_slack.mp B.margin_nonneg⟩

lemma widthQuad_optimal :
    widthQuad B.A B.N B.Q B.ell = -B.ell * contactMargin B.A B.N B.Q := by
  unfold widthQuad ell width
  rw [EnlargedFrontier.quad_optimal_width B.A B.N B.Q B.A_pos B.Q_pos]
  unfold contactMargin width w delta theta EnlargedFrontier.w
  ring

lemma optimal_widthQuad_nonpos : widthQuad B.A B.N B.Q B.ell ≤ 0 := by
  rw [B.widthQuad_optimal]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr B.ell_pos.le) B.margin_nonneg

lemma some_positive_width : ∃ ell > 0, widthQuad B.A B.N B.Q ell ≤ 0 :=
  ⟨B.ell, B.ell_pos, B.optimal_widthQuad_nonpos⟩

/-- The exact constant `4*N*w*theta/delta` in the receiver certificate. -/
lemma receiver_width :
    4 * B.ell ^ 2 +
        (4 * B.N * delta B.A B.N B.Q - w B.A B.N B.Q) * B.ell +
          4 * B.N * w B.A B.N B.Q * theta B.A B.N B.Q / delta B.A B.N B.Q ≤ 0 := by
  have hc := B.contact_ratio
  have hq := B.optimal_widthQuad_nonpos
  unfold widthQuad EnlargedFrontier.quad at hq
  rw [show 4 * B.N * w B.A B.N B.Q * theta B.A B.N B.Q / delta B.A B.N B.Q =
      4 * (B.A * B.Q) by
    calc
      _ = 4 * (B.N * w B.A B.N B.Q * theta B.A B.N B.Q / delta B.A B.N B.Q) := by ring
      _ = _ := by rw [hc]]
  simpa only [delta, w, theta, EnlargedFrontier.w, mul_assoc] using hq

/-- The selected width satisfies the original generalized intermediate test. -/
lemma generalizedIntermediate :
    ContactAlgebra.GeneralizedIntermediate B.A B.N B.Q B.ell := by
  apply (ContactAlgebra.generalizedIntermediate_iff_quadratic
    B.A_pos B.N_pos B.Q_pos B.ell_pos).2
  have hθ : ContactAlgebra.contactTheta B.A B.N B.Q = theta B.A B.N B.Q := by
    rw [ContactAlgebra.contactTheta_eq B.A_pos B.N_pos B.Q_pos]
    rfl
  change 4 * B.ell ^ 2 +
      (4 * B.N * (1 - ContactAlgebra.contactTheta B.A B.N B.Q) -
        ContactAlgebra.contactWidth B.A B.N B.Q) * B.ell + 4 * B.A * B.Q ≤ 0
  rw [hθ]
  exact B.optimal_widthQuad_nonpos

lemma rotation_gates :
    OptimizedRotation.contactBeta B.A B.N B.Q *
        (B.A / (B.A + B.N) - (1 - B.A / (B.A + B.N)) / (B.ell / B.A + 2)) ≤ 1 ∧
    OptimizedRotation.contactBeta B.A B.N B.Q *
        ((B.A / (B.A + B.N)) * (1 - 1 /
          (3 + 2 * (B.A / (B.A + B.N)) * (B.ell / B.A - 1)))) ≤ 1 := by
  exact OptimizedRotation.optimal_contact_gates B.A B.N B.Q
    B.A_pos B.N_pos B.Q_pos B.power_restriction B.enlarged_condition.2

/-- Actual averaged component-KL rotation, parameterized only by the enlarged
certificate. The remaining hypotheses are genuine measure-theoretic inputs. -/
theorem reproduction_rotation {n : ℕ} (Qc : Reproduction n)
    (hSub : ∀ᵐ q ∂Qc.ν, DirectionalSubgaussianAbout B.ell (Qc.κ q) q)
    (hFin : ∀ᵐ q ∂Qc.ν, KL (Qc.κ q) (isotropicGaussian q B.A) ≠ ∞)
    (hInt₁ : Integrable (fun q => KLReal (Qc.κ q) (isotropicGaussian q B.A)) Qc.ν)
    (hIntT : Integrable (fun q => KLReal
      (addIndependent Qc.κ (isotropicGaussian 0 B.N) q)
      (isotropicGaussian q B.b)) Qc.ν) :
    beta B.A B.N B.Q * Qc.averagedDiv
        (addIndependent Qc.κ (isotropicGaussian 0 B.N)) B.b ≤
      Qc.averagedDiv Qc.κ B.A := by
  rw [B.beta_eq_contactBeta]
  exact OptimizedRotation.optimized_reproduction_rotation Qc B.A B.N B.Q
    B.A_pos B.N_pos B.Q_pos B.power_restriction B.enlarged_condition.2 hSub hFin hInt₁ hIntT

end Certificate

/-- The five analytic F/L/C inputs at one actual posterior-replica block. All
scalar geometry, including the width inequality, comes from `B`. -/
structure ReceiverAnalyticCertificate (B : Certificate) {n : ℕ}
    (Qc : Reproduction n) (ρ : Measure (Block n)) [IsProbabilityMeasure ρ]
    (κLate : Kernel (Block n) (Block n)) [IsMarkovKernel κLate] : Prop where
  firstReceiver : Qc.IQ Qc.κ ≤ PosteriorReplica.replicaResidualInformation Qc ρ +
    PosteriorReplica.replicaError Qc ρ * PosteriorReplica.noiseRegressionParameter Qc ρ / B.ell
  lateReceiver : PosteriorReplica.lateInformation Qc κLate B.C ≤
    PosteriorReplica.replicaCenterInformation Qc ρ + PosteriorReplica.replicaError Qc ρ / (2 * B.C)
  intermediateReceiver : Qc.IQ (addIndependent Qc.κ ρ) -
      theta B.A B.N B.Q * PosteriorReplica.replicaResidualInformation Qc ρ -
      delta B.A B.N B.Q * PosteriorReplica.replicaCenterInformation Qc ρ =
    delta B.A B.N B.Q * PosteriorReplica.residualConditionalInformation Qc ρ +
      PosteriorReplica.noiseConditionalInformation Qc ρ
  residualRegression : PosteriorReplica.replicaError Qc ρ *
      (1 / 2 - PosteriorReplica.noiseRegressionParameter Qc ρ) ^ 2 / (2 * B.ell) ≤
    PosteriorReplica.residualConditionalInformation Qc ρ
  noiseRegression : PosteriorReplica.replicaError Qc ρ *
      PosteriorReplica.noiseRegressionParameter Qc ρ ^ 2 / (2 * B.N) ≤
    PosteriorReplica.noiseConditionalInformation Qc ρ

namespace ReceiverAnalyticCertificate

open PosteriorReplica

/-- The actual posterior-replica comparison, without a `V11.Reference` or its
legacy `contact_power` hypothesis. -/
theorem receiver_comparison (B : Certificate) {n : ℕ}
    (Qc : Reproduction n) (ρ : Measure (Block n)) [IsProbabilityMeasure ρ]
    (κLate : Kernel (Block n) (Block n)) [IsMarkovKernel κLate]
    (h : ReceiverAnalyticCertificate B Qc ρ κLate) :
    theta B.A B.N B.Q * Qc.IQ Qc.κ +
        delta B.A B.N B.Q * lateInformation Qc κLate B.C ≤
      Qc.IQ (addIndependent Qc.κ ρ) := by
  exact receiver_algebra (Qc.IQ Qc.κ) (Qc.IQ (addIndependent Qc.κ ρ))
    (lateInformation Qc κLate B.C) (replicaResidualInformation Qc ρ)
    (replicaCenterInformation Qc ρ) (replicaError Qc ρ) (noiseRegressionParameter Qc ρ)
    (residualConditionalInformation Qc ρ) (noiseConditionalInformation Qc ρ)
    B.ell B.N B.C (theta B.A B.N B.Q) (delta B.A B.N B.Q)
    B.ell_pos B.N_pos B.w_pos B.theta_pos B.delta_pos B.theta_add_delta
    (replicaError_nonneg Qc ρ) h.firstReceiver h.lateReceiver h.intermediateReceiver
    h.residualRegression h.noiseRegression B.receiver_width

end ReceiverAnalyticCertificate

/-- The explicitly checked margin at the strict finite-separation channel. -/
theorem finiteSeparation_margin : contactMargin 2 512 2048 = 10762 / 1285 := by
  have hs : Real.sqrt ((2 : ℝ) * 2048) = 64 := by
    rw [show (2 : ℝ) * 2048 = 64 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  unfold contactMargin w delta theta width EnlargedFrontier.theta
  rw [hs]
  norm_num

/-- A concrete certificate that passes the enlarged test with strict margin. -/
def finiteSeparation : Certificate where
  A := 2
  N := 512
  Q := 2048
  A_pos := by norm_num
  N_pos := by norm_num
  Q_pos := by norm_num
  power_restriction := by norm_num
  margin_nonneg := by rw [show contactMargin 2 512 2048 = 10762 / 1285 from finiteSeparation_margin]; norm_num

lemma finiteSeparation_margin_pos : 0 < contactMargin 2 512 2048 := by
  rw [finiteSeparation_margin]
  norm_num

lemma finiteSeparation_ell : finiteSeparation.ell = 64 := by
  unfold Certificate.ell width finiteSeparation
  rw [show (2 : ℝ) * 2048 = 64 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

lemma finiteSeparation_widthQuad_neg : widthQuad 2 512 2048 64 < 0 := by
  norm_num [widthQuad, EnlargedFrontier.quad, EnlargedFrontier.theta, EnlargedFrontier.w]

lemma finiteSeparation_old_F_neg : ExactBoundary.F 2 512 2048 < 0 := by
  norm_num [ExactBoundary.F, ExactBoundary.B]

/-- Strict feasibility and legacy failure stated on the actual structure. -/
lemma finiteSeparation_optimal_widthQuad_neg :
    widthQuad finiteSeparation.A finiteSeparation.N finiteSeparation.Q finiteSeparation.ell < 0 := by
  rw [finiteSeparation_ell]
  exact finiteSeparation_widthQuad_neg

lemma finiteSeparation_certificate_F_neg :
    ExactBoundary.F finiteSeparation.A finiteSeparation.N finiteSeparation.Q < 0 :=
  finiteSeparation_old_F_neg

lemma finiteSeparation_not_old_exact : ¬ ExactBoundary.T 2 512 ≤ 2048 := by
  intro h
  have hF := (ExactBoundary.threshold_le_iff_F_nonneg 2 512 2048
    (by norm_num) (by norm_num) (by norm_num)).mp h
  linarith [finiteSeparation_old_F_neg]

/-- No old `Reference`, with any total first-sender power, can represent this
contact: doing so would reintroduce precisely the failed condition. -/
theorem finiteSeparation_no_exactReference :
    ¬ ∃ R : Reference, R.P₂ = 2048 ∧ R.N₂ = 512 ∧ R.P₁P_star = 1 := by
  rintro ⟨R, hQ, hN, hv⟩
  have hold := R.contact_power
  rw [hQ, hN, hv] at hold
  norm_num at hold
  exact finiteSeparation_not_old_exact hold

end GaussianZ.EnlargedBlock

#print axioms GaussianZ.EnlargedBlock.Certificate.receiver_width
#print axioms GaussianZ.EnlargedBlock.Certificate.reproduction_rotation
#print axioms GaussianZ.EnlargedBlock.ReceiverAnalyticCertificate.receiver_comparison
#print axioms GaussianZ.EnlargedBlock.finiteSeparation
#print axioms GaussianZ.EnlargedBlock.finiteSeparation_no_exactReference
#print axioms GaussianZ.EnlargedBlock.Certificate.ofNewRegion
#print axioms GaussianZ.EnlargedBlock.Certificate.supporting_price
#print axioms GaussianZ.EnlargedBlock.Certificate.generalizedIntermediate
#print axioms GaussianZ.EnlargedBlock.finiteSeparation_optimal_widthQuad_neg
