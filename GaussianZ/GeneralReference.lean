import GaussianZ.V11.Main
import GaussianZ.OptimizedComparison
import GaussianZ.OptimizedRotation
import GaussianZ.ParameterDomain
import GaussianZ.PosteriorReplica

/-!
# Parameters at an enlarged-feasible Gaussian--Z contact

`GeneralReference` contains the parameter part of `V11.Reference`, but replaces
its fixed-width `contact_power` hypothesis by the full optimized-width contact
condition. No capacity or priced-dual statement is made here. The analytic
inputs for trials and reproductions remain hypotheses of the later assembly.

The conversion `ofReference` records compatibility with the old route. The
converse conversion `toReference` takes the old exact condition as an explicit
additional argument; it is deliberately not inferred from the new condition.
-/

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace GaussianZ.V11

/-- Physical normalized powers and private power at a contact satisfying the
manuscript's complete optimized-width test `Q ≥ A` and contact margin.
Unlike `Reference`, there is no fixed-width exact-boundary field. -/
structure GeneralReference where
  P₁ : ℝ
  P₂ : ℝ
  N₂ : ℝ
  P₁P_star : ℝ
  P₁_pos : 0 < P₁
  P₂_pos : 0 < P₂
  N₂_pos : 0 < N₂
  private_nonneg : 0 ≤ P₁P_star
  private_le : P₁P_star ≤ P₁
  contact : OptimizedComparison.NewRegion (1 + P₁P_star) N₂ P₂

namespace GeneralReference

/-- First conditional variance. -/
def a (G : GeneralReference) : ℝ := 1 + G.P₁P_star
/-- Intermediate conditional variance. -/
def b (G : GeneralReference) : ℝ := G.a + G.N₂
/-- Late conditional variance, also denoted `w` in the contact calculation. -/
def C (G : GeneralReference) : ℝ := G.b + G.P₂
/-- Unconditional late-output variance at full first-sender power. -/
def V (G : GeneralReference) : ℝ := G.P₁ + 1 + G.N₂ + G.P₂
/-- Sato--Costa contact weight. -/
def β (G : GeneralReference) : ℝ := G.b / G.a * (1 + G.N₂ / G.P₂)
/-- Reciprocal contact weight. -/
def θ (G : GeneralReference) : ℝ := 1 / G.β
/-- Complementary contact weight. -/
def δ (G : GeneralReference) : ℝ := 1 - G.θ
/-- The minimizing posterior-replica width. -/
def ell (G : GeneralReference) : ℝ := Real.sqrt (G.a * G.P₂)
/-- Normalized width used by the two-branch rotation estimate. -/
def K (G : GeneralReference) : ℝ := G.ell / G.a
/-- First physical total-power price. -/
def lambda₁ (G : GeneralReference) : ℝ := 1 / (2 * G.V)
/-- Second physical total-power price. -/
def lambda₂ (G : GeneralReference) : ℝ := (1 / G.V + (G.β - 1) / G.C) / 2
/-- The optimized-contact margin (nonnegative by `G.contact`). -/
def margin (G : GeneralReference) : ℝ := G.C - 4 * G.N₂ * G.δ - 8 * G.ell

/-- Gaussian reference value, with natural logarithms inherited from `F_G`. -/
def FG (G : GeneralReference) (n : ℕ) : ℝ :=
  F_G n G.β G.N₂ G.lambda₁ G.lambda₂ G.P₁ G.P₂ G.P₁P_star

/-- The same priced functional on an actual finitely constrained block trial. -/
def trialF {n : ℕ} {U : Type} [MeasurableSpace U]
    (G : GeneralReference) (trial : Trial n U) : ℝ :=
  F G.β G.N₂ G.lambda₁ G.lambda₂ trial

/-- Statewise divergences to the three actual contact Gaussians. -/
def D₁ {n : ℕ} {U : Type} [MeasurableSpace U]
    (G : GeneralReference) (trial : Trial n U) (u : U) : ℝ :=
  KLReal (trial.P_Y1_given_U u)
    (isotropicGaussian (mean (trial.P_X1_given_U u)) G.a)

def D_T {n : ℕ} {U : Type} [MeasurableSpace U]
    (G : GeneralReference) (trial : Trial n U) (u : U) : ℝ :=
  KLReal (trial.P_T_given_U G.N₂ u)
    (isotropicGaussian (mean (trial.P_X1_given_U u)) G.b)

def D₂ {n : ℕ} {U : Type} [MeasurableSpace U]
    (G : GeneralReference) (trial : Trial n U) (u : U) : ℝ :=
  KLReal (trial.P_Y2_given_U G.N₂ u)
    (isotropicGaussian (mean (trial.P_X1_given_U u)) G.C)

def D₂₀ {n : ℕ} {U : Type} [MeasurableSpace U]
    (G : GeneralReference) (trial : Trial n U) : ℝ :=
  KLReal (trial.P_Y2 G.N₂) (isotropicGaussian 0 G.V)

lemma a_pos (G : GeneralReference) : 0 < G.a := by
  unfold a
  linarith [G.private_nonneg]

lemma b_pos (G : GeneralReference) : 0 < G.b := by
  unfold b
  linarith [G.a_pos, G.N₂_pos]

lemma C_pos (G : GeneralReference) : 0 < G.C := by
  unfold C
  linarith [G.b_pos, G.P₂_pos]

lemma V_pos (G : GeneralReference) : 0 < G.V := by
  unfold V
  linarith [G.P₁_pos, G.N₂_pos, G.P₂_pos]

lemma a_le (G : GeneralReference) : G.a ≤ G.P₁ + 1 := by
  unfold a
  linarith [G.private_le]

/-- The rotation-side power restriction is retained, not hidden in width
feasibility. -/
lemma power_restriction (G : GeneralReference) : G.a ≤ G.P₂ := G.contact.1

lemma contact_margin_nonneg (G : GeneralReference) :
    0 ≤ OptimizedComparison.margin G.a G.N₂ G.P₂ := G.contact.2

lemma beta_eq_exactBoundary (G : GeneralReference) :
    G.β = ExactBoundary.beta G.a G.N₂ G.P₂ := rfl

lemma beta_eq_optimized (G : GeneralReference) :
    G.β = OptimizedRotation.contactBeta G.a G.N₂ G.P₂ := by
  rw [beta_eq_exactBoundary]
  unfold ExactBoundary.beta OptimizedRotation.contactBeta
  field_simp [G.a_pos.ne', G.P₂_pos.ne']

lemma beta_gt_one (G : GeneralReference) : 1 < G.β := by
  rw [beta_eq_exactBoundary]
  exact NewContact.ParameterAudit.beta_gt_one G.a G.N₂ G.P₂
    G.a_pos G.N₂_pos G.P₂_pos

lemma beta_pos (G : GeneralReference) : 0 < G.β := by linarith [G.beta_gt_one]
lemma beta_ge_one (G : GeneralReference) : 1 ≤ G.β := G.beta_gt_one.le

lemma theta_eq_exactBoundary (G : GeneralReference) :
    G.θ = ExactBoundary.theta G.a G.N₂ G.P₂ := by
  unfold θ ExactBoundary.theta
  rw [beta_eq_exactBoundary]

lemma theta_eq_enlarged (G : GeneralReference) :
    G.θ = EnlargedFrontier.theta G.a G.N₂ G.P₂ := by
  rw [theta_eq_exactBoundary, ExactBoundary.theta_eq G.a G.N₂ G.P₂
    G.a_pos G.N₂_pos G.P₂_pos]
  rfl

lemma theta_pos (G : GeneralReference) : 0 < G.θ := by
  unfold θ
  positivity [G.beta_pos]

lemma theta_lt_one (G : GeneralReference) : G.θ < 1 := by
  rw [theta_eq_enlarged]
  exact EnlargedFrontier.theta_lt_one G.a G.N₂ G.P₂ G.a_pos G.N₂_pos G.P₂_pos

lemma theta_add_delta (G : GeneralReference) : G.θ + G.δ = 1 := by
  unfold δ
  ring

lemma delta_pos (G : GeneralReference) : 0 < G.δ := by
  unfold δ
  linarith [G.theta_lt_one]

lemma delta_eq_exactBoundary (G : GeneralReference) :
    G.δ = OptimizedComparison.delta G.a G.N₂ G.P₂ := by
  unfold δ OptimizedComparison.delta
  rw [theta_eq_exactBoundary]

lemma beta_mul_theta (G : GeneralReference) : G.β * G.θ = 1 := by
  unfold θ
  field_simp [G.beta_pos.ne']

lemma beta_mul_delta (G : GeneralReference) : G.β * G.δ = G.β - 1 := by
  unfold δ
  rw [mul_sub, beta_mul_theta, mul_one]

lemma beta_sub_one (G : GeneralReference) :
    G.β - 1 = G.N₂ * G.C / (G.a * G.P₂) := by
  rw [beta_eq_exactBoundary]
  exact NewContact.ParameterAudit.beta_sub_one_eq G.a G.N₂ G.P₂
    G.a_pos G.N₂_pos G.P₂_pos

/-- The manuscript contact identity `N*w*θ/δ = A*Q`. -/
lemma contact_relation (G : GeneralReference) :
    G.N₂ * G.C * G.θ / G.δ = G.a * G.P₂ := by
  have h := NewContact.ParameterAudit.contact_relation G.a G.N₂ G.P₂
    G.a_pos G.N₂_pos G.P₂_pos
  rw [← theta_eq_exactBoundary] at h
  exact h

lemma contact_relation_mul (G : GeneralReference) :
    G.N₂ * G.C * G.θ = G.δ * (G.a * G.P₂) := by
  simpa [mul_comm] using (div_eq_iff G.delta_pos.ne').mp G.contact_relation

lemma beta_ge_smoothing_ratio (G : GeneralReference) : 1 + G.N₂ / G.a ≤ G.β := by
  have h : G.b / G.a = 1 + G.N₂ / G.a := by
    unfold b
    rw [add_div, div_self G.a_pos.ne']
  unfold β
  rw [h]
  have h₀ : 0 ≤ G.N₂ / G.a := div_nonneg G.N₂_pos.le G.a_pos.le
  have h₁ : 0 ≤ G.N₂ / G.P₂ := div_nonneg G.N₂_pos.le G.P₂_pos.le
  nlinarith [mul_nonneg h₀ h₁]

/-- Supporting hyperplane identity for the two physical power prices. -/
lemma supporting_weight (G : GeneralReference) :
    G.β / G.b = 1 / G.a + (G.β - 1) / G.C :=
  Algebra.supporting_weight_identity G.a G.N₂ G.P₂ G.b G.C G.β
    G.a_pos G.N₂_pos G.P₂_pos rfl rfl rfl

lemma lambda₁_pos (G : GeneralReference) : 0 < G.lambda₁ := by
  unfold lambda₁
  positivity [G.V_pos]

lemma lambda₂_pos (G : GeneralReference) : 0 < G.lambda₂ := by
  have h₁ : 0 < 1 / G.V := one_div_pos.mpr G.V_pos
  have h₂ : 0 < (G.β - 1) / G.C := div_pos (sub_pos.mpr G.beta_gt_one) G.C_pos
  unfold lambda₂
  linarith

lemma two_mul_lambda₁ (G : GeneralReference) : 2 * G.lambda₁ = 1 / G.V := by
  unfold lambda₁
  ring

lemma two_mul_lambda₂ (G : GeneralReference) :
    2 * G.lambda₂ = 1 / G.V + (G.β - 1) / G.C := by
  unfold lambda₂
  ring

lemma ell_pos (G : GeneralReference) : 0 < G.ell :=
  Real.sqrt_pos.2 (mul_pos G.a_pos G.P₂_pos)

lemma ell_sq (G : GeneralReference) : G.ell ^ 2 = G.a * G.P₂ :=
  Real.sq_sqrt (mul_nonneg G.a_pos.le G.P₂_pos.le)

lemma a_le_ell (G : GeneralReference) : G.a ≤ G.ell := by
  have hsA : Real.sqrt (G.a * G.a) = G.a := by
    rw [show G.a * G.a = G.a ^ 2 by ring, Real.sqrt_sq G.a_pos.le]
  calc
    G.a = Real.sqrt (G.a * G.a) := hsA.symm
    _ ≤ Real.sqrt (G.a * G.P₂) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left G.power_restriction G.a_pos.le)

lemma one_le_K (G : GeneralReference) : 1 ≤ G.K :=
  (one_le_div G.a_pos).2 G.a_le_ell

/-- Exact optimal-width factorization in the generalized parameter object. -/
lemma widthQuad_optimal (G : GeneralReference) :
    OptimizedComparison.widthQuad G.a G.N₂ G.P₂ G.ell =
      -G.ell * OptimizedComparison.margin G.a G.N₂ G.P₂ :=
  OptimizedComparison.widthQuad_optimal G.a G.N₂ G.P₂
    (mul_nonneg G.a_pos.le G.P₂_pos.le)

lemma widthQuad_optimal_nonpos (G : GeneralReference) :
    OptimizedComparison.widthQuad G.a G.N₂ G.P₂ G.ell ≤ 0 := by
  rw [G.widthQuad_optimal]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr G.ell_pos.le)
    G.contact_margin_nonneg

/-- The full contact-margin inequality, using the same natural square root and
normalized physical powers as the manuscript. -/
lemma contact_margin (G : GeneralReference) :
    8 * G.ell ≤ G.C - 4 * G.N₂ * G.δ := by
  have hm := G.contact_margin_nonneg
  unfold OptimizedComparison.margin OptimizedComparison.delta at hm
  rw [← theta_eq_exactBoundary] at hm
  exact sub_nonneg.mp hm

lemma margin_nonneg (G : GeneralReference) : 0 ≤ G.margin := by
  unfold margin
  linarith [G.contact_margin]

/-- The constant term of the actual replica polynomial is exactly `4*A*Q`. -/
lemma replica_width_constant (G : GeneralReference) :
    4 * G.N₂ * G.C * G.θ / G.δ = 4 * G.a * G.P₂ := by
  calc
    4 * G.N₂ * G.C * G.θ / G.δ =
        4 * (G.N₂ * G.C * G.θ / G.δ) := by ring
    _ = 4 * (G.a * G.P₂) := by rw [G.contact_relation]
    _ = 4 * G.a * G.P₂ := by ring

/-- The selected width discharges the scalar condition in
`PosteriorReplica.ReplicaReceiverCertificate` without any legacy threshold. -/
lemma replica_width (G : GeneralReference) :
    4 * G.ell ^ 2 + (4 * G.N₂ * G.δ - G.C) * G.ell +
      4 * G.N₂ * G.C * G.θ / G.δ ≤ 0 := by
  rw [replica_width_constant]
  have h := G.widthQuad_optimal_nonpos
  unfold OptimizedComparison.widthQuad at h
  rw [← delta_eq_exactBoundary] at h
  exact h

/-- The explicit Gaussian reference tensorizes exactly; this is only an
identity for the Gaussian objective, not a claim about arbitrary trials. -/
lemma block_reference (G : GeneralReference) (n : ℕ) :
    G.FG n = (n : ℝ) * G.FG 1 := by
  unfold FG F_G gaussianEntropy
  push_cast
  ring

/-- Legacy exact contacts form a subset of generalized contacts. -/
def ofReference (R : Reference) : GeneralReference where
  P₁ := R.P₁
  P₂ := R.P₂
  N₂ := R.N₂
  P₁P_star := R.P₁P_star
  P₁_pos := R.P₁_pos
  P₂_pos := R.P₂_pos
  N₂_pos := R.N₂_pos
  private_nonneg := R.private_nonneg
  private_le := R.private_le
  contact := OptimizedComparison.old_region_subset_new R.a R.N₂ R.P₂
    R.a_pos R.N₂_pos R.P₂_pos.le R.contact_power

/-- Returning to the old interface is an explicitly gated transition. -/
def toReference (G : GeneralReference)
    (hExact : ExactBoundary.T G.a G.N₂ ≤ G.P₂) : Reference where
  P₁ := G.P₁
  P₂ := G.P₂
  N₂ := G.N₂
  P₁P_star := G.P₁P_star
  P₁_pos := G.P₁_pos
  P₂_pos := G.P₂_pos
  N₂_pos := G.N₂_pos
  private_nonneg := G.private_nonneg
  private_le := G.private_le
  contact_power := hExact

@[simp] lemma ofReference_a (R : Reference) : (ofReference R).a = R.a := rfl
@[simp] lemma ofReference_b (R : Reference) : (ofReference R).b = R.b := rfl
@[simp] lemma ofReference_C (R : Reference) : (ofReference R).C = R.C := rfl
@[simp] lemma ofReference_V (R : Reference) : (ofReference R).V = R.V := rfl
@[simp] lemma ofReference_beta (R : Reference) : (ofReference R).β = R.β := rfl
@[simp] lemma ofReference_lambda₁ (R : Reference) :
    (ofReference R).lambda₁ = R.lambda₁ := rfl
@[simp] lemma ofReference_lambda₂ (R : Reference) :
    (ofReference R).lambda₂ = R.lambda₂ := rfl
@[simp] lemma ofReference_FG (R : Reference) (n : ℕ) :
    (ofReference R).FG n = R.FG n := rfl

@[simp] lemma toReference_a (G : GeneralReference) (hExact) :
    (toReference G hExact).a = G.a := rfl
@[simp] lemma toReference_b (G : GeneralReference) (hExact) :
    (toReference G hExact).b = G.b := rfl
@[simp] lemma toReference_C (G : GeneralReference) (hExact) :
    (toReference G hExact).C = G.C := rfl
@[simp] lemma toReference_V (G : GeneralReference) (hExact) :
    (toReference G hExact).V = G.V := rfl
@[simp] lemma toReference_beta (G : GeneralReference) (hExact) :
    (toReference G hExact).β = G.β := rfl
@[simp] lemma toReference_lambda₁ (G : GeneralReference) (hExact) :
    (toReference G hExact).lambda₁ = G.lambda₁ := rfl
@[simp] lemma toReference_lambda₂ (G : GeneralReference) (hExact) :
    (toReference G hExact).lambda₂ = G.lambda₂ := rfl
@[simp] lemma toReference_FG (G : GeneralReference) (hExact) (n : ℕ) :
    (toReference G hExact).FG n = G.FG n := rfl

/-- Optimized-width rotation on the same actual reproduction kernels used by
V11. The only contact inputs are the new power restriction and margin. -/
lemma optimized_reproduction_rotation {n : ℕ} (G : GeneralReference)
    (Qc : Reproduction n)
    (hSub : ∀ᵐ q ∂Qc.ν, DirectionalSubgaussianAbout G.ell (Qc.κ q) q)
    (hFin : ∀ᵐ q ∂Qc.ν, KL (Qc.κ q) (isotropicGaussian q G.a) ≠ ∞)
    (hInt₁ : Integrable (fun q => KLReal (Qc.κ q) (isotropicGaussian q G.a)) Qc.ν)
    (hIntT : Integrable (fun q => KLReal
      (addIndependent Qc.κ (isotropicGaussian 0 G.N₂) q)
      (isotropicGaussian q G.b)) Qc.ν) :
    G.β * Qc.averagedDiv (addIndependent Qc.κ (isotropicGaussian 0 G.N₂)) G.b ≤
      Qc.averagedDiv Qc.κ G.a := by
  rw [beta_eq_optimized]
  apply OptimizedRotation.optimized_reproduction_rotation Qc G.a G.N₂ G.P₂
    G.a_pos G.N₂_pos G.P₂_pos G.power_restriction _ hSub hFin hInt₁ hIntT
  rw [← theta_eq_enlarged]
  exact G.contact_margin

end GeneralReference

/-- A concrete generalized contact strictly beyond the old exact boundary.
Here `P₁=P₁P_star=1`, hence `(A,N,Q)=(2,512,2048)`. -/
def finiteSeparationReference : GeneralReference where
  P₁ := 1
  P₂ := 2048
  N₂ := 512
  P₁P_star := 1
  P₁_pos := by norm_num
  P₂_pos := by norm_num
  N₂_pos := by norm_num
  private_nonneg := by norm_num
  private_le := by norm_num
  contact := by
    norm_num only [show (1 : ℝ) + 1 = 2 by norm_num]
    exact OptimizedComparison.finite_separation_new

namespace finiteSeparationReference

lemma a_eq : finiteSeparationReference.a = 2 := by
  norm_num [finiteSeparationReference, GeneralReference.a]
lemma N_eq : finiteSeparationReference.N₂ = 512 := rfl
lemma Q_eq : finiteSeparationReference.P₂ = 2048 := rfl
lemma ell_eq : finiteSeparationReference.ell = 64 := by
  unfold GeneralReference.ell
  rw [a_eq, Q_eq, show (2 : ℝ) * 2048 = 64 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

lemma margin_exact : OptimizedComparison.margin finiteSeparationReference.a
    finiteSeparationReference.N₂ finiteSeparationReference.P₂ = 10762 / 1285 := by
  rw [a_eq, N_eq, Q_eq]
  exact OptimizedComparison.finite_separation_margin

lemma margin_pos : 0 < OptimizedComparison.margin finiteSeparationReference.a
    finiteSeparationReference.N₂ finiteSeparationReference.P₂ := by
  rw [margin_exact]
  norm_num

lemma F_value : ExactBoundary.F finiteSeparationReference.a
    finiteSeparationReference.N₂ finiteSeparationReference.P₂ = -1493807104 := by
  rw [a_eq, N_eq, Q_eq]
  norm_num [ExactBoundary.F, ExactBoundary.B]

lemma F_neg : ExactBoundary.F finiteSeparationReference.a
    finiteSeparationReference.N₂ finiteSeparationReference.P₂ < 0 := by
  rw [F_value]
  norm_num

lemma not_legacy : ¬ ExactBoundary.T finiteSeparationReference.a
    finiteSeparationReference.N₂ ≤ finiteSeparationReference.P₂ := by
  rw [a_eq, N_eq, Q_eq]
  exact OptimizedComparison.finite_separation_not_old

end finiteSeparationReference

/-- Finite separation is inhabited by an actual generalized-reference value,
not merely by an uninstantiated scalar tuple. -/
theorem exists_strictly_beyond_legacy :
    ∃ G : GeneralReference,
      0 < OptimizedComparison.margin G.a G.N₂ G.P₂ ∧
      ExactBoundary.F G.a G.N₂ G.P₂ < 0 :=
  ⟨finiteSeparationReference, finiteSeparationReference.margin_pos,
    finiteSeparationReference.F_neg⟩

end GaussianZ.V11

#print axioms GaussianZ.V11.GeneralReference.contact_relation
#print axioms GaussianZ.V11.GeneralReference.replica_width
#print axioms GaussianZ.V11.GeneralReference.optimized_reproduction_rotation
#print axioms GaussianZ.V11.GeneralReference.ofReference
#print axioms GaussianZ.V11.finiteSeparationReference.F_value
#print axioms GaussianZ.V11.finiteSeparationReference.F_neg
#print axioms GaussianZ.V11.exists_strictly_beyond_legacy
