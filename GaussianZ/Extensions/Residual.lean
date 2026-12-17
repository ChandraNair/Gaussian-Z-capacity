import Mathlib

/-!
# Residual algebra and exact obstructions

This is a standalone scalar/linear-algebra development, not a probability or
capacity proof. In particular `scalarGaussianKL`, `gaussianMutualInformation`
and the contact objects are formulas used in the frozen calculation; this file
does not identify them with actual measure-theoretic KL or mutual information.
The cloud-width counterexample, budget-feasible priced obstruction and RD
endpoint variational calculation are proved exactly. The general
negative-residual enlargement is not claimed.

Source: `gaussian_z_extensions.tex`, Section 7.
-/

noncomputable section

namespace GaussianZ.Residual

open scoped Matrix

def stateResidual (beta Rrot Ihat I1 I2 D2 : ℝ) : ℝ :=
  Rrot + beta * Ihat - I1 + (beta - 1) * (D2 - I2)

/-- The generalized intermediate/post residual at test width `u`. -/
def intermediateResidual (beta Ihat I1 Bu : ℝ) : ℝ :=
  beta * Ihat - I1 - (beta - 1) * Bu

/-- The normalized cloud residual at test width `u`; `d` is the vector
dimension, and `w` is the physical cloud width. -/
noncomputable def normalizedCloudResidual (d : ℕ) (u w B I2 D2 : ℝ) : ℝ :=
  B + (d : ℝ) / 2 * Real.log (u / w) - I2 + D2

/-- The source late-cloud residual (the case `u = w`, without needing to
simplify the logarithm). -/
def cloudResidual (B I2 D2 : ℝ) : ℝ := B - I2 + D2

/-- The original three-term residual decomposition. -/
theorem stateResidual_eq_source_decomposition
    (beta Rrot Ihat I1 I2 D2 Bw : ℝ) :
    stateResidual beta Rrot Ihat I1 I2 D2 =
      Rrot + intermediateResidual beta Ihat I1 Bw +
        (beta - 1) * cloudResidual Bw I2 D2 := by
  unfold stateResidual intermediateResidual cloudResidual
  ring

/-- Exact free-width coupling. The final logarithmic term is compulsory. -/
theorem free_width_identity (d : ℕ) (beta Rrot Ihat I1 I2 D2 u w Bu : ℝ) :
    stateResidual beta Rrot Ihat I1 I2 D2 =
      Rrot + intermediateResidual beta Ihat I1 Bu +
        (beta - 1) * normalizedCloudResidual d u w Bu I2 D2 -
        (beta - 1) * (d : ℝ) / 2 * Real.log (u / w) := by
  unfold stateResidual intermediateResidual normalizedCloudResidual
  ring

/-- The coupled sufficient test from the extension note. -/
theorem gamma_ge_intermediate_of_coupled_test
    (d : ℕ) (beta Rrot Ihat I1 I2 D2 u w Bu : ℝ)
    (hcoupled : 0 ≤ Rrot + (beta - 1) *
      (normalizedCloudResidual d u w Bu I2 D2 - (d : ℝ) / 2 * Real.log (u / w))) :
    intermediateResidual beta Ihat I1 Bu ≤
      stateResidual beta Rrot Ihat I1 I2 D2 := by
  rw [free_width_identity d beta Rrot Ihat I1 I2 D2 u w Bu]
  linarith

/-- In particular, a nonnegative coupled test and a nonnegative intermediate
comparison prove nonnegativity of the original residual. -/
theorem gamma_nonneg_of_coupled_test
    (d : ℕ) (beta Rrot Ihat I1 I2 D2 u w Bu : ℝ)
    (hcoupled : 0 ≤ Rrot + (beta - 1) *
      (normalizedCloudResidual d u w Bu I2 D2 - (d : ℝ) / 2 * Real.log (u / w)))
    (hpost : 0 ≤ intermediateResidual beta Ihat I1 Bu) :
    0 ≤ stateResidual beta Rrot Ihat I1 I2 D2 :=
  hpost.trans (gamma_ge_intermediate_of_coupled_test
    d beta Rrot Ihat I1 I2 D2 u w Bu hcoupled)

/-! ### Matrix form of the cloud Hessian sign -/

/-- The Hessian matrix displayed in equation (7) of the extension note. A
posterior covariance is supplied as `Sigma`; its positive-semidefiniteness is
kept as a hypothesis of the sign theorem. -/
noncomputable def cloudHessian {n : Type*} [DecidableEq n] (t w : ℝ) (Sigma : Matrix n n ℝ) : Matrix n n ℝ :=
  (t⁻¹ - w⁻¹) • (1 : Matrix n n ℝ) - (t ^ 2)⁻¹ • Sigma

/-- For `t ≥ w > 0`, the negative cloud Hessian is positive semidefinite. -/
theorem neg_cloudHessian_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {t w : ℝ} (ht : 0 < t) (hwt : w ≤ t) (hw : 0 < w)
    {Sigma : Matrix n n ℝ} (hSigma : Sigma.PosSemidef) :
    (-cloudHessian t w Sigma).PosSemidef := by
  have hcoeff : 0 ≤ w⁻¹ - t⁻¹ := by
    have h := one_div_le_one_div_of_le hw hwt
    simpa only [one_div, sub_nonneg] using h
  have hsq : 0 ≤ (t ^ 2)⁻¹ := by positivity
  have hpsd : ((w⁻¹ - t⁻¹) • (1 : Matrix n n ℝ) +
      (t ^ 2)⁻¹ • Sigma).PosSemidef :=
    (Matrix.PosSemidef.one.smul hcoeff).add (hSigma.smul hsq)
  have heq : -cloudHessian t w Sigma =
      (w⁻¹ - t⁻¹) • (1 : Matrix n n ℝ) + (t ^ 2)⁻¹ • Sigma := by
    ext i j
    simp [cloudHessian]
    ring
  rwa [heq]

/-- The nonnegativity conclusion when the exact cloud chain rule has already
isolated its KL and conditional-Jensen slacks. -/
theorem normalizedCloudResidual_nonneg_of_exact_slacks
    {C K J : ℝ} (hC : C = K + J) (hK : 0 ≤ K) (hJ : 0 ≤ J) : 0 ≤ C := by
  rw [hC]
  exact add_nonneg hK hJ

/-! ### Gaussian kernel calculation and failure at a smaller width -/

/-- The scalar Gaussian kernel quantity `B_t` for `Q ~ N(0,s)`. -/
noncomputable def gaussianKernelB (s t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (1 + s / t) + s / (2 * (s + t))

/-- Scalar Gaussian mutual information for signal variance `s` and final
noise variance `v`. -/
noncomputable def gaussianMutualInformation (s v : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (1 + s / v)

private lemma log_nine_eighths :
    Real.log (9 / 8 : ℝ) = 2 * Real.log 3 - 3 * Real.log 2 := by
  rw [show (9 / 8 : ℝ) = 3 ^ 2 / 2 ^ 3 by norm_num, Real.log_div, Real.log_pow,
    Real.log_pow]
  · ring
  · norm_num
  · norm_num

private lemma log_one_eighth : Real.log (1 / 8 : ℝ) = -3 * Real.log 2 := by
  rw [show (1 / 8 : ℝ) = 1 / 2 ^ 3 by norm_num, Real.log_div, Real.log_pow]
  · simp
  · norm_num
  · norm_num

private lemma log_two_ninths :
    Real.log (2 / 9 : ℝ) = Real.log 2 - 2 * Real.log 3 := by
  rw [show (2 / 9 : ℝ) = 2 / 3 ^ 2 by norm_num, Real.log_div, Real.log_pow]
  · ring
  · norm_num
  · norm_num

/-- At the source's smaller-width example, the normalized cloud term has the
exact value `1/4 + (1/2) log(2/9)`. -/
theorem smaller_width_cloud_value :
    normalizedCloudResidual 1 (1 / 2) 4
      (gaussianKernelB (1 / 2) (1 / 2))
      (gaussianMutualInformation (1 / 2) 4) 0 =
      1 / 4 + (1 / 2 : ℝ) * Real.log (2 / 9) := by
  rw [normalizedCloudResidual, gaussianKernelB, gaussianMutualInformation]
  norm_num only [Nat.cast_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    one_div, one_mul, zero_add, mul_zero, add_zero]
  rw [log_nine_eighths, log_one_eighth, log_two_ninths]
  ring

/-- The same example has positive cloud residual at the physical width `w`. -/
theorem physical_width_cloud_value :
    normalizedCloudResidual 1 4 4
      (gaussianKernelB (1 / 2) 4)
      (gaussianMutualInformation (1 / 2) 4) 0 = 1 / 18 := by
  rw [normalizedCloudResidual, gaussianKernelB, gaussianMutualInformation]
  norm_num only [Nat.cast_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    one_div, one_mul, zero_add, mul_zero, add_zero]
  rw [Real.log_one]
  ring

/-- Consequently the cloud comparison cannot be extended to arbitrary smaller
widths: this is an actual negative value, not merely an unsigned hypothesis. -/
theorem smaller_width_cloud_neg :
    normalizedCloudResidual 1 (1 / 2) 4
      (gaussianKernelB (1 / 2) (1 / 2))
      (gaussianMutualInformation (1 / 2) 4) 0 < 0 := by
  rw [smaller_width_cloud_value]
  have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 / 9 by norm_num)
  linarith

/-- The physical-width value is strictly positive in the same example. -/
theorem physical_width_cloud_pos :
    0 < normalizedCloudResidual 1 4 4
      (gaussianKernelB (1 / 2) 4)
      (gaussianMutualInformation (1 / 2) 4) 0 := by
  rw [physical_width_cloud_value]
  norm_num

/-! ### Contact data and a budget-feasible priced-dual obstruction -/

/-- Traditional channel and contact parameters. The equivalent degraded
channel uses `noise = a^(-2) - 1` and `budget2 = P2 / a^2`. -/
structure Contact where
  aSq : ℝ
  P1 : ℝ
  P2 : ℝ
  PV : ℝ

namespace Contact

/-- The usual scalar contact range; no positivity field is hidden in the data. -/
def Valid (c : Contact) : Prop :=
  0 < c.aSq ∧ c.aSq < 1 ∧ 0 < c.P1 ∧ 0 < c.P2 ∧ 0 ≤ c.PV ∧ c.PV ≤ c.P1

noncomputable def noise (c : Contact) : ℝ := c.aSq⁻¹ - 1
noncomputable def budget2 (c : Contact) : ℝ := c.P2 / c.aSq
noncomputable def A (c : Contact) : ℝ := 1 + c.PV
noncomputable def W (c : Contact) : ℝ := c.A + c.noise + c.budget2
noncomputable def beta (c : Contact) : ℝ :=
  (c.A + c.noise) / c.A * (1 + c.noise / c.budget2)
noncomputable def firstPrice (c : Contact) : ℝ :=
  (2 * (c.P1 + c.aSq⁻¹ + c.budget2))⁻¹
noncomputable def secondPrice (c : Contact) : ℝ :=
  c.firstPrice + (c.beta - 1) / (2 * (c.PV + c.aSq⁻¹ + c.budget2))
noncomputable def ell (c : Contact) : ℝ := 8 * c.A

/-- Weighted Gaussian support value at the chosen superposition contact. -/
noncomputable def weightedGaussianSupport (c : Contact) : ℝ :=
  (1 / 2 : ℝ) *
    (Real.log (c.P1 + c.aSq⁻¹ + c.budget2) +
      (c.beta - 1) * Real.log (c.PV + c.aSq⁻¹ + c.budget2) +
      Real.log c.A - c.beta * Real.log (c.PV + c.aSq⁻¹))

end Contact

/-- Input powers in the equivalent degraded channel. -/
structure InputPowers where
  first : ℝ
  secondPrime : ℝ

/-- Power admissibility is stated against the same contact budget. -/
def Contact.PowerAdmissible (c : Contact) (p : InputPowers) : Prop :=
  0 ≤ p.first ∧ 0 ≤ p.secondPrime ∧ p.first ≤ c.P1 ∧ p.secondPrime ≤ c.budget2

/-- Scalar centered-Gaussian KL divergence, as a function of actual and
reference variances. -/
noncomputable def scalarGaussianKL (actual reference : ℝ) : ℝ :=
  (actual / reference - 1 - Real.log (actual / reference)) / 2

/-- The priced dual objective. -/
noncomputable def pricedObjective (H lambda1 power1 lambda2 power2 : ℝ) : ℝ :=
  H - lambda1 * power1 - lambda2 * power2

/-- Scalar priced value of the physical Gaussian contact. -/
noncomputable def Contact.gaussianPricedValue (c : Contact) : ℝ :=
  pricedObjective c.weightedGaussianSupport c.firstPrice c.P1 c.secondPrice c.budget2

/-- Priced value of a trial with weighted information `H` and input powers `p`. -/
noncomputable def Contact.trialPricedValue (c : Contact) (p : InputPowers) (H : ℝ) : ℝ :=
  pricedObjective H c.firstPrice p.first c.secondPrice p.secondPrime

/-- The explicit traditional parameter point in equation (10) of the note. -/
noncomputable def obstructionContact : Contact := ⟨1 / 2, 1, 1 / 2, 0⟩

/-- Zero second-input power makes the trial budget feasible at that contact. -/
def obstructionPowers : InputPowers := ⟨1, 0⟩

theorem obstructionContact_valid : obstructionContact.Valid := by
  norm_num [Contact.Valid, obstructionContact]

theorem obstructionPowers_admissible : obstructionContact.PowerAdmissible obstructionPowers := by
  norm_num [Contact.PowerAdmissible, obstructionPowers, obstructionContact,
    Contact.budget2]

/-- All contact parameters used by the scalar obstruction evaluate to their
source values. -/
theorem obstructionContact_parameters :
    obstructionContact.noise = 1 ∧
    obstructionContact.budget2 = 1 ∧
    obstructionContact.A = 1 ∧
    obstructionContact.W = 3 ∧
    obstructionContact.beta = 4 ∧
    obstructionContact.firstPrice = 1 / 8 ∧
    obstructionContact.secondPrice = 5 / 8 ∧
    obstructionContact.ell = 8 := by
  norm_num [Contact.noise, Contact.budget2, Contact.A, Contact.W, Contact.beta,
    Contact.firstPrice, Contact.secondPrice, Contact.ell, obstructionContact]

private lemma log_three_halves :
    Real.log (3 / 2 : ℝ) = Real.log 3 - Real.log 2 := by
  rw [Real.log_div] <;> norm_num

private lemma log_eightyone_thirtyseconds :
    Real.log (81 / 32 : ℝ) = 4 * Real.log 3 - 5 * Real.log 2 := by
  rw [show (81 / 32 : ℝ) = 3 ^ 4 / 2 ^ 5 by norm_num, Real.log_div,
    Real.log_pow, Real.log_pow]
  · ring
  · norm_num
  · norm_num

private lemma log_twentyseven_quarters :
    Real.log (27 / 4 : ℝ) = 3 * Real.log 3 - 2 * Real.log 2 := by
  rw [show (27 / 4 : ℝ) = 3 ^ 3 / 2 ^ 2 by norm_num, Real.log_div,
    Real.log_pow, Real.log_pow]
  · ring
  · norm_num
  · norm_num

private lemma log_twentyseven_eighths :
    Real.log (27 / 8 : ℝ) = 3 * Real.log 3 - 3 * Real.log 2 := by
  rw [show (27 / 8 : ℝ) = 3 ^ 3 / 2 ^ 3 by norm_num, Real.log_div,
    Real.log_pow, Real.log_pow]
  · ring
  · norm_num
  · norm_num

/-- At the degenerate RD reproduction, the original post and cloud slacks are
zero. This statement is at the physical width, where no free-width logarithm
is present. -/
theorem degenerate_reproduction_original_slacks (beta Rrot : ℝ) :
    intermediateResidual beta 0 0 0 = 0 ∧
      cloudResidual 0 0 0 = 0 ∧
      stateResidual beta Rrot 0 0 0 0 = Rrot := by
  constructor
  · unfold intermediateResidual; ring
  constructor
  · unfold cloudResidual; ring
  · unfold stateResidual; ring

/-- Values of the three scalar Gaussian KL terms in the budget-feasible trial. -/
theorem obstruction_gaussian_kl_values :
    scalarGaussianKL 2 1 = (1 - Real.log 2) / 2 ∧
    scalarGaussianKL (3 / 2) 1 = (1 / 2 - Real.log (3 / 2 : ℝ)) / 2 ∧
    scalarGaussianKL 3 3 = 0 := by
  constructor
  · unfold scalarGaussianKL; norm_num
  constructor
  · unfold scalarGaussianKL; norm_num
  · unfold scalarGaussianKL; norm_num

/-- The exact residual of the explicit budget-feasible Gaussian trial. -/
theorem obstruction_residual_value :
    stateResidual 4
      (scalarGaussianKL 2 1 - 4 * scalarGaussianKL (3 / 2) 1) 0 0 0 0 =
      (1 / 2 : ℝ) * (Real.log (81 / 32) - 1) := by
  unfold stateResidual scalarGaussianKL
  norm_num only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, div_one,
    zero_mul, sub_zero, add_zero, mul_zero]
  rw [log_three_halves, log_eightyone_thirtyseconds]
  ring

/-- The rotation residual is strictly negative. -/
theorem obstruction_residual_neg :
    stateResidual 4
      (scalarGaussianKL 2 1 - 4 * scalarGaussianKL (3 / 2) 1) 0 0 0 0 < 0 := by
  rw [obstruction_residual_value, log_eightyone_thirtyseconds]
  have h2 := Real.log_two_gt_d9
  have h3 := Real.log_three_lt_d9
  norm_num at h2 h3 ⊢
  linarith

/-- The Gaussian weighted support value at the contact. -/
theorem obstruction_gaussian_support_value :
    obstructionContact.weightedGaussianSupport =
      (1 / 2 : ℝ) * Real.log (27 / 4) := by
  unfold Contact.weightedGaussianSupport Contact.beta Contact.A Contact.noise
    Contact.budget2 obstructionContact
  norm_num only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, add_zero,
    zero_add, sub_zero, one_div, inv_eq_one_div]
  norm_num [Real.log_one]
  rw [show Real.log 4 = 2 * Real.log 2 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring]
  rw [show (3 : ℝ) * Real.log 3 = 3 * Real.log 3 by rfl]
  rw [log_twentyseven_quarters]
  ring

/-- The scalar Gaussian priced value at the contact. -/
theorem obstruction_gaussian_priced_value :
    obstructionContact.gaussianPricedValue =
      (1 / 2 : ℝ) * Real.log (27 / 4) - 3 / 4 := by
  rw [Contact.gaussianPricedValue, obstruction_gaussian_support_value]
  unfold pricedObjective Contact.firstPrice Contact.secondPrice Contact.beta
    Contact.A Contact.noise Contact.budget2 obstructionContact
  simp only [Contact.firstPrice, Contact.budget2]
  norm_num
  ring

/-- The budget-feasible trial uses the scalar Gaussian information expression `(1/2) log 2`. -/
theorem obstruction_trial_priced_value :
    obstructionContact.trialPricedValue obstructionPowers
      (gaussianMutualInformation 1 1) =
      (1 / 2 : ℝ) * Real.log 2 - 1 / 8 := by
  unfold Contact.trialPricedValue pricedObjective gaussianMutualInformation
    Contact.firstPrice Contact.secondPrice Contact.beta Contact.A Contact.noise
    Contact.budget2 obstructionPowers obstructionContact
  norm_num

/-- Exact positive priced-dual gap. -/
theorem obstruction_priced_gap_value :
    obstructionContact.trialPricedValue obstructionPowers
        (gaussianMutualInformation 1 1) - obstructionContact.gaussianPricedValue =
      (1 / 2 : ℝ) * (5 / 4 - Real.log (27 / 8)) := by
  rw [obstruction_trial_priced_value, obstruction_gaussian_priced_value,
    log_twentyseven_quarters, log_twentyseven_eighths]
  ring

/-- The unrestricted priced dual therefore fails, even at the smaller input
powers actually used by the trial. -/
theorem obstruction_priced_dual_violation :
    obstructionContact.gaussianPricedValue <
      obstructionContact.trialPricedValue obstructionPowers
        (gaussianMutualInformation 1 1) := by
  rw [← sub_pos, obstruction_priced_gap_value, log_twentyseven_eighths]
  have h2 := Real.log_two_gt_d9
  have h3 := Real.log_three_lt_d9
  norm_num at h2 h3 ⊢
  linarith

/-- The unweighted information stays below the Gaussian support value. Hence
the preceding theorem is not a weighted-capacity counterexample. -/
theorem obstruction_information_below_gaussian_support :
    gaussianMutualInformation 1 1 < obstructionContact.weightedGaussianSupport := by
  rw [obstruction_gaussian_support_value]
  unfold gaussianMutualInformation
  norm_num only [div_one, one_div]
  have h := Real.log_lt_log (show (0 : ℝ) < 2 by norm_num)
    (show (2 : ℝ) < 27 / 4 by norm_num)
  linarith

/-! ### The whole `Q = A` negative-residual family -/

/-- The numerator in the accepted `Q=A` residual calculation. -/
noncomputable def qEqualsA_H (z : ℝ) : ℝ :=
  Real.log (1 + z) - z ^ 2 * Real.log 2 - z * (1 - z)

/-- The auxiliary function `z H'(z) - 2 H(z)`. -/
noncomputable def qEqualsA_L (z : ℝ) : ℝ :=
  2 * z - z ^ 2 / (1 + z) - 2 * Real.log (1 + z)

/-- The family residual `J(z) = H(z) / (2 z^2)`. -/
noncomputable def qEqualsA_J (z : ℝ) : ℝ := qEqualsA_H z / (2 * z ^ 2)

/-- Residual computed directly from the scalar Gaussian variances and
`beta = z^(-2)`. -/
noncomputable def qEqualsAResidual (z : ℝ) : ℝ :=
  stateResidual (z ^ 2)⁻¹
    (scalarGaussianKL 2 1 - (z ^ 2)⁻¹ * scalarGaussianKL (1 + z) 1) 0 0 0 0

/-- The direct Gaussian expression agrees with `J`. -/
theorem qEqualsAResidual_eq_J {z : ℝ} (hz : z ≠ 0) :
    qEqualsAResidual z = qEqualsA_J z := by
  unfold qEqualsAResidual qEqualsA_J qEqualsA_H stateResidual scalarGaussianKL
  field_simp [hz]
  ring

private lemma hasDerivAt_qEqualsA_L {z : ℝ} (hz : 0 ≤ z) :
    HasDerivAt qEqualsA_L (z ^ 2 / (1 + z) ^ 2) z := by
  have hz1 : (1 + z) ≠ 0 := by linarith
  have hone : HasDerivAt (fun x : ℝ => 1 + x) 1 z := by
    simpa only [id_eq] using (hasDerivAt_id z).const_add (1 : ℝ)
  have hlog : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + z)) z := by
    simpa using hone.log hz1
  have hderiv := (((hasDerivAt_id z).const_mul 2).sub
    (((hasDerivAt_id z).pow 2).div hone hz1)).sub (hlog.const_mul 2)
  unfold qEqualsA_L
  convert hderiv using 1
  · ext x
    simp [id]
  · simp only [id_eq, Pi.pow_apply]
    field_simp
    ring

private lemma qEqualsA_L_strictMonoOn : StrictMonoOn qEqualsA_L (Set.Ici 0) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
  · intro x hx
    exact (hasDerivAt_qEqualsA_L hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    exact (hasDerivAt_qEqualsA_L hx.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx0 : 0 < x := hx
    have hden : 0 < (1 + x) ^ 2 := by
      have : 0 < 1 + x := by linarith
      positivity
    exact div_pos (sq_pos_of_pos hx0) hden

private lemma qEqualsA_L_pos {z : ℝ} (hz : 0 < z) : 0 < qEqualsA_L z := by
  have h := qEqualsA_L_strictMonoOn (show (0 : ℝ) ∈ Set.Ici 0 by simp)
    (show z ∈ Set.Ici 0 by exact hz.le) hz
  simpa [qEqualsA_L] using h

private lemma hasDerivAt_qEqualsA_H {z : ℝ} (hz : 0 < z) :
    HasDerivAt qEqualsA_H
      (1 / (1 + z) - 2 * z * Real.log 2 - 1 + 2 * z) z := by
  have hz1 : (1 + z) ≠ 0 := by linarith
  have hone : HasDerivAt (fun x : ℝ => 1 + x) 1 z := by
    simpa only [id_eq] using (hasDerivAt_id z).const_add (1 : ℝ)
  have hlog : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + z)) z := by
    simpa using hone.log hz1
  have hquad : HasDerivAt (fun x : ℝ => x ^ 2 * Real.log 2)
      (2 * z * Real.log 2) z := by
    convert ((hasDerivAt_id z).pow 2).mul_const (Real.log 2) using 1
    · ext x
      simp [id]
    · simp [id]
  have hprod : HasDerivAt (fun x : ℝ => x * (1 - x)) (1 - 2 * z) z := by
    convert (hasDerivAt_id z).mul ((hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id z)) using 1
    · ext x
      simp [id]
    · simp [id]
      ring
  unfold qEqualsA_H
  convert (hlog.sub hquad).sub hprod using 1
  ring

private lemma qEqualsA_L_eq {z : ℝ} (hz : 0 < z) :
    qEqualsA_L z = z *
      (1 / (1 + z) - 2 * z * Real.log 2 - 1 + 2 * z) - 2 * qEqualsA_H z := by
  have hz1 : 1 + z ≠ 0 := by linarith
  unfold qEqualsA_L qEqualsA_H
  field_simp [hz1]
  ring

private lemma hasDerivAt_qEqualsA_J {z : ℝ} (hz : 0 < z) :
    HasDerivAt qEqualsA_J (qEqualsA_L z / (2 * z ^ 3)) z := by
  have hden : HasDerivAt (fun x : ℝ => 2 * x ^ 2) (4 * z) z := by
    convert ((hasDerivAt_id z).pow 2).const_mul 2 using 1
    · ext x
      simp [id]
    · simp [id]
      ring
  have hdiv := (hasDerivAt_qEqualsA_H hz).div hden (by positivity : 2 * z ^ 2 ≠ 0)
  have hderiv : HasDerivAt qEqualsA_J
      (((1 / (1 + z) - 2 * z * Real.log 2 - 1 + 2 * z) * (2 * z ^ 2) -
        qEqualsA_H z * (4 * z)) / (2 * z ^ 2) ^ 2) z := by
    exact hdiv
  convert hderiv using 1
  rw [qEqualsA_L_eq hz]
  field_simp [hz.ne']
  ring

private lemma qEqualsA_J_strictMonoOn : StrictMonoOn qEqualsA_J (Set.Ioi 0) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioi 0)
  · intro x hx
    exact (hasDerivAt_qEqualsA_J hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    exact (hasDerivAt_qEqualsA_J hx).hasDerivWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    have hx0 : 0 < x := hx
    exact div_pos (qEqualsA_L_pos hx0) (by positivity)

private lemma qEqualsA_J_one : qEqualsA_J 1 = 0 := by
  norm_num [qEqualsA_J, qEqualsA_H]

/-- Every member of the `Q=A` family has strictly negative residual. -/
theorem qEqualsAResidual_neg {z : ℝ} (hz : 0 < z) (hz1 : z < 1) :
    qEqualsAResidual z < 0 := by
  rw [qEqualsAResidual_eq_J hz.ne']
  have h := qEqualsA_J_strictMonoOn hz (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num) hz1
  rw [qEqualsA_J_one] at h
  exact h

/-! ### The `Q=A` family as valid traditional channel contacts -/

/-- Traditional parameters for the accepted `Q=A` family. Writing
`D = A + (1-A)z`, one has `a^2 = z/D`, `N = A(z^(-1)-1)`, and
`P2' = A`. -/
noncomputable def qEqualsAContact (A z : ℝ) : Contact :=
  { aSq := z / (A + (1 - A) * z)
    P1 := 2 * A - 1
    P2 := z / (A + (1 - A) * z) * A
    PV := A - 1 }

private lemma qEqualsAContact_denom_pos {A z : ℝ}
    (hA : 1 ≤ A) (hz : 0 < z) (hz1 : z < 1) : 0 < A + (1 - A) * z := by
  have hprod : 0 < A * (1 - z) := mul_pos (by linarith) (by linarith)
  nlinarith

private lemma qEqualsAContact_aSq_pos {A z : ℝ}
    (hA : 1 ≤ A) (hz : 0 < z) (hz1 : z < 1) :
    0 < (qEqualsAContact A z).aSq := by
  exact div_pos hz (qEqualsAContact_denom_pos hA hz hz1)

private lemma qEqualsAContact_A {A z : ℝ} :
    (qEqualsAContact A z).A = A := by
  unfold Contact.A qEqualsAContact
  dsimp
  ring

private lemma qEqualsAContact_noise {A z : ℝ}
    (hA : 1 ≤ A) (hz : 0 < z) (hz1 : z < 1) :
    (qEqualsAContact A z).noise = A * (z⁻¹ - 1) := by
  have hD := qEqualsAContact_denom_pos hA hz hz1
  unfold Contact.noise qEqualsAContact
  dsimp
  field_simp [hz.ne', hD.ne']
  ring

private lemma qEqualsAContact_budget2 {A z : ℝ}
    (hA : 1 ≤ A) (hz : 0 < z) (hz1 : z < 1) :
    (qEqualsAContact A z).budget2 = A := by
  have hD := qEqualsAContact_denom_pos hA hz hz1
  unfold Contact.budget2 qEqualsAContact
  dsimp
  field_simp [hD.ne', hz.ne']
  apply div_self
  nlinarith [hD]

private lemma qEqualsAContact_beta {A z : ℝ}
    (hA : 1 ≤ A) (hz : 0 < z) (hz1 : z < 1) :
    (qEqualsAContact A z).beta = (z ^ 2)⁻¹ := by
  have hA0 : 0 < A := by linarith
  rw [Contact.beta, qEqualsAContact_A, qEqualsAContact_noise hA hz hz1,
    qEqualsAContact_budget2 hA hz hz1]
  field_simp [hA0.ne', hz.ne']
  ring

/-- Every member is in the traditional contact range. -/
theorem qEqualsAContact_valid {A z : ℝ}
    (hA : 1 ≤ A) (hz : 0 < z) (hz1 : z < 1) :
    (qEqualsAContact A z).Valid := by
  have hD := qEqualsAContact_denom_pos hA hz hz1
  have haSq : 0 < (qEqualsAContact A z).aSq := qEqualsAContact_aSq_pos hA hz hz1
  have hzD : z < A + (1 - A) * z := by
    have : 0 < A * (1 - z) := mul_pos (by linarith) (by linarith)
    nlinarith
  refine ⟨haSq, ?_, ?_, ?_, ?_, ?_⟩
  · exact (div_lt_one hD).mpr hzD
  · dsimp [qEqualsAContact]
    linarith
  · exact mul_pos haSq (by linarith)
  · dsimp [qEqualsAContact]
    linarith
  · dsimp [qEqualsAContact]
    linarith

/-- Using all first-input power and zero second-input power is admissible at
 every member of the family. -/
theorem qEqualsAContact_fullFirstPower_admissible {A z : ℝ}
    (hA : 1 ≤ A) (hz : 0 < z) (hz1 : z < 1) :
    (qEqualsAContact A z).PowerAdmissible ⟨2 * A - 1, 0⟩ := by
  have hA0 : 0 < A := by linarith
  refine ⟨by dsimp; linarith, le_rfl, ?_, ?_⟩
  · rfl
  · rw [qEqualsAContact_budget2 hA hz hz1]
    exact hA0.le

/-- Concise statement of the contact-level obstruction: valid channel/contact
parameters and a power-admissible trial, with the source weight and a strictly
negative residual. -/
theorem qEqualsA_contact_obstruction {A z : ℝ}
    (hA : 1 ≤ A) (hz : 0 < z) (hz1 : z < 1) :
    (qEqualsAContact A z).Valid ∧
      (qEqualsAContact A z).PowerAdmissible ⟨2 * A - 1, 0⟩ ∧
      (qEqualsAContact A z).beta = (z ^ 2)⁻¹ ∧ qEqualsAResidual z < 0 :=
  ⟨qEqualsAContact_valid hA hz hz1,
    qEqualsAContact_fullFirstPower_admissible hA hz hz1,
    qEqualsAContact_beta hA hz hz1, qEqualsAResidual_neg hz hz1⟩

/-! ### Scalar Shannon-lower-bound variational minimum -/

/-- The scalar Gaussian Shannon-lower-bound objective on distortion `r`. -/
noncomputable def gaussianRDObjective (S ell r : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (S / r) + r / (2 * ell)

/-- When `S ≤ ell`, the endpoint `r = S` minimizes that objective over all
`0 < r ≤ S`. This is the variational calculation behind the zero reproduction;
it does not assume the Gaussian Shannon lower bound itself. -/
theorem gaussianRDObjective_isLeast {S ell : ℝ} (hS : 0 < S) (hSell : S ≤ ell) :
    IsLeast (gaussianRDObjective S ell '' Set.Ioc 0 S)
      (gaussianRDObjective S ell S) := by
  constructor
  · exact ⟨S, ⟨hS, le_rfl⟩, rfl⟩
  · rintro y ⟨r, ⟨hr, hrS⟩, rfl⟩
    have hell : 0 < ell := hS.trans_le hSell
    have hratio : 0 < r / S := div_pos hr hS
    have hlog := Real.log_le_sub_one_of_pos hratio
    have hlog' : 1 - r / S ≤ Real.log (S / r) := by
      calc
        1 - r / S ≤ -Real.log (r / S) := by linarith
        _ = Real.log (S / r) := by
          rw [← Real.log_inv]
          congr 1
          field_simp
    have hnonneg : 0 ≤ S - r := sub_nonneg.mpr hrS
    have hdist : (S - r) / (2 * ell) ≤ (S - r) / (2 * S) := by
      apply div_le_div_of_nonneg_left hnonneg (by positivity)
      nlinarith
    have hendpoint : gaussianRDObjective S ell S = S / (2 * ell) := by
      unfold gaussianRDObjective
      rw [div_self hS.ne', Real.log_one]
      ring
    have hscaled : (1 / 2 : ℝ) * (1 - r / S) ≤
        (1 / 2 : ℝ) * Real.log (S / r) := by linarith
    have hform : (1 - r / S) = (S - r) / S := by
      field_simp
    have hscaled' : (S - r) / (2 * S) ≤
        (1 / 2 : ℝ) * Real.log (S / r) := by
      calc
        (S - r) / (2 * S) = (1 / 2 : ℝ) * (1 - r / S) := by rw [hform]; ring
        _ ≤ (1 / 2 : ℝ) * Real.log (S / r) := hscaled
    have hsum : (S - r) / (2 * ell) + r / (2 * ell) = S / (2 * ell) := by ring
    rw [hendpoint]
    unfold gaussianRDObjective
    linarith


end GaussianZ.Residual

#print axioms GaussianZ.Residual.free_width_identity
#print axioms GaussianZ.Residual.gamma_nonneg_of_coupled_test
#print axioms GaussianZ.Residual.neg_cloudHessian_posSemidef
#print axioms GaussianZ.Residual.smaller_width_cloud_neg
#print axioms GaussianZ.Residual.physical_width_cloud_pos
#print axioms GaussianZ.Residual.obstruction_residual_neg
#print axioms GaussianZ.Residual.obstruction_priced_dual_violation
#print axioms GaussianZ.Residual.obstruction_information_below_gaussian_support
#print axioms GaussianZ.Residual.qEqualsA_contact_obstruction
#print axioms GaussianZ.Residual.gaussianRDObjective_isLeast
