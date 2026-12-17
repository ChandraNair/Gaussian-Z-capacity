import GaussianZ.V11.ArchiveCompat
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Tactic.FunProp

/-!
# Gaussian Z-interference channel: measure-theoretic model

The blocklength is arbitrary. The Euclidean norm is the usual ℓ² norm rather
than the sup norm on a function space. Probability measures and kernels describe
an arbitrary auxiliary and the independent inputs; all the noise distributions
are actual Mathlib Gaussian measures. In particular N₁ is fixed to 1.

The real-valued differential entropy is used only when the accompanying
finiteness predicate holds. This is important because the total Bochner integral
and `ENNReal.toReal` otherwise take values with no finite-entropy interpretation.
No analytic finiteness assertion is built into the definitions or assumed as an
axiom.
-/

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace GaussianZ.V11

/-- The input and output space of a length-`n` real channel block. -/
abbrev Block (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Gaussian distribution with mean `m` and isotropic covariance `v Iₙ`.
The intended parameters always satisfy `0 ≤ v`; zero variance is allowed. -/
def isotropicGaussian {n : ℕ} (m : Block n) (v : ℝ) : Measure (Block n) :=
  multivariateGaussian m (v • (1 : Matrix (Fin n) (Fin n) ℝ))

instance isotropicGaussian_isProbabilityMeasure {n : ℕ} (m : Block n) (v : ℝ) :
    IsProbabilityMeasure (isotropicGaussian m v) := by
  unfold isotropicGaussian
  infer_instance

/-- The expectation of squared Euclidean norm. -/
def secondMoment {n : ℕ} (P : Measure (Block n)) : ℝ :=
  ∫ x, ‖x‖ ^ 2 ∂P

/-- The finite-second-moment condition needed for the real-valued expectation. -/
def HasFiniteSecondMoment {n : ℕ} (P : Measure (Block n)) : Prop :=
  Integrable (fun x => ‖x‖ ^ 2) P

theorem isotropicGaussian_finiteSecondMoment {n : ℕ} (m : Block n) (v : ℝ) :
    HasFiniteSecondMoment (isotropicGaussian m v) := by
  unfold HasFiniteSecondMoment isotropicGaussian
  exact IsGaussian.memLp_two_id.integrable_norm_pow' (p := 2)

/-- Expected vector (its conditional uses are under finite second moments). -/
def mean {n : ℕ} (P : Measure (Block n)) : Block n :=
  ∫ x, x ∂P

/-- The trace of the covariance matrix. -/
def varianceTrace {n : ℕ} (P : Measure (Block n)) : ℝ :=
  ∫ x, ‖x - mean P‖ ^ 2 ∂P

/-- Differential entropy, in nats, of a distribution with Lebesgue density.
Only `HasFiniteDifferentialEntropy P` gives this total definition its intended
finite-real interpretation. -/
def differentialEntropy {n : ℕ} (P : Measure (Block n)) : ℝ :=
  -∫ x, Real.log ((P.rnDeriv volume x).toReal) ∂P

/-- The domain on which `differentialEntropy` is a finite differential entropy. -/
def HasFiniteDifferentialEntropy {n : ℕ} (P : Measure (Block n)) : Prop :=
  P ≪ volume ∧ Integrable (fun x => Real.log ((P.rnDeriv volume x).toReal)) P

/-- Conditional differential entropy, computed using the given conditional kernel. -/
def conditionalDifferentialEntropy {n : ℕ} {U : Type*} [MeasurableSpace U]
    (P_U : Measure U) (κ : Kernel U (Block n)) : ℝ :=
  ∫ u, differentialEntropy (κ u) ∂P_U

/-- Domain of finite conditional differential entropy. The integral over the
auxiliary variable must also be integrable, not merely finite in each state. -/
def HasFiniteConditionalDifferentialEntropy {n : ℕ} {U : Type*} [MeasurableSpace U]
    (P_U : Measure U) (κ : Kernel U (Block n)) : Prop :=
  (∀ᵐ u ∂P_U, HasFiniteDifferentialEntropy (κ u)) ∧
    Integrable (fun u => differentialEntropy (κ u)) P_U

/-- The canonical (possibly infinite) KL divergence is Mathlib's measure KL. -/
abbrev KL {α : Type*} [MeasurableSpace α] (P Q : Measure α) : ℝ≥0∞ := klDiv P Q

/-- Real-valued KL divergence is only to be used with finiteness of `KL P Q`. -/
def KLReal {α : Type*} [MeasurableSpace α] (P Q : Measure α) : ℝ :=
  (KL P Q).toReal

/-- Mutual information in nats, defined by a measure-theoretic KL divergence. -/
def mutualInformation {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure (α × β)) : ℝ≥0∞ :=
  KL P ((P.map Prod.fst).prod (P.map Prod.snd))

/-- Independent addition of a distribution to a conditional distribution. -/
def addIndependent {n : ℕ} {U : Type*} [MeasurableSpace U]
    (κ : Kernel U (Block n)) (ν : Measure (Block n)) : Kernel U (Block n) :=
  (κ.prod (Kernel.const U ν)).map (fun x : Block n × Block n => x.1 + x.2)

/-- Independent addition of two block distributions. -/
def independentSum {n : ℕ} (P Q : Measure (Block n)) : Measure (Block n) :=
  (P.prod Q).map (fun x : Block n × Block n => x.1 + x.2)

theorem addIndependent_apply {n : ℕ} {U : Type*} [MeasurableSpace U]
    (κ : Kernel U (Block n)) (ν : Measure (Block n))
    [IsMarkovKernel κ] [IsProbabilityMeasure ν] (u : U) :
    addIndependent κ ν u = independentSum (κ u) ν := by
  unfold addIndependent independentSum
  rw [Kernel.map_apply _ (by fun_prop), Kernel.prod_apply]
  simp

instance addIndependent_isMarkovKernel {n : ℕ} {U : Type*} [MeasurableSpace U]
    (κ : Kernel U (Block n)) (ν : Measure (Block n))
    [IsMarkovKernel κ] [IsProbabilityMeasure ν] :
    IsMarkovKernel (addIndependent κ ν) := by
  unfold addIndependent
  exact Kernel.IsMarkovKernel.map _ (by fun_prop)

/-- Independent sums preserve finite second moments. -/
theorem independentSum_finiteSecondMoment {n : ℕ} (P Q : Measure (Block n))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : HasFiniteSecondMoment P) (hQ : HasFiniteSecondMoment Q) :
    HasFiniteSecondMoment (independentSum P Q) := by
  have hP₂ : MemLp id 2 P :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2 hP
  have hQ₂ : MemLp id 2 Q :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2 hQ
  have hs : MemLp (fun p : Block n × Block n => p.1 + p.2) 2 (P.prod Q) :=
    (hP₂.comp_fst Q).add (hQ₂.comp_snd P)
  have hs' : MemLp id 2 (independentSum P Q) := by
    unfold independentSum
    exact (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).2 hs
  exact (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).1 hs'

/-- A trial consists of an arbitrary auxiliary distribution, the conditional
first-user kernel, and the independent second-user distribution. The auxiliary
is standard Borel; its first-user kernel is an arbitrary Markov kernel. The
power conditions require finite trial powers, not physical-power constraints. -/
structure Trial (n : ℕ) (U : Type*) [MeasurableSpace U] where
  standardBorel : StandardBorelSpace U
  P_U : Measure U
  probability_U : IsProbabilityMeasure P_U
  P_X1_given_U : Kernel U (Block n)
  markov_X1 : IsMarkovKernel P_X1_given_U
  P_X2 : Measure (Block n)
  probability_X2 : IsProbabilityMeasure P_X2
  finitePower_X1 : HasFiniteSecondMoment (P_U.bind ⇑P_X1_given_U)
  finitePower_X2 : HasFiniteSecondMoment P_X2

attribute [instance] Trial.probability_U Trial.markov_X1 Trial.probability_X2

namespace Trial

variable {n : ℕ} {U : Type*} [MeasurableSpace U]

/-- First input distribution. -/
def P_X1 (trial : Trial n U) : Measure (Block n) :=
  trial.P_U.bind ⇑trial.P_X1_given_U

instance probability_X1 (trial : Trial n U) : IsProbabilityMeasure trial.P_X1 := by
  unfold P_X1
  infer_instance

/-- Joint distribution of auxiliary and first input. -/
def P_UX1 (trial : Trial n U) : Measure (U × Block n) :=
  trial.P_U.compProd trial.P_X1_given_U

/-- Joint input distribution, with `(U,X₁)` independent of `X₂`. -/
def P_UX1X2 (trial : Trial n U) : Measure ((U × Block n) × Block n) :=
  trial.P_UX1.prod trial.P_X2

/-- `Y₁ = X₁ + Z₁`, with first noise variance normalized to 1. -/
def P_Y1_given_U (trial : Trial n U) : Kernel U (Block n) :=
  addIndependent trial.P_X1_given_U (isotropicGaussian 0 1)

/-- `T = Y₁ + Z₂`. The second noise is independent and has covariance `N₂ Iₙ`. -/
def P_T_given_U (trial : Trial n U) (N₂ : ℝ) : Kernel U (Block n) :=
  addIndependent trial.P_Y1_given_U (isotropicGaussian 0 N₂)

/-- `Y₂ = T + X₂`, with independent second-user input. -/
def P_Y2_given_U (trial : Trial n U) (N₂ : ℝ) : Kernel U (Block n) :=
  addIndependent (trial.P_T_given_U N₂) trial.P_X2

instance markov_Y1 (trial : Trial n U) : IsMarkovKernel trial.P_Y1_given_U := by
  unfold P_Y1_given_U
  infer_instance

instance markov_T (trial : Trial n U) (N₂ : ℝ) : IsMarkovKernel (trial.P_T_given_U N₂) := by
  unfold P_T_given_U
  infer_instance

instance markov_Y2 (trial : Trial n U) (N₂ : ℝ) : IsMarkovKernel (trial.P_Y2_given_U N₂) := by
  unfold P_Y2_given_U
  infer_instance

/-- The first output distribution. -/
def P_Y1 (trial : Trial n U) : Measure (Block n) :=
  trial.P_U.bind ⇑trial.P_Y1_given_U

/-- The intermediate output distribution. -/
def P_T (trial : Trial n U) (N₂ : ℝ) : Measure (Block n) :=
  trial.P_U.bind ⇑(trial.P_T_given_U N₂)

/-- The second output distribution. -/
def P_Y2 (trial : Trial n U) (N₂ : ℝ) : Measure (Block n) :=
  trial.P_U.bind ⇑(trial.P_Y2_given_U N₂)

instance probability_Y1 (trial : Trial n U) : IsProbabilityMeasure trial.P_Y1 := by
  unfold P_Y1
  infer_instance

instance probability_T (trial : Trial n U) (N₂ : ℝ) : IsProbabilityMeasure (trial.P_T N₂) := by
  unfold P_T
  infer_instance

instance probability_Y2 (trial : Trial n U) (N₂ : ℝ) : IsProbabilityMeasure (trial.P_Y2 N₂) := by
  unfold P_Y2
  infer_instance

/-- Finiteness obligations for the four differential entropies used in `F`.
Gaussian smoothing of finite-power inputs should imply these conditions; the
definition deliberately does not silently assume that theorem. -/
def OutputsFinite (trial : Trial n U) (N₂ : ℝ) : Prop :=
  HasFiniteDifferentialEntropy (trial.P_Y2 N₂) ∧
  HasFiniteConditionalDifferentialEntropy trial.P_U (trial.P_Y2_given_U N₂) ∧
  HasFiniteConditionalDifferentialEntropy trial.P_U trial.P_Y1_given_U ∧
  HasFiniteConditionalDifferentialEntropy trial.P_U (trial.P_T_given_U N₂)

end Trial

/-- Block priced trial objective, with natural logarithms and `N₁ = 1`. -/
def F {n : ℕ} {U : Type*} [MeasurableSpace U]
    (β N₂ «λ₁» «λ₂» : ℝ) (trial : Trial n U) : ℝ :=
  differentialEntropy (trial.P_Y2 N₂) +
    (β - 1) * conditionalDifferentialEntropy trial.P_U (trial.P_Y2_given_U N₂) +
    conditionalDifferentialEntropy trial.P_U trial.P_Y1_given_U -
    β * conditionalDifferentialEntropy trial.P_U (trial.P_T_given_U N₂) -
    «λ₁» * secondMoment trial.P_X1 - «λ₂» * secondMoment trial.P_X2

/-- The entropy of the positive-variance isotropic Gaussian, in nats. The
identification with `differentialEntropy` is a separate analytic theorem. -/
def gaussianEntropy (n : ℕ) (v : ℝ) : ℝ :=
  (n : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * v) / 2

/-- Gaussian objective at arbitrary trial total powers and private power.
All actual output variances are positive for admissible parameters. -/
def F_G (n : ℕ) (β N₂ «λ₁» «λ₂» p₁ p₂ P₁P : ℝ) : ℝ :=
  gaussianEntropy n (p₁ + 1 + N₂ + p₂) +
    (β - 1) * gaussianEntropy n (P₁P + 1 + N₂ + p₂) +
    gaussianEntropy n (P₁P + 1) - β * gaussianEntropy n (P₁P + 1 + N₂) -
    «λ₁» * (n : ℝ) * p₁ - «λ₂» * (n : ℝ) * p₂

/-- Gaussian feasibility allows arbitrary finite trial powers and private power
between zero and the first total power. -/
def GaussianFeasible (p₁ p₂ P₁P : ℝ) : Prop :=
  0 ≤ p₁ ∧ 0 ≤ p₂ ∧ 0 ≤ P₁P ∧ P₁P ≤ p₁

/-- Actual independent Gaussian superposition inputs. The auxiliary and the
private part are sampled from their product Gaussian distribution; `X₁` is
their vector sum. The second-user input is an independent Gaussian because
`Trial` forms the product with it. For `GaussianFeasible p₁ p₂ P₁P`, these
have precisely the intended nonnegative variances. -/
def gaussianTrial (n : ℕ) (p₁ p₂ P₁P : ℝ) : Trial n (Block n) := by
  let P_U := isotropicGaussian (0 : Block n) (p₁ - P₁P)
  let P_X1P := isotropicGaussian (0 : Block n) P₁P
  let P_UX1P := P_U.prod P_X1P
  let f : Block n × Block n → Block n := fun p => p.1 + p.2
  haveI : IsProbabilityMeasure P_U := by dsimp [P_U]; infer_instance
  haveI : IsProbabilityMeasure P_X1P := by dsimp [P_X1P]; infer_instance
  haveI : IsProbabilityMeasure P_UX1P := by dsimp [P_UX1P]; infer_instance
  refine { standardBorel := inferInstance
           P_U := P_U
           probability_U := inferInstance
           P_X1_given_U := condDistrib f Prod.fst P_UX1P
           markov_X1 := inferInstance
           P_X2 := isotropicGaussian 0 p₂
           probability_X2 := inferInstance
           finitePower_X1 := ?_
           finitePower_X2 := isotropicGaussian_finiteSecondMoment 0 p₂ }
  have hmap : P_UX1P.map Prod.fst = P_U := by simp [P_UX1P]
  have hcomp := condDistrib_comp_map (μ := P_UX1P) (X := Prod.fst) (Y := f)
    (by fun_prop) (by fun_prop)
  have hcomp' : P_U.bind ⇑(condDistrib f Prod.fst P_UX1P) = P_UX1P.map f := by
    simpa only [hmap] using hcomp
  rw [hcomp']
  exact independentSum_finiteSecondMoment P_U P_X1P
    (isotropicGaussian_finiteSecondMoment 0 _) (isotropicGaussian_finiteSecondMoment 0 _)

/-- Candidate values of the unrestricted objective, over all standard Borel
auxiliaries in the fixed universe. A proof of finite output entropies is needed
to verify directly that `F` has the textbook finite interpretation on all trials. -/
def trialValues (n : ℕ) (β N₂ «λ₁» «λ₂» : ℝ) : Set ℝ :=
  {f | ∃ (U : Type) (mU : MeasurableSpace U) (trial : @Trial n U mU),
    f = @F n U mU β N₂ «λ₁» «λ₂» trial}

/-- Unrestricted dual, over all finite trial powers.
Since `ℝ` has a conditionally complete order, a theorem about this supremum
must establish that its defining set is nonempty and bounded above. -/
def D (n : ℕ) (β N₂ «λ₁» «λ₂» : ℝ) : ℝ :=
  sSup (trialValues n β N₂ «λ₁» «λ₂»)

/-- Candidate values of the Gaussian dual. -/
def gaussianValues (n : ℕ) (β N₂ «λ₁» «λ₂» : ℝ) : Set ℝ :=
  {f | ∃ p₁ p₂ P₁P, GaussianFeasible p₁ p₂ P₁P ∧
    f = F_G n β N₂ «λ₁» «λ₂» p₁ p₂ P₁P}

/-- Gaussian dual, over all Gaussian-feasible trial powers. -/
def D_G (n : ℕ) (β N₂ «λ₁» «λ₂» : ℝ) : ℝ :=
  sSup (gaussianValues n β N₂ «λ₁» «λ₂»)

/-- The squared-error rate-distortion auxiliary objective. Its codomain is
extended nonnegative reals: infinite mutual information is not treated as zero. -/
def centerObjective {n : ℕ} (ℓ : ℝ) (P_Y1Q : Measure (Block n × Block n)) : ℝ≥0∞ :=
  mutualInformation P_Y1Q +
    ∫⁻ p, ENNReal.ofReal (‖p.1 - p.2‖ ^ 2 / (2 * ℓ)) ∂P_Y1Q

/-- The quantity `B_w(ν)` used in the two information comparisons. -/
def B_w {n : ℕ} (w : ℝ) (ν : Measure (Block n)) : ℝ :=
  -∫ q, Real.log (∫ j, Real.exp (-‖q - j‖ ^ 2 / (2*w)) ∂ν) ∂ν

/-- Directional `K`-subgaussianity used in the rotation lemma. The exponential
moment is required to be integrable, preventing vacuous Bochner-integral bounds. -/
def DirectionalSubgaussian {n : ℕ} (K : ℝ) (P : Measure (Block n)) : Prop :=
  ∀ t : Block n, Integrable (fun x => Real.exp (inner ℝ t x)) P ∧
    (∫ x, Real.exp (inner ℝ t x) ∂P) ≤ Real.exp (K * ‖t‖ ^ 2 / 2)

/-- Distribution of `H_z = √z H + √(1-z) G`, with `G` independent standard
Gaussian. The rotation lemma uses `0 ≤ z ≤ 1`. -/
def ouSmoothing {n : ℕ} (P : Measure (Block n)) (z : ℝ) : Measure (Block n) :=
  (P.prod (stdGaussian (Block n))).map
    (fun x : Block n × Block n => Real.sqrt z • x.1 + Real.sqrt (1-z) • x.2)

end GaussianZ.V11
