import GaussianZ.RD.FullForward
import GaussianZ.Analysis.Intermediate.Gaussian.GaussianMI
import GaussianZ.Analysis.Intermediate.Gaussian.PostAverage

/-!
# Frozen-backward source boundary

The actual backward law is kept as `μ ⊗ₘ cloudKernel ξ (gaussianWeight ℓ)`.
The independent additive Gaussian experiment is used only in the negative
comparison theorem; it is never identified with the backward law.

No differential-entropy, capacity, or rate-region assertion is made here.
The finite cloud-KL facts below are not substitutes for the downstream
`syntheticJoint`/noised-joint `hPSfin`, `hIhatFin`, and `hOutFin` obligations.
-/

namespace GaussianZ.RD.FrozenBoundary

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open InformationTheory
open scoped ENNReal NNReal InnerProductSpace MeasureTheory

variable {ι : Type*} [Fintype ι]

/-- The frozen backward experiment, with arbitrary (possibly atomic) output
reference. -/
abbrev frozenBackward (μ ξ : Measure (EuclideanSpace ℝ ι)) [SFinite ξ]
    (ell : ℝ) : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
  μ ⊗ₘ cloudKernel ξ (gaussianWeight ell)

/-- The independent additive Gaussian experiment, swapped to the coordinate
order `(input, reproduction)` used by the frozen backward experiment. -/
abbrev swappedIndependentForward (ξ : Measure (EuclideanSpace ℝ ι))
    (ell : ℝ) : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
  (GaussianZ.translationJoint ξ
    (Analysis.Intermediate.gaussianNoise ell)).map Prod.swap

lemma frozenBackward_fst (μ ξ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ]
    {ell : ℝ} (hell : 0 < ell) :
    (frozenBackward μ ξ ell).fst = μ := by
  letI := isMarkovKernel_gaussianCloud ξ hell
  exact Measure.fst_compProd μ (cloudKernel ξ (gaussianWeight ell))

lemma swappedIndependentForward_fst (ξ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure ξ] {ell : ℝ} (hell : 0 < ell) :
    (swappedIndependentForward ξ ell).fst =
      volume.withDensity (cloudMass ξ (gaussianWeight ell)) := by
  rw [swappedIndependentForward, Measure.fst_map_swap,
    Analysis.Intermediate.translationJoint_snd_gaussianNoise ξ hell]

/-- A necessary source identity for substituting the independent-forward
posterior for the frozen backward law.  In particular, self-consistency or
finite KL hypotheses cannot remove this requirement. -/
theorem input_eq_gaussianConvolution_of_frozen_eq_swappedIndependentForward
    (μ ξ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ]
    {ell : ℝ} (hell : 0 < ell)
    (heq : frozenBackward μ ξ ell = swappedIndependentForward ξ ell) :
    μ = volume.withDensity (cloudMass ξ (gaussianWeight ell)) := by
  have h := congrArg
    (fun ρ : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ↦ ρ.fst) heq
  rw [frozenBackward_fst μ ξ hell, swappedIndependentForward_fst ξ hell] at h
  exact h

/-- Any singular (in particular, non-Dirac-free atomic) input gives a rigorous
first-marginal obstruction to the independent-forward substitution. -/
theorem frozenBackward_ne_swappedIndependentForward_of_not_ac_input
    (μ ξ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ]
    {ell : ℝ} (hell : 0 < ell)
    (hμ : ¬ μ ≪ (volume : Measure (EuclideanSpace ℝ ι))) :
    frozenBackward μ ξ ell ≠ swappedIndependentForward ξ ell := by
  intro heq
  apply hμ
  rw [input_eq_gaussianConvolution_of_frozen_eq_swappedIndependentForward
    μ ξ hell heq]
  exact withDensity_absolutelyContinuous _ _

/-- A positive-dimensional atom already refutes the necessary convolutional
source identity. -/
theorem frozenBackward_ne_swappedIndependentForward_of_atom
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (μ ξ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ]
    {ell : ℝ} (hell : 0 < ell) (a : EuclideanSpace ℝ ι)
    (ha : μ {a} ≠ 0) :
    frozenBackward μ ξ ell ≠ swappedIndependentForward ξ ell := by
  apply frozenBackward_ne_swappedIndependentForward_of_not_ac_input μ ξ hell
  intro hac
  apply ha
  apply hac
  simp

/-- The uniform symmetric two-point law, kept as a genuine measure rather
than as a scalar information placeholder. -/
abbrev twoPointMeasure {E : Type*} [MeasurableSpace E] [Neg E]
    (a : E) : Measure E :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac a + Measure.dirac (-a))

lemma isProbabilityMeasure_twoPointMeasure
    {E : Type*} [MeasurableSpace E] [Neg E] (a : E) :
    IsProbabilityMeasure (twoPointMeasure a) := by
  constructor
  simpa [twoPointMeasure] using (ENNReal.inv_two_add_inv_two)

lemma integrable_norm_sq_twoPointMeasure (a : EuclideanSpace ℝ ι) :
    Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) (twoPointMeasure a) := by
  rw [twoPointMeasure, integrable_smul_measure (by norm_num) (by norm_num),
    integrable_add_measure]
  exact ⟨integrable_dirac (by simp), integrable_dirac (by simp)⟩

lemma twoPointMeasure_atom_ne_zero {ι : Type*} [Fintype ι]
    (a : EuclideanSpace ℝ ι) : twoPointMeasure a {a} ≠ 0 := by
  have hle : ((2 : ℝ≥0∞)⁻¹ • Measure.dirac a) ≤ twoPointMeasure a := by
    change (2 : ℝ≥0∞)⁻¹ • Measure.dirac a ≤
      (2 : ℝ≥0∞)⁻¹ • (Measure.dirac a + Measure.dirac (-a))
    gcongr
    exact Measure.le_add_right le_rfl
  have h := hle {a}
  have hpos : (0 : ℝ≥0∞) < ((2 : ℝ≥0∞)⁻¹ • Measure.dirac a) {a} := by
    simp
  exact ne_of_gt (hpos.trans_le h)

/-- The source-fidelity obstruction applies directly to a symmetric atomic
input and output, with finite moments available for all subsequent guards. -/
theorem twoPoint_frozenBackward_ne_swappedIndependentForward
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (a b : EuclideanSpace ℝ ι) {ell : ℝ} (hell : 0 < ell) :
    frozenBackward (twoPointMeasure a) (twoPointMeasure b) ell ≠
      swappedIndependentForward (twoPointMeasure b) ell := by
  letI := isProbabilityMeasure_twoPointMeasure a
  letI := isProbabilityMeasure_twoPointMeasure b
  exact frozenBackward_ne_swappedIndependentForward_of_atom
    (twoPointMeasure a) (twoPointMeasure b) hell a (twoPointMeasure_atom_ne_zero a)

lemma cloudMass_dirac (a : EuclideanSpace ℝ ι)
    (w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ≥0∞)
    (hw : Measurable (Function.uncurry w)) (y : EuclideanSpace ℝ ι) :
    cloudMass (Measure.dirac a) w y = w y a := by
  exact lintegral_dirac' a hw.of_uncurry_left

/-- A Gaussian posterior carried by a Dirac reference is that same Dirac law;
no smoothing of the reference is introduced. -/
theorem cloudKernel_dirac_gaussian (a : EuclideanSpace ℝ ι)
    {ell : ℝ} (hell : 0 < ell) (y : EuclideanSpace ℝ ι) :
    cloudKernel (Measure.dirac a) (gaussianWeight ell) y = Measure.dirac a := by
  have hmass : cloudMass (Measure.dirac a) (gaussianWeight ell) y =
      gaussianWeight ell y a := cloudMass_dirac a _ (measurable_gaussianWeight ell) y
  have hnorm : normalizedCloudDensity (Measure.dirac a) (gaussianWeight ell) y a = 1 := by
    rw [normalizedCloudDensity, hmass]
    exact ENNReal.inv_mul_cancel (gaussianWeight_pos ell y a).ne' ENNReal.ofReal_ne_top
  rw [cloudKernel_apply _ (measurable_gaussianWeight ell) y, dirac_withDensity,
    hnorm, one_smul]

/-- Dirac references are genuine self-consistent output references for every
input probability measure. -/
theorem cloudOutput_dirac (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] (a : EuclideanSpace ℝ ι)
    {ell : ℝ} (hell : 0 < ell) :
    cloudOutput μ (Measure.dirac a) (gaussianWeight ell) = Measure.dirac a := by
  letI := isMarkovKernel_gaussianCloud (Measure.dirac a) hell
  have hk : cloudKernel (Measure.dirac a) (gaussianWeight ell) =
      Kernel.const _ (Measure.dirac a) := by
    apply Kernel.ext
    intro y
    exact cloudKernel_dirac_gaussian a hell y
  change (μ ⊗ₘ cloudKernel (Measure.dirac a) (gaussianWeight ell)).snd = Measure.dirac a
  rw [hk, Measure.compProd_const]
  simp

/-- The positive-dimensional Dirac case also refutes the independent-forward
substitution, despite output self-consistency. -/
theorem dirac_frozenBackward_ne_swappedIndependentForward
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (a b : EuclideanSpace ℝ ι) {ell : ℝ} (hell : 0 < ell) :
    frozenBackward (Measure.dirac a) (Measure.dirac b) ell ≠
      swappedIndependentForward (Measure.dirac b) ell := by
  exact frozenBackward_ne_swappedIndependentForward_of_atom
    (Measure.dirac a) (Measure.dirac b) hell a (by simp)

/-- Finite joint information, finite output/reference divergence, and their
AC/integrable-LLR semantics for the genuine backward cloud joint.  Only raw
second moments are used; self-consistency is not needed for these bounds. -/
theorem frozen_finite_information_and_llr_of_secondMoment
    (μ ξ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ]
    {ell : ℝ} (hell : 0 < ell)
    (hμ : Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) μ)
    (hξ : Integrable (fun q : EuclideanSpace ℝ ι ↦ ‖q‖ ^ 2) ξ) :
    let A := frozenBackward μ ξ ell
    klDiv A (μ.prod A.snd) ≠ ∞ ∧
      klDiv A.snd ξ ≠ ∞ ∧
      klDiv A (μ.prod ξ) ≠ ∞ ∧
      A ≪ μ.prod A.snd ∧
      Integrable (llr A (μ.prod A.snd)) A := by
  let A := frozenBackward μ ξ ell
  letI := isMarkovKernel_gaussianCloud ξ hell
  have hinfo : klDiv A (μ.prod A.snd) ≠ ∞ ∧ klDiv A.snd ξ ≠ ∞ := by
    exact Forward.gaussianCloud_information_ne_top_of_secondMoment μ ξ hell hμ hξ
  have href : klDiv A (μ.prod ξ) ≠ ∞ := by
    exact Forward.gaussianCloud_joint_reference_kl_ne_top_of_secondMoment
      μ ξ hell hμ hξ
  have hac : A ≪ μ.prod A.snd := (klDiv_ne_top_iff.mp hinfo.1).1
  have hint : Integrable (llr A (μ.prod A.snd)) A :=
    (klDiv_ne_top_iff.mp hinfo.1).2
  exact ⟨hinfo.1, hinfo.2, href, hac, hint⟩

/-- On a self-consistent backward cloud, its actual second marginal is the
frozen reference; the genuine mutual-information reference is therefore
`μ.prod ξ`, not an independent convolution substituted for `A`. -/
theorem selfConsistent_frozen_information_ne_top
    (μ ξ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ]
    {ell : ℝ} (hell : 0 < ell)
    (hμ : Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) μ)
    (hξ : Integrable (fun q : EuclideanSpace ℝ ι ↦ ‖q‖ ^ 2) ξ)
    (hself : cloudOutput μ ξ (gaussianWeight ell) = ξ) :
    klDiv (frozenBackward μ ξ ell) (μ.prod ξ) ≠ ∞ ∧
      (frozenBackward μ ξ ell) ≪ μ.prod ξ ∧
      Integrable (llr (frozenBackward μ ξ ell) (μ.prod ξ))
        (frozenBackward μ ξ ell) := by
  have hinfo := Forward.gaussianCloud_information_ne_top_of_secondMoment
    μ ξ hell hμ hξ
  have hsnd : (frozenBackward μ ξ ell).snd = ξ := hself
  have hfin0 := hinfo.1
  rw [hself] at hfin0
  have hfin : klDiv (frozenBackward μ ξ ell) (μ.prod ξ) ≠ ∞ := hfin0
  exact ⟨hfin, (klDiv_ne_top_iff.mp hfin).1, (klDiv_ne_top_iff.mp hfin).2⟩

/-- The first-coordinate moment transports from the prescribed input law. -/
theorem integrable_fst_norm_sq_frozenBackward
    (μ ξ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ]
    {ell : ℝ} (hell : 0 < ell)
    (hμ : Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) μ) :
    Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ‖p.1‖ ^ 2)
      (frozenBackward μ ξ ell) := by
  letI := isMarkovKernel_gaussianCloud ξ hell
  have hfst := frozenBackward_fst μ ξ hell
  have hm : Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2)
      ((frozenBackward μ ξ ell).map Prod.fst) := by
    rw [show (frozenBackward μ ξ ell).map Prod.fst = μ from hfst]
    exact hμ
  have h := (integrable_map_measure
    (μ := frozenBackward μ ξ ell) (f := Prod.fst)
    (g := fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2)
    (by fun_prop) measurable_fst.aemeasurable).mp hm
  simpa only [Function.comp_def] using h

/-- The second-coordinate moment follows from self-consistency, rather than
from assuming the frozen reference is already an input base measure. -/
theorem integrable_snd_norm_sq_frozenBackward_of_selfConsistent
    (μ ξ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ]
    {ell : ℝ} (hell : 0 < ell)
    (hξ : Integrable (fun q : EuclideanSpace ℝ ι ↦ ‖q‖ ^ 2) ξ)
    (hself : cloudOutput μ ξ (gaussianWeight ell) = ξ) :
    Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ‖p.2‖ ^ 2)
      (frozenBackward μ ξ ell) := by
  letI := isMarkovKernel_gaussianCloud ξ hell
  change Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ‖p.2‖ ^ 2)
    (μ ⊗ₘ cloudKernel ξ (gaussianWeight ell))
  apply (Measure.integrable_compProd_snd_iff
    (μ := μ) (κ := cloudKernel ξ (gaussianWeight ell))
    (f := fun q : EuclideanSpace ℝ ι ↦ ‖q‖ ^ 2) (by fun_prop)).2
  rw [← Measure.snd_compProd]
  change Integrable (fun q : EuclideanSpace ℝ ι ↦ ‖q‖ ^ 2)
    (cloudOutput μ ξ (gaussianWeight ell))
  rwa [hself]

/-- The physical centered A-log is integrable on the actual backward law.  We
transport through `(y,q) ↦ (q,y-q)`, use self-consistency for the centered
law's first marginal, and retain both genuine second-moment hypotheses. -/
theorem integrable_aLog_frozenBackward_of_selfConsistent
    (μ ξ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ]
    {ell : ℝ} (hell : 0 < ell)
    (hμ : Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) μ)
    (hξ : Integrable (fun q : EuclideanSpace ℝ ι ↦ ‖q‖ ^ 2) ξ)
    (hself : cloudOutput μ ξ (gaussianWeight ell) = ξ) :
    Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      Analysis.Intermediate.tiltedLog ξ ell 1 1 p.2 (p.1 - p.2))
      (frozenBackward μ ξ ell) := by
  letI := isMarkovKernel_gaussianCloud ξ hell
  let A := frozenBackward μ ξ ell
  let T : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι →
      EuclideanSpace ℝ ι × EuclideanSpace ℝ ι := fun p ↦ (p.2, p.1 - p.2)
  let B := A.map T
  have hTm : Measurable T := by fun_prop
  have hY2 : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ‖p.1‖ ^ 2) A :=
    integrable_fst_norm_sq_frozenBackward μ ξ hell hμ
  have hQ2 : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ‖p.2‖ ^ 2) A :=
    integrable_snd_norm_sq_frozenBackward_of_selfConsistent μ ξ hell hξ hself
  have hnoise : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      ‖p.1 - p.2‖ ^ 2) A := by
    apply Integrable.mono' ((hY2.const_mul 2).add (hQ2.const_mul 2)) (by fun_prop)
    filter_upwards [] with p
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact norm_sub_sq_le_two p.1 p.2
  have hBfst : B.fst = ξ := by
    dsimp only [B, T, Measure.fst]
    rw [Measure.map_map measurable_fst hTm]
    change A.map Prod.snd = ξ
    exact hself
  have hBZ2 : Integrable (fun u : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ‖u.2‖ ^ 2) B := by
    apply (integrable_map_measure (μ := A) (f := T)
      (g := fun u : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ‖u.2‖ ^ 2)
      (by fun_prop) hTm.aemeasurable).mpr
    simpa only [Function.comp_def, T] using hnoise
  have hcenter : Integrable (fun u : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      Analysis.Intermediate.tiltedLog ξ ell 1 1 u.1 u.2) B :=
    Analysis.Intermediate.integrable_tiltedLog_joint_of_marginal_snd_secondMoment
      ξ B hell zero_lt_one 1 hBfst hξ hBZ2
  have hback := (integrable_map_measure (μ := A) (f := T)
    (g := fun u : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      Analysis.Intermediate.tiltedLog ξ ell 1 1 u.1 u.2)
    (Analysis.Intermediate.measurable_tiltedLog_joint ξ ell 1 1).aestronglyMeasurable
      hTm.aemeasurable).mp hcenter
  simpa only [Function.comp_def, T, A] using hback

/-- A complete boundary check for an arbitrary self-consistent symmetric
atomic pair.  The conclusion includes genuine AC/LLR and centered-log
integrability, yet the frozen and independent-forward experiments remain
unequal.  No downstream noised/synthetic KL finiteness is asserted. -/
theorem twoPoint_frozen_boundary_package
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (a b : EuclideanSpace ℝ ι) {ell : ℝ} (hell : 0 < ell)
    (hself : cloudOutput (twoPointMeasure a) (twoPointMeasure b)
      (gaussianWeight ell) = twoPointMeasure b) :
    (klDiv (frozenBackward (twoPointMeasure a) (twoPointMeasure b) ell)
        ((twoPointMeasure a).prod (twoPointMeasure b)) ≠ ∞ ∧
      frozenBackward (twoPointMeasure a) (twoPointMeasure b) ell ≪
        (twoPointMeasure a).prod (twoPointMeasure b) ∧
      Integrable (llr (frozenBackward (twoPointMeasure a) (twoPointMeasure b) ell)
        ((twoPointMeasure a).prod (twoPointMeasure b)))
        (frozenBackward (twoPointMeasure a) (twoPointMeasure b) ell)) ∧
    Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      Analysis.Intermediate.tiltedLog (twoPointMeasure b) ell 1 1 p.2 (p.1 - p.2))
      (frozenBackward (twoPointMeasure a) (twoPointMeasure b) ell) ∧
    frozenBackward (twoPointMeasure a) (twoPointMeasure b) ell ≠
      swappedIndependentForward (twoPointMeasure b) ell := by
  letI := isProbabilityMeasure_twoPointMeasure a
  letI := isProbabilityMeasure_twoPointMeasure b
  have hinfo := selfConsistent_frozen_information_ne_top
    (twoPointMeasure a) (twoPointMeasure b) hell
    (integrable_norm_sq_twoPointMeasure a) (integrable_norm_sq_twoPointMeasure b) hself
  have hA := integrable_aLog_frozenBackward_of_selfConsistent
    (twoPointMeasure a) (twoPointMeasure b) hell
    (integrable_norm_sq_twoPointMeasure a) (integrable_norm_sq_twoPointMeasure b) hself
  have hne := twoPoint_frozenBackward_ne_swappedIndependentForward a b hell
  exact ⟨hinfo, hA, hne⟩

/-- In zero dimensions all probability laws are Dirac at the sole point.  In
particular the cloud output is self-consistent and the two formally different
experiments are in fact equal; the positive-dimensional obstruction does not
incorrectly claim a counterexample here. -/
theorem cloudOutput_empty (μ ξ : Measure (EuclideanSpace ℝ Empty))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ]
    {ell : ℝ} (hell : 0 < ell) :
    cloudOutput μ ξ (gaussianWeight ell) = ξ := by
  letI := isMarkovKernel_gaussianCloud ξ hell
  letI : IsProbabilityMeasure (cloudOutput μ ξ (gaussianWeight ell)) := by
    change IsProbabilityMeasure ((μ ⊗ₘ cloudKernel ξ (gaussianWeight ell)).snd)
    infer_instance
  exact (GaussianZ.measure_eq_dirac_of_subsingleton
    (cloudOutput μ ξ (gaussianWeight ell)) 0).trans
      (GaussianZ.measure_eq_dirac_of_subsingleton ξ 0).symm

theorem frozenBackward_eq_swappedIndependentForward_empty
    (μ ξ : Measure (EuclideanSpace ℝ Empty))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ]
    {ell : ℝ} (hell : 0 < ell) :
    frozenBackward μ ξ ell = swappedIndependentForward ξ ell := by
  letI := isMarkovKernel_gaussianCloud ξ hell
  letI := Analysis.Intermediate.isProbabilityMeasure_gaussianNoise (ι := Empty) hell
  exact (GaussianZ.measure_eq_dirac_of_subsingleton
    (frozenBackward μ ξ ell) (0, 0)).trans
      (GaussianZ.measure_eq_dirac_of_subsingleton
        (swappedIndependentForward ξ ell) (0, 0)).symm

end
end GaussianZ.RD.FrozenBoundary

#print axioms GaussianZ.RD.FrozenBoundary.frozenBackward_ne_swappedIndependentForward_of_not_ac_input
#print axioms GaussianZ.RD.FrozenBoundary.frozen_finite_information_and_llr_of_secondMoment
#print axioms GaussianZ.RD.FrozenBoundary.integrable_aLog_frozenBackward_of_selfConsistent
#print axioms GaussianZ.RD.FrozenBoundary.cloudOutput_empty
#print axioms GaussianZ.RD.FrozenBoundary.frozenBackward_eq_swappedIndependentForward_empty
#print axioms GaussianZ.RD.FrozenBoundary.twoPoint_frozenBackward_ne_swappedIndependentForward
#print axioms GaussianZ.RD.FrozenBoundary.twoPoint_frozen_boundary_package
#print axioms GaussianZ.RD.FrozenBoundary.cloudKernel_dirac_gaussian
#print axioms GaussianZ.RD.FrozenBoundary.cloudOutput_dirac
