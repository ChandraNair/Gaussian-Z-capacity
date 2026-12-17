import GaussianZ.RD.Attainment
import GaussianZ.RD.ForwardGibbs

/-!
# Normalized-cloud channel laws and the attained RD objective

These are structural identities for actual composition-product probability
measures.  No forward-Gibbs or output self-consistency statement is assumed.
-/

namespace GaussianZ.RD.Attainment

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open InformationTheory
open scoped ENNReal NNReal Topology BoundedContinuousFunction

/-- The genuine composition-product law, bundled with its proved probability
instance. -/
def compProdProb {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : ProbabilityMeasure X) (κ : Kernel X Y) [IsMarkovKernel κ] :
    ProbabilityMeasure (X × Y) :=
  ((μ : Measure X) ⊗ₘ κ).toProbabilityMeasure

/-- Its genuine second marginal. -/
def compProdOutput {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : ProbabilityMeasure X) (κ : Kernel X Y) [IsMarkovKernel κ] :
    ProbabilityMeasure Y :=
  (compProdProb μ κ).map Prod.snd

@[simp] lemma compProdProb_map_fst
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [TopologicalSpace X] [OpensMeasurableSpace X]
    (μ : ProbabilityMeasure X) (κ : Kernel X Y) [IsMarkovKernel κ] :
    (compProdProb μ κ).map Prod.fst = μ := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  exact Measure.fst_compProd (μ : Measure X) κ

@[simp] lemma compProdProb_map_snd
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [TopologicalSpace Y] [OpensMeasurableSpace Y]
    (μ : ProbabilityMeasure X) (κ : Kernel X Y) [IsMarkovKernel κ] :
    (compProdProb μ κ).map Prod.snd = compProdOutput μ κ := rfl

lemma productReference_compProdProb
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [TopologicalSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [OpensMeasurableSpace Y]
    (μ : ProbabilityMeasure X) (κ : Kernel X Y) [IsMarkovKernel κ] :
    productReference (compProdProb μ κ) = μ.prod (compProdOutput μ κ) := by
  unfold productReference
  rw [compProdProb_map_fst, compProdProb_map_snd]

lemma mutualInformation_compProdProb
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [TopologicalSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [OpensMeasurableSpace Y]
    (μ : ProbabilityMeasure X) (κ : Kernel X Y) [IsMarkovKernel κ] :
    mutualInformation (compProdProb μ κ) =
      klDiv ((μ : Measure X) ⊗ₘ κ)
        ((μ : Measure X).prod ((μ : Measure X) ⊗ₘ κ).snd) := by
  rw [mutualInformation, productReference_compProdProb]
  rfl

lemma toReal_rdObjective_of_ne_top
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [BorelSpace E]
    {ell : ℝ} (hell : 0 < ell) (Q : ProbabilityMeasure (E × E))
    (hobj : rdObjective ell Q ≠ ∞) :
    (rdObjective ell Q).toReal =
      (mutualInformation Q).toReal + (1 / (2 * ell)) *
        (∫⁻ p, ENNReal.ofReal (sqDist p) ∂(Q : Measure (E × E))).toReal := by
  have hI : mutualInformation Q ≠ ∞ := by
    apply ne_top_of_le_ne_top hobj
    exact self_le_add_right _ _
  have hD : ENNReal.ofReal (1 / (2 * ell)) *
      (∫⁻ p, ENNReal.ofReal (sqDist p) ∂(Q : Measure (E × E))) ≠ ∞ := by
    apply ne_top_of_le_ne_top hobj
    exact self_le_add_left _ _
  rw [rdObjective, ENNReal.toReal_add hI hD, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]

section GaussianCloud

open GaussianZ GaussianZ.RD GaussianZ.RD.Forward

variable {ι : Type*} [Fintype ι]
variable (μ ξ : ProbabilityMeasure (EuclideanSpace ℝ ι)) (ell : ℝ) (hell : 0 < ell)

/-- The normalized Gaussian-cloud joint law. -/
def gaussianCloudJoint : ProbabilityMeasure
    (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) := by
  letI := RD.isMarkovKernel_gaussianCloud (ξ : Measure (EuclideanSpace ℝ ι)) hell
  exact compProdProb μ (RD.cloudKernel (ξ : Measure (EuclideanSpace ℝ ι))
    (RD.gaussianWeight ell))

/-- Its output marginal. -/
def gaussianCloudOutput : ProbabilityMeasure (EuclideanSpace ℝ ι) := by
  letI := RD.isMarkovKernel_gaussianCloud (ξ : Measure (EuclideanSpace ℝ ι)) hell
  exact compProdOutput μ (RD.cloudKernel (ξ : Measure (EuclideanSpace ℝ ι))
    (RD.gaussianWeight ell))

lemma mutualInformation_gaussianCloudJoint :
    mutualInformation (gaussianCloudJoint μ ξ ell hell) =
      klDiv ((μ : Measure (EuclideanSpace ℝ ι)) ⊗ₘ
        RD.cloudKernel (ξ : Measure (EuclideanSpace ℝ ι)) (RD.gaussianWeight ell))
        ((μ : Measure (EuclideanSpace ℝ ι)).prod
          (RD.cloudOutput (μ : Measure (EuclideanSpace ℝ ι))
            (ξ : Measure (EuclideanSpace ℝ ι)) (RD.gaussianWeight ell))) := by
  letI := RD.isMarkovKernel_gaussianCloud (ξ : Measure (EuclideanSpace ℝ ι)) hell
  exact mutualInformation_compProdProb μ _

lemma toReal_distortion_gaussianCloudJoint_of_ne_top
    (hobj : rdObjective ell (gaussianCloudJoint μ ξ ell hell) ≠ ∞) :
    Integrable (sqDist (E := EuclideanSpace ℝ ι))
      (((μ : Measure (EuclideanSpace ℝ ι)) ⊗ₘ
        RD.cloudKernel (ξ : Measure (EuclideanSpace ℝ ι)) (RD.gaussianWeight ell))) := by
  letI := RD.isMarkovKernel_gaussianCloud (ξ : Measure (EuclideanSpace ℝ ι)) hell
  have hbound := lintegral_sqDist_le_of_rdObjective_le hell
    (gaussianCloudJoint μ ξ ell hell) le_rfl
  have hDne : (∫⁻ p, ENNReal.ofReal (sqDist p)
      ∂((gaussianCloudJoint μ ξ ell hell : ProbabilityMeasure
        (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) : Measure
        (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι))) ≠ ∞ := by
    apply ne_top_of_le_ne_top (ENNReal.mul_ne_top hobj ENNReal.ofReal_ne_top)
    exact hbound
  exact (lintegral_ofReal_ne_top_iff_integrable
    continuous_sqDist.stronglyMeasurable.aestronglyMeasurable
    (ae_of_all _ fun _ ↦ sqDist_nonneg _)).mp hDne

/-- Finite actual priced RD cost identifies the real normalized-cloud trial
objective with the RD objective on exactly the same composition-product law. -/
theorem cloudTrialObjective_eq_toReal_rdObjective_of_ne_top
    (hobj : rdObjective ell (gaussianCloudJoint μ ξ ell hell) ≠ ∞) :
    cloudTrialObjective (μ : Measure (EuclideanSpace ℝ ι))
      (ξ : Measure (EuclideanSpace ℝ ι)) ell =
      (rdObjective ell (gaussianCloudJoint μ ξ ell hell)).toReal := by
  letI := RD.isMarkovKernel_gaussianCloud (ξ : Measure (EuclideanSpace ℝ ι)) hell
  let κ := RD.cloudKernel (ξ : Measure (EuclideanSpace ℝ ι)) (RD.gaussianWeight ell)
  let c : ℝ := 1 / (2 * ell)
  have hdist := toReal_distortion_gaussianCloudJoint_of_ne_top μ ξ ell hell hobj
  have hcomp : (∫ y, (∫ q, c * sqDist (y, q) ∂κ y)
      ∂(μ : Measure (EuclideanSpace ℝ ι))) =
      ∫ p, c * sqDist p ∂((μ : Measure (EuclideanSpace ℝ ι)) ⊗ₘ κ) :=
    (Measure.integral_compProd (hdist.const_mul c)).symm
  have hscaled : (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ c * sqDist p) =
      (fun p ↦ dist p.1 p.2 ^ 2 / (2 * ell)) := by
    funext p
    dsimp [c, sqDist]
    ring
  have hcomp' : (∫ y, (∫ q, dist y q ^ 2 / (2 * ell) ∂κ y)
      ∂(μ : Measure (EuclideanSpace ℝ ι))) =
      ∫ p, c * sqDist p ∂((μ : Measure (EuclideanSpace ℝ ι)) ⊗ₘ κ) := by
    rw [← hcomp]
    apply integral_congr_ae
    filter_upwards [] with y
    apply integral_congr_ae
    filter_upwards [] with q
    exact (congrFun hscaled (y, q)).symm
  rw [toReal_rdObjective_of_ne_top hell _ hobj, mutualInformation_gaussianCloudJoint]
  have hint : (∫ p, sqDist p ∂((μ : Measure (EuclideanSpace ℝ ι)) ⊗ₘ κ)) =
      (∫⁻ p, ENNReal.ofReal (sqDist p) ∂((μ : Measure (EuclideanSpace ℝ ι)) ⊗ₘ κ)).toReal :=
    integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun _ ↦ sqDist_nonneg _)
      continuous_sqDist.stronglyMeasurable.aestronglyMeasurable
  unfold cloudTrialObjective
  change _ + (∫ y, (∫ q, dist y q ^ 2 / (2 * ell) ∂κ y)
    ∂(μ : Measure (EuclideanSpace ℝ ι))) = _
  rw [hcomp', integral_const_mul, hint]
  rfl

end GaussianCloud

end
end GaussianZ.RD.Attainment

#print axioms GaussianZ.RD.Attainment.mutualInformation_compProdProb
#print axioms GaussianZ.RD.Attainment.toReal_rdObjective_of_ne_top
#print axioms GaussianZ.RD.Attainment.mutualInformation_gaussianCloudJoint
#print axioms GaussianZ.RD.Attainment.cloudTrialObjective_eq_toReal_rdObjective_of_ne_top
