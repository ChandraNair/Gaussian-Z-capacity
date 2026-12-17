import GaussianZ.ConditionalInformation
import GaussianZ.FiniteCodeFano
import GaussianZ.InformationApproximation.GaussianAWGNQuantization

/-!
# Exact information identities for scalar superposition experiments

These are identities for drawing ensembles, not laws of selected codebooks.
In particular, the Gaussian private-interference hypothesis is explicit.
-/

namespace GaussianZ.SuperpositionInformation

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- The random-variable and joint-law formulations of mutual information agree. -/
lemma mutualInformation_eq_jointMutualInformation
    {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure Ω) (U : Ω → X) (Y₀ : Ω → Y)
    (hU : Measurable U) (hY : Measurable Y₀) :
    FiniteCode.mutualInformation μ U Y₀ =
      jointMutualInformation (μ.map fun ω ↦ (U ω, Y₀ ω)) := by
  unfold FiniteCode.mutualInformation jointMutualInformation
  rw [Measure.map_map measurable_fst (hU.prodMk hY),
    Measure.map_map measurable_snd (hU.prodMk hY)]
  rfl

/-- Measurable reparametrization of both coordinates preserves joint-law MI. -/
lemma jointMutualInformation_map_equiv
    {X Y X' Y' : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace X'] [MeasurableSpace Y']
    (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ]
    (eX : X ≃ᵐ X') (eY : Y ≃ᵐ Y') :
    jointMutualInformation (ρ.map (Prod.map eX eY)) = jointMutualInformation ρ := by
  apply le_antisymm
  · exact jointMutualInformation_map_le ρ eX eY eX.measurable eY.measurable
  · have h := jointMutualInformation_map_le (ρ.map (Prod.map eX eY))
      eX.symm eY.symm eX.symm.measurable eY.symm.measurable
    have hcomp : (Prod.map eX.symm eY.symm) ∘ (Prod.map eX eY) = id := by
      funext p
      ext <;> simp
    rw [Measure.map_map (eX.symm.measurable.prodMap eY.symm.measurable)
      (eX.measurable.prodMap eY.measurable), hcomp, Measure.map_id] at h
    exact h

/-- Nonzero real multiplication as a measurable equivalence. -/
def realMulEquiv (c : ℝ) (hc : c ≠ 0) : ℝ ≃ᵐ ℝ where
  toFun x := c * x
  invFun x := c⁻¹ * x
  left_inv x := by simp [hc]
  right_inv x := by simp [hc]
  measurable_toFun := measurable_const_mul c
  measurable_invFun := measurable_const_mul c⁻¹

/-- Scaling input and output of an AWGN joint law scales its noise variance by
`c²`; this also covers the degenerate choice `c = 0`. -/
lemma awgnJoint_map_scale (μ : Measure ℝ) (v : ℝ≥0) (c : ℝ) :
    (awgnJoint μ v).map (Prod.map (fun x ↦ c * x) (fun y ↦ c * y)) =
      awgnJoint (μ.map fun x ↦ c * x) (NNReal.mk (c ^ 2) (sq_nonneg c) * v) := by
  have hm : Measurable (fun x : ℝ ↦ c * x) := measurable_const_mul c
  have hgauss : (gaussianReal 0 v).map (fun z : ℝ ↦ c * z) =
      gaussianReal 0 (NNReal.mk (c ^ 2) (sq_nonneg c) * v) := by
    simpa using (gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := v) c)
  unfold awgnJoint
  rw [← hgauss, Measure.map_prod_map μ (gaussianReal 0 v) hm hm,
    Measure.map_map (MeasurableEquiv.shearAddRight ℝ).measurable (hm.prodMap hm),
    Measure.map_map (hm.prodMap hm) (MeasurableEquiv.shearAddRight ℝ).measurable]
  congr 1
  funext p
  ext
  · rfl
  · change c * (p.1 + p.2) = c * p.1 + c * p.2
    exact mul_add c p.1 p.2

/-- Mutual information is unchanged by simultaneous nonzero input/output
scaling. -/
lemma jointMutualInformation_awgnJoint_scale
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (v : ℝ≥0) {c : ℝ} (hc : c ≠ 0) :
    jointMutualInformation
        (awgnJoint (μ.map fun x ↦ c * x) (NNReal.mk (c ^ 2) (sq_nonneg c) * v)) =
      jointMutualInformation (awgnJoint μ v) := by
  rw [← awgnJoint_map_scale]
  exact jointMutualInformation_map_equiv (awgnJoint μ v)
    (realMulEquiv c hc) (realMulEquiv c hc)

/-- A product input/noise experiment has exactly the translation-joint law. -/
lemma mutualInformation_translationJoint
    {G : Type*} [MeasurableSpace G] [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G]
    (μ γ : Measure G) [IsProbabilityMeasure μ] [IsProbabilityMeasure γ] :
    FiniteCode.mutualInformation (μ.prod γ) Prod.fst (fun p ↦ p.1 + p.2) =
      jointMutualInformation (translationJoint μ γ) := by
  rw [mutualInformation_eq_jointMutualInformation (μ.prod γ) Prod.fst
    (fun p ↦ p.1 + p.2) measurable_fst measurable_add]
  rfl

/-- Normalize a Gaussian-input AWGN experiment to unit noise. -/
lemma jointMutualInformation_awgnJoint_gaussian_eq_unit
    (p s : ℝ≥0) (hs : s ≠ 0) :
    jointMutualInformation (awgnJoint (gaussianReal 0 p) s) =
      jointMutualInformation (awgnJoint (gaussianReal 0 (s⁻¹ * p)) 1) := by
  let c : ℝ := (Real.sqrt (s : ℝ))⁻¹
  have hspos : 0 < (s : ℝ) := by
    exact_mod_cast (pos_iff_ne_zero.mpr hs)
  have hc : c ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hspos).ne'
  have hcsq : c ^ 2 = (s : ℝ)⁻¹ := by
    dsimp [c]
    rw [inv_pow, Real.sq_sqrt hspos.le]
  have hcnn : NNReal.mk (c ^ 2) (sq_nonneg c) = s⁻¹ := by
    apply NNReal.eq
    simpa using hcsq
  have hinput : (gaussianReal 0 p).map (fun x : ℝ ↦ c * x) =
      gaussianReal 0 (s⁻¹ * p) := by
    simpa [hcnn] using (gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := p) c)
  have hnoise : NNReal.mk (c ^ 2) (sq_nonneg c) * s = 1 := by
    rw [hcnn]
    exact inv_mul_cancel₀ hs
  calc
    jointMutualInformation (awgnJoint (gaussianReal 0 p) s) =
        jointMutualInformation
          (awgnJoint ((gaussianReal 0 p).map fun x : ℝ ↦ c * x)
            (NNReal.mk (c ^ 2) (sq_nonneg c) * s)) :=
      (jointMutualInformation_awgnJoint_scale (gaussianReal 0 p) s hc).symm
    _ = jointMutualInformation (awgnJoint (gaussianReal 0 (s⁻¹ * p)) 1) := by
      rw [hinput, hnoise]

/-- Exact Gaussian information at arbitrary positive noise power. -/
lemma toReal_jointMutualInformation_awgnJoint_gaussian_nonzeroNoise
    (p s : ℝ≥0) (hs : s ≠ 0) :
    (jointMutualInformation (awgnJoint (gaussianReal 0 p) s)).toReal =
      (1 / 2 : ℝ) * Real.log (1 + (p : ℝ) / (s : ℝ)) := by
  rw [jointMutualInformation_awgnJoint_gaussian_eq_unit p s hs,
    InformationApproximation.toReal_jointMutualInformation_awgnJoint_gaussian]
  congr 3
  push_cast
  ring

/-- Three independent inputs are an ordinary translation channel whose noise
is the actual law of `V + Z`; no Gaussianity of `V` is assumed here. -/
lemma map_superposition_joint (μ ν γ : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure γ] :
    (μ.prod (ν.prod γ)).map
        (fun p ↦ (p.1, p.1 + (p.2.1 + p.2.2))) =
      translationJoint μ ((ν.prod γ).map fun q ↦ q.1 + q.2) := by
  have hadd : Measurable (fun q : ℝ × ℝ ↦ q.1 + q.2) := measurable_add
  have hprod : μ.prod ((ν.prod γ).map fun q ↦ q.1 + q.2) =
      (μ.prod (ν.prod γ)).map
        (Prod.map id (fun q : ℝ × ℝ ↦ q.1 + q.2)) := by
    simpa using Measure.map_prod_map μ (ν.prod γ) measurable_id hadd
  unfold translationJoint
  rw [hprod, Measure.map_map (MeasurableEquiv.shearAddRight ℝ).measurable
    (measurable_id.prodMap hadd)]
  rfl

/-- The sum of independent centered Gaussian drawing variables has the
expected Gaussian noise law. -/
lemma map_gaussian_sum (v w : ℝ≥0) :
    ((gaussianReal 0 v).prod (gaussianReal 0 w)).map (fun q ↦ q.1 + q.2) =
      gaussianReal 0 (v + w) := by
  change (gaussianReal 0 v) ∗ (gaussianReal 0 w) = gaussianReal 0 (v + w)
  simpa using (gaussianReal_conv_gaussianReal (m₁ := (0 : ℝ)) (m₂ := (0 : ℝ))
    (v₁ := v) (v₂ := w))

/-- Cloud superposition with Gaussian private drawing variance `v` and unit
Gaussian receiver noise is exactly AWGN of variance `v + 1`. -/
lemma map_cloud_gaussian_ensemble (μ : Measure ℝ) [IsProbabilityMeasure μ] (v : ℝ≥0) :
    (μ.prod ((gaussianReal 0 v).prod (gaussianReal 0 1))).map
        (fun p ↦ (p.1, p.1 + (p.2.1 + p.2.2))) =
      awgnJoint μ (v + 1) := by
  rw [map_superposition_joint, map_gaussian_sum]
  rfl

/-- Random-variable MI for the actual three-factor cloud experiment. -/
lemma mutualInformation_cloud_gaussian_ensemble
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (v : ℝ≥0) :
    FiniteCode.mutualInformation
      (μ.prod ((gaussianReal 0 v).prod (gaussianReal 0 1))) Prod.fst
      (fun p ↦ p.1 + (p.2.1 + p.2.2)) =
      jointMutualInformation (awgnJoint μ (v + 1)) := by
  rw [mutualInformation_eq_jointMutualInformation _ _ _ measurable_fst (by fun_prop),
    map_cloud_gaussian_ensemble]

/-- Unit-noise Gaussian interference after known-cloud subtraction. -/
lemma mutualInformation_private_gaussian_ensemble (v : ℝ≥0) :
    FiniteCode.mutualInformation
      ((gaussianReal 0 v).prod (gaussianReal 0 1)) Prod.fst (fun p ↦ p.1 + p.2) =
      jointMutualInformation (awgnJoint (gaussianReal 0 v) 1) := by
  exact mutualInformation_translationJoint (gaussianReal 0 v) (gaussianReal 0 1)

/-- Private information after correct cloud recovery and subtraction. -/
lemma mutualInformation_private_gaussian_ensemble_toReal (v : ℝ≥0) :
    (FiniteCode.mutualInformation
      ((gaussianReal 0 v).prod (gaussianReal 0 1)) Prod.fst (fun p ↦ p.1 + p.2)).toReal =
      (1 / 2 : ℝ) * Real.log (1 + (v : ℝ)) := by
  rw [mutualInformation_private_gaussian_ensemble,
    InformationApproximation.toReal_jointMutualInformation_awgnJoint_gaussian]

/-- Cloud information for Gaussian cloud/private drawing powers `p` and `v`.
This is the ordered-SIC cloud expression with private-as-noise variance
`1 + v`, not a sum of the cloud and private rate ceilings. -/
lemma mutualInformation_cloud_gaussian_ensemble_toReal (p v : ℝ≥0) :
    (FiniteCode.mutualInformation
      ((gaussianReal 0 p).prod ((gaussianReal 0 v).prod (gaussianReal 0 1)))
      Prod.fst (fun q ↦ q.1 + (q.2.1 + q.2.2))).toReal =
      (1 / 2 : ℝ) * Real.log (1 + (p : ℝ) / (1 + (v : ℝ))) := by
  rw [mutualInformation_cloud_gaussian_ensemble,
    toReal_jointMutualInformation_awgnJoint_gaussian_nonzeroNoise p (v + 1)
      (by positivity)]
  congr 3
  push_cast
  ring

end

end GaussianZ.SuperpositionInformation

#print axioms GaussianZ.SuperpositionInformation.mutualInformation_eq_jointMutualInformation
#print axioms GaussianZ.SuperpositionInformation.jointMutualInformation_map_equiv
#print axioms GaussianZ.SuperpositionInformation.realMulEquiv
#print axioms GaussianZ.SuperpositionInformation.awgnJoint_map_scale
#print axioms GaussianZ.SuperpositionInformation.jointMutualInformation_awgnJoint_scale
#print axioms GaussianZ.SuperpositionInformation.mutualInformation_translationJoint
#print axioms GaussianZ.SuperpositionInformation.jointMutualInformation_awgnJoint_gaussian_eq_unit
#print axioms GaussianZ.SuperpositionInformation.toReal_jointMutualInformation_awgnJoint_gaussian_nonzeroNoise
#print axioms GaussianZ.SuperpositionInformation.map_superposition_joint
#print axioms GaussianZ.SuperpositionInformation.map_gaussian_sum
#print axioms GaussianZ.SuperpositionInformation.map_cloud_gaussian_ensemble
#print axioms GaussianZ.SuperpositionInformation.mutualInformation_cloud_gaussian_ensemble
#print axioms GaussianZ.SuperpositionInformation.mutualInformation_private_gaussian_ensemble
#print axioms GaussianZ.SuperpositionInformation.mutualInformation_private_gaussian_ensemble_toReal
#print axioms GaussianZ.SuperpositionInformation.mutualInformation_cloud_gaussian_ensemble_toReal
