import GaussianZ.Analysis.VectorRotatedScore
import GaussianZ.InformationFiniteness
import GaussianZ.Analysis.RotatedScore
import GaussianZ.GaussianReference

/-!
# Finite rotated information from a finite Gaussian-reference divergence

The finite-information input used by the vector conditional Gibbs estimate is
derived here from `D(P_H ‖ γ) ≠ ∞`.  The proof uses the exact KL chain rule
and regular disintegration; it does not identify finite Fisher information
with finite KL, and no `toReal ∞ = 0` convention is used to prove finiteness.
-/

namespace GaussianZ.OUModel

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-- A product-reference KL chain rule for a genuine joint probability law.
Besides the real identity, the conclusion certifies finiteness of mutual
information and of both marginal divergences. -/
theorem jointMutualInformation_ne_top_and_reference_chain_of_ne_top
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y] [Nonempty Y]
    (P : Measure (X × Y)) [IsProbabilityMeasure P]
    (ξ : Measure X) (η : Measure Y)
    [IsProbabilityMeasure ξ] [IsProbabilityMeasure η]
    (href : klDiv P (ξ.prod η) ≠ ∞) :
    GaussianZ.jointMutualInformation P ≠ ∞ ∧
      klDiv P.fst ξ ≠ ∞ ∧ klDiv P.snd η ≠ ∞ ∧
      (klDiv P (ξ.prod η)).toReal =
        (GaussianZ.jointMutualInformation P).toReal +
          (klDiv P.fst ξ).toReal + (klDiv P.snd η).toReal := by
  let κ : Kernel X Y := P.condKernel
  let ηk : Kernel X Y := Kernel.const X η
  have hdis : P.fst ⊗ₘ κ = P := Measure.IsCondKernel.disintegrate
  have hchain : klDiv P (ξ.prod η) =
      klDiv P.fst ξ + klDiv P (P.fst.prod η) := by
    have h := klDiv_compProd_eq_add P.fst ξ κ ηk
    dsimp only [ηk] at h
    rw [Measure.compProd_const, Measure.compProd_const, hdis] at h
    exact h
  have hsum : klDiv P.fst ξ + klDiv P (P.fst.prod η) ≠ ∞ := by
    rw [← hchain]
    exact href
  have hparts := ENNReal.add_ne_top.mp hsum
  have hfst : klDiv P.fst ξ ≠ ∞ := hparts.1
  have hmid : klDiv P (P.fst.prod η) ≠ ∞ := hparts.2
  have hmid' : klDiv (P.fst ⊗ₘ κ) (P.fst.prod η) ≠ ∞ := by
    rw [hdis]
    exact hmid
  obtain ⟨hinfo', hsnd'⟩ :=
    GaussianZ.InformationFiniteness.klDiv_mi_ne_top_of_reference_ne_top
      P.fst κ η hmid'
  have hinfo : GaussianZ.jointMutualInformation P ≠ ∞ := by
    change klDiv P (P.fst.prod P.snd) ≠ ∞
    rw [← hdis]
    simpa only [Measure.fst_compProd] using hinfo'
  have hsnd : klDiv P.snd η ≠ ∞ := by
    rw [← hdis]
    exact hsnd'
  have hout : (klDiv P (P.fst.prod η)).toReal =
      (GaussianZ.jointMutualInformation P).toReal +
        (klDiv P.snd η).toReal := by
    change (klDiv P (P.fst.prod η)).toReal =
      (klDiv P (P.fst.prod P.snd)).toReal + (klDiv P.snd η).toReal
    have h := GaussianZ.RD.toReal_klDiv_compProd_eq_add_output
      P.fst κ η hinfo' hsnd'
    rw [hdis] at h
    exact h
  refine ⟨hinfo, hfst, hsnd, ?_⟩
  rw [hchain, ENNReal.toReal_add hfst hmid, hout]
  ring

/-- The product-reference chain identity holds in `ENNReal` without a
finiteness hypothesis.  In particular, no infinite KL is converted to zero. -/
theorem klDiv_joint_eq_mutualInformation_add_marginals
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y] [Nonempty Y]
    (P : Measure (X × Y)) [IsProbabilityMeasure P]
    (ξ : Measure X) (η : Measure Y)
    [IsProbabilityMeasure ξ] [IsProbabilityMeasure η] :
    klDiv P (ξ.prod η) = GaussianZ.jointMutualInformation P +
      klDiv P.fst ξ + klDiv P.snd η := by
  let κ : Kernel X Y := P.condKernel
  let ηk : Kernel X Y := Kernel.const X η
  have hdis : P.fst ⊗ₘ κ = P := Measure.IsCondKernel.disintegrate
  have hchain : klDiv P (ξ.prod η) =
      klDiv P.fst ξ + klDiv P (P.fst.prod η) := by
    have h := klDiv_compProd_eq_add P.fst ξ κ ηk
    dsimp only [ηk] at h
    rw [Measure.compProd_const, Measure.compProd_const, hdis] at h
    exact h
  by_cases htop : klDiv P (ξ.prod η) = ∞
  · have hrhs : GaussianZ.jointMutualInformation P +
        klDiv P.fst ξ + klDiv P.snd η = ∞ := by
      by_contra hfin
      obtain ⟨hJD, hsnd⟩ := ENNReal.add_ne_top.mp hfin
      obtain ⟨hJ, hfst⟩ := ENNReal.add_ne_top.mp hJD
      have hinfo' : klDiv (P.fst ⊗ₘ κ)
          (P.fst.prod (P.fst ⊗ₘ κ).snd) ≠ ∞ := by
        rw [hdis]
        exact hJ
      have hsnd' : klDiv (P.fst ⊗ₘ κ).snd η ≠ ∞ := by
        rw [hdis]
        exact hsnd
      have hmid' : klDiv (P.fst ⊗ₘ κ) (P.fst.prod η) ≠ ∞ :=
        GaussianZ.RD.klDiv_compProd_const_ne_top P.fst κ η hinfo' hsnd'
      have hmid : klDiv P (P.fst.prod η) ≠ ∞ := by
        rw [← hdis]
        simpa only [Measure.fst_compProd] using hmid'
      have href : klDiv P (ξ.prod η) ≠ ∞ := by
        rw [hchain]
        exact ENNReal.add_ne_top.mpr ⟨hfst, hmid⟩
      exact href htop
    rw [htop, hrhs]
  · obtain ⟨hJ, hfst, hsnd, hreal⟩ :=
      jointMutualInformation_ne_top_and_reference_chain_of_ne_top
        P ξ η htop
    have hfin : GaussianZ.jointMutualInformation P +
        klDiv P.fst ξ + klDiv P.snd η ≠ ∞ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hJ, hfst⟩, hsnd⟩
    apply (ENNReal.toReal_eq_toReal_iff' htop hfin).mp
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hJ, hfst⟩) hsnd,
      ENNReal.toReal_add hJ hfst]
    exact hreal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The frozen rotation identity in its unconditional extended-nonnegative
form: `D_H = J + D_(1/2) + D_(1/2)`. -/
theorem klDiv_eq_rotationInformation_add_half_kl
    (μ : Measure E) [IsProbabilityMeasure μ] :
    klDiv μ (stdGaussian E) = rotationInformation μ +
      klDiv (ouLaw μ (1 / 2)) (stdGaussian E) +
        klDiv (ouLaw μ (1 / 2)) (stdGaussian E) := by
  rw [← klDiv_rotatedPairLaw μ]
  have h := klDiv_joint_eq_mutualInformation_add_marginals
    (rotatedPairLaw μ) (stdGaussian E) (stdGaussian E)
  rw [rotatedPairLaw_fst μ, rotatedPairLaw_snd μ] at h
  exact h

/-- Finite `D(P_H ‖ γ)` supplies exactly the finite rotated-information
premise of the conditional estimate, and proves the source rotation identity
in real values. -/
theorem rotationInformation_ne_top_and_identity_of_kl_ne_top
    (μ : Measure E) [IsProbabilityMeasure μ]
    (hD : klDiv μ (stdGaussian E) ≠ ∞) :
    rotationInformation μ ≠ ∞ ∧
      klDiv (ouLaw μ (1 / 2)) (stdGaussian E) ≠ ∞ ∧
      (klDiv μ (stdGaussian E)).toReal =
        2 * (klDiv (ouLaw μ (1 / 2)) (stdGaussian E)).toReal +
          (rotationInformation μ).toReal := by
  have hrot : klDiv (rotatedPairLaw μ)
      ((stdGaussian E).prod (stdGaussian E)) ≠ ∞ := by
    rw [klDiv_rotatedPairLaw]
    exact hD
  obtain ⟨hJ, hfst, hsnd, hid⟩ :=
    jointMutualInformation_ne_top_and_reference_chain_of_ne_top
      (rotatedPairLaw μ) (stdGaussian E) (stdGaussian E) hrot
  have hJ' : rotationInformation μ ≠ ∞ := hJ
  have hhalf : klDiv (ouLaw μ (1 / 2)) (stdGaussian E) ≠ ∞ := by
    rw [← rotatedPairLaw_fst]
    exact hfst
  refine ⟨hJ', hhalf, ?_⟩
  rw [← klDiv_rotatedPairLaw μ]
  rw [rotatedPairLaw_fst μ] at hfst hid
  rw [rotatedPairLaw_snd μ] at hsnd hid
  change (klDiv (rotatedPairLaw μ)
    ((stdGaussian E).prod (stdGaussian E))).toReal =
      2 * (klDiv (ouLaw μ (1 / 2)) (stdGaussian E)).toReal +
        (GaussianZ.jointMutualInformation (rotatedPairLaw μ)).toReal
  rw [hid]
  ring

/-- Data processing through the half rotation is visible directly in the
exact identity. -/
theorem klDiv_ouLaw_half_le (μ : Measure E) [IsProbabilityMeasure μ] :
    klDiv (ouLaw μ (1 / 2)) (stdGaussian E) ≤ klDiv μ (stdGaussian E) := by
  rw [klDiv_eq_rotationInformation_add_half_kl (μ := μ)]
  calc
    klDiv (ouLaw μ (1 / 2)) (stdGaussian E) ≤
        rotationInformation μ + klDiv (ouLaw μ (1 / 2)) (stdGaussian E) :=
      le_add_self
    _ ≤ _ := le_add_right le_rfl

/-- Rotated mutual information is bounded by the original Gaussian-reference
KL, including when both are infinite. -/
theorem rotationInformation_le_klDiv (μ : Measure E) [IsProbabilityMeasure μ] :
    rotationInformation μ ≤ klDiv μ (stdGaussian E) := by
  rw [klDiv_eq_rotationInformation_add_half_kl]
  exact le_self_add.trans le_self_add

/-- Standard Gaussian input is a finite-dimensional sanity test: its rotated
pair has exactly zero mutual information. -/
theorem rotationInformation_stdGaussian :
    rotationInformation (stdGaussian E) = 0 := by
  have h := klDiv_eq_rotationInformation_add_half_kl (stdGaussian E)
  rw [klDiv_self] at h
  have h' := h.symm
  simp only [add_eq_zero] at h'
  exact h'.1.1

/-- Bounded instantiation of the accepted vector conditional Gibbs estimate:
its separate finite-information premise is now discharged by finite `D_H`. -/
theorem vector_score_sq_le_conditional_kl_of_mgf_and_kl_ne_top
    (μ : Measure E) [IsProbabilityMeasure μ] {K : ℝ}
    (hK : 1 ≤ K) (hmgf : HasSubgaussianMGF μ K)
    (hD : klDiv μ (stdGaussian E) ≠ ∞) :
    ∀ᵐ y ∂ouLaw μ (1 / 2),
      ‖vectorMixtureRelativeScore μ vectorHalfScale vectorHalfVariance y‖ ^ 2 /
        (K + 1) ≤
      (klDiv ((rotatedPairLaw μ).condKernel y) (ouLaw μ (1 / 2))).toReal := by
  exact vector_score_sq_le_conditional_kl_of_mgf_and_finite_information
    μ hK hmgf (rotationInformation_ne_top_and_identity_of_kl_ne_top μ hD).1

/-- A one-dimensional singular law is not absolutely continuous with respect
to the standard Gaussian, so its Gaussian-reference KL is genuinely infinite. -/
theorem klDiv_dirac_stdGaussian_real (x : ℝ) :
    klDiv (Measure.dirac x) (stdGaussian ℝ) = ∞ := by
  apply klDiv_of_not_ac
  intro hac
  have hzero : (gaussianReal 0 1) {x} = 0 :=
    (gaussianReal_absolutelyContinuous 0 (by norm_num)) Real.volume_singleton
  have hzero' : (stdGaussian ℝ) {x} = 0 := by
    rw [stdGaussian_real_eq]
    exact hzero
  have hdirac := hac hzero'
  simp at hdirac

/-- MGF alone cannot discharge the finite-KL premise: the Dirac law has the
source's genuine subgaussian MGF predicate but infinite Gaussian-reference KL. -/
theorem dirac_zero_mgf_and_kl_top :
    HasSubgaussianMGF (Measure.dirac (0 : ℝ)) 1 ∧
      klDiv (Measure.dirac (0 : ℝ)) (stdGaussian ℝ) = ∞ := by
  exact ⟨hasSubgaussianMGF_dirac_zero (by norm_num), klDiv_dirac_stdGaussian_real 0⟩

/-- Positive one-dimensional test: every finite Gaussian mean shift supplies
finite rotated information through the theorem above. -/
theorem rotationInformation_gaussianReal_mean_shift_ne_top (m : ℝ) :
    rotationInformation (gaussianReal m 1) ≠ ∞ := by
  apply (rotationInformation_ne_top_and_identity_of_kl_ne_top
    (gaussianReal m 1) ?_).1
  rw [stdGaussian_real_eq]
  exact GaussianZ.GaussianReference.klDiv_gaussianReal_mean_shift_ne_top m

omit [BorelSpace E] in
/-- In dimension zero (more generally, on a subsingleton block), the actual
rotated mutual information is zero. -/
theorem rotationInformation_eq_zero_of_subsingleton [Subsingleton E]
    (μ : Measure E) [IsProbabilityMeasure μ] : rotationInformation μ = 0 := by
  exact GaussianZ.jointMutualInformation_of_subsingleton (rotatedPairLaw μ) 0 0

#print axioms GaussianZ.OUModel.jointMutualInformation_ne_top_and_reference_chain_of_ne_top
#print axioms GaussianZ.OUModel.klDiv_joint_eq_mutualInformation_add_marginals
#print axioms GaussianZ.OUModel.klDiv_eq_rotationInformation_add_half_kl
#print axioms GaussianZ.OUModel.rotationInformation_ne_top_and_identity_of_kl_ne_top
#print axioms GaussianZ.OUModel.klDiv_ouLaw_half_le
#print axioms GaussianZ.OUModel.rotationInformation_le_klDiv
#print axioms GaussianZ.OUModel.rotationInformation_stdGaussian
#print axioms GaussianZ.OUModel.vector_score_sq_le_conditional_kl_of_mgf_and_kl_ne_top
#print axioms GaussianZ.OUModel.klDiv_dirac_stdGaussian_real
#print axioms GaussianZ.OUModel.dirac_zero_mgf_and_kl_top
#print axioms GaussianZ.OUModel.rotationInformation_gaussianReal_mean_shift_ne_top
#print axioms GaussianZ.OUModel.rotationInformation_eq_zero_of_subsingleton

end
end GaussianZ.OUModel
