import GaussianZ.SingleRotationEstimate
import GaussianZ.EnlargedFrontier
import GaussianZ.RotationArithmetic

noncomputable section
namespace GaussianZ.V11.OptimizedRotation

open GaussianZ GaussianZ.V11
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal RealInnerProductSpace

/-- Contact weight in the normalized physical parameters, without requiring
the older exact-threshold constraint. -/
def contactBeta (A N Q : ℝ) : ℝ := (A + N) * (Q + N) / (A * Q)

lemma contactBeta_normalized (A N Q : ℝ) (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) :
    contactBeta A N Q = (1 + N / A) * (1 + (N / A) / (Q / A)) := by
  unfold contactBeta
  field_simp [hA.ne', hN.ne', hQ.ne']

lemma signalFraction_normalized (A N : ℝ) (hA : 0 < A) :
    A / (A + N) = 1 / (1 + N / A) := by
  field_simp [hA.ne']

/-- The coefficient gate at the selected width `√(AQ)`. -/
lemma optimal_contact_gates (A N Q : ℝ) (hA : 0 < A) (hN : 0 < N)
    (hQ : 0 < Q) (hAQ : A ≤ Q)
    (hmargin : 8 * Real.sqrt (A * Q) ≤
      EnlargedFrontier.w A N Q - 4 * N * (1 - EnlargedFrontier.theta A N Q)) :
    contactBeta A N Q *
        (A / (A + N) - (1 - A / (A + N)) / (Real.sqrt (A * Q) / A + 2)) ≤ 1 ∧
    contactBeta A N Q *
        ((A / (A + N)) * (1 - 1 /
          (3 + 2 * (A / (A + N)) * (Real.sqrt (A * Q) / A - 1)))) ≤ 1 := by
  let x := N / A
  let r := Q / A
  let K := Real.sqrt (A * Q) / A
  have hx : 0 < x := div_pos hN hA
  have hsA : Real.sqrt (A * A) = A := by
    rw [show A * A = A ^ 2 by ring, Real.sqrt_sq hA.le]
  have hs_le : A ≤ Real.sqrt (A * Q) := by
    calc
      A = Real.sqrt (A * A) := hsA.symm
      _ ≤ Real.sqrt (A * Q) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hAQ hA.le)
  have hK : 1 ≤ K := (one_le_div hA).2 hs_le
  have hs_sq : (Real.sqrt (A * Q)) ^ 2 = A * Q :=
    Real.sq_sqrt (mul_nonneg hA.le hQ.le)
  have hr : r = K ^ 2 := by
    dsimp [r, K]
    rw [div_pow, hs_sq]
    field_simp [hA.ne']
  have htheta : EnlargedFrontier.theta A N Q =
      r / ((1 + x) * (r + x)) := by
    dsimp [x, r, EnlargedFrontier.theta]
    field_simp [hA.ne']
  have hAK : A * K = Real.sqrt (A * Q) := by
    dsimp [K]
    field_simp [hA.ne']
  have hscaled : A * (1 + r - 3 * x + 4 * (x * (r / ((1 + x) * (r + x))))) =
      EnlargedFrontier.w A N Q - 4 * N * (1 - EnlargedFrontier.theta A N Q) := by
    rw [← htheta]
    dsimp [x, r, EnlargedFrontier.w]
    field_simp [hA.ne']
    ring
  have hnorm : 8 * K ≤ 1 + r - 3 * x +
      4 * (x * (r / ((1 + x) * (r + x)))) := by
    have hmA : A * (8 * K) ≤
        A * (1 + r - 3 * x + 4 * (x * (r / ((1 + x) * (r + x))))) := by
      calc
        A * (8 * K) = 8 * Real.sqrt (A * Q) := by rw [← hAK]; ring
        _ ≤ _ := by rw [hscaled]; exact hmargin
    exact le_of_mul_le_mul_left hmA hA
  have hg := contact_rotation_coefficients_le_one x r K hx.le hK hr hnorm
  dsimp only at hg
  constructor
  · rw [contactBeta_normalized A N Q hA hN hQ, signalFraction_normalized A N hA]
    exact hg.1
  · rw [contactBeta_normalized A N Q hA hN hQ, signalFraction_normalized A N hA]
    exact hg.2

/-- At the optimal width, the new scalar contact condition contracts the
actual conditional Gaussian-reference divergence.  This is a componentwise
KL theorem, not a capacity assertion. -/
theorem optimized_component_rotation {n : ℕ} (P : Measure (Block n))
    [IsProbabilityMeasure P] (q : Block n) (A N Q : ℝ)
    (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) (hAQ : A ≤ Q)
    (hmargin : 8 * Real.sqrt (A * Q) ≤
      EnlargedFrontier.w A N Q - 4 * N * (1 - EnlargedFrontier.theta A N Q))
    (hSub : DirectionalSubgaussianAbout (Real.sqrt (A * Q)) P q)
    (hFin : KL P (isotropicGaussian q A) ≠ ∞) :
    KL (independentSum P (isotropicGaussian 0 N)) (isotropicGaussian q (A + N)) ≠ ∞ ∧
      contactBeta A N Q *
        KLReal (independentSum P (isotropicGaussian 0 N))
          (isotropicGaussian q (A + N)) ≤ KLReal P (isotropicGaussian q A) := by
  let K := Real.sqrt (A * Q) / A
  have hsA : Real.sqrt (A * A) = A := by
    rw [show A * A = A ^ 2 by ring, Real.sqrt_sq hA.le]
  have hs_le : A ≤ Real.sqrt (A * Q) := by
    calc
      A = Real.sqrt (A * A) := hsA.symm
      _ ≤ Real.sqrt (A * Q) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hAQ hA.le)
  have hK : 1 ≤ K := (one_le_div hA).2 hs_le
  have hKA : K * A = Real.sqrt (A * Q) := by
    dsimp [K]
    field_simp [hA.ne']
  have hSub' : DirectionalSubgaussianAbout (K * A) P q := by
    rw [hKA]
    exact hSub
  obtain ⟨hOut, hcomp⟩ := SingleRotationEstimate.component_rotation_two_branch P q hA hN.le hK hSub' hFin
  have hg := optimal_contact_gates A N Q hA hN hQ hAQ hmargin
  refine ⟨hOut, ?_⟩
  split_ifs at hcomp with hn
  · have hβ : 0 ≤ contactBeta A N Q := by
      unfold contactBeta
      positivity
    calc
      contactBeta A N Q * _ ≤ contactBeta A N Q *
          ((A / (A + N) - (1 - A / (A + N)) / (K + 2)) *
            KLReal P (isotropicGaussian q A)) := mul_le_mul_of_nonneg_left hcomp hβ
      _ = (contactBeta A N Q *
          (A / (A + N) - (1 - A / (A + N)) / (K + 2))) *
            KLReal P (isotropicGaussian q A) := by ring
      _ ≤ 1 * KLReal P (isotropicGaussian q A) :=
        mul_le_mul_of_nonneg_right hg.1 ENNReal.toReal_nonneg
      _ = _ := one_mul _
  · have hβ : 0 ≤ contactBeta A N Q := by
      unfold contactBeta
      positivity
    calc
      contactBeta A N Q * _ ≤ contactBeta A N Q *
          ((A / (A + N)) * (1 - 1 /
            (3 + 2 * (A / (A + N)) * (K - 1))) *
              KLReal P (isotropicGaussian q A)) := mul_le_mul_of_nonneg_left hcomp hβ
      _ = (contactBeta A N Q *
          ((A / (A + N)) * (1 - 1 /
            (3 + 2 * (A / (A + N)) * (K - 1))))) *
              KLReal P (isotropicGaussian q A) := by ring
      _ ≤ 1 * KLReal P (isotropicGaussian q A) :=
        mul_le_mul_of_nonneg_right hg.2 ENNReal.toReal_nonneg
      _ = _ := one_mul _

/-- Averaged optimized-width rotation for an actual reproduction.  Only the
finite-KL hypotheses and the two genuine averaged-component integrability
guards are needed; no `Reference` threshold is hidden in this statement. -/
theorem optimized_reproduction_rotation {n : ℕ} (Qc : Reproduction n)
    (A N P₂ : ℝ) (hA : 0 < A) (hN : 0 < N) (hP₂ : 0 < P₂) (hAP₂ : A ≤ P₂)
    (hmargin : 8 * Real.sqrt (A * P₂) ≤
      EnlargedFrontier.w A N P₂ - 4 * N * (1 - EnlargedFrontier.theta A N P₂))
    (hSub : ∀ᵐ q ∂Qc.ν, DirectionalSubgaussianAbout (Real.sqrt (A * P₂)) (Qc.κ q) q)
    (hFin : ∀ᵐ q ∂Qc.ν, KL (Qc.κ q) (isotropicGaussian q A) ≠ ∞)
    (hInt₁ : Integrable (fun q => KLReal (Qc.κ q) (isotropicGaussian q A)) Qc.ν)
    (hIntT : Integrable (fun q => KLReal (addIndependent Qc.κ (isotropicGaussian 0 N) q)
      (isotropicGaussian q (A + N))) Qc.ν) :
    contactBeta A N P₂ * Qc.averagedDiv (addIndependent Qc.κ (isotropicGaussian 0 N)) (A + N) ≤
      Qc.averagedDiv Qc.κ A := by
  have hPoint : ∀ᵐ q ∂Qc.ν,
      contactBeta A N P₂ *
        KLReal (addIndependent Qc.κ (isotropicGaussian 0 N) q)
          (isotropicGaussian q (A + N)) ≤ KLReal (Qc.κ q) (isotropicGaussian q A) := by
    filter_upwards [hSub, hFin] with q hsub hfin
    rw [addIndependent_apply]
    exact (optimized_component_rotation (Qc.κ q) q A N P₂ hA hN hP₂ hAP₂ hmargin hsub hfin).2
  have h := integral_mono_ae (hIntT.const_mul (contactBeta A N P₂)) hInt₁ hPoint
  simpa only [Reproduction.averagedDiv, integral_const_mul] using h

end GaussianZ.V11.OptimizedRotation

#print axioms GaussianZ.V11.OptimizedRotation.optimal_contact_gates
#print axioms GaussianZ.V11.OptimizedRotation.optimized_component_rotation
#print axioms GaussianZ.V11.OptimizedRotation.optimized_reproduction_rotation
