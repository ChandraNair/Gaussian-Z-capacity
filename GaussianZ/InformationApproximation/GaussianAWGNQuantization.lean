import GaussianZ.InformationApproximation.CanonicalPartitions

/-!
# Finite-alphabet information approximation for scalar AWGN

The input is an actual real Gaussian law of arbitrary nonnegative variance,
including the degenerate zero-variance law.  The selected channel codes remain
a separate finite-DMC problem; this file proves the exact information limit.
-/

namespace GaussianZ.InformationApproximation

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

open GaussianZ

lemma awgnJoint_gaussian_snd (v : ℝ≥0) :
    (awgnJoint (gaussianReal 0 v) 1).snd = gaussianReal 0 (v + 1) := by
  have hmapsnd : (awgnJoint (gaussianReal 0 v) 1).snd =
      (gaussianReal 0 v) ∗ (gaussianReal 0 1) := by
    rw [awgnJoint, Measure.snd, Measure.map_map measurable_snd
      (MeasurableEquiv.shearAddRight ℝ).measurable]
    rfl
  rw [hmapsnd, gaussianReal_conv_gaussianReal]
  simp

lemma awgnJoint_gaussian_integrable_log_output (v : ℝ≥0) :
    Integrable (fun y ↦ Real.log
      (((awgnJoint (gaussianReal 0 v) 1).snd.rnDeriv volume y).toReal))
      (awgnJoint (gaussianReal 0 v) 1).snd := by
  rw [awgnJoint_gaussian_snd]
  exact integrable_log_rnDeriv_gaussianReal_channel 0 (by positivity)

lemma jointMutualInformation_awgnJoint_gaussian_ne_top (v : ℝ≥0) :
    jointMutualInformation (awgnJoint (gaussianReal 0 v) 1) ≠ ∞ := by
  exact awgnJoint_jointMutualInformation_ne_top (gaussianReal 0 v)
    (by norm_num : (1 : ℝ≥0) ≠ 0) (awgnJoint_gaussian_integrable_log_output v)

lemma toReal_jointMutualInformation_awgnJoint_gaussian (v : ℝ≥0) :
    (jointMutualInformation (awgnJoint (gaussianReal 0 v) 1)).toReal =
      (1 / 2 : ℝ) * Real.log (1 + (v : ℝ)) := by
  have hmi := toReal_jointMutualInformation_awgnJoint_unit (gaussianReal 0 v)
    (awgnJoint_gaussian_integrable_log_output v)
  rw [awgnJoint_gaussian_snd, differentialEntropy_gaussianReal_channel 0 (by positivity),
    standardGaussianNoiseEntropy] at hmi
  have hlogexp : Real.log (2 * Real.pi * Real.exp 1) = Real.log (2 * Real.pi) + 1 := by
    rw [Real.log_mul (by positivity) (Real.exp_ne_zero 1), Real.log_exp]
  rw [hlogexp] at hmi
  have hlogvar : Real.log (2 * Real.pi * ((v + 1 : ℝ≥0) : ℝ)) =
      Real.log (2 * Real.pi) + Real.log (1 + (v : ℝ)) := by
    rw [NNReal.coe_add, NNReal.coe_one,
      show (v : ℝ) + 1 = 1 + (v : ℝ) by ring,
      Real.log_mul (by positivity : 2 * Real.pi ≠ 0) (by positivity : 1 + (v : ℝ) ≠ 0)]
  rw [hlogvar] at hmi
  calc
    (jointMutualInformation (awgnJoint (gaussianReal 0 v) 1)).toReal =
        (1 / 2 : ℝ) * (Real.log (2 * Real.pi) + Real.log (1 + (v : ℝ))) + 1 / 2 -
          (1 / 2 : ℝ) * (Real.log (2 * Real.pi) + 1) := hmi
    _ = (1 / 2 : ℝ) * Real.log (1 + (v : ℝ)) := by ring

lemma awgnJoint_gaussian_absolutelyContinuous_prod_marginals (v : ℝ≥0) :
    awgnJoint (gaussianReal 0 v) 1 ≪
      ((awgnJoint (gaussianReal 0 v) 1).map Prod.fst).prod
        ((awgnJoint (gaussianReal 0 v) 1).map Prod.snd) := by
  have hfst : (awgnJoint (gaussianReal 0 v) 1).map Prod.fst = gaussianReal 0 v := by
    change (awgnJoint (gaussianReal 0 v) 1).fst = gaussianReal 0 v
    rw [← compProd_awgnKernel (gaussianReal 0 v) 1]
    exact Measure.fst_compProd (gaussianReal 0 v) (awgnKernel 1)
  rw [hfst]
  exact awgnJoint_absolutelyContinuous_prod_marginals (gaussianReal 0 v)
    (by norm_num : (1 : ℝ≥0) ≠ 0)

/-- For every nonnegative input variance, there is an explicit sequence of
finite input and finite output alphabets (canonical cells) whose actual mutual
information approaches the full scalar Gaussian AWGN information. -/
theorem tendsto_jointMutualInformation_gaussianAWGN_partitionSymbol (v : ℝ≥0) :
    Tendsto (fun k ↦ jointMutualInformation
      ((awgnJoint (gaussianReal 0 v) 1).map
        (Prod.map (partitionSymbol (Ω := ℝ) k) (partitionSymbol (Ω := ℝ) k)))) atTop
      (nhds (ENNReal.ofReal ((1 / 2 : ℝ) * Real.log (1 + (v : ℝ))))) := by
  have h := tendsto_jointMutualInformation_partitionSymbol
    (awgnJoint (gaussianReal 0 v) 1)
    (awgnJoint_gaussian_absolutelyContinuous_prod_marginals v)
  have hlimit : jointMutualInformation (awgnJoint (gaussianReal 0 v) 1) =
      ENNReal.ofReal ((1 / 2 : ℝ) * Real.log (1 + (v : ℝ))) := by
    rw [← toReal_jointMutualInformation_awgnJoint_gaussian v,
      ENNReal.ofReal_toReal (jointMutualInformation_awgnJoint_gaussian_ne_top v)]
  simpa only [hlimit] using h

end

end GaussianZ.InformationApproximation

#print axioms GaussianZ.InformationApproximation.awgnJoint_gaussian_snd
#print axioms GaussianZ.InformationApproximation.toReal_jointMutualInformation_awgnJoint_gaussian
#print axioms GaussianZ.InformationApproximation.tendsto_jointMutualInformation_gaussianAWGN_partitionSymbol
