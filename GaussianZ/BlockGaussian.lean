import Mathlib
import GaussianZ.ProductGaussian
import GaussianZ.RegularChannel
import GaussianZ.Coding.WeightedInformation

/-! # Finite-dimensional block Gaussian information -/

namespace GaussianZ.BlockGaussian

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal NNReal ProbabilityTheory

open GaussianZ.RegularChannel GaussianZ.ProductGaussian GaussianZ.WeightedInformation
open GaussianZ.InformationFiniteness

abbrev Block (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Standard unit-noise AWGN on a finite-dimensional real inner-product block. -/
noncomputable def blockAWGNKernel {n : ℕ} : Kernel (Block n) (Block n) :=
  memorylessKernel (stdGaussian (Block n)) (fun p ↦ p.1 + p.2) measurable_add

instance blockAWGNKernel.instIsMarkovKernel {n : ℕ} :
    IsMarkovKernel (blockAWGNKernel (n := n)) := by
  rw [blockAWGNKernel]
  infer_instance

instance blockAWGNKernel.instIsFiniteKernel {n : ℕ} :
    IsFiniteKernel (blockAWGNKernel (n := n)) := by
  rw [blockAWGNKernel]
  infer_instance

/-- The coordinate model and the inner-product block model have exactly the
same additive channel after `toLp`. -/
theorem piAWGNKernel_map_toLp {n : ℕ} :
    let e : (Fin n → ℝ) ≃ᵐ Block n := MeasurableEquiv.toLp 2 (Fin n → ℝ)
    piAWGNKernel.map e = blockAWGNKernel.comap e e.measurable := by
  let e : (Fin n → ℝ) ≃ᵐ Block n := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  apply Kernel.ext
  intro x
  rw [Kernel.map_apply _ e.measurable, Kernel.comap_apply]
  simp only [piAWGNKernel, blockAWGNKernel, memorylessKernel_apply_measure]
  rw [Measure.map_map e.measurable (by fun_prop), ← map_pi_eq_stdGaussian,
    Measure.map_map (g := fun z : Block n ↦
      ((MeasurableEquiv.toLp 2 (Fin n → ℝ)) x + z))
      (measurable_const_add _) (WithLp.measurable_toLp _ _)]
  congr 1

/-- Norm-squared moment used by the finite-coordinate Gaussian calculation. -/
theorem norm_sq_toLp {n : ℕ} (x : Fin n → ℝ) :
    ‖(MeasurableEquiv.toLp 2 (Fin n → ℝ) x : Block n)‖ ^ 2 / 2 =
      ∑ i, x i ^ 2 / 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_div]
  exact congrArg (fun s : Fin n → ℝ ↦ (∑ i, s i) / 2) (by
    funext i
    rfl)

/-- KL-MI is preserved exactly when a finite-coordinate block is transported
from function coordinates to the inner-product block. -/
theorem blockAWGN_mi_eq_pi {n : ℕ} (μ : Measure (Block n)) [IsProbabilityMeasure μ] :
    let e : (Fin n → ℝ) ≃ᵐ Block n := MeasurableEquiv.toLp 2 (Fin n → ℝ)
    InformationTheory.klDiv (μ ⊗ₘ blockAWGNKernel) (μ.prod (μ ⊗ₘ blockAWGNKernel).snd) =
      InformationTheory.klDiv ((μ.map e.symm) ⊗ₘ piAWGNKernel)
        ((μ.map e.symm).prod ((μ.map e.symm) ⊗ₘ piAWGNKernel).snd) := by
  let e : (Fin n → ℝ) ≃ᵐ Block n := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  let μ' : Measure (Fin n → ℝ) := μ.map e.symm
  let P' : Measure ((Fin n → ℝ) × (Fin n → ℝ)) := μ' ⊗ₘ piAWGNKernel
  let P : Measure (Block n × Block n) := μ ⊗ₘ blockAWGNKernel
  let pe : (Fin n → ℝ) × (Fin n → ℝ) ≃ᵐ Block n × Block n :=
    MeasurableEquiv.prodCongr e e
  have hμ : μ'.map e = μ := by
    dsimp only [μ']
    rw [Measure.map_map e.measurable e.symm.measurable]
    simp only [MeasurableEquiv.self_comp_symm, Measure.map_id]
  have hout : P'.map (Prod.map id e) = μ' ⊗ₘ blockAWGNKernel.comap e e.measurable := by
    dsimp only [P']
    rw [← Measure.compProd_map e.measurable, piAWGNKernel_map_toLp]
  have hjoint : P'.map pe = P := by
    calc
      P'.map pe = (P'.map (Prod.map id e)).map (Prod.map e id) := by
        rw [Measure.map_map (e.measurable.prodMap measurable_id)
          (measurable_id.prodMap e.measurable)]
        rfl
      _ = (μ' ⊗ₘ blockAWGNKernel.comap e e.measurable).map (Prod.map e id) := by rw [hout]
      _ = (μ'.map e) ⊗ₘ blockAWGNKernel := map_prod_compProd_comap μ' blockAWGNKernel e e.measurable
      _ = P := by rw [hμ]
  have hsnd : P'.snd.map e = P.snd := by
    have h := congrArg (fun m : Measure (Block n × Block n) ↦ m.map Prod.snd) hjoint
    have hcomp : (Prod.snd ∘ pe) = (e ∘ Prod.snd) := by rfl
    rw [Measure.map_map measurable_snd pe.measurable, hcomp,
      ← Measure.map_map e.measurable measurable_snd] at h
    exact h
  have hR : (μ'.prod P'.snd).map pe = μ.prod P.snd := by
    change (μ'.prod P'.snd).map (Prod.map e e) = μ.prod P.snd
    rw [← Measure.map_prod_map μ' P'.snd e.measurable e.measurable, hμ, hsnd]
  change InformationTheory.klDiv P (μ.prod P.snd) =
    InformationTheory.klDiv P' (μ'.prod P'.snd)
  calc
    InformationTheory.klDiv P (μ.prod P.snd) =
        InformationTheory.klDiv (P'.map pe) (μ.prod P.snd) := by rw [hjoint]
    _ = InformationTheory.klDiv (P'.map pe) ((μ'.prod P'.snd).map pe) := by rw [hR]
    _ = InformationTheory.klDiv P' (μ'.prod P'.snd) :=
      klDiv_map_measurableEquiv P' (μ'.prod P'.snd) pe

/-- **Finite finite-dimensional AWGN MI from the actual block second moment.**
This includes `n = 0`; no nondegenerate covariance or input-density assumption
is made. -/
theorem blockAWGN_mi_ne_top {n : ℕ} (μ : Measure (Block n)) [IsProbabilityMeasure μ]
    (hmoment : Integrable (fun x : Block n ↦ ‖x‖ ^ 2 / 2) μ) :
    InformationTheory.klDiv (μ ⊗ₘ blockAWGNKernel) (μ.prod (μ ⊗ₘ blockAWGNKernel).snd) ≠ ∞ := by
  let e : (Fin n → ℝ) ≃ᵐ Block n := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  have hmap : (μ.map e.symm).map e = μ := by
    rw [Measure.map_map e.measurable e.symm.measurable]
    simp only [MeasurableEquiv.self_comp_symm, Measure.map_id]
  have hmoment' : Integrable (fun x : Fin n → ℝ ↦ ∑ i, x i ^ 2 / 2) (μ.map e.symm) := by
    have hiff := integrable_map_measure (μ := μ.map e.symm) (f := e)
      (g := fun x : Block n ↦ ‖x‖ ^ 2 / 2) (by fun_prop) e.measurable.aemeasurable
    rw [hmap] at hiff
    apply Integrable.congr (hiff.mp hmoment)
    exact ae_of_all _ fun x ↦ by simpa only [Function.comp_def, e] using (norm_sq_toLp x)
  rw [blockAWGN_mi_eq_pi]
  exact piAWGN_mi_ne_top (μ.map e.symm) hmoment'

end
end GaussianZ.BlockGaussian

namespace GaussianZ.BlockGaussian

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal NNReal ProbabilityTheory

open GaussianZ.RegularChannel GaussianZ.ProductGaussian GaussianZ.WeightedInformation
open GaussianZ.InformationFiniteness

/-- Raw independent input/noise realization of the block AWGN joint law. -/
theorem map_add_of_indepFun_stdGaussian {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] (X Z : Ω → Block n)
    (hX : Measurable X) (hZ : Measurable Z) (hindep : IndepFun X Z μ)
    (hnoise : μ.map Z = stdGaussian (Block n)) :
    μ.map (fun ω ↦ (X ω, X ω + Z ω)) = (μ.map X) ⊗ₘ blockAWGNKernel := by
  calc
    μ.map (fun ω ↦ (X ω, X ω + Z ω)) =
        ((μ.map X).prod (μ.map Z)).map (fun p : Block n × Block n ↦
          (p.1, p.1 + p.2)) :=
      map_of_indepFun_sender_noise μ X Z hX hZ hindep _
        (measurable_fst.prodMk measurable_add)
    _ = ((μ.map X).prod (stdGaussian (Block n))).map (fun p : Block n × Block n ↦
        (p.1, p.1 + p.2)) := by rw [hnoise]
    _ = (μ.map X) ⊗ₘ blockAWGNKernel := by
      exact map_sender_output_prod (μ.map X) (stdGaussian (Block n))
        (fun p : Block n × Block n ↦ p.1 + p.2) measurable_add

/-- Actual raw-channel MI is finite under a finite input second moment and an
almost-sure additive standard-Gaussian channel equation. -/
theorem rawAWGN_mi_ne_top_of_add_ae {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] (X Z Y : Ω → Block n)
    (hX : Measurable X) (hZ : Measurable Z) (hY : Measurable Y)
    (hindep : IndepFun X Z μ) (hnoise : μ.map Z = stdGaussian (Block n))
    (hchannel : Y =ᵐ[μ] fun ω ↦ X ω + Z ω)
    (hmoment : Integrable (fun ω ↦ ‖X ω‖ ^ 2 / 2) μ) :
    InformationTheory.klDiv (μ.map fun ω ↦ (X ω, Y ω))
      ((μ.map X).prod (μ.map Y)) ≠ ∞ := by
  have hmoment' : Integrable (fun x : Block n ↦ ‖x‖ ^ 2 / 2) (μ.map X) := by
    have hiff := integrable_map_measure (μ := μ) (f := X) (g := fun x : Block n ↦
      ‖x‖ ^ 2 / 2) (by fun_prop) hX.aemeasurable
    apply hiff.mpr
    simpa only [Function.comp_def] using hmoment
  have hadd : μ.map (fun ω ↦ (X ω, X ω + Z ω)) =
      (μ.map X) ⊗ₘ blockAWGNKernel := map_add_of_indepFun_stdGaussian μ X Z hX hZ hindep hnoise
  have hout : μ.map Y = ((μ.map X) ⊗ₘ blockAWGNKernel).snd := by
    calc
      μ.map Y = μ.map (fun ω ↦ X ω + Z ω) := Measure.map_congr hchannel
      _ = (μ.map fun ω ↦ (X ω, X ω + Z ω)).map Prod.snd := by
        symm
        simpa only [Function.comp_def, Pi.add_apply] using
          Measure.map_map measurable_snd (hX.prodMk (hX.add hZ))
      _ = ((μ.map X) ⊗ₘ blockAWGNKernel).snd := by rw [hadd]; rfl
  have hjoint : μ.map (fun ω ↦ (X ω, Y ω)) = (μ.map X) ⊗ₘ blockAWGNKernel := by
    calc
      μ.map (fun ω ↦ (X ω, Y ω)) = μ.map (fun ω ↦ (X ω, X ω + Z ω)) := by
        apply Measure.map_congr
        filter_upwards [hchannel] with ω hω
        rw [hω]
      _ = _ := hadd
  rw [hout, hjoint]
  exact blockAWGN_mi_ne_top (μ.map X) hmoment'

end
end GaussianZ.BlockGaussian

namespace GaussianZ.BlockGaussian

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal NNReal ProbabilityTheory

/-- Explicit zero-blocklength check: no positive-dimensional or nonsingular
covariance hypothesis is needed for the moment-finiteness theorem. -/
theorem zeroBlockAWGN_mi_ne_top (μ : Measure (Block 0)) [IsProbabilityMeasure μ]
    (hmoment : Integrable (fun x : Block 0 ↦ ‖x‖ ^ 2 / 2) μ) :
    InformationTheory.klDiv (μ ⊗ₘ blockAWGNKernel) (μ.prod (μ ⊗ₘ blockAWGNKernel).snd) ≠ ∞ :=
  blockAWGN_mi_ne_top μ hmoment

end
end GaussianZ.BlockGaussian
