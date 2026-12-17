import GaussianZ.Hypercontractivity.ITAFisher
import GaussianZ.Hypercontractivity.ITAVarBound

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal RealInnerProductSpace NNReal
open GaussianZ.V11
open GaussianZ.ITAScore GaussianZ.ITAFisher GaussianZ.ITARotation

namespace GaussianZ.ITAFibre

variable {d : ℕ}

/-- A.e. finiteness of the fibre divergence of `H_-` against its marginal. -/
lemma fibre_klDiv_ne_top_ae
    (P : Measure (Block d)) [IsProbabilityMeasure P]
    (hMoment : Integrable (id : Block d → Block d) P)
    (hKL : klDiv P (stdGaussian (Block d)) ≠ ⊤) :
    ∀ᵐ y ∂(ITARotation.halfSmoothing P),
      klDiv (minusConditionalKernel P y)
        ((ITARotation.rotatedPairLaw P).snd) ≠ ⊤ := by
  let M : Measure (Block d) := ouSmoothing P (1/2)
  let κ : Kernel (Block d) (Block d) := minusConditionalKernel P
  let R : Measure (Block d) := (ITARotation.rotatedPairLaw P).snd
  let η : Kernel (Block d) (Block d) := Kernel.const (Block d) R
  have hMprob : IsProbabilityMeasure M := by
    dsimp [M, ouSmoothing]
    exact Measure.isProbabilityMeasure_map (by fun_prop)
  have hM_eq : M = ITARotation.halfSmoothing P :=
    (halfSmoothing_eq_ouSmoothing P).symm
  have hMI : mutualInformation (ITARotation.rotatedPairLaw P) ≠ ⊤ := by
    have h := rotation_kl_identity_halfSmoothing P
    rw [h] at hKL
    exact (ENNReal.add_ne_top.mp hKL).2
  have hκmarkov : IsMarkovKernel κ := by
    dsimp [κ, minusConditionalKernel]
    exact HalfFisher.minusPosteriorKernel_markov P hMoment
  have hinst : IsMarkovKernel κ := hκmarkov
  have hJ : M.compProd κ = ITARotation.rotatedPairLaw P := by
    rw [show M = ITARotation.halfSmoothing P from hM_eq]
    have hκ : κ = minusConditionalKernel P := rfl
    rw [hκ]
    exact compProd_minusConditionalKernel P hMoment
  have hMfst : M = (ITARotation.rotatedPairLaw P).fst := by
    rw [hM_eq]
    exact (rotatedPairLaw_fst P).symm
  have hMIeq : klDiv (M.compProd κ) (M.prod R) = mutualInformation (ITARotation.rotatedPairLaw P) := by
    rw [hJ, hMfst]
    rfl
  have hJointFin : klDiv (M.compProd κ) (M.prod R) ≠ ⊤ := by
    rw [hMIeq]
    exact hMI
  have hChain := GaussianZ.ITAKLChain.klDiv_compProd_same_left_eq_lintegral
    (μ := M) (κ := κ) (η := η)
  have hCompProdEq : M.compProd η = M.prod R := by
    simp [η, Measure.compProd_const]
  have hFinCond : (∫⁻ y, klDiv (κ y) (η y) ∂M) ≠ ⊤ := by
    rw [← hChain]
    rw [hCompProdEq]
    exact hJointFin
  have hAE := ae_lt_top
    (GaussianZ.ITAKLChain.measurable_klDiv_kernel (κ := κ) (η := η)) hFinCond
  have hAE' : ∀ᵐ y ∂M, klDiv (κ y) R ≠ ⊤ := by
    filter_upwards [hAE] with y hy
    simpa [η, Kernel.const_apply] using hy.ne
  rw [hM_eq] at hAE'
  exact hAE'

/-- **Fibre variance bound** (`eq:fibre-bound`): at almost every observation `y`, the
squared relative score is bounded by `(K+1)` times the fibre relative entropy of `H_-`
against its marginal. -/
theorem fibre_variance_bound
    (P : Measure (Block d)) [IsProbabilityMeasure P]
    (K : ℝ) (hK : 0 ≤ K) (hSub : DirectionalSubgaussian K P)
    (hMoment : Integrable (id : Block d → Block d) P)
    (hKL : klDiv P (stdGaussian (Block d)) ≠ ⊤) :
    ∀ᵐ y ∂(ITARotation.halfSmoothing P),
      ‖rhoPlus P y‖ ^ 2 / (K + 1)
        ≤ (klDiv (minusConditionalKernel P y)
            ((ITARotation.rotatedPairLaw P).snd)).toReal := by
  let R : Measure (Block d) := (ITARotation.rotatedPairLaw P).snd
  have hSubR : DirectionalSubgaussian ((K + 1) / 2) R := by
    have h := HalfFisher.minusMarginal_subgaussian P K hK hSub
    exact h
  have hκpos : 0 < (K + 1) / 2 := by positivity
  have hAE := fibre_klDiv_ne_top_ae P hMoment hKL
  filter_upwards [hAE] with y hy
  have hsub : ∀ s : Block d, Real.log (GaussianZ.ITAVarBound.tiltMv R s) ≤ ((K + 1) / 2) * ‖s‖ ^ 2 / 2 := by
    intro s
    have hpos : 0 < GaussianZ.ITAVarBound.tiltMv R s := integral_exp_pos (hSubR s).1
    have hlog := Real.log_le_log hpos (hSubR s).2
    simpa [GaussianZ.ITAVarBound.tiltMv, Real.log_exp] using hlog
  have hint : ∀ s : Block d,
      Integrable (fun z : Block d => Real.exp (inner ℝ s z)) R :=
    fun s => (hSubR s).1
  have hx : Integrable (fun x : Block d => x) (minusConditionalKernel P y) :=
    HalfFisher.minusPosteriorKernel_integrable_id P hMoment y
  have hprob : IsProbabilityMeasure (minusConditionalKernel P y) := by
    have hmarkov : IsMarkovKernel (minusConditionalKernel P) := by
      dsimp [minusConditionalKernel]
      exact HalfFisher.minusPosteriorKernel_markov P hMoment
    exact hmarkov.isProbabilityMeasure y
  have h := GaussianZ.ITAVarBound.varBound_vec (κ := (K + 1) / 2) hκpos hy hsub hint hx
  have hL : (2 : ℝ) * ((K + 1) / 2) = K + 1 := by ring
  have hmean : (∫ x : Block d, x ∂(minusConditionalKernel P y)) = rhoPlus P y := rfl
  rw [hmean, hL] at h
  exact h


/-- **Averaged fibre bound** (`eq:F-half-bound`):
`F(1/2) ≤ (K+1) I(H_+;H_-)` for a directionally `K`-subgaussian input law with finite
KL to the standard Gaussian. -/
theorem halfFisher_le_information
    (P : Measure (Block d)) [IsProbabilityMeasure P]
    (K : ℝ) (hK : 0 ≤ K) (hSub : DirectionalSubgaussian K P)
    (hMoment : Integrable (id : Block d → Block d) P)
    (hKL : klDiv P (stdGaussian (Block d)) ≠ ⊤) :
    relativeFisher P (1/2) ≤
      (K + 1) * (GaussianZ.ITAKLChain.mutualInformation
        (ITARotation.rotatedPairLaw P)).toReal := by
  let M : Measure (Block d) := ITARotation.halfSmoothing P
  let κ : Kernel (Block d) (Block d) := minusConditionalKernel P
  let R : Measure (Block d) := (ITARotation.rotatedPairLaw P).snd
  let η : Kernel (Block d) (Block d) := Kernel.const (Block d) R
  have hM_eq : M = ITARotation.halfSmoothing P := rfl
  have hM_ou : M = ouSmoothing P (1/2) :=
    (hM_eq).trans (halfSmoothing_eq_ouSmoothing P)
  have hMprob : IsProbabilityMeasure M := by
    rw [hM_ou]
    dsimp [ouSmoothing]
    exact Measure.isProbabilityMeasure_map (by fun_prop)
  have hR_eq : R = M := by
    dsimp [R, M]
    exact ITARotation.rotatedPairLaw_snd P
  have hRprob : IsProbabilityMeasure R := by rw [hR_eq]; exact hMprob
  have hκmarkov : IsMarkovKernel κ := by
    dsimp [κ, minusConditionalKernel]
    exact HalfFisher.minusPosteriorKernel_markov P hMoment
  have hηmarkov : IsMarkovKernel η := by
    dsimp [η]
    infer_instance
  have hMI : GaussianZ.ITAKLChain.mutualInformation
      (ITARotation.rotatedPairLaw P) ≠ ⊤ := by
    have h := rotation_kl_identity_halfSmoothing P
    rw [h] at hKL
    exact (ENNReal.add_ne_top.mp hKL).2
  have hJ : M.compProd κ = ITARotation.rotatedPairLaw P := by
    rw [hM_eq]
    have hκ : κ = minusConditionalKernel P := rfl
    rw [hκ]
    exact compProd_minusConditionalKernel P hMoment
  have hMfst : M = (ITARotation.rotatedPairLaw P).fst := by
    rw [hM_eq]
    exact (rotatedPairLaw_fst P).symm
  have hMIeq : klDiv (M.compProd κ) (M.prod R) =
      GaussianZ.ITAKLChain.mutualInformation (ITARotation.rotatedPairLaw P) := by
    rw [hJ, hMfst]
    rfl
  have hJointFin : klDiv (M.compProd κ) (M.prod R) ≠ ⊤ := by
    rw [hMIeq]
    exact hMI
  have hCompProdEq : M.compProd η = M.prod R := by
    simp [η, Measure.compProd_const]
  have hJointFin' : klDiv (M.compProd κ) (M.compProd η) ≠ ⊤ := by
    rwa [hCompProdEq]
  have hIntg : Integrable (fun y : Block d => (klDiv (κ y) R).toReal) M := by
    have hInt := GaussianZ.ITAKLChain.integrable_klDiv_kernel_real
      (μ := M) (κ := κ) (η := η) hJointFin'
    simpa [η, Kernel.const_apply] using hInt
  have hIntEq : (∫ y, (klDiv (κ y) R).toReal ∂M) =
      (GaussianZ.ITAKLChain.mutualInformation
        (ITARotation.rotatedPairLaw P)).toReal := by
    have h := GaussianZ.ITAKLChain.klDiv_compProd_same_left_eq_integral_real
      (μ := M) (κ := κ) (η := η) hJointFin'
    have h' : (∫ x, (klDiv (κ x) (η x)).toReal ∂M) =
        (GaussianZ.ITAKLChain.mutualInformation
          (ITARotation.rotatedPairLaw P)).toReal := by
      rw [← h, hCompProdEq, ← hMIeq]
    simpa [η, Kernel.const_apply] using h'
  have hPoint : ∀ᵐ y ∂M, ‖rhoPlus P y‖ ^ 2 / (K + 1) ≤
      (klDiv (κ y) R).toReal := by
    have h := fibre_variance_bound P K hK hSub hMoment hKL
    rw [hM_eq]
    simpa [κ, R] using h
  have hintRho : Integrable (fun y : Block d => ‖rhoPlus P y‖ ^ 2) M := by
    have h := HalfFisher.halfFisher_integrable P K hK hSub hMoment hKL
    rw [hM_ou]
    have hEq : (fun y : Block d => ‖rhoPlus P y‖ ^ 2) =
        fun y => ‖Score.ouRelativeScore P (1/2) y‖ ^ 2 := by
      funext y
      rw [rhoPlus_eq_ouRelativeScore P hMoment y]
    rw [hEq]
    exact h
  have hinta : Integrable (fun y : Block d => ‖rhoPlus P y‖ ^ 2 / (K + 1)) M :=
    hintRho.div_const (K + 1)
  have hmono := integral_mono_ae hinta hIntg hPoint
  have hLeftEq : (∫ y, ‖rhoPlus P y‖ ^ 2 / (K + 1) ∂M) =
      relativeFisher P (1/2) / (K + 1) := by
    rw [integral_div]
    congr 1
    have hEq : (fun y : Block d => ‖rhoPlus P y‖ ^ 2) =
        fun y => ‖Score.ouRelativeScore P (1/2) y‖ ^ 2 := by
      funext y
      rw [rhoPlus_eq_ouRelativeScore P hMoment y]
    rw [hEq, hM_ou]
    rfl
  rw [hLeftEq, hIntEq] at hmono
  have hK1 : (0 : ℝ) < K + 1 := by linarith
  have h := (div_le_iff₀ hK1).mp hmono
  simpa [mul_comm] using h

end GaussianZ.ITAFibre
