import GaussianZ.V11.Smoothing
import GaussianZ.V11.CrossEntropy
import GaussianZ.V11.RelativeEntropy
import GaussianZ.V11.MeanShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Reproduction-component divergence identity

Equation (20) is an identity of actual distributions and kernels. The
conditional entropy finiteness, and the finiteness and integrability of the
component relative entropies, are derived from the finite marginal entropy,
finite second moments, and finite mutual information, rather than postulated.
-/

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal RealInnerProductSpace

namespace GaussianZ.V11
namespace ComponentIdentity

variable {n : ℕ}

/-- Squared displacement from an arbitrary vector is integrable for a
finite-second-moment distribution. -/
theorem moment_cost_integrable (P : Measure (Block n)) [IsProbabilityMeasure P]
    (hP : HasFiniteSecondMoment P) (m : Block n) :
    Integrable (fun y => ‖y-m‖^2) P := by
  convert Smoothing.squared_norm_sub_integrable P hP m using 1
  funext y
  rw [norm_sub_rev]

/-- The common-reference joint KL identity in extended nonnegative reals. -/
theorem jointKL_eq_MI_add_marginal
    (ν : Measure (Block n)) [IsProbabilityMeasure ν]
    (κ : Kernel (Block n) (Block n)) [IsMarkovKernel κ]
    (γ : Measure (Block n)) [IsProbabilityMeasure γ] :
    KL (ν.compProd κ) (ν.prod γ) =
      mutualInformation (ν.compProd κ) + KL (ν.bind ⇑κ) γ := by
  unfold mutualInformation
  change KL (ν.compProd κ) (ν.prod γ) =
    KL (ν.compProd κ) ((ν.compProd κ).fst.prod (ν.compProd κ).snd) +
      KL (ν.bind ⇑κ) γ
  simpa only [Measure.fst_compProd, Measure.snd_compProd] using
    RelativeEntropy.klDiv_joint_prod_marginal (ν.compProd κ) γ

/-- Finite marginal KL and finite mutual information imply finiteness of the
common-reference conditional KLs and their mean, including the actual chain
rule in real values. -/
theorem common_reference_kl_identity
    (ν : Measure (Block n)) [IsProbabilityMeasure ν]
    (κ : Kernel (Block n) (Block n)) [IsMarkovKernel κ]
    (γ : Measure (Block n)) [IsProbabilityMeasure γ]
    (hI : mutualInformation (ν.compProd κ) ≠ ⊤)
    (hD : KL (ν.bind ⇑κ) γ ≠ ⊤) :
    (∀ᵐ q ∂ν, KL (κ q) γ ≠ ⊤) ∧
    Integrable (fun q => KLReal (κ q) γ) ν ∧
    (∫ q, KLReal (κ q) γ ∂ν) =
      (mutualInformation (ν.compProd κ)).toReal + KLReal (ν.bind ⇑κ) γ := by
  have hchain := jointKL_eq_MI_add_marginal ν κ γ
  let η := Kernel.const (Block n) γ
  have : IsMarkovKernel η := by dsimp [η]; infer_instance
  have hJ : KL (ν.compProd κ) (ν.compProd η) ≠ ⊤ := by
    dsimp [η]
    rw [Measure.compProd_const, hchain]
    exact ENNReal.add_ne_top.mpr ⟨hI,hD⟩
  have hL := RelativeEntropy.klDiv_compProd_same_left_eq_lintegral κ η ν
  have hLfin : (∫⁻ q, klDiv (κ q) (η q) ∂ν) ≠ ⊤ := by
    rw [← hL]
    exact hJ
  have hAE := (ae_lt_top (RelativeEntropy.measurable_klDiv_kernel κ η) hLfin).mono
    (fun _ h => ne_of_lt h)
  have hInt := RelativeEntropy.integrable_klDiv_kernel_real κ η ν hJ
  have hReal := RelativeEntropy.klDiv_compProd_same_left_eq_integral_real κ η ν hJ
  refine ⟨?_, ?_, ?_⟩
  · simpa [η] using hAE
  · simpa [η, KLReal] using hInt
  · calc
      _ = (KL (ν.compProd κ) (ν.prod γ)).toReal := by
        simpa [η, KLReal, Measure.compProd_const] using hReal.symm
      _ = _ := by rw [hchain, ENNReal.toReal_add hI hD]; rfl

/-- A finite divergence to a nondegenerate Gaussian and a finite second moment
imply finite differential entropy. -/
theorem finiteDifferentialEntropy_of_finiteKL_gaussian
    (P : Measure (Block n)) [IsProbabilityMeasure P]
    (hP : HasFiniteSecondMoment P) (m : Block n) {v : ℝ} (hv : 0 < v)
    (hD : KL P (isotropicGaussian m v) ≠ ⊤) : HasFiniteDifferentialEntropy P := by
  let Q := isotropicGaussian m v
  have : IsProbabilityMeasure Q := by dsimp [Q]; infer_instance
  obtain ⟨hPQ,hL⟩ := klDiv_ne_top_iff.mp hD
  have hQac : Q ≪ volume := isotropicGaussian_ac_volume m hv
  have hPvol : P ≪ volume := hPQ.trans hQac
  have hCost := moment_cost_integrable P hP m
  have hLog : llr Q volume =ᵐ[volume] fun x =>
      -((n : ℝ) * Real.log (2 * Real.pi * v) / 2) - ‖x-m‖^2/(2*v) := by
    filter_upwards [isotropicGaussian_llr_ae m hv] with x hx
    rw [hx]
    ring
  obtain ⟨hCross,_⟩ := Entropy.quadratic_crossEntropy P Q volume _ _ _ hPvol hLog hCost
  refine ⟨hPvol, ?_⟩
  exact (hL.add hCross).congr (Entropy.llr_chain P Q volume hPQ hQac).symm

/-- A common-reference conditional squared displacement is integrable on the
auxiliary when it is integrable on the marginal distribution. -/
theorem integrable_conditionalCost
    (ν : Measure (Block n)) [IsProbabilityMeasure ν]
    (κ : Kernel (Block n) (Block n)) [IsMarkovKernel κ] (m : Block n)
    (hP : HasFiniteSecondMoment (ν.bind ⇑κ)) :
    Integrable (fun q => ∫ y, ‖y-m‖^2 ∂κ q) ν := by
  have hCost := moment_cost_integrable (ν.bind ⇑κ) hP m
  have hh := Measure.integrable_integral_norm_of_integrable_comp hCost
  convert hh using 1
  funext q
  apply integral_congr_ae
  filter_upwards with y
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (‖y-m‖))]

/-- Finite marginal entropy, finite marginal second moment, and finite mutual
information imply finite conditional differential entropy. The conclusion
includes integrability in the conditioning state, not merely pointwise
existence. -/
theorem finiteConditionalEntropy_of_marginal_and_MI
    (ν : Measure (Block n)) [IsProbabilityMeasure ν]
    (κ : Kernel (Block n) (Block n)) [IsMarkovKernel κ]
    (hP : HasFiniteSecondMoment (ν.bind ⇑κ))
    (hEntropy : HasFiniteDifferentialEntropy (ν.bind ⇑κ))
    (hI : mutualInformation (ν.compProd κ) ≠ ⊤) :
    HasFiniteConditionalDifferentialEntropy ν κ := by
  let m : Block n := 0
  let v : ℝ := 1
  have hv : 0 < v := by norm_num [v]
  have hCost := moment_cost_integrable (ν.bind ⇑κ) hP m
  have hD := (entropy_sub_isotropicGaussian (ν.bind ⇑κ) m hv hEntropy hCost).1
  obtain ⟨hDAE,hIntD,_⟩ := common_reference_kl_identity ν κ (isotropicGaussian m v) hI hD
  have hPAE : ∀ᵐ q ∂ν, HasFiniteSecondMoment (κ q) :=
    Measure.ae_integrable_of_integrable_comp hP
  have hEAE : ∀ᵐ q ∂ν, HasFiniteDifferentialEntropy (κ q) := by
    filter_upwards [hPAE,hDAE] with q hMoment hKL
    exact finiteDifferentialEntropy_of_finiteKL_gaussian (κ q) hMoment m hv hKL
  refine ⟨hEAE, ?_⟩
  let cost : Block n → ℝ := fun q => ∫ y, ‖y-m‖^2 ∂κ q
  have hIntCost : Integrable cost ν := integrable_conditionalCost ν κ m hP
  have hEq : (fun q => differentialEntropy (κ q)) =ᵐ[ν]
      fun q => gaussianEntropy n v + (cost q - (n : ℝ)*v)/(2*v) -
        KLReal (κ q) (isotropicGaussian m v) := by
    filter_upwards [hPAE,hEAE] with q hMoment hEnt
    have heq := (entropy_sub_isotropicGaussian (κ q) m hv hEnt
      (moment_cost_integrable (κ q) hMoment m)).2
    change differentialEntropy (κ q) - gaussianEntropy n v =
      (cost q - (n : ℝ)*v)/(2*v) - KLReal (κ q) (isotropicGaussian m v) at heq
    linarith
  exact (((integrable_const _).add ((hIntCost.sub (integrable_const _)).div_const _)).sub
    hIntD).congr hEq.symm

/-- Conditional mean equal to the labeling center implies equality of the
output mean and the reproduction-center mean. -/
theorem mean_marginal_eq_mean_aux
    (ν : Measure (Block n)) [IsProbabilityMeasure ν]
    (κ : Kernel (Block n) (Block n)) [IsMarkovKernel κ]
    (hP : HasFiniteSecondMoment (ν.bind ⇑κ))
    (hMean : ∀ᵐ q ∂ν, mean (κ q) = q) : mean (ν.bind ⇑κ) = mean ν := by
  have hId := integrable_id_of_finiteMoment (ν.bind ⇑κ) hP
  have hJ : Integrable (fun p : Block n × Block n => p.2) (ν.compProd κ) :=
    (Measure.integrable_compProd_snd_iff hId.aestronglyMeasurable).2 hId
  have hmap : (ν.compProd κ).map Prod.snd = ν.bind ⇑κ := Measure.snd_compProd ν κ
  calc
    _ = ∫ p : Block n × Block n, p.2 ∂(ν.compProd κ) := by
      unfold mean
      rw [← hmap, integral_map (by fun_prop) (by fun_prop)]
    _ = ∫ q, mean (κ q) ∂ν := Measure.integral_compProd hJ
    _ = _ := integral_congr_ae hMean

/-- Equation (20), including finiteness and integrability of the component
KLs: conditional relative entropy to the Gaussian centered at the label,
plus the between-component variance correction, minus mutual information.
Both the first reference mean and all component reference means are actual
means of the corresponding distributions. -/
theorem component_identity
    (ν : Measure (Block n)) [IsProbabilityMeasure ν]
    (κ : Kernel (Block n) (Block n)) [IsMarkovKernel κ]
    (hν : HasFiniteSecondMoment ν)
    (hP : HasFiniteSecondMoment (ν.bind ⇑κ))
    (hEntropy : HasFiniteDifferentialEntropy (ν.bind ⇑κ))
    (hI : mutualInformation (ν.compProd κ) ≠ ⊤)
    (hMean : ∀ᵐ q ∂ν, mean (κ q) = q) (v : ℝ) (hv : 0 < v) :
    HasFiniteConditionalDifferentialEntropy ν κ ∧
    (∀ᵐ q ∂ν, KL (κ q) (isotropicGaussian q v) ≠ ⊤) ∧
    Integrable (fun q => KLReal (κ q) (isotropicGaussian q v)) ν ∧
    KLReal (ν.bind ⇑κ) (isotropicGaussian (mean (ν.bind ⇑κ)) v) =
      (∫ q, KLReal (κ q) (isotropicGaussian q v) ∂ν) + varianceTrace ν/(2*v) -
        (mutualInformation (ν.compProd κ)).toReal := by
  let m := mean ν
  have hCondEnt := finiteConditionalEntropy_of_marginal_and_MI ν κ hP hEntropy hI
  have hD := (entropy_sub_isotropicGaussian (ν.bind ⇑κ) m hv hEntropy
    (moment_cost_integrable (ν.bind ⇑κ) hP m)).1
  obtain ⟨_, hInt0,hAvg0⟩ := common_reference_kl_identity ν κ (isotropicGaussian m v) hI hD
  have hPAE : ∀ᵐ q ∂ν, HasFiniteSecondMoment (κ q) :=
    Measure.ae_integrable_of_integrable_comp hP
  let d₀ : Block n → ℝ := fun q => KLReal (κ q) (isotropicGaussian m v)
  let d : Block n → ℝ := fun q => KLReal (κ q) (isotropicGaussian q v)
  let b : Block n → ℝ := fun q => ‖q-m‖^2/(2*v)
  have hShift : ∀ᵐ q ∂ν, KL (κ q) (isotropicGaussian q v) ≠ ⊤ ∧ d₀ q = d q+b q := by
    filter_upwards [hMean,hCondEnt.1,hPAE] with q hmq heq hPq
    obtain ⟨_,hFin,hEq⟩ := gaussian_reference_mean_shift (κ q) m q hv hPq heq hmq
    exact ⟨hFin,hEq⟩
  have hEq : d =ᵐ[ν] fun q => d₀ q - b q := by
    filter_upwards [hShift] with q hq
    linarith [hq.2]
  have hIntb : Integrable b ν := (moment_cost_integrable ν hν m).div_const _
  have hIntd : Integrable d ν := (hInt0.sub hIntb).congr hEq.symm
  have hAvgShift : (∫ q, d₀ q ∂ν) = (∫ q, d q ∂ν) + (∫ q, b q ∂ν) := by
    have hAEq : d₀ =ᵐ[ν] fun q => d q+b q := hShift.mono (fun _ hq => hq.2)
    rw [integral_congr_ae hAEq, integral_add hIntd hIntb]
  have hb : (∫ q, b q ∂ν) = varianceTrace ν/(2*v) := by
    unfold b varianceTrace m
    rw [integral_div]
  refine ⟨hCondEnt,hShift.mono (fun _ hq => hq.1),hIntd,?_⟩
  rw [mean_marginal_eq_mean_aux ν κ hP hMean]
  change KLReal (ν.bind ⇑κ) (isotropicGaussian m v) = (∫ q, d q ∂ν) +
    varianceTrace ν/(2*v) - (mutualInformation (ν.compProd κ)).toReal
  change (∫ q, d₀ q ∂ν) = (mutualInformation (ν.compProd κ)).toReal +
    KLReal (ν.bind ⇑κ) (isotropicGaussian m v) at hAvg0
  linarith

/-- Conversely to the conditional KL integrability result, a.e.-finite and
integrable conditional KLs imply finite joint KL. This generic form is useful
for any moving Gaussian reference kernel, including the kernel in (8). -/
theorem jointKL_of_finite_components
    (ν : Measure (Block n)) [IsProbabilityMeasure ν]
    (κ η : Kernel (Block n) (Block n)) [IsMarkovKernel κ] [IsMarkovKernel η]
    (hFin : ∀ᵐ q ∂ν, KL (κ q) (η q) ≠ ⊤)
    (hInt : Integrable (fun q => KLReal (κ q) (η q)) ν) :
    KL (ν.compProd κ) (ν.compProd η) ≠ ⊤ ∧
    KLReal (ν.compProd κ) (ν.compProd η) = ∫ q, KLReal (κ q) (η q) ∂ν := by
  have hEq : (fun q => klDiv (κ q) (η q)) =ᵐ[ν]
      fun q => ENNReal.ofReal (KLReal (κ q) (η q)) := by
    filter_upwards [hFin] with q hq
    exact (ENNReal.ofReal_toReal hq).symm
  have hL : (∫⁻ q, klDiv (κ q) (η q) ∂ν) ≠ ⊤ := by
    rw [lintegral_congr_ae hEq,
      ← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun _ => ENNReal.toReal_nonneg)]
    exact ENNReal.ofReal_ne_top
  have hJ : KL (ν.compProd κ) (ν.compProd η) ≠ ⊤ := by
    change klDiv (ν.compProd κ) (ν.compProd η) ≠ ⊤
    rw [RelativeEntropy.klDiv_compProd_same_left_eq_lintegral]
    exact hL
  exact ⟨hJ, RelativeEntropy.klDiv_compProd_same_left_eq_integral_real κ η ν hJ⟩

/-- Specialization to the actual Gaussian reference whose mean is the label. -/
theorem jointKL_moving_gaussian_of_finite_components
    (ν : Measure (Block n)) [IsProbabilityMeasure ν]
    (κ : Kernel (Block n) (Block n)) [IsMarkovKernel κ]
    (v : ℝ) (hFin : ∀ᵐ q ∂ν, KL (κ q) (isotropicGaussian q v) ≠ ⊤)
    (hInt : Integrable (fun q => KLReal (κ q) (isotropicGaussian q v)) ν) :
    KL (ν.compProd κ) (ν.compProd (gaussianReferenceKernel id measurable_id v)) ≠ ⊤ ∧
      KLReal (ν.compProd κ) (ν.compProd (gaussianReferenceKernel id measurable_id v)) =
        ∫ q, KLReal (κ q) (isotropicGaussian q v) ∂ν := by
  let η := gaussianReferenceKernel (id : Block n → Block n) measurable_id v
  have : IsMarkovKernel η := by dsimp [η]; infer_instance
  have hη : ∀ q, η q = isotropicGaussian q v := fun q => gaussianReferenceKernel_apply id measurable_id v q
  have hFin' : ∀ᵐ q ∂ν, KL (κ q) (η q) ≠ ⊤ := by simp_rw [hη]; exact hFin
  have hInt' : Integrable (fun q => KLReal (κ q) (η q)) ν := by simp_rw [hη]; exact hInt
  have hJ := jointKL_of_finite_components ν κ η hFin' hInt'
  simpa only [hη, η] using hJ

end ComponentIdentity
end GaussianZ.V11
