import GaussianZ.V11.Attainment
import GaussianZ.V11.ReproductionCost
import GaussianZ.V11.ComponentRotation
import GaussianZ.V11.RotationMGF

/-! # Actual subgaussian properties connecting reproduction and posterior comparison -/
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal RealInnerProductSpace NNReal
namespace GaussianZ.V11
variable {n : ℕ}

theorem directionalSubgaussianAbout_of_lintegral (P : Measure (Block n)) [IsProbabilityMeasure P]
    (K : ℝ) (hK : 0 ≤ K) (q : Block n)
    (hmgf : ∀ t : Block n, (∫⁻ x, ENNReal.ofReal (Real.exp ⟪t,x-q⟫) ∂P) ≤
      ENNReal.ofReal (Real.exp (K*‖t‖^2/2))) : DirectionalSubgaussianAbout K P q := by
  have hS := Attainment.directional_of_lintegral_bound P K hK q hmgf
  intro t
  refine ⟨?_,?_⟩
  · simpa using (hS t).integrable_exp_mul 1
  · simpa only [Real.coe_toNNReal _ hK] using hS.exp_bound t

theorem directionalSubgaussian_residual_map (P : Measure (Block n)) (K : ℝ) (q : Block n)
    (h : DirectionalSubgaussianAbout K P q) : DirectionalSubgaussian K (P.map (fun x => x-q)) := by
  intro t
  obtain ⟨hi,hb⟩ := h t
  have hm : Measurable (fun x : Block n => Real.exp ⟪t,x⟫) := by fun_prop
  refine ⟨?_,?_⟩
  · exact (integrable_map_measure hm.aestronglyMeasurable (by fun_prop)).2 hi
  · rw [integral_map (by fun_prop) hm.aestronglyMeasurable]
    exact hb

theorem directionalSubgaussian_isotropicGaussian (v : ℝ) (hv : 0 ≤ v) :
    DirectionalSubgaussian v (isotropicGaussian (0 : Block n) v) := by
  have hm : (stdGaussian (Block n)).map (fun x => Real.sqrt v • x) = isotropicGaussian (0 : Block n) v := by
    have h0 : stdGaussian (Block n) = isotropicGaussian 0 1 := by simp [isotropicGaussian, multivariateGaussian_zero_one]
    rw [h0, isotropicGaussian_zero_map_smul _ _ (by norm_num), Real.sq_sqrt hv, mul_one]
  rw [← hm]
  intro t
  have hS := Rotation.stdGaussian_directional_subgaussian (E := Block n)
  let r := Real.sqrt v • t
  have hfn (x : Block n) : ⟪t,Real.sqrt v • x⟫ = ⟪r,x⟫ := by simp [r, real_inner_smul_left, real_inner_smul_right]
  have hmexp : Measurable (fun x : Block n => Real.exp ⟪t,x⟫) := by fun_prop
  constructor
  · apply (integrable_map_measure hmexp.aestronglyMeasurable (by fun_prop)).2
    have hInt : Integrable (fun x : Block n => Real.exp ⟪r,x⟫) (stdGaussian (Block n)) := by
      simpa using (hS r).integrable_exp_mul 1
    simpa only [Function.comp_def,hfn] using hInt
  · rw [integral_map (by fun_prop) hmexp.aestronglyMeasurable]
    simp_rw [hfn]
    have h := hS.exp_bound r
    change (∫ x, Real.exp ⟪r,x⟫ ∂stdGaussian (Block n)) ≤ Real.exp ((1:ℝ)*‖r‖^2/2) at h
    refine h.trans_eq ?_
    congr 1
    simp [r,norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt hv]

/-- A realized minimizing Gibbs reproduction, including finite mutual information
and its exact reversed score representation. -/
structure GibbsReproduction (μ : Measure (Block n)) (ℓ : ℝ) where
  Q : Reproduction n
  marginal : Q.ν.bind ⇑Q.κ = μ
  finitePower : HasFiniteSecondMoment Q.ν
  posteriorMean : ∀ᵐ q ∂Q.ν, mean (Q.κ q) = q
  subgaussian : ∀ᵐ q ∂Q.ν, DirectionalSubgaussianAbout ℓ (Q.κ q) q
  finiteMI : mutualInformation (Q.ν.compProd Q.κ) ≠ ⊤
  score : Q.IQ Q.κ = ∫ p, Reproduction.gibbsScore Q.ν ℓ p.swap ∂(Q.ν.compProd Q.κ)

/-- The actual minimizing reproduction exists unconditionally for every
finite-second-moment source. -/
theorem exists_gibbsReproduction (μ : Measure (Block n)) [IsProbabilityMeasure μ]
    (hμ : HasFiniteSecondMoment μ) (ℓ : ℝ) (hℓ : 0 < ℓ) : Nonempty (GibbsReproduction μ ℓ) := by
  obtain ⟨ν,κ,hκ,_,hfirst,hjoint,hbind,_,hmgf,hcenter,hν,_⟩ :=
    Attainment.exists_subgaussian_reproduction μ ℓ hℓ hμ
  let _ : IsMarkovKernel κ := hκ
  let Q : Reproduction n := ⟨(ν : Measure (Block n)), inferInstance, κ, hκ⟩
  have hS : ∀ᵐ q ∂Q.ν, DirectionalSubgaussianAbout ℓ (Q.κ q) q := by
    filter_upwards [hmgf] with q hq
    exact directionalSubgaussianAbout_of_lintegral (κ q) ℓ hℓ.le q hq
  have hM : ∀ᵐ q ∂Q.ν, mean (Q.κ q) = q := hcenter.mono (fun q h => h.1)
  have hsnd := Reproduction.gibbsJoint_snd_eq (μ := μ) (ν := (ν : Measure (Block n))) hℓ hfirst
  obtain ⟨hIFin, hIG⟩ := Reproduction.finiteMI_gibbsJoint (μ := μ) (ν := (ν : Measure (Block n))) hℓ hsnd hμ hν
  have hI : mutualInformation (Q.ν.compProd Q.κ) = KL (Reproduction.gibbsJoint μ Q.ν ℓ) (μ.prod Q.ν) := by
    unfold mutualInformation
    change KL (Q.ν.compProd Q.κ) ((Q.ν.compProd Q.κ).fst.prod (Q.ν.compProd Q.κ).snd) = _
    rw [Measure.fst_compProd, Measure.snd_compProd]
    change KL ((ν : Measure (Block n)).compProd κ) ((ν : Measure (Block n)).prod ((ν : Measure (Block n)).bind ⇑κ)) = _
    rw [hbind,hjoint, ← Measure.prod_swap (μ := μ) (ν := (ν : Measure (Block n)))]
    let _ := Reproduction.gibbsJoint_prob (μ := μ) (ν := (ν : Measure (Block n))) hℓ
    exact RelativeEntropy.klDiv_map_swap _ _
  have hScore : Q.IQ Q.κ = ∫ p, Reproduction.gibbsScore Q.ν ℓ p.swap ∂(Q.ν.compProd Q.κ) := by
    unfold Reproduction.IQ
    rw [hI,hIG]
    change _ = ∫ p, Reproduction.gibbsScore (ν : Measure (Block n)) ℓ p.swap ∂((ν : Measure (Block n)).compProd κ)
    rw [hjoint]
    have hMeas : Measurable (fun (p : Block n × Block n) => Reproduction.gibbsScore (ν : Measure (Block n)) ℓ p.swap) := by
      unfold Reproduction.gibbsScore Reproduction.distortion
      exact (by fun_prop : Measurable (fun p : Block n × Block n => -(‖p.swap.1-p.swap.2‖^2/(2*ℓ)))).sub
        (Real.measurable_log.comp ((Mixture.kernel_measurable (ν := (ν : Measure (Block n))) ℓ).comp (by fun_prop)))
    rw [integral_map measurable_swap.aemeasurable hMeas.aestronglyMeasurable]
    simp
  exact ⟨⟨Q,hbind,hν,hM,hS,by rw [hI]; exact hIFin,hScore⟩⟩

end GaussianZ.V11
