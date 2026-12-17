import GaussianZ.V11.ChannelInformation
import GaussianZ.V11.ComponentIdentity
import GaussianZ.V11.PosteriorComparison
import GaussianZ.V11.ComponentRotation

/-! # Reproduction certificate assembly
The measure-level entropy identities, finiteness and mixture comparison are
now consequences of the stated source marginal and posterior barycenter.
The rotation comparison follows from the sole unit-reference contraction
`OUContraction n`; the posterior inequality (7) is supplied separately. -/
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal RealInnerProductSpace

namespace GaussianZ.V11
variable {n : ℕ} {U : Type} [MeasurableSpace U]

theorem ReproductionCertificate.of_kernel (R : Reference) (t : Trial n U) (u : U)
    (hc : Centered t) (Q : Reproduction n)
    (hν : HasFiniteSecondMoment Q.ν)
    (hbind : Q.ν.bind ⇑Q.κ = t.P_Y1_given_U u)
    (hMeanQ : ∀ᵐ q ∂Q.ν, mean (Q.κ q) = q)
    (hI : mutualInformation (Q.ν.compProd Q.κ) ≠ ⊤)
    (hM₁ : HasFiniteSecondMoment (t.P_Y1_given_U u))
    (hMT : HasFiniteSecondMoment (t.P_T_given_U R.N₂ u))
    (hM₂ : HasFiniteSecondMoment (t.P_Y2_given_U R.N₂ u))
    (hE₁ : HasFiniteDifferentialEntropy (t.P_Y1_given_U u))
    (hET : HasFiniteDifferentialEntropy (t.P_T_given_U R.N₂ u))
    (hE₂ : HasFiniteDifferentialEntropy (t.P_Y2_given_U R.N₂ u))
    (hMean₁ : mean (t.P_Y1_given_U u) = mean (t.P_X1_given_U u))
    (hMeanT : mean (t.P_T_given_U R.N₂ u) = mean (t.P_X1_given_U u))
    (hMean₂ : mean (t.P_Y2_given_U R.N₂ u) = mean (t.P_X1_given_U u))
    (hPosterior : Q.IQ Q.κ + (R.β-1) * B_w R.C Q.ν ≤ R.β * Q.IQ (Q.κT R))
    (hOU : OUContraction n)
    (hSub : ∀ᵐ q ∂Q.ν, DirectionalSubgaussianAbout (8*R.a) (Q.κ q) q) :
    ReproductionCertificate R t u Q := by
  let _ : IsMarkovKernel (Q.κT R) := by unfold Reproduction.κT; infer_instance
  let _ : IsMarkovKernel (Q.κ₂ R t.P_X2) := by unfold Reproduction.κ₂; infer_instance
  have hBindT : Q.ν.bind ⇑(Q.κT R) = t.P_T_given_U R.N₂ u := by
    unfold Reproduction.κT
    rw [bind_addIndependent, hbind, Trial.P_T_given_U, addIndependent_apply]
  have hBind₂ : Q.ν.bind ⇑(Q.κ₂ R t.P_X2) = t.P_Y2_given_U R.N₂ u := by
    unfold Reproduction.κ₂
    rw [bind_addIndependent, hBindT, Trial.P_Y2_given_U, addIndependent_apply]
  have hM1' : HasFiniteSecondMoment (Q.ν.bind ⇑Q.κ) := by rw [hbind]; exact hM₁
  have hMT' : HasFiniteSecondMoment (Q.ν.bind ⇑(Q.κT R)) := by rw [hBindT]; exact hMT
  have hM2' : HasFiniteSecondMoment (Q.ν.bind ⇑(Q.κ₂ R t.P_X2)) := by rw [hBind₂]; exact hM₂
  have hMeanQT : ∀ᵐ q ∂Q.ν, mean (Q.κT R q) = q := by
    filter_upwards [hMeanQ, Measure.ae_integrable_of_integrable_comp hM1'] with q hm hp
    unfold Reproduction.κT
    rw [addIndependent_apply, mean_independentSum _ _ hp (isotropicGaussian_finiteSecondMoment 0 R.N₂),
      hm, mean_isotropicGaussian, add_zero]
  have hMeanQ₂ : ∀ᵐ q ∂Q.ν, mean (Q.κ₂ R t.P_X2 q) = q := by
    filter_upwards [hMeanQT, Measure.ae_integrable_of_integrable_comp hMT'] with q hm hp
    unfold Reproduction.κ₂
    rw [addIndependent_apply, mean_independentSum _ _ hp t.finitePower_X2, hm, hc.2, add_zero]
  have hIT : mutualInformation (Q.ν.compProd (Q.κT R)) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (mutualInformation_addIndependent_le Q.ν Q.κ (isotropicGaussian 0 R.N₂))
      (lt_top_iff_ne_top.mpr hI))
  have hI₂ : mutualInformation (Q.ν.compProd (Q.κ₂ R t.P_X2)) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (mutualInformation_addIndependent_le Q.ν (Q.κT R) t.P_X2)
      (lt_top_iff_ne_top.mpr hIT))
  obtain ⟨_,hFin₁,hInt₁,hEq₁⟩ := ComponentIdentity.component_identity Q.ν Q.κ hν hM1'
    (by rw [hbind]; exact hE₁) hI hMeanQ R.a R.a_pos
  obtain ⟨_,hFinT,hIntT,hEqT⟩ := ComponentIdentity.component_identity Q.ν (Q.κT R) hν hMT'
    (by rw [hBindT]; exact hET) hIT hMeanQT R.b R.b_pos
  obtain ⟨_,hFin₂,hInt₂,hEq₂⟩ := ComponentIdentity.component_identity Q.ν (Q.κ₂ R t.P_X2) hν hM2'
    (by rw [hBind₂]; exact hE₂) hI₂ hMeanQ₂ R.C R.C_pos
  have hMeanCost₂ : ∀ᵐ q ∂Q.ν, Integrable (fun y => y) (Q.κ₂ R t.P_X2 q) ∧ mean (Q.κ₂ R t.P_X2 q) = q := by
    filter_upwards [hMeanQ₂, Measure.ae_integrable_of_integrable_comp hM2'] with q hm hp
    exact ⟨integrable_id_of_finiteMoment _ hp,hm⟩
  have hCost₂ : ∀ᵐ q ∂Q.ν, Integrable (fun y => ‖y-q‖ ^ 2) (Q.κ₂ R t.P_X2 q) := by
    filter_upwards [Measure.ae_integrable_of_integrable_comp hM2'] with q hp
    exact varianceTrace_integrable_cost _ hp q
  let η := PosteriorComparison.normalKernel n R.C
  let _ : IsMarkovKernel η := PosteriorComparison.normalKernel_markov R.C R.C_pos
  have hJoint₂ : KL (Q.ν.compProd (Q.κ₂ R t.P_X2)) (Q.ν.compProd η) ≠ ⊤ := by
    apply (klDiv_compProd_same_left_of_integrable Q.ν (Q.κ₂ R t.P_X2) η ?_ ?_).1
    · simpa only [η, PosteriorComparison.normalKernel_apply R.C R.C_pos] using hFin₂
    · simpa only [η, PosteriorComparison.normalKernel_apply R.C R.C_pos] using hInt₂
  have hMix := (PosteriorComparison.equation8 Q.ν (Q.κ₂ R t.P_X2) R.C R.C_pos
    (integrable_id_of_finiteMoment Q.ν hν) hν hMeanCost₂ hCost₂ hJoint₂).2
  have hRotation := Q.rotation_of_OU R hOU (Measure.ae_integrable_of_integrable_comp hM1')
    hMeanQ hSub hFin₁ hInt₁ hIntT
  refine ⟨hν,hI,hIT,hI₂,?_,hbind,hBindT,hBind₂,?_,?_,?_,hRotation,hPosterior,hMix⟩
  · filter_upwards [hFin₁,hFinT,hFin₂] with q h1 hT h2 using ⟨h1,hT,h2⟩
  · rw [hbind,hMean₁] at hEq₁
    exact hEq₁
  · rw [hBindT,hMeanT] at hEqT
    exact hEqT
  · rw [hBind₂,hMean₂] at hEq₂
    exact hEq₂

end GaussianZ.V11
