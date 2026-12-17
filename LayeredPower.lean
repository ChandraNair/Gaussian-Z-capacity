import LayeredAssembly

/-! # Expected power of the finite layered code

The finite product message makes cloud and private layers independent. This
file works out the resulting moment identity without pretending that the
empirical cross term of a selected codebook vanishes.
-/

namespace GaussianZ.LayeredAchievability

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal InnerProductSpace
open GaussianZ.FiniteCode
open GaussianZ.FiniteCode.FiniteTwoUserBlockCode
open GaussianZ.FiniteCode.TimeSharing
open GaussianZ.PositiveRateBase

/-- The inverse product-message equivalence sends the uniform product-message
law back to the product of the two uniform layer laws. -/
lemma map_symm_uniformMessageLaw {Mc Mp : ℕ} [NeZero Mc] [NeZero Mp] :
    Measure.map finProdFinEquiv.symm (uniformMessageLaw (Mc * Mp)) =
      (uniformMessageLaw Mc).prod (uniformMessageLaw Mp) := by
  rw [← map_finProdFinEquiv_uniformMessageLaw]
  rw [Measure.map_map (measurable_of_finite _) (measurable_of_finite _)]
  simp

lemma measurable_cloudMessage {Mc Mp M₂ n : ℕ} [NeZero Mc] [NeZero Mp] :
    Measurable (cloudMessage (Mc := Mc) (Mp := Mp) (M₂ := M₂) (n := n)) := by
  exact (measurable_of_finite (cloudIndex (Mc := Mc) (Mp := Mp))).comp
    (measurable_fst.comp measurable_fst)

lemma measurable_privateMessage {Mc Mp M₂ n : ℕ} [NeZero Mc] [NeZero Mp] :
    Measurable (privateMessage (Mc := Mc) (Mp := Mp) (M₂ := M₂) (n := n)) := by
  exact (measurable_of_finite (privateIndex (Mc := Mc) (Mp := Mp))).comp
    (measurable_fst.comp measurable_fst)

/-- Cloud and private coordinates have the genuine product uniform law on the
existing finite coding experiment. -/
lemma map_cloud_private {Mc Mp M₂ n : ℕ} [NeZero Mc] [NeZero Mp] [NeZero M₂] :
    (codingLaw (Mc * Mp) M₂ n).map
        (fun ω ↦ (cloudMessage ω, privateMessage ω)) =
      (uniformMessageLaw Mc).prod (uniformMessageLaw Mp) := by
  have hcomp : (fun ω : CodingExperiment (Mc * Mp) M₂ n ↦
      (cloudMessage ω, privateMessage ω)) =
      finProdFinEquiv.symm ∘ message₁ := by
    rfl
  rw [hcomp]
  calc
    (codingLaw (Mc * Mp) M₂ n).map (finProdFinEquiv.symm ∘ message₁) =
        ((codingLaw (Mc * Mp) M₂ n).map message₁).map finProdFinEquiv.symm := by
      exact (Measure.map_map (μ := codingLaw (Mc * Mp) M₂ n)
        (g := finProdFinEquiv.symm) (f := message₁)
        (measurable_of_finite _) (measurable_fst.comp measurable_fst)).symm
    _ = (uniformMessageLaw Mc).prod (uniformMessageLaw Mp) := by
      rw [map_message₁, map_symm_uniformMessageLaw]

lemma map_cloudMessage {Mc Mp M₂ n : ℕ} [NeZero Mc] [NeZero Mp] [NeZero M₂] :
    (codingLaw (Mc * Mp) M₂ n).map cloudMessage = uniformMessageLaw Mc := by
  have hcomp : (cloudMessage (Mc := Mc) (Mp := Mp) (M₂ := M₂) (n := n)) =
      Prod.fst ∘ (fun ω ↦ (cloudMessage ω, privateMessage ω)) := rfl
  rw [hcomp]
  calc
    (codingLaw (Mc * Mp) M₂ n).map
        (Prod.fst ∘ (fun ω ↦ (cloudMessage ω, privateMessage ω))) =
        ((codingLaw (Mc * Mp) M₂ n).map
          (fun ω ↦ (cloudMessage ω, privateMessage ω))).map Prod.fst := by
      exact (Measure.map_map (μ := codingLaw (Mc * Mp) M₂ n)
        (g := Prod.fst) (f := fun ω ↦ (cloudMessage ω, privateMessage ω)) measurable_fst
        (measurable_cloudMessage.prodMk measurable_privateMessage)).symm
    _ = uniformMessageLaw Mc := by
      rw [map_cloud_private (Mc := Mc) (Mp := Mp) (M₂ := M₂) (n := n)]
      simpa using (Measure.map_fst_prod
        (μ := uniformMessageLaw Mc) (ν := uniformMessageLaw Mp))

lemma map_privateMessage {Mc Mp M₂ n : ℕ} [NeZero Mc] [NeZero Mp] [NeZero M₂] :
    (codingLaw (Mc * Mp) M₂ n).map privateMessage = uniformMessageLaw Mp := by
  have hcomp : (privateMessage (Mc := Mc) (Mp := Mp) (M₂ := M₂) (n := n)) =
      Prod.snd ∘ (fun ω ↦ (cloudMessage ω, privateMessage ω)) := rfl
  rw [hcomp]
  calc
    (codingLaw (Mc * Mp) M₂ n).map
        (Prod.snd ∘ (fun ω ↦ (cloudMessage ω, privateMessage ω))) =
        ((codingLaw (Mc * Mp) M₂ n).map
          (fun ω ↦ (cloudMessage ω, privateMessage ω))).map Prod.snd := by
      exact (Measure.map_map (μ := codingLaw (Mc * Mp) M₂ n)
        (g := Prod.snd) (f := fun ω ↦ (cloudMessage ω, privateMessage ω)) measurable_snd
        (measurable_cloudMessage.prodMk measurable_privateMessage)).symm
    _ = uniformMessageLaw Mp := by
      rw [map_cloud_private (Mc := Mc) (Mp := Mp) (M₂ := M₂) (n := n)]
      simpa using (Measure.map_snd_prod
        (μ := uniformMessageLaw Mc) (ν := uniformMessageLaw Mp))

/-- The two sender-one layers really are independent, rather than merely
component projections of an arbitrary product message. -/
lemma independent_cloud_private {Mc Mp M₂ n : ℕ}
    [NeZero Mc] [NeZero Mp] [NeZero M₂] :
    IndepFun (cloudMessage (Mp := Mp) (M₂ := M₂) (n := n)) privateMessage
      (codingLaw (Mc * Mp) M₂ n) := by
  apply (indepFun_iff_map_prod_eq_prod_map_map
    (measurable_cloudMessage (Mc := Mc) (Mp := Mp) (M₂ := M₂) (n := n)).aemeasurable
    (measurable_privateMessage (Mc := Mc) (Mp := Mp) (M₂ := M₂) (n := n)).aemeasurable).2
  rw [map_cloud_private (Mc := Mc) (Mp := Mp) (M₂ := M₂) (n := n),
    map_cloudMessage (Mc := Mc) (Mp := Mp) (M₂ := M₂) (n := n),
    map_privateMessage (Mc := Mc) (Mp := Mp) (M₂ := M₂) (n := n)]

/-- Exact factorization of the empirical cloud/private inner product. -/
lemma integral_inner_cloud_private {Mc Mp M₂ n : ℕ}
    [NeZero Mc] [NeZero Mp] [NeZero M₂]
    (u : Fin Mc → Block n) (v : Fin Mp → Block n) :
    ∫ ω, ⟪u (cloudMessage ω), v (privateMessage ω)⟫_ℝ ∂codingLaw (Mc * Mp) M₂ n =
      ⟪∫ ω, u (cloudMessage ω) ∂codingLaw (Mc * Mp) M₂ n,
        ∫ ω, v (privateMessage ω) ∂codingLaw (Mc * Mp) M₂ n⟫_ℝ := by
  have h := (independent_cloud_private (Mc := Mc) (Mp := Mp) (M₂ := M₂) (n := n)).integral_bilin_comp_comp
    (measurable_cloudMessage (Mc := Mc) (Mp := Mp) (M₂ := M₂) (n := n)).aemeasurable
    (measurable_privateMessage (Mc := Mc) (Mp := Mp) (M₂ := M₂) (n := n)).aemeasurable
    (f := u) (g := v) (Integrable.of_finite) (Integrable.of_finite) (innerSL ℝ)
  change (∫ ω, (innerSL ℝ) (u (cloudMessage ω)) (v (privateMessage ω))
      ∂codingLaw (Mc * Mp) M₂ n) = _
  exact h

end
end GaussianZ.LayeredAchievability
