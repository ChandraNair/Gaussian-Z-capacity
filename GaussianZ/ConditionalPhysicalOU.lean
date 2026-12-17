import GaussianZ.PhysicalBridge.Bridge
import GaussianZ.RD.BackwardSelfConsistency
import GaussianZ.Analysis.OUStrengthenedContraction

/-!
# Conditional physical OU normalization

This file develops the measure-level link between an RD backward-cloud fiber
and the physical residual OU rotation.  All Gaussian references and noise
laws are genuine vector measures.  No residual-positivity or finite-KL fact
is asserted beyond the explicit hypotheses.
-/

namespace GaussianZ.PhysicalOU

noncomputable section

open Filter MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

open GaussianZ.OUModel
open GaussianZ.Analysis.Intermediate

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The physical `gaussianLaw` used by intermediate/cloud reassembly is the
same isotropic vector Gaussian measure as the OU reference. -/
lemma gaussianLaw_eq_vectorGaussianMeasure
    {ι : Type*} [Fintype ι] {v : ℝ≥0} (hv : v ≠ 0)
    (q : EuclideanSpace ℝ ι) :
    GaussianZ.Analysis.Intermediate.LateCloudMixture.gaussianLaw (v : ℝ) q =
      vectorGaussianMeasure v q := by
  unfold GaussianZ.Analysis.Intermediate.LateCloudMixture.gaussianLaw vectorGaussianMeasure
  apply congrArg (fun f : EuclideanSpace ℝ ι → ℝ≥0∞ ↦ volume.withDensity f)
  funext y
  rw [GaussianZ.RD.gaussianWeight, vectorGaussianDensity,
    GaussianZ.PhysicalBridge.vectorGaussianNormalizer_eq_exp hv,
    GaussianZ.RD.gaussianLogDensity, ← Real.exp_add,
    finrank_euclideanSpace, norm_sub_rev]
  ring

/-- Center at `q` and divide by the actual positive Gaussian standard
deviation `√v`. -/
def residualNormalize {v : ℝ≥0} (hv : v ≠ 0) (q : E) : E ≃ᵐ E where
  toFun y := (Real.sqrt (v : ℝ))⁻¹ • (y - q)
  invFun h := Real.sqrt (v : ℝ) • h + q
  left_inv y := by
    have hs : Real.sqrt (v : ℝ) ≠ 0 :=
      Real.sqrt_ne_zero'.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))
    simp [smul_smul, hs]
  right_inv h := by
    have hs : Real.sqrt (v : ℝ) ≠ 0 :=
      Real.sqrt_ne_zero'.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))
    simp [smul_smul, hs]
  measurable_toFun := by
    change Measurable (fun y : E ↦ (Real.sqrt (v : ℝ))⁻¹ • (y - q))
    fun_prop
  measurable_invFun := by
    change Measurable (fun h : E ↦ Real.sqrt (v : ℝ) • h + q)
    fun_prop

@[simp] lemma residualNormalize_apply {v : ℝ≥0} (hv : v ≠ 0) (q y : E) :
    residualNormalize (E := E) hv q y = (Real.sqrt (v : ℝ))⁻¹ • (y - q) := rfl

@[simp] lemma residualNormalize_symm_apply {v : ℝ≥0} (hv : v ≠ 0) (q h : E) :
    (residualNormalize (E := E) hv q).symm h = Real.sqrt (v : ℝ) • h + q := rfl

/-- Affine normalization sends the actual Gaussian reference with mean `q`
and covariance `vI` to the standard Gaussian. -/
lemma map_vectorGaussianMeasure_residualNormalize {v : ℝ≥0} (hv : v ≠ 0) (q : E) :
    (vectorGaussianMeasure (E := E) v q).map (residualNormalize hv q) =
      stdGaussian E := by
  rw [vectorGaussianMeasure_eq_map_stdGaussian hv q,
    Measure.map_map (residualNormalize hv q).measurable (by fun_prop)]
  have hs : Real.sqrt (v : ℝ) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))
  rw [show (residualNormalize hv q ∘ fun g : E ↦ Real.sqrt (v : ℝ) • g + q) = id by
    funext g
    simp [smul_smul, hs]]
  exact Measure.map_id

/-- KL against a shifted isotropic Gaussian is unchanged by the physical
residual normalization. -/
lemma klDiv_residualNormalize {v : ℝ≥0} (hv : v ≠ 0)
    (μ : Measure E) [IsFiniteMeasure μ] (q : E) :
    klDiv (μ.map (residualNormalize hv q)) (stdGaussian E) =
      klDiv μ (vectorGaussianMeasure v q) := by
  letI := vectorGaussianMeasure_isProbability hv q
  rw [← map_vectorGaussianMeasure_residualNormalize hv q,
    GaussianZ.WeightedInformation.klDiv_map_measurableEquiv]

/-- The centered Gaussian MGF with width `8v` is exactly an
8-subgaussian MGF after division by `√v`. -/
lemma hasSubgaussianMGF_residualNormalize_eight {v : ℝ≥0} (hv : v ≠ 0)
    (μ : Measure E) (q : E)
    (hcenter : ∀ t : E,
      Integrable (fun y : E ↦ Real.exp (inner ℝ t (y - q))) μ ∧
        (∫ y : E, Real.exp (inner ℝ t (y - q)) ∂μ) ≤
          Real.exp ((8 * (v : ℝ)) * ‖t‖ ^ 2 / 2)) :
    HasSubgaussianMGF (μ.map (residualNormalize hv q)) 8 := by
  intro t
  let s : E := (Real.sqrt (v : ℝ))⁻¹ • t
  have hs := hcenter s
  have hfun : (fun h : E ↦ Real.exp (inner ℝ t h)) ∘ residualNormalize hv q =
      fun y : E ↦ Real.exp (inner ℝ s (y - q)) := by
    funext y
    simp only [Function.comp_apply, residualNormalize_apply, s,
      real_inner_smul_left, real_inner_smul_right]
  have hvR : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  have hsnorm : ‖s‖ = (Real.sqrt (v : ℝ))⁻¹ * ‖t‖ := by
    dsimp [s]
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  have hexponent : (8 * (v : ℝ)) * ‖s‖ ^ 2 / 2 = 8 * ‖t‖ ^ 2 / 2 := by
    rw [hsnorm, mul_pow, inv_pow, Real.sq_sqrt (NNReal.coe_nonneg v)]
    field_simp [hvR]
    <;> ring
  constructor
  · apply (integrable_map_measure (by fun_prop)
      (residualNormalize hv q).measurable.aemeasurable).2
    rw [hfun]
    exact hs.1
  · rw [integral_map (residualNormalize hv q).measurable.aemeasurable
      (by fun_prop)]
    change (∫ y : E, ((fun h : E ↦ Real.exp (inner ℝ t h)) ∘
      residualNormalize hv q) y ∂μ) ≤ Real.exp (8 * ‖t‖ ^ 2 / 2)
    rw [hfun]
    calc
      (∫ y : E, Real.exp (inner ℝ s (y - q)) ∂μ) ≤
          Real.exp ((8 * (v : ℝ)) * ‖s‖ ^ 2 / 2) := hs.2
      _ = Real.exp (8 * ‖t‖ ^ 2 / 2) := by rw [hexponent]

/-- The actual RD all-action estimate supplies the centered 8-subgaussian
hypothesis on every normalized backward-cloud fiber. -/
lemma hasSubgaussianMGF_backwardCloud_residualNormalize_eight
    {ι : Type*} [Fintype ι]
    (μ ξ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ]
    {v : ℝ≥0} (hv : v ≠ 0)
    (h_all : ∀ j : EuclideanSpace ℝ ι,
      (∫⁻ y, GaussianZ.RD.normalizedCloudDensity ξ
        (GaussianZ.RD.gaussianWeight (8 * (v : ℝ))) y j ∂μ) ≤ 1)
    (q : EuclideanSpace ℝ ι) :
    HasSubgaussianMGF
      ((GaussianZ.RD.backwardCloudMeasure μ ξ
        (GaussianZ.RD.gaussianWeight (8 * (v : ℝ))) q).map
          (residualNormalize hv q)) 8 := by
  apply hasSubgaussianMGF_residualNormalize_eight hv _ q
  intro t
  have hvpos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hell : 0 < 8 * (v : ℝ) := by positivity
  have hi := GaussianZ.RD.integrable_exp_inner_backwardCloud_of_all_actions
    μ ξ hell q t h_all
  refine ⟨hi, ?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp
  rw [ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
  exact GaussianZ.RD.gaussian_backward_mgf_le_of_all_actions μ ξ hell q t h_all

/-- Adding the actual independent Gaussian of variance `N` and normalizing
by `v+N` is exactly the OU rotation of the `v`-normalized source at
`z=v/(v+N)`. -/
lemma normalized_add_vectorGaussian_eq_ouLaw
    (μ : Measure E) {v N : ℝ≥0} (hv : v ≠ 0) (hN : N ≠ 0) (q : E) :
    let z : ℝ := (v : ℝ) / ((v + N : ℝ≥0) : ℝ)
    let η : Measure E := vectorGaussianMeasure N 0
    ((μ.prod η).map (fun p : E × E ↦ p.1 + p.2)).map
        (residualNormalize (v := v + N) (add_ne_zero.mpr (Or.inl hv)) q) =
      ouLaw (μ.map (residualNormalize hv q)) z := by
  let z : ℝ := (v : ℝ) / ((v + N : ℝ≥0) : ℝ)
  let η : Measure E := vectorGaussianMeasure N 0
  let eV := residualNormalize (E := E) hv q
  let eT := residualNormalize (E := E) (v := v + N)
    (add_ne_zero.mpr (Or.inl hv)) q
  have hvpos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hs : Real.sqrt (v : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hvpos
  have hη : η = (stdGaussian E).map (fun g : E ↦ Real.sqrt (N : ℝ) • g) := by
    simpa only [η, add_zero] using vectorGaussianMeasure_eq_map_stdGaussian hN (0 : E)
  have hleft : (μ.map eV).prod (stdGaussian E) =
      (μ.prod (stdGaussian E)).map (Prod.map eV id) := by
    simpa only [Measure.map_id] using
      (Measure.map_prod_map μ (stdGaussian E) eV.measurable measurable_id)
  have hright : μ.prod η = (μ.prod (stdGaussian E)).map
      (Prod.map id (fun g : E ↦ Real.sqrt (N : ℝ) • g)) := by
    rw [hη]
    simpa only [Measure.map_id] using
      (Measure.map_prod_map μ (stdGaussian E) measurable_id
        (by fun_prop : Measurable (fun g : E ↦ Real.sqrt (N : ℝ) • g)))
  have hzsqrt : Real.sqrt z =
      (Real.sqrt ((v + N : ℝ≥0) : ℝ))⁻¹ * Real.sqrt (v : ℝ) := by
    dsimp [z]
    rw [Real.sqrt_div (NNReal.coe_nonneg v)]
    rw [div_eq_mul_inv]
    ring
  have hzone : 1 - z = (N : ℝ) / ((v + N : ℝ≥0) : ℝ) := by
    have hsum : ((v + N : ℝ≥0) : ℝ) ≠ 0 := by
      exact_mod_cast (add_ne_zero.mpr (Or.inl hv))
    dsimp [z]
    push_cast
    field_simp [hsum]
    <;> ring
  have hzsqrtN : Real.sqrt (1 - z) =
      (Real.sqrt ((v + N : ℝ≥0) : ℝ))⁻¹ * Real.sqrt (N : ℝ) := by
    rw [hzone, Real.sqrt_div (NNReal.coe_nonneg N), div_eq_mul_inv]
    ring
  change ((μ.prod η).map (fun p : E × E ↦ p.1 + p.2)).map eT =
    ouLaw (μ.map eV) z
  calc
    ((μ.prod η).map (fun p : E × E ↦ p.1 + p.2)).map eT =
        (μ.prod (stdGaussian E)).map
          (eT ∘ (fun p : E × E ↦ p.1 + p.2) ∘
            Prod.map id (fun g : E ↦ Real.sqrt (N : ℝ) • g)) := by
      rw [hright, Measure.map_map eT.measurable (by fun_prop),
        Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    _ = (μ.prod (stdGaussian E)).map
          (ouMap z ∘ Prod.map eV id) := by
      congr 1
      funext p
      change eT (p.1 + Real.sqrt (N : ℝ) • p.2) = ouMap z (eV p.1, p.2)
      have hcoef : (Real.sqrt ((v + N : ℝ≥0) : ℝ))⁻¹ * Real.sqrt (v : ℝ) *
          (Real.sqrt (v : ℝ))⁻¹ = (Real.sqrt ((v + N : ℝ≥0) : ℝ))⁻¹ := by
        field_simp [hs]
      simp only [eT, eV, residualNormalize_apply, ouMap, hzsqrt, hzsqrtN,
        smul_sub, smul_add, smul_smul]
      rw [hcoef]
      abel
    _ = ((μ.prod (stdGaussian E)).map (Prod.map eV id)).map (ouMap z) :=
      (Measure.map_map (measurable_ouMap z)
        (eV.measurable.prodMap measurable_id)).symm
    _ = ((μ.map eV).prod (stdGaussian E)).map (ouMap z) := by rw [← hleft]
    _ = ouLaw (μ.map eV) z := rfl

/-- Conditional Gaussian-OU component bound in the original, unnormalized
physical divergences.  The source is an arbitrary actual probability fiber;
its normalized 8-MGF and finite Gaussian KL are explicit separate inputs. -/
theorem conditional_component_rotation
    (μ : Measure E) [IsProbabilityMeasure μ]
    {v N : ℝ≥0} (hv : v ≠ 0) (hN : N ≠ 0) (q : E)
    (hmgf : HasSubgaussianMGF (μ.map (residualNormalize hv q)) 8)
    (hD : klDiv μ (vectorGaussianMeasure v q) ≠ ∞) :
    let z : ℝ := (v : ℝ) / ((v + N : ℝ≥0) : ℝ)
    let noised : Measure E :=
      (μ.prod (vectorGaussianMeasure N 0)).map (fun p : E × E ↦ p.1 + p.2)
    (klDiv noised (vectorGaussianMeasure (v + N) q)).toReal ≤
      z ^ (11 / 10 : ℝ) * (klDiv μ (vectorGaussianMeasure v q)).toReal := by
  let z : ℝ := (v : ℝ) / ((v + N : ℝ≥0) : ℝ)
  let noised : Measure E :=
    (μ.prod (vectorGaussianMeasure N 0)).map (fun p : E × E ↦ p.1 + p.2)
  let eV := residualNormalize (E := E) hv q
  let eT := residualNormalize (E := E) (v := v + N)
    (add_ne_zero.mpr (Or.inl hv)) q
  letI := vectorGaussianMeasure_isProbability hN (0 : E)
  letI := vectorGaussianMeasure_isProbability hv q
  letI := vectorGaussianMeasure_isProbability (v := v + N)
    (add_ne_zero.mpr (Or.inl hv)) q
  have hvpos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hsumpos : 0 < ((v + N : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_add]
    exact add_pos_of_pos_of_nonneg hvpos (NNReal.coe_nonneg N)
  have hz0 : 0 ≤ z := div_nonneg (NNReal.coe_nonneg v) hsumpos.le
  have hz1 : z ≤ 1 := by
    dsimp [z]
    apply (div_le_one hsumpos).mpr
    rw [NNReal.coe_add]
    exact le_add_of_nonneg_right (NNReal.coe_nonneg N)
  have hDn : klDiv (μ.map eV) (stdGaussian E) ≠ ∞ := by
    change klDiv (μ.map (residualNormalize hv q)) (stdGaussian E) ≠ ∞
    rw [klDiv_residualNormalize hv μ q]
    exact hD
  have hrot :=
    GaussianZ.OUModel.Dissipation.ouDeficit_le_rpow_eleven_div_ten_of_subgaussianMGF8
      (μ.map eV) hmgf hDn hz0 hz1
  have hnoised_norm : noised.map eT = ouLaw (μ.map eV) z := by
    exact normalized_add_vectorGaussian_eq_ouLaw μ hv hN q
  have hDhat : klDiv noised (vectorGaussianMeasure (v + N) q) =
      klDiv (ouLaw (μ.map eV) z) (stdGaussian E) := by
    calc
      klDiv noised (vectorGaussianMeasure (v + N) q) =
          klDiv (noised.map eT)
            ((vectorGaussianMeasure (v + N) q).map eT) :=
        (GaussianZ.WeightedInformation.klDiv_map_measurableEquiv _ _ eT).symm
      _ = klDiv (noised.map eT) (stdGaussian E) := by
        rw [map_vectorGaussianMeasure_residualNormalize]
      _ = klDiv (ouLaw (μ.map eV) z) (stdGaussian E) := by rw [hnoised_norm]
  change (klDiv noised (vectorGaussianMeasure (v + N) q)).toReal ≤
    z ^ (11 / 10 : ℝ) * (klDiv μ (vectorGaussianMeasure v q)).toReal
  calc
    (klDiv noised (vectorGaussianMeasure (v + N) q)).toReal =
        ouDeficit (μ.map eV) z := by rw [hDhat]; rfl
    _ ≤ z ^ (11 / 10 : ℝ) * (klDiv (μ.map eV) (stdGaussian E)).toReal := hrot
    _ = z ^ (11 / 10 : ℝ) * (klDiv μ (vectorGaussianMeasure v q)).toReal := by
      change _ = z ^ (11 / 10 : ℝ) *
        (klDiv μ (vectorGaussianMeasure v q)).toReal
      rw [show μ.map eV = μ.map (residualNormalize hv q) from rfl,
        klDiv_residualNormalize hv μ q]

/-- The shifted-Gaussian reference is the actual translation kernel of its
zero-mean law. -/
lemma translationKernel_vectorGaussian_apply {v : ℝ≥0} (hv : v ≠ 0) (q : E) :
    let _ : IsProbabilityMeasure (vectorGaussianMeasure v (0 : E)) :=
      vectorGaussianMeasure_isProbability hv (0 : E)
    GaussianZ.translationKernel (vectorGaussianMeasure v (0 : E)) q =
      vectorGaussianMeasure v q := by
  let _ : IsProbabilityMeasure (vectorGaussianMeasure v (0 : E)) :=
    vectorGaussianMeasure_isProbability hv (0 : E)
  dsimp only
  rw [GaussianZ.translationKernel_apply,
    vectorGaussianMeasure_eq_map_stdGaussian hv (0 : E),
    vectorGaussianMeasure_eq_map_stdGaussian hv q,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext g
  simp only [Function.comp_apply, add_zero]
  abel

/-- Finiteness of the genuine posterior-joint KL against the shifted
Gaussian reference implies finite Gaussian KL on almost every physical
backward-cloud fiber. -/
lemma backwardCloud_gaussian_kl_ne_top_ae_of_joint
    {ι : Type*} [Fintype ι]
    (μ ξ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ]
    {ell : ℝ} (hell : 0 < ell) {v : ℝ≥0} (hv : v ≠ 0)
    (hself : GaussianZ.RD.cloudOutput μ ξ (GaussianZ.RD.gaussianWeight ell) = ξ) :
    let _ : IsMarkovKernel (GaussianZ.RD.cloudKernel ξ
      (GaussianZ.RD.gaussianWeight ell)) := GaussianZ.RD.isMarkovKernel_gaussianCloud ξ hell
    let _ : IsProbabilityMeasure (vectorGaussianMeasure v (0 : EuclideanSpace ℝ ι)) :=
      vectorGaussianMeasure_isProbability hv (0 : EuclideanSpace ℝ ι)
    klDiv (ξ ⊗ₘ ProbabilityTheory.posterior
        (GaussianZ.RD.cloudKernel ξ (GaussianZ.RD.gaussianWeight ell)) μ)
      (ξ ⊗ₘ GaussianZ.translationKernel (vectorGaussianMeasure v (0 : EuclideanSpace ℝ ι))) ≠ ∞ →
    ∀ᵐ q ∂ξ, klDiv (GaussianZ.RD.backwardCloudMeasure μ ξ
      (GaussianZ.RD.gaussianWeight ell) q) (vectorGaussianMeasure v q) ≠ ∞ := by
  let _ : IsMarkovKernel (GaussianZ.RD.cloudKernel ξ
    (GaussianZ.RD.gaussianWeight ell)) := GaussianZ.RD.isMarkovKernel_gaussianCloud ξ hell
  let _ : IsProbabilityMeasure (vectorGaussianMeasure v (0 : EuclideanSpace ℝ ι)) :=
    vectorGaussianMeasure_isProbability hv (0 : EuclideanSpace ℝ ι)
  dsimp only
  intro hjoint
  have hreg := GaussianZ.RD.Forward.kernel_kl_regular_of_compProd_ne_top ξ
    (ProbabilityTheory.posterior
      (GaussianZ.RD.cloudKernel ξ (GaussianZ.RD.gaussianWeight ell)) μ)
    (GaussianZ.translationKernel (vectorGaussianMeasure v (0 : EuclideanSpace ℝ ι))) hjoint
  have hpost := GaussianZ.RD.posterior_cloudKernel_eq_backwardCloudMeasure_ae_of_cloudOutput_eq_self
    μ ξ (GaussianZ.RD.measurable_gaussianWeight ell) hself
  filter_upwards [hpost, hreg.2.1] with q hpostq hq
  rw [← hpostq]
  rw [translationKernel_vectorGaussian_apply hv q] at hq
  exact hq

/-- Exact physical residual component on one normalized RD backward-cloud
fiber.  The noised output uses the repository's actual `gaussianNoise` law. -/
theorem backwardCloud_component_rotation
    {ι : Type*} [Fintype ι]
    (μ ξ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ]
    {v N : ℝ≥0} (hv : v ≠ 0) (hN : N ≠ 0)
    (h_all : ∀ j : EuclideanSpace ℝ ι,
      (∫⁻ y, GaussianZ.RD.normalizedCloudDensity ξ
        (GaussianZ.RD.gaussianWeight (8 * (v : ℝ))) y j ∂μ) ≤ 1)
    (q : EuclideanSpace ℝ ι)
    (hP : IsProbabilityMeasure (GaussianZ.RD.backwardCloudMeasure μ ξ
      (GaussianZ.RD.gaussianWeight (8 * (v : ℝ))) q))
    (hD : klDiv (GaussianZ.RD.backwardCloudMeasure μ ξ
      (GaussianZ.RD.gaussianWeight (8 * (v : ℝ))) q)
        (vectorGaussianMeasure v q) ≠ ∞) :
    let B := GaussianZ.RD.backwardCloudMeasure μ ξ
      (GaussianZ.RD.gaussianWeight (8 * (v : ℝ))) q
    let z : ℝ := (v : ℝ) / ((v + N : ℝ≥0) : ℝ)
    let noised : Measure (EuclideanSpace ℝ ι) :=
      (B.prod (gaussianNoise (N : ℝ))).map (fun p ↦ p.1 + p.2)
    (klDiv noised (vectorGaussianMeasure (v + N) q)).toReal ≤
      z ^ (11 / 10 : ℝ) * (klDiv B (vectorGaussianMeasure v q)).toReal := by
  let B := GaussianZ.RD.backwardCloudMeasure μ ξ
    (GaussianZ.RD.gaussianWeight (8 * (v : ℝ))) q
  letI : IsProbabilityMeasure B := hP
  have hvpos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hNpos : 0 < (N : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hN)
  have hnoise : gaussianNoise (ι := ι) (N : ℝ) =
      vectorGaussianMeasure N 0 := by
    have hsub : (⟨(N : ℝ), hNpos.le⟩ : ℝ≥0) = N := by ext; rfl
    rw [GaussianZ.PhysicalBridge.gaussianNoise_eq_vectorGaussianMeasure hNpos, hsub]
  have hcomp := conditional_component_rotation B hv hN q
    (hasSubgaussianMGF_backwardCloud_residualNormalize_eight μ ξ hv h_all q) hD
  dsimp only at hcomp ⊢
  simpa only [hnoise] using hcomp

/-- Fiberwise form: self-consistency gives the actual backward probability
laws almost everywhere.  Finite source Gaussian KL is required almost
everywhere and is not manufactured from an infinite `toReal` value. -/
theorem backwardCloud_component_rotation_ae
    {ι : Type*} [Fintype ι]
    (μ ξ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ]
    {v N : ℝ≥0} (hv : v ≠ 0) (hN : N ≠ 0)
    (h_all : ∀ j : EuclideanSpace ℝ ι,
      (∫⁻ y, GaussianZ.RD.normalizedCloudDensity ξ
        (GaussianZ.RD.gaussianWeight (8 * (v : ℝ))) y j ∂μ) ≤ 1)
    (hself : GaussianZ.RD.cloudOutput μ ξ
      (GaussianZ.RD.gaussianWeight (8 * (v : ℝ))) = ξ)
    (hD : ∀ᵐ q ∂ξ, klDiv (GaussianZ.RD.backwardCloudMeasure μ ξ
      (GaussianZ.RD.gaussianWeight (8 * (v : ℝ))) q)
        (vectorGaussianMeasure v q) ≠ ∞) :
    ∀ᵐ q ∂ξ,
      let B := GaussianZ.RD.backwardCloudMeasure μ ξ
        (GaussianZ.RD.gaussianWeight (8 * (v : ℝ))) q
      let z : ℝ := (v : ℝ) / ((v + N : ℝ≥0) : ℝ)
      let noised : Measure (EuclideanSpace ℝ ι) :=
        (B.prod (gaussianNoise (N : ℝ))).map (fun p ↦ p.1 + p.2)
      (klDiv noised (vectorGaussianMeasure (v + N) q)).toReal ≤
        z ^ (11 / 10 : ℝ) * (klDiv B (vectorGaussianMeasure v q)).toReal := by
  have hvpos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hell : 0 < 8 * (v : ℝ) := by positivity
  have hP := GaussianZ.PhysicalBridge.isProbabilityMeasure_backwardCloudMeasure_ae_of_cloudOutput_self
    μ ξ hell hself
  filter_upwards [hP, hD] with q hqP hqD
  exact backwardCloud_component_rotation μ ξ hv hN h_all q hqP hqD

end
end GaussianZ.PhysicalOU

#print axioms GaussianZ.PhysicalOU.klDiv_residualNormalize
#print axioms GaussianZ.PhysicalOU.hasSubgaussianMGF_residualNormalize_eight
#print axioms GaussianZ.PhysicalOU.normalized_add_vectorGaussian_eq_ouLaw
#print axioms GaussianZ.PhysicalOU.conditional_component_rotation
#print axioms GaussianZ.PhysicalOU.backwardCloud_gaussian_kl_ne_top_ae_of_joint
#print axioms GaussianZ.PhysicalOU.backwardCloud_component_rotation
#print axioms GaussianZ.PhysicalOU.backwardCloud_component_rotation_ae
