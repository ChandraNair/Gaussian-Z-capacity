import GaussianZ.RefinedReceiver
import GaussianZ.FirstReceiver

/-!
Component-level Gaussian KL and integrability lemmas for the primed receiver.
All results are proved from exact KL chain identities; no old receiver
certificate or width/contact hypothesis is used.
-/

noncomputable section

namespace GaussianZ.PosteriorReplica

open GaussianZ GaussianZ.V11 MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal RealInnerProductSpace

/-- Extended-real form of `klReal_centeredOutputKernel`. -/
lemma kl_centeredOutputKernel' {n : ℕ} (κ : Kernel (Block n) (Block n))
    [IsMarkovKernel κ] (q : Block n) (b : ℝ) :
    KL (centeredOutputKernel κ q) (isotropicGaussian 0 b) =
      KL (κ q) (isotropicGaussian q b) := by
  have hmap : (isotropicGaussian q b).map (fun x : Block n => x - q) =
      isotropicGaussian 0 b := by
    rw [show (fun x : Block n => x - q) = (fun x => (-q) + x) by
      funext x; simp [sub_eq_add_neg, add_comm]]
    rw [isotropicGaussian_map_add]
    simp
  have h := V11.RelativeEntropy.klDiv_map_equiv (κ q) (isotropicGaussian q b)
    (subtractCenterEquiv q)
  change (klDiv ((κ q).map (fun x : Block n => x - q))
    ((isotropicGaussian q b).map (fun x : Block n => x - q))) = _ at h
  rw [hmap] at h
  rw [centeredOutputKernel_apply]
  exact h

/-- Finite conditional MI and finite, integrable output-marginal KLs give
finite joint KL against the kernel reference preserving the first channel.
This is the converse finiteness direction of the exact fiber chain rule. -/
theorem jointKL_ne_top_of_condMI_and_output
    {U X Y : Type*} [MeasurableSpace U] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace.CountableOrCountablyGenerated U (X × Y)]
    [StandardBorelSpace X] [Nonempty X]
    (μ : Measure U) [IsProbabilityMeasure μ]
    (r : Kernel U X) [IsMarkovKernel r]
    (κ : Kernel (U × X) Y) [IsMarkovKernel κ]
    (γ : Kernel U Y) [IsMarkovKernel γ]
    (hCMI : GaussianZ.condMutualInformation μ (r.compProd κ) ≠ ∞)
    (hOutFin : ∀ᵐ u ∂μ, KL (((r.compProd κ) u).snd) (γ u) ≠ ∞)
    (hOutInt : Integrable (fun u => KLReal (((r.compProd κ) u).snd) (γ u)) μ) :
    KL (μ.compProd (r.compProd κ)) (μ.compProd (r ×ₖ γ)) ≠ ∞ := by
  let K : Kernel U (X × Y) := r.compProd κ
  have hCMI' : KL (μ.compProd K) (μ.compProd (GaussianZ.conditionalProduct K)) ≠ ∞ :=
    hCMI
  have hLfin : (∫⁻ u, KL (K u) (GaussianZ.conditionalProduct K u) ∂μ) ≠ ∞ := by
    rw [← V11.RelativeEntropy.klDiv_compProd_same_left_eq_lintegral]
    exact hCMI'
  have hIFin : ∀ᵐ u ∂μ, GaussianZ.jointMutualInformation (K u) ≠ ∞ := by
    have hae := ae_lt_top
      (V11.RelativeEntropy.measurable_klDiv_kernel K (GaussianZ.conditionalProduct K)) hLfin
    filter_upwards [hae] with u hu
    have hu' : KL (K u) (GaussianZ.conditionalProduct K u) ≠ ∞ := hu.ne
    simpa only [GaussianZ.jointMutualInformation, GaussianZ.conditionalProduct_apply,
      Measure.fst, Measure.snd] using hu'
  have hIInt : Integrable (fun u => (GaussianZ.jointMutualInformation (K u)).toReal) μ := by
    have h := V11.RelativeEntropy.integrable_klDiv_kernel_real K
      (GaussianZ.conditionalProduct K) μ hCMI'
    simpa only [GaussianZ.jointMutualInformation, GaussianZ.conditionalProduct_apply,
      Measure.fst, Measure.snd] using h
  have hfirst : ∀ u, (K u).fst = r u := by
    intro u
    change (K u).map Prod.fst = r u
    rw [← Kernel.fst_apply]
    rw [show Kernel.fst K = r from Kernel.fst_compProd r κ]
  have hFiberEq : ∀ u, KL (K u) ((r u).prod (γ u)) =
      GaussianZ.jointMutualInformation (K u) + KL ((K u).snd) (γ u) := by
    intro u
    have hchain := V11.RelativeEntropy.klDiv_joint_prod_marginal (K u) (γ u)
    rw [← hfirst u]
    simpa only [GaussianZ.jointMutualInformation, Measure.fst, Measure.snd] using hchain
  have hFiberFin : ∀ᵐ u ∂μ, KL (K u) ((r u).prod (γ u)) ≠ ∞ := by
    filter_upwards [hIFin, hOutFin] with u hu ho
    rw [hFiberEq]
    exact ENNReal.add_ne_top.mpr ⟨hu, ho⟩
  have hFiberReal : (fun u => KLReal (K u) ((r u).prod (γ u))) =ᵐ[μ]
      fun u => (GaussianZ.jointMutualInformation (K u)).toReal +
        KLReal ((K u).snd) (γ u) := by
    filter_upwards [hIFin, hOutFin] with u hu ho
    change (KL (K u) ((r u).prod (γ u))).toReal = _
    rw [hFiberEq, ENNReal.toReal_add hu ho]
    rfl
  have hFiberInt : Integrable (fun u => KLReal (K u) ((r u).prod (γ u))) μ :=
    (hIInt.add hOutInt).congr hFiberReal.symm
  exact (V11.klDiv_compProd_same_left_of_integrable μ K (r ×ₖ γ)
    (by simpa only [K, Kernel.prod_apply] using hFiberFin)
    (by simpa only [K, Kernel.prod_apply] using hFiberInt)).1

/-- Sequential-coordinate form of `jointKL_ne_top_of_condMI_and_output` for a
fixed output reference measure. -/
theorem sequential_jointKL_ne_top_of_condMI_and_output
    {U X Y : Type*} [MeasurableSpace U] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace.CountableOrCountablyGenerated U (X × Y)]
    [StandardBorelSpace X] [Nonempty X]
    (μ : Measure U) [IsProbabilityMeasure μ]
    (r : Kernel U X) [IsMarkovKernel r]
    (κ : Kernel (U × X) Y) [IsMarkovKernel κ]
    (γ : Measure Y) [IsProbabilityMeasure γ]
    (hCMI : GaussianZ.condMutualInformation μ (r.compProd κ) ≠ ∞)
    (hOutFin : ∀ᵐ u ∂μ, KL (((r.compProd κ) u).snd) γ ≠ ∞)
    (hOutInt : Integrable (fun u => KLReal (((r.compProd κ) u).snd) γ) μ) :
    KL ((μ.compProd r).compProd κ) ((μ.compProd r).prod γ) ≠ ∞ := by
  let γk : Kernel U Y := Kernel.const U γ
  have hcanon := jointKL_ne_top_of_condMI_and_output μ r κ γk hCMI
    (by simpa only [γk, Kernel.const_apply] using hOutFin)
    (by simpa only [γk, Kernel.const_apply] using hOutInt)
  have hP : (((μ.compProd r).compProd κ).map MeasurableEquiv.prodAssoc) =
      μ.compProd (r.compProd κ) := Measure.compProd_assoc'
  have hR : (((μ.compProd r).prod γ).map MeasurableEquiv.prodAssoc) =
      μ.compProd (r ×ₖ γk) := by
    rw [← Measure.compProd_const, Measure.compProd_assoc']
    congr 1
    apply Kernel.ext
    intro u
    rw [Kernel.compProd_apply_eq_compProd_sectR]
    have hsect : (Kernel.const (U × X) γ).sectR u = Kernel.const X γ := by
      apply Kernel.ext
      intro x
      simp only [Kernel.sectR_apply, Kernel.const_apply]
    rw [hsect, Measure.compProd_const, Kernel.prod_apply]
    rfl
  have hmap := V11.RelativeEntropy.klDiv_map_equiv
    ((μ.compProd r).compProd κ) ((μ.compProd r).prod γ) MeasurableEquiv.prodAssoc
  rw [hP, hR] at hmap
  change klDiv (μ.compProd (r.compProd κ)) (μ.compProd (r ×ₖ γk)) ≠ ∞ at hcanon
  change klDiv ((μ.compProd r).compProd κ) ((μ.compProd r).prod γ) ≠ ∞
  rw [hmap] at hcanon
  exact hcanon


/-- The output marginal of the actual centered sequential kernel is the
centered original intermediate-output kernel. -/
theorem snd_centerReplica_intermediateResidual
    {n : ℕ} (Q : Reproduction n) (ρ : Measure (Block n)) [IsProbabilityMeasure ρ] :
    Kernel.snd ((centerReplicaConditional Q ρ).compProd
      (intermediateResidualGivenCenterReplicaConditional Q ρ)) =ᵐ[Q.ν]
      centeredOutputKernel (addIndependent Q.κ ρ) := by
  let r : Kernel (Block n) (Block n) := centerReplicaConditional Q ρ
  let a : Kernel (Block n × Block n) (Block n) :=
    intermediateResidualGivenCenterReplicaConditional Q ρ
  let B : Measure (Block n × Block n) := Q.ν.compProd r
  let K : Kernel (Block n) (Block n × Block n) := r.compProd a
  let Λ : Measure (Block n × (Block n × Block n)) := Q.ν.compProd K
  let jointMap : ReplicaState n → (Block n × Block n) × Block n :=
    fun p => ((p.1.1.1, p.2), intermediateResidual p)
  let sourceMap : ReplicaState n → Block n × (Block n × Block n) :=
    fun p => (p.1.1.1, (p.2, intermediateResidual p))
  have hjointMap : Measurable jointMap :=
    (measurable_fst.fst.fst.prodMk measurable_snd).prodMk measurable_intermediateResidual
  have hsourceMap : Measurable sourceMap :=
    measurable_fst.fst.fst.prodMk (measurable_snd.prodMk measurable_intermediateResidual)
  have hbase : B = centerReplicaJoint Q ρ := compProd_centerReplicaConditional Q ρ
  have hjoint : B.compProd a = (extendedJoint Q ρ).map jointMap :=
    compProd_intermediateResidualGivenCenterReplicaConditional Q ρ
  have hcan : Λ = (extendedJoint Q ρ).map sourceMap := by
    dsimp only [Λ, K, B]
    rw [← Measure.compProd_assoc', hjoint]
    dsimp only [sourceMap, jointMap]
    rw [Measure.map_map MeasurableEquiv.prodAssoc.measurable hjointMap]
    rfl
  have hQT : Measurable (fun p : ReplicaState n =>
      (p.1.1.1, intermediateObservation p.1)) :=
    measurable_fst.fst.fst.prodMk (measurable_intermediateObservation.comp measurable_fst)
  have hResidualLaw : (extendedJoint Q ρ).map
        (fun p : ReplicaState n => (p.1.1.1, intermediateResidual p)) =
      (intermediateJoint Q ρ).map (fun p : Block n × Block n => (p.1, p.2 - p.1)) := by
    calc
      _ = ((extendedJoint Q ρ).map (fun p : ReplicaState n =>
          (p.1.1.1, intermediateObservation p.1))).map
          (fun p : Block n × Block n => (p.1, p.2 - p.1)) := by
        rw [Measure.map_map (by fun_prop) hQT]
        rfl
      _ = _ := by rw [extendedJoint_original_intermediate]
  change Kernel.snd K =ᵐ[Q.ν] centeredOutputKernel (addIndependent Q.κ ρ)
  apply Kernel.ae_eq_of_compProd_eq
  rw [Kernel.snd_eq, Measure.compProd_map measurable_snd,
    compProd_centeredOutputKernel]
  change Λ.map (Prod.map id Prod.snd) = _
  rw [hcan]
  dsimp only [sourceMap]
  rw [Measure.map_map (by fun_prop) hsourceMap]
  exact hResidualLaw

/-- Squared residual cost is integrable for finite input/output second moments. -/
lemma compProd_residual_integrable_sq' {n : ℕ}
    (ν : Measure (Block n)) [IsProbabilityMeasure ν]
    (κ : Kernel (Block n) (Block n)) [IsMarkovKernel κ]
    (hν : HasFiniteSecondMoment ν)
    (hP : HasFiniteSecondMoment (ν.bind ⇑κ)) :
    Integrable (fun p : Block n × Block n => ‖p.2 - p.1‖ ^ 2) (ν.compProd κ) := by
  have hν' : MemLp id 2 ν :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2 hν
  have hP' : MemLp id 2 (ν.bind ⇑κ) :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2 hP
  have hFst : MemLp (fun p : Block n × Block n => p.1) 2 (ν.compProd κ) := by
    have hm : MemLp id 2 ((ν.compProd κ).map Prod.fst) := by
      rw [show (ν.compProd κ).map Prod.fst = ν from Measure.fst_compProd ν κ]
      exact hν'
    exact (memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable).1 hm
  have hSnd : MemLp (fun p : Block n × Block n => p.2) 2 (ν.compProd κ) := by
    have hm : MemLp id 2 ((ν.compProd κ).map Prod.snd) := by
      rw [show (ν.compProd κ).map Prod.snd = ν.bind ⇑κ from Measure.snd_compProd ν κ]
      exact hP'
    exact (memLp_map_measure_iff aestronglyMeasurable_id measurable_snd.aemeasurable).1 hm
  exact (memLp_two_iff_integrable_sq_norm (by fun_prop)).1 (hSnd.sub hFst)

/-- Finite centered-output Gaussian KL guards from moments, output entropy and
MI.  No conditional-mean identity is required. -/
theorem centeredOutput_gaussian_guards {n : ℕ}
    (ν : Measure (Block n)) [IsProbabilityMeasure ν]
    (κ : Kernel (Block n) (Block n)) [IsMarkovKernel κ]
    {b : ℝ} (hb : 0 < b)
    (hν : HasFiniteSecondMoment ν)
    (hP : HasFiniteSecondMoment (ν.bind ⇑κ))
    (hEntropy : HasFiniteDifferentialEntropy (ν.bind ⇑κ))
    (hI : mutualInformation (ν.compProd κ) ≠ ∞) :
    (∀ᵐ q ∂ν, KL (centeredOutputKernel κ q) (isotropicGaussian 0 b) ≠ ∞) ∧
      Integrable (fun q => KLReal (centeredOutputKernel κ q) (isotropicGaussian 0 b)) ν := by
  let γ : Measure (Block n) := isotropicGaussian 0 b
  have hD : KL (ν.bind ⇑κ) γ ≠ ∞ :=
    (entropy_sub_isotropicGaussian (ν.bind ⇑κ) 0 hb hEntropy
      (ComponentIdentity.moment_cost_integrable _ hP 0)).1
  obtain ⟨hDae, hIntD, -⟩ := ComponentIdentity.common_reference_kl_identity ν κ γ hI hD
  have hPae : ∀ᵐ q ∂ν, HasFiniteSecondMoment (κ q) :=
    Measure.ae_integrable_of_integrable_comp hP
  have hEae : ∀ᵐ q ∂ν, HasFiniteDifferentialEntropy (κ q) := by
    filter_upwards [hPae, hDae] with q hPq hDq
    exact ComponentIdentity.finiteDifferentialEntropy_of_finiteKL_gaussian
      (κ q) hPq 0 hb hDq
  have hShift : ∀ᵐ q ∂ν,
      KL (centeredOutputKernel κ q) γ ≠ ∞ ∧
      KLReal (centeredOutputKernel κ q) γ =
        KLReal (κ q) γ +
          ((∫ y, ‖y - q‖ ^ 2 ∂κ q) - (∫ y, ‖y‖ ^ 2 ∂κ q)) / (2 * b) := by
    filter_upwards [hPae, hEae] with q hPq hEq
    have hFinQ := (entropy_sub_isotropicGaussian (κ q) q hb hEq
      (ComponentIdentity.moment_cost_integrable _ hPq q)).1
    have h0 := (entropy_sub_isotropicGaussian (κ q) 0 hb hEq
      (ComponentIdentity.moment_cost_integrable _ hPq 0)).2
    have hq := (entropy_sub_isotropicGaussian (κ q) q hb hEq
      (ComponentIdentity.moment_cost_integrable _ hPq q)).2
    simp only [sub_zero] at h0
    have hreal : KLReal (κ q) (isotropicGaussian q b) =
        KLReal (κ q) γ +
          ((∫ y, ‖y - q‖ ^ 2 ∂κ q) - (∫ y, ‖y‖ ^ 2 ∂κ q)) / (2 * b) := by
      dsimp only [γ]
      field_simp [hb.ne'] at h0 hq ⊢
      linarith
    refine ⟨?_, ?_⟩
    · rw [kl_centeredOutputKernel']
      exact hFinQ
    · rw [klReal_centeredOutputKernel]
      exact hreal
  have hJoint := compProd_residual_integrable_sq' ν κ hν hP
  have hCost : Integrable (fun q => ∫ y, ‖y - q‖ ^ 2 ∂κ q) ν := by
    have hh := (Measure.integrable_compProd_iff hJoint.aestronglyMeasurable).1 hJoint
    convert hh.2 using 1
    funext q
    apply integral_congr_ae
    filter_upwards with y
    exact (Real.norm_of_nonneg (sq_nonneg _)).symm
  have hCost0 : Integrable (fun q => ∫ y, ‖y‖ ^ 2 ∂κ q) ν := by
    simpa using ComponentIdentity.integrable_conditionalCost ν κ 0 hP
  refine ⟨hShift.mono fun _ h => h.1, ?_⟩
  exact (hIntD.add ((hCost.sub hCost0).div_const (2 * b))).congr
    (hShift.mono fun _ h => h.2.symm)


/-- Finiteness of the conditional MI in the centered posterior-triple chain. -/
theorem centerReplica_condMI_ne_top_of_intermediate
    {n : ℕ} (Q : Reproduction n) (ρ : Measure (Block n)) [IsProbabilityMeasure ρ]
    (hfinC : mutualInformation (intermediateJoint Q ρ) ≠ ∞) :
    GaussianZ.condMutualInformation Q.ν ((centerReplicaConditional Q ρ).compProd
      (intermediateResidualGivenCenterReplicaConditional Q ρ)) ≠ ∞ := by
  let r : Kernel (Block n) (Block n) := centerReplicaConditional Q ρ
  let a : Kernel (Block n × Block n) (Block n) :=
    intermediateResidualGivenCenterReplicaConditional Q ρ
  let B : Measure (Block n × Block n) := Q.ν.compProd r
  let K : Kernel (Block n) (Block n × Block n) := r.compProd a
  let Λ : Measure (Block n × (Block n × Block n)) := Q.ν.compProd K
  let T : Measure ((Block n × Block n) × Block n) := Λ.map
    (fun p : Block n × (Block n × Block n) => ((p.1, p.2.2), p.2.1))
  let jointMap : ReplicaState n → (Block n × Block n) × Block n :=
    fun p => ((p.1.1.1, p.2), intermediateResidual p)
  let sourceMap : ReplicaState n → Block n × (Block n × Block n) :=
    fun p => (p.1.1.1, (p.2, intermediateResidual p))
  have hjointMap : Measurable jointMap :=
    (measurable_fst.fst.fst.prodMk measurable_snd).prodMk measurable_intermediateResidual
  have hsourceMap : Measurable sourceMap :=
    measurable_fst.fst.fst.prodMk (measurable_snd.prodMk measurable_intermediateResidual)
  have hbase : B = centerReplicaJoint Q ρ := compProd_centerReplicaConditional Q ρ
  have hjoint : B.compProd a = (extendedJoint Q ρ).map jointMap :=
    compProd_intermediateResidualGivenCenterReplicaConditional Q ρ
  have hcan : Λ = (extendedJoint Q ρ).map sourceMap := by
    dsimp only [Λ, K, B]
    rw [← Measure.compProd_assoc', hjoint]
    dsimp only [sourceMap, jointMap]
    rw [Measure.map_map MeasurableEquiv.prodAssoc.measurable hjointMap]
    rfl
  have hTlaw : T = centeredPosteriorTriple Q ρ := by
    dsimp only [T]
    rw [hcan]
    unfold centeredPosteriorTriple
    dsimp only [sourceMap]
    rw [Measure.map_map (by fun_prop) hsourceMap]
    rfl
  have hchain := (canonical_chain_decompositions Q.ν r a).1
  change mutualInformation T = mutualInformation B +
    GaussianZ.condMutualInformation Q.ν K at hchain
  rw [hbase, hTlaw, centeredPosteriorTriple_information] at hchain
  have hsum : mutualInformation B + GaussianZ.condMutualInformation Q.ν K ≠ ∞ := by
    rw [hbase, ← hchain]
    exact hfinC
  exact (ENNReal.add_ne_top.mp hsum).2

/-- The exact joint Gaussian-reference guard in Lemma 13′ follows from actual
intermediate-output data.  No conditional-mean or separate component-KL
hypothesis is required. -/
theorem replica_jointKL_ne_top_of_actual_data
    {n : ℕ} (Q : Reproduction n) (ρ : Measure (Block n)) [IsProbabilityMeasure ρ]
    {b : ℝ} (hb : 0 < b)
    (hν : HasFiniteSecondMoment Q.ν)
    (hY : HasFiniteSecondMoment (Q.ν.bind ⇑Q.κ))
    (hρ : HasFiniteSecondMoment ρ)
    (hEntropy : HasFiniteDifferentialEntropy (Q.ν.bind ⇑(addIndependent Q.κ ρ)))
    (hfinC : mutualInformation (intermediateJoint Q ρ) ≠ ∞) :
    KL ((Q.ν.compProd (centerReplicaConditional Q ρ)).compProd
        (intermediateResidualGivenCenterReplicaConditional Q ρ))
      ((Q.ν.compProd (centerReplicaConditional Q ρ)).prod
        (isotropicGaussian 0 b)) ≠ ∞ := by
  let r : Kernel (Block n) (Block n) := centerReplicaConditional Q ρ
  let a : Kernel (Block n × Block n) (Block n) :=
    intermediateResidualGivenCenterReplicaConditional Q ρ
  let K : Kernel (Block n) (Block n × Block n) := r.compProd a
  let κT : Kernel (Block n) (Block n) := addIndependent Q.κ ρ
  have hT : HasFiniteSecondMoment (Q.ν.bind ⇑κT) := by
    have h := intermediateJoint_snd_finiteSecondMoment Q ρ hY hρ
    simpa only [κT, intermediateJoint, Measure.snd_compProd] using h
  have hI : mutualInformation (Q.ν.compProd κT) ≠ ∞ := by
    simpa only [κT, intermediateJoint] using hfinC
  have hComp := centeredOutput_gaussian_guards Q.ν κT hb hν hT hEntropy hI
  have hOutKernel : Kernel.snd K =ᵐ[Q.ν] centeredOutputKernel κT := by
    simpa only [K, r, a, κT] using snd_centerReplica_intermediateResidual Q ρ
  have hOutFin : ∀ᵐ q ∂Q.ν, KL ((K q).snd) (isotropicGaussian 0 b) ≠ ∞ := by
    filter_upwards [hOutKernel, hComp.1] with q hk hf
    change (K q).snd = centeredOutputKernel κT q at hk
    rw [hk]
    exact hf
  have hOutInt : Integrable (fun q => KLReal ((K q).snd) (isotropicGaussian 0 b)) Q.ν := by
    apply hComp.2.congr
    filter_upwards [hOutKernel] with q hk
    change (K q).snd = centeredOutputKernel κT q at hk
    exact congrArg (fun m : Measure (Block n) => KLReal m (isotropicGaussian 0 b)) hk.symm
  have hCMI : GaussianZ.condMutualInformation Q.ν K ≠ ∞ := by
    simpa only [K, r, a] using centerReplica_condMI_ne_top_of_intermediate Q ρ hfinC
  simpa only [r, a] using sequential_jointKL_ne_top_of_condMI_and_output
    Q.ν r a (isotropicGaussian 0 b) hCMI hOutFin hOutInt


/-- In the intended independent Gaussian-noise case, the joint KL guard needs
only original reproduction data.  Gaussian smoothing proves output entropy,
and data processing proves finite intermediate MI. -/
theorem replica_jointKL_ne_top_of_original_gaussian_noise
    {n : ℕ} (Q : Reproduction n) {N b : ℝ} (hN : 0 < N) (hb : 0 < b)
    (hν : HasFiniteSecondMoment Q.ν)
    (hY : HasFiniteSecondMoment (Q.ν.bind ⇑Q.κ))
    (hI : mutualInformation (Q.ν.compProd Q.κ) ≠ ∞) :
    KL ((Q.ν.compProd (centerReplicaConditional Q (isotropicGaussian 0 N))).compProd
        (intermediateResidualGivenCenterReplicaConditional Q (isotropicGaussian 0 N)))
      ((Q.ν.compProd (centerReplicaConditional Q (isotropicGaussian 0 N))).prod
        (isotropicGaussian 0 b)) ≠ ∞ := by
  let ρ : Measure (Block n) := isotropicGaussian 0 N
  have hρ : HasFiniteSecondMoment ρ := by
    dsimp only [ρ]
    exact isotropicGaussian_finiteSecondMoment 0 N
  have hfinC : mutualInformation (intermediateJoint Q ρ) ≠ ∞ := by
    apply ne_top_of_le_ne_top hI
    dsimp only [intermediateJoint, ρ]
    exact mutualInformation_addIndependent_le Q.ν Q.κ (isotropicGaussian 0 N)
  have hEntropy : HasFiniteDifferentialEntropy (Q.ν.bind ⇑(addIndependent Q.κ ρ)) := by
    rw [bind_addIndependent]
    dsimp only [ρ]
    exact Smoothing.independentSum_gaussian_finiteEntropy (Smoothing.gaussianDensityFormula n)
      (Q.ν.bind ⇑Q.κ) hY N hN
  simpa only [ρ] using replica_jointKL_ne_top_of_actual_data Q ρ hb hν hY hρ
    hEntropy hfinC


/-- End-to-end check: the Gaussian-noise form of Lemma 13′ no longer takes the
joint KL or intermediate MI as an assumption. -/
theorem refined_receiver_comparison_actual_of_original_gaussian_noise
    {n : ℕ} (Q : Reproduction n) (κLate : Kernel (Block n) (Block n))
    [IsMarkovKernel κLate] (ell N w θ δ A s : ℝ)
    (h : RefinedReplicaReceiverCertificate Q (isotropicGaussian 0 N) κLate ell N w θ δ)
    (hN : 0 < N)
    (hν : HasFiniteSecondMoment Q.ν)
    (hY : HasFiniteSecondMoment (Q.ν.bind ⇑Q.κ))
    (hI : mutualInformation (Q.ν.compProd Q.κ) ≠ ∞)
    (hAN : 0 < A + N) (hs : 0 ≤ s) (hsδ : s ≤ δ) :
    replicaError Q (isotropicGaussian 0 N) / 2 *
        refinedB ell N w A θ δ s (noiseRegressionParameter Q (isotropicGaussian 0 N)) ≤
      s * Q.averagedDiv (addIndependent Q.κ (isotropicGaussian 0 N)) (A + N) +
        Q.IQ (addIndependent Q.κ (isotropicGaussian 0 N)) - θ * Q.IQ Q.κ -
          δ * lateInformation Q κLate w := by
  have hρ : HasFiniteSecondMoment (isotropicGaussian (0 : Block n) N) :=
    isotropicGaussian_finiteSecondMoment 0 N
  have hfinC : mutualInformation (intermediateJoint Q (isotropicGaussian 0 N)) ≠ ∞ := by
    apply ne_top_of_le_ne_top hI
    exact mutualInformation_addIndependent_le Q.ν Q.κ (isotropicGaussian 0 N)
  have hKL := replica_jointKL_ne_top_of_original_gaussian_noise Q hN hAN hν hY hI
  exact refined_receiver_comparison_actual Q (isotropicGaussian 0 N) κLate ell N w θ δ A s
    h hν hY hρ hfinC hKL hAN hs hsδ


/-- Gibbs-attainment form: the original output's finite second moment is the
only external analytic input beyond the attained reproduction package. -/
theorem gibbs_replica_jointKL_ne_top_of_output_moment
    {n : ℕ} {P : Measure (Block n)} [IsProbabilityMeasure P] {ell : ℝ}
    (A : FirstReceiverGibbs P ell) {N b : ℝ} (hN : 0 < N) (hb : 0 < b)
    (hP : HasFiniteSecondMoment P) :
    KL ((A.gibbs.Q.ν.compProd
          (centerReplicaConditional A.gibbs.Q (isotropicGaussian 0 N))).compProd
        (intermediateResidualGivenCenterReplicaConditional A.gibbs.Q
          (isotropicGaussian 0 N)))
      ((A.gibbs.Q.ν.compProd
          (centerReplicaConditional A.gibbs.Q (isotropicGaussian 0 N))).prod
        (isotropicGaussian 0 b)) ≠ ∞ := by
  have hY : HasFiniteSecondMoment (A.gibbs.Q.ν.bind ⇑A.gibbs.Q.κ) := by
    rw [A.gibbs.marginal]
    exact hP
  exact replica_jointKL_ne_top_of_original_gaussian_noise A.gibbs.Q hN hb
    A.gibbs.finitePower hY A.gibbs.finiteMI

end GaussianZ.PosteriorReplica

#print axioms GaussianZ.PosteriorReplica.kl_centeredOutputKernel'
#print axioms GaussianZ.PosteriorReplica.jointKL_ne_top_of_condMI_and_output
#print axioms GaussianZ.PosteriorReplica.sequential_jointKL_ne_top_of_condMI_and_output
#print axioms GaussianZ.PosteriorReplica.snd_centerReplica_intermediateResidual
#print axioms GaussianZ.PosteriorReplica.compProd_residual_integrable_sq'
#print axioms GaussianZ.PosteriorReplica.centeredOutput_gaussian_guards
#print axioms GaussianZ.PosteriorReplica.centerReplica_condMI_ne_top_of_intermediate
#print axioms GaussianZ.PosteriorReplica.replica_jointKL_ne_top_of_actual_data
#print axioms GaussianZ.PosteriorReplica.replica_jointKL_ne_top_of_original_gaussian_noise
#print axioms GaussianZ.PosteriorReplica.refined_receiver_comparison_actual_of_original_gaussian_noise
#print axioms GaussianZ.PosteriorReplica.gibbs_replica_jointKL_ne_top_of_output_moment
