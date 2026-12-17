import GaussianZ.PosteriorReplica
import GaussianZ.V11.ComponentIdentity
import GaussianZ.ResidualMeanKL
import GaussianZ.RegularChannel

noncomputable section

namespace GaussianZ.PosteriorReplica

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal RealInnerProductSpace
open GaussianZ GaussianZ.V11

variable {n : ℕ}

/-- Integrable facts on the original center marginal pull back to the actual
center-replica joint. -/
lemma ae_centerReplicaJoint_fst {Q : Reproduction n} {ρ : Measure (Block n)}
    [IsProbabilityMeasure ρ] {p : Block n → Prop} (h : ∀ᵐ q ∂Q.ν, p q) :
    ∀ᵐ x ∂centerReplicaJoint Q ρ, p x.1 := by
  rw [← centerReplicaJoint_fst Q ρ] at h
  exact ae_of_ae_map measurable_fst.aemeasurable h

/-- The exact averaged mean shift on the actual late law.  The only Gaussian
mean-shift expansion is at fixed `(Q,J)`; no conditional mean of `Q` given
`J` is asserted. -/
theorem lateJoint_gaussian_mean_shift
    (Q : Reproduction n) (ρ : Measure (Block n)) [IsProbabilityMeasure ρ]
    (κ : Kernel (Block n) (Block n)) [IsMarkovKernel κ] {w : ℝ} (hw : 0 < w)
    (hPower : HasFiniteSecondMoment Q.ν)
    (hLate : HasFiniteSecondMoment (Q.ν.bind ⇑κ))
    (hEntropy : HasFiniteDifferentialEntropy (Q.ν.bind ⇑κ))
    (hInfo : mutualInformation (Q.ν.compProd κ) ≠ ⊤)
    (hMean : ∀ᵐ q ∂Q.ν, mean (κ q) = q)
    (hError : Integrable (fun p : ReplicaState n ↦ ‖p.2-p.1.1.1‖^2)
      (extendedJoint Q ρ)) :
    (∀ᵐ x ∂centerReplicaJoint Q ρ,
      KL (κ x.1) (isotropicGaussian x.2 w) ≠ ⊤) ∧
    Integrable (fun x : Block n × Block n ↦
      KLReal (κ x.1) (isotropicGaussian x.2 w)) (centerReplicaJoint Q ρ) ∧
    (∫ x, KLReal (κ x.1) (isotropicGaussian x.2 w)
        ∂centerReplicaJoint Q ρ) =
      Q.averagedDiv κ w + replicaError Q ρ / (2*w) := by
  let η := centerReplicaJoint Q ρ
  have hCI := ComponentIdentity.component_identity Q.ν κ hPower hLate hEntropy hInfo hMean w hw
  have hMoment : ∀ᵐ q ∂Q.ν, HasFiniteSecondMoment (κ q) := by
    exact Measure.ae_integrable_of_integrable_comp hLate
  have hError' : Integrable (fun x : Block n × Block n ↦ ‖x.1-x.2‖^2) η := by
    have hi := integrable_map_measure (μ := extendedJoint Q ρ)
      (f := fun p : ReplicaState n ↦ (p.1.1.1, p.2))
      (g := fun x : Block n × Block n ↦ ‖x.1-x.2‖^2)
      (by fun_prop) (by fun_prop)
    apply hi.mpr
    simpa only [Function.comp_def, centerReplicaJoint, norm_sub_rev] using hError
  have hErrorMean : Integrable (fun x : Block n × Block n ↦ ‖x.1-x.2‖^2/(2*w)) η :=
    hError'.div_const _
  have hAvg : Integrable (fun x : Block n × Block n ↦
      KLReal (κ x.1) (isotropicGaussian x.1 w)) η := by
    have hmap : η.map Prod.fst = Q.ν := centerReplicaJoint_fst Q ρ
    have hm : AEStronglyMeasurable (fun q ↦ KLReal (κ q) (isotropicGaussian q w))
        (η.map Prod.fst) := by
      rw [hmap]
      exact hCI.2.2.1.aestronglyMeasurable
    exact (integrable_map_measure hm measurable_fst.aemeasurable).mp (hmap.symm ▸ hCI.2.2.1)
  have hMean' : ∀ᵐ x ∂η, mean (κ x.1) = x.1 :=
    ae_centerReplicaJoint_fst hMean
  have hMoment' : ∀ᵐ x ∂η, HasFiniteSecondMoment (κ x.1) :=
    ae_centerReplicaJoint_fst hMoment
  have hEntropy' : ∀ᵐ x ∂η, HasFiniteDifferentialEntropy (κ x.1) :=
    ae_centerReplicaJoint_fst hCI.1.1
  have hShift : ∀ᵐ x ∂η,
      KL (κ x.1) (isotropicGaussian x.2 w) ≠ ⊤ ∧
      KLReal (κ x.1) (isotropicGaussian x.2 w) =
        KLReal (κ x.1) (isotropicGaussian x.1 w) + ‖x.1-x.2‖^2/(2*w) := by
    filter_upwards [hMean', hMoment', hEntropy'] with x hm hsec hent
    obtain ⟨hfin, _, heq⟩ := gaussian_reference_mean_shift (κ x.1) x.2 x.1 hw hsec hent hm
    exact ⟨hfin, heq⟩
  refine ⟨hShift.mono fun _ h ↦ h.1, ?_, ?_⟩
  · exact (hAvg.add hErrorMean).congr (hShift.mono fun _ h ↦ h.2.symm)
  · calc
      _ = ∫ x, (KLReal (κ x.1) (isotropicGaussian x.1 w) +
          ‖x.1-x.2‖^2/(2*w)) ∂η := integral_congr_ae (hShift.mono fun _ h ↦ h.2)
      _ = (∫ x, KLReal (κ x.1) (isotropicGaussian x.1 w) ∂η) +
          ∫ x, ‖x.1-x.2‖^2/(2*w) ∂η := integral_add hAvg hErrorMean
      _ = Q.averagedDiv κ w + replicaError Q ρ/(2*w) := by
        have hfst : (∫ x, KLReal (κ x.1) (isotropicGaussian x.1 w) ∂η) =
            Q.averagedDiv κ w := by
          have hmap : η.map Prod.fst = Q.ν := centerReplicaJoint_fst Q ρ
          have hm : AEStronglyMeasurable (fun q ↦ KLReal (κ q) (isotropicGaussian q w))
              (η.map Prod.fst) := by rw [hmap]; exact hCI.2.2.1.aestronglyMeasurable
          have hi := integral_map measurable_fst.aemeasurable hm
          rw [hmap] at hi
          exact hi.symm
        have herr : (∫ x : Block n × Block n, ‖x.1-x.2‖^2 ∂η) = replicaError Q ρ := by
          dsimp only [η]
          unfold replicaError centerReplicaJoint
          rw [integral_map (by fun_prop) (by fun_prop)]
          apply integral_congr_ae
          filter_upwards [] with p
          rw [norm_sub_rev]
        rw [hfst, integral_div, herr]

section KernelDecomposition

open GaussianZ

variable {U : Type*} [MeasurableSpace U]
variable [MeasurableSpace.CountableOrCountablyGenerated U (Block n)]
variable [StandardBorelSpace (Block n)] [Nonempty (Block n)]

/-- A joint fiber KL against an independent output reference is exactly the
sum of fiber mutual information and output-marginal KL.  The averaged form
uses the actual regular conditional mutual information, with all finiteness
obligations derived from the integrable joint fiber KL. -/
theorem jointKL_eq_condMI_add_output
    (μ : Measure U) [IsProbabilityMeasure μ]
    (r : Kernel U (Block n)) [IsMarkovKernel r]
    (κ : Kernel (U × Block n) (Block n)) [IsMarkovKernel κ]
    (γ : Kernel U (Block n)) [IsMarkovKernel γ]
    (hFin : ∀ᵐ u ∂μ, KL ((r.compProd κ) u) ((r u).prod (γ u)) ≠ ∞)
    (hInt : Integrable (fun u ↦ KLReal ((r.compProd κ) u) ((r u).prod (γ u))) μ) :
    GaussianZ.condMutualInformation μ (r.compProd κ) ≠ ∞ ∧
    Integrable (fun u ↦ KLReal ((r.compProd κ) u).snd (γ u)) μ ∧
    KLReal (μ.compProd (r.compProd κ)) (μ.compProd (r ×ₖ γ)) =
      (GaussianZ.condMutualInformation μ (r.compProd κ)).toReal +
        ∫ u, KLReal ((r.compProd κ) u).snd (γ u) ∂μ := by
  let K := r.compProd κ
  have hRef : ∀ u, (r ×ₖ γ) u = (r u).prod (γ u) := fun u ↦ Kernel.prod_apply r γ u
  have hFiber : ∀ᵐ u ∂μ,
      KLReal (K u) ((r u).prod (γ u)) =
        (GaussianZ.jointMutualInformation (K u)).toReal +
          KLReal (K u).snd (γ u) := by
    filter_upwards [hFin] with u hu
    change KL (K u) ((r u).prod (γ u)) ≠ ∞ at hu
    have hchain := V11.RelativeEntropy.klDiv_joint_prod_marginal (K u) (γ u)
    have hfirst : (K u).fst = r u := by
      change (K u).map Prod.fst = r u
      rw [← Kernel.fst_apply]
      change (Kernel.fst K) u = r u
      rw [show Kernel.fst K = r from Kernel.fst_compProd r κ]
    rw [← hfirst] at hu
    change klDiv (K u) ((K u).fst.prod (γ u)) ≠ ∞ at hu
    rw [hchain] at hu
    have hchainFin := ENNReal.add_ne_top.mp hu
    change (klDiv (K u) ((r u).prod (γ u))).toReal = _
    rw [← hfirst, hchain, ENNReal.toReal_add hchainFin.1 hchainFin.2]
    rfl
  have hJointMeas : AEMeasurable (fun u ↦ GaussianZ.jointMutualInformation (K u)) μ := by
    have hm := V11.RelativeEntropy.measurable_klDiv_kernel K (GaussianZ.conditionalProduct K)
    apply hm.aemeasurable.congr
    filter_upwards [] with u
    unfold GaussianZ.jointMutualInformation
    rw [GaussianZ.conditionalProduct_apply]
  have hOutMeas : AEMeasurable (fun u ↦ KL (K u).snd (γ u)) μ := by
    have hm := V11.RelativeEntropy.measurable_klDiv_kernel (Kernel.snd K) γ
    apply hm.aemeasurable.congr
    filter_upwards [] with u
    rfl
  have hJointInt : Integrable (fun u ↦ (GaussianZ.jointMutualInformation (K u)).toReal) μ := by
    apply Integrable.mono hInt hJointMeas.ennreal_toReal.aestronglyMeasurable
    filter_upwards [hFiber] with u hu
    change (KL (K u) ((r u).prod (γ u))).toReal = _ at hu
    change ‖(GaussianZ.jointMutualInformation (K u)).toReal‖ ≤
      ‖(KL (K u) ((r u).prod (γ u))).toReal‖
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg,
      Real.norm_of_nonneg ENNReal.toReal_nonneg, hu]
    exact le_add_of_nonneg_right ENNReal.toReal_nonneg
  have hOutInt : Integrable (fun u ↦ KLReal (K u).snd (γ u)) μ := by
    apply Integrable.mono hInt hOutMeas.ennreal_toReal.aestronglyMeasurable
    filter_upwards [hFiber] with u hu
    change (KL (K u) ((r u).prod (γ u))).toReal = _ at hu
    change ‖(KL (K u).snd (γ u)).toReal‖ ≤
      ‖(KL (K u) ((r u).prod (γ u))).toReal‖
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg,
      Real.norm_of_nonneg ENNReal.toReal_nonneg, hu]
    exact le_add_of_nonneg_left ENNReal.toReal_nonneg
  have hJointNe : ∀ᵐ u ∂μ, GaussianZ.jointMutualInformation (K u) ≠ ∞ := by
    filter_upwards [hFin] with u hu
    change KL (K u) ((r u).prod (γ u)) ≠ ∞ at hu
    have hchain := V11.RelativeEntropy.klDiv_joint_prod_marginal (K u) (γ u)
    have hfirst : (K u).fst = r u := by
      change (K u).map Prod.fst = r u
      rw [← Kernel.fst_apply]
      change (Kernel.fst K) u = r u
      rw [show Kernel.fst K = r from Kernel.fst_compProd r κ]
    rw [← hfirst] at hu
    change klDiv (K u) ((K u).fst.prod (γ u)) ≠ ∞ at hu
    rw [hchain] at hu
    exact (ENNReal.add_ne_top.mp hu).1
  have hAC : μ.compProd K ≪ μ.compProd (GaussianZ.conditionalProduct K) := by
    apply Measure.absolutelyContinuous_compProd_right_iff.mpr
    filter_upwards [hJointNe] with u hu
    change K u ≪ (GaussianZ.conditionalProduct K) u
    rw [GaussianZ.conditionalProduct_apply]
    exact (klDiv_ne_top_iff.mp hu).1
  have hAvg := GaussianZ.condMutualInformation_eq_averaged μ K hAC
  have hJointNeLintegral : (∫⁻ u, GaussianZ.jointMutualInformation (K u) ∂μ) ≠ ∞ := by
    have hOfReal : (fun u ↦ GaussianZ.jointMutualInformation (K u)) =ᵐ[μ]
        fun u ↦ ENNReal.ofReal (GaussianZ.jointMutualInformation (K u)).toReal :=
      hJointNe.mono fun _ hu ↦ (ENNReal.ofReal_toReal hu).symm
    rw [lintegral_congr_ae hOfReal,
      ← ofReal_integral_eq_lintegral_ofReal hJointInt
        (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)]
    exact ENNReal.ofReal_ne_top
  have hCne : GaussianZ.condMutualInformation μ K ≠ ∞ := by
    rw [hAvg]
    exact hJointNeLintegral
  have hCreal : (GaussianZ.condMutualInformation μ K).toReal =
      ∫ u, (GaussianZ.jointMutualInformation (K u)).toReal ∂μ := by
    rw [hAvg]
    exact (integral_toReal hJointMeas (hJointNe.mono fun _ hu ↦ hu.lt_top)).symm
  obtain ⟨hTotalNe, hTotal⟩ := V11.klDiv_compProd_same_left_of_integrable
    μ K (r ×ₖ γ) (by simpa only [hRef] using hFin) (by simpa only [hRef] using hInt)
  refine ⟨hCne, hOutInt, ?_⟩
  calc
    _ = ∫ u, KLReal (K u) ((r u).prod (γ u)) ∂μ := by simpa only [hRef] using hTotal
    _ = ∫ u, ((GaussianZ.jointMutualInformation (K u)).toReal +
        KLReal (K u).snd (γ u)) ∂μ := integral_congr_ae hFiber
    _ = (∫ u, (GaussianZ.jointMutualInformation (K u)).toReal ∂μ) +
        ∫ u, KLReal (K u).snd (γ u) ∂μ := integral_add hJointInt hOutInt
    _ = _ := by rw [← hCreal]

end KernelDecomposition


section TripleChain

open GaussianZ

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- Put the private coordinate after the two coordinates used for the chain. -/
def tripleConditional : ((X × Z) × Y) ≃ᵐ (X × (Y × Z)) :=
  MeasurableEquiv.prodAssoc.trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl X) MeasurableEquiv.prodComm)

/-- The same rearrangement, with `X` and the private coordinate joined for an
unconditional mutual information. -/
def triplePublic : ((X × Z) × Y) ≃ᵐ ((X × Y) × Z) :=
  tripleConditional.trans MeasurableEquiv.prodAssoc.symm

/-- Reassociation of a sequential law against a kernel ignoring the public
coordinate gives precisely the product kernel used in conditional MI. -/
theorem map_compProd_compProd_prodMkRight_conditional
    (μ : Measure X) [SFinite μ]
    (s : Kernel X Z) [IsMarkovKernel s]
    (r : Kernel X Y) [IsMarkovKernel r] :
    ((μ.compProd s).compProd (r.prodMkRight Z)).map tripleConditional =
      μ.compProd (r ×ₖ s) := by
  change (((μ.compProd s).compProd (r.prodMkRight Z)).map
    (Prod.map id Prod.swap ∘ MeasurableEquiv.prodAssoc)) = _
  rw [← Measure.map_map (by fun_prop) MeasurableEquiv.prodAssoc.measurable,
    Measure.compProd_assoc']
  rw [← Measure.compProd_map measurable_swap]
  rw [GaussianZ.RegularChannel.compProd_prodMkRight_eq_prod,
    Kernel.map_prod_swap]

/-- The corresponding unconditional product reference. -/
theorem map_prod_compProd_prodMkRight_public
    (μ : Measure X) [SFinite μ] (ζ : Measure Z) [IsProbabilityMeasure ζ]
    (r : Kernel X Y) [IsMarkovKernel r] :
    ((μ.prod ζ).compProd (r.prodMkRight Z)).map triplePublic =
      (μ.compProd r).prod ζ := by
  rw [← Measure.compProd_const]
  change (((μ.compProd (Kernel.const X ζ)).compProd (r.prodMkRight Z)).map
    (MeasurableEquiv.prodAssoc.symm ∘ tripleConditional)) = _
  rw [← Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable (by fun_prop),
    map_compProd_compProd_prodMkRight_conditional]
  rw [← GaussianZ.RegularChannel.compProd_prodMkRight_eq_prod r (Kernel.const X ζ)]
  rw [Measure.compProd_assoc, ← Measure.compProd_const]
  rfl

/-- `((X,Z),Y)` and `(X,(Y,Z))` coordinatizations of an actual conditional
product reference. -/
theorem conditionalProduct_ref_map
    (μ : Measure X) [SFinite μ]
    (s : Kernel X Z) [IsMarkovKernel s]
    (r : Kernel X Y) [IsMarkovKernel r] :
    ((μ.compProd s).compProd (r.prodMkRight Z)).map tripleConditional =
      μ.compProd (r ×ₖ s) :=
  map_compProd_compProd_prodMkRight_conditional μ s r

/-- First conditional marginal of a genuine regular pair disintegration. -/
lemma condDistrib_fst_pair
    {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Y] [Nonempty Y] [StandardBorelSpace Z] [Nonempty Z]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (U : Ω → X) (V : Ω → Y) (W : Ω → Z)
    (hU : Measurable U) (hV : Measurable V) (hW : Measurable W) :
    Kernel.fst (condDistrib (fun ω ↦ (V ω, W ω)) U ν) =ᵐ[ν.map U]
      condDistrib V U ν := by
  apply Kernel.ae_eq_of_compProd_eq
  calc
    (ν.map U).compProd (Kernel.fst (condDistrib (fun ω ↦ (V ω, W ω)) U ν)) =
        ((ν.map U).compProd (condDistrib (fun ω ↦ (V ω, W ω)) U ν)).map
          (Prod.map id Prod.fst) := by
            rw [Kernel.fst_eq, Measure.compProd_map measurable_fst]
    _ = (ν.map (fun ω ↦ (U ω, (V ω, W ω)))).map (Prod.map id Prod.fst) := by
      rw [compProd_map_condDistrib hU.aemeasurable (hV.prodMk hW).aemeasurable]
    _ = ν.map (fun ω ↦ (U ω, V ω)) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    _ = (ν.map U).compProd (condDistrib V U ν) :=
      (compProd_map_condDistrib hU.aemeasurable hV.aemeasurable).symm

/-- Second conditional marginal of a genuine regular pair disintegration. -/
lemma condDistrib_snd_pair
    {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Y] [Nonempty Y] [StandardBorelSpace Z] [Nonempty Z]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (U : Ω → X) (V : Ω → Y) (W : Ω → Z)
    (hU : Measurable U) (hV : Measurable V) (hW : Measurable W) :
    Kernel.snd (condDistrib (fun ω ↦ (V ω, W ω)) U ν) =ᵐ[ν.map U]
      condDistrib W U ν := by
  apply Kernel.ae_eq_of_compProd_eq
  calc
    (ν.map U).compProd (Kernel.snd (condDistrib (fun ω ↦ (V ω, W ω)) U ν)) =
        ((ν.map U).compProd (condDistrib (fun ω ↦ (V ω, W ω)) U ν)).map
          (Prod.map id Prod.snd) := by
            rw [Kernel.snd_eq, Measure.compProd_map measurable_snd]
    _ = (ν.map (fun ω ↦ (U ω, (V ω, W ω)))).map (Prod.map id Prod.snd) := by
      rw [compProd_map_condDistrib hU.aemeasurable (hV.prodMk hW).aemeasurable]
    _ = ν.map (fun ω ↦ (U ω, W ω)) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    _ = (ν.map U).compProd (condDistrib W U ν) :=
      (compProd_map_condDistrib hU.aemeasurable hW.aemeasurable).symm

/-- Exact mutual-information chain rule on the actual measure, retaining
infinite values. -/
theorem mutualInformation_chain
    {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Y] [Nonempty Y] [StandardBorelSpace Z] [Nonempty Z]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (U : Ω → X) (V : Ω → Y) (W : Ω → Z)
    (hU : Measurable U) (hV : Measurable V) (hW : Measurable W) :
    mutualInformation (ν.map (fun ω ↦ ((U ω, V ω), W ω))) =
      mutualInformation (ν.map (fun ω ↦ (U ω, W ω))) +
        GaussianZ.condMutualInformation (ν.map U)
          (condDistrib (fun ω ↦ (V ω, W ω)) U ν) := by
  let r : Kernel X Y := condDistrib V U ν
  let s : Kernel X Z := condDistrib W U ν
  let K : Kernel X (Y × Z) := condDistrib (fun ω ↦ (V ω, W ω)) U ν
  let A : Measure (X × Z) := ν.map (fun ω ↦ (U ω, W ω))
  let k : Kernel (X × Z) Y := condDistrib V (fun ω ↦ (U ω, W ω)) ν
  let P : Measure ((X × Z) × Y) := ν.map (fun p ↦ ((U p, W p), V p))
  let ref : Kernel (X × Z) Y := r.prodMkRight Z
  let R : Measure ((X × Z) × Y) := ((ν.map U).prod (ν.map W)).compProd ref
  have hPdis : A.compProd k = P := compProd_map_condDistrib (by fun_prop) hV.aemeasurable
  have hchain : KL P R = KL A ((ν.map U).prod (ν.map W)) +
      KL P (A.compProd ref) := by
    rw [← hPdis]
    exact klDiv_compProd_eq_add A ((ν.map U).prod (ν.map W)) k ref
  have hPpublic : P.map triplePublic = ν.map (fun p ↦ ((U p, V p), W p)) := by
    dsimp only [P]
    change (ν.map (fun p ↦ ((U p, W p), V p))).map
      (fun p : ((X × Z) × Y) ↦ ((p.1.1, p.2), p.1.2)) = _
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have hRpublic : R.map triplePublic = (ν.map (fun p ↦ (U p, V p))).prod (ν.map W) := by
    dsimp only [R, ref]
    rw [map_prod_compProd_prodMkRight_public]
    change ((ν.map U).compProd (condDistrib V U ν)).prod (ν.map W) = _
    rw [compProd_map_condDistrib hU.aemeasurable hV.aemeasurable]
  have hLeft : KL P R = mutualInformation (ν.map (fun p ↦ ((U p, V p), W p))) := by
    change klDiv P R = _
    rw [← V11.RelativeEntropy.klDiv_map_equiv P R triplePublic]
    rw [hPpublic, hRpublic, mutualInformation]
    have hfst : (ν.map (fun p ↦ ((U p, V p), W p))).fst = ν.map (fun p ↦ (U p, V p)) :=
      Measure.fst_map_prodMk₀ (hU.prodMk hV).aemeasurable hW.aemeasurable
    have hsnd : (ν.map (fun p ↦ ((U p, V p), W p))).snd = ν.map W :=
      Measure.snd_map_prodMk₀ (hU.prodMk hV).aemeasurable hW.aemeasurable
    change (ν.map (fun p ↦ ((U p, V p), W p))).map Prod.fst =
      ν.map (fun p ↦ (U p, V p)) at hfst
    change (ν.map (fun p ↦ ((U p, V p), W p))).map Prod.snd = ν.map W at hsnd
    rw [hfst, hsnd]
  have hPcond : P.map tripleConditional = ν.map (fun p ↦ (U p, (V p, W p))) := by
    dsimp only [P]
    change (ν.map (fun p ↦ ((U p, W p), V p))).map
      (fun p : ((X × Z) × Y) ↦ (p.1.1, (p.2, p.1.2))) = _
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have hA : A = (ν.map U).compProd s := by
    dsimp only [A, s]
    exact (compProd_map_condDistrib hU.aemeasurable hW.aemeasurable).symm
  have hRcond : (A.compProd ref).map tripleConditional = (ν.map U).compProd (r ×ₖ s) := by
    rw [hA]
    exact map_compProd_compProd_prodMkRight_conditional (ν.map U) s r
  have hprod : GaussianZ.conditionalProduct K =ᵐ[ν.map U] r ×ₖ s := by
    have hfst : Kernel.fst K =ᵐ[ν.map U] r := condDistrib_fst_pair ν U V W hU hV hW
    have hsnd : Kernel.snd K =ᵐ[ν.map U] s := condDistrib_snd_pair ν U V W hU hV hW
    filter_upwards [hfst, hsnd] with x hx hy
    change (Kernel.fst K ×ₖ Kernel.snd K) x = (r ×ₖ s) x
    rw [Kernel.prod_apply, Kernel.prod_apply, hx, hy]
  have hSecond : KL P (A.compProd ref) = GaussianZ.condMutualInformation (ν.map U) K := by
    change klDiv P (A.compProd ref) = _
    rw [← V11.RelativeEntropy.klDiv_map_equiv P (A.compProd ref) tripleConditional]
    rw [hPcond, hRcond, GaussianZ.condMutualInformation,
      compProd_map_condDistrib hU.aemeasurable (hV.prodMk hW).aemeasurable]
    exact congrArg (klDiv (ν.map (fun p ↦ (U p, (V p, W p)))))
      (Measure.compProd_congr hprod).symm
  have hBase : KL A ((ν.map U).prod (ν.map W)) =
      mutualInformation (ν.map (fun p ↦ (U p, W p))) := by
    dsimp only [A]
    rw [mutualInformation]
    have hfst : (ν.map (fun p ↦ (U p, W p))).fst = ν.map U :=
      Measure.fst_map_prodMk₀ hU.aemeasurable hW.aemeasurable
    have hsnd : (ν.map (fun p ↦ (U p, W p))).snd = ν.map W :=
      Measure.snd_map_prodMk₀ hU.aemeasurable hW.aemeasurable
    change (ν.map (fun p ↦ (U p, W p))).map Prod.fst = ν.map U at hfst
    change (ν.map (fun p ↦ (U p, W p))).map Prod.snd = ν.map W at hsnd
    rw [hfst, hsnd]
  rw [← hLeft, ← hBase, ← hSecond]
  exact hchain

end TripleChain


end GaussianZ.PosteriorReplica

namespace GaussianZ.PosteriorReplica

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal RealInnerProductSpace
open GaussianZ GaussianZ.V11

/-- Component KL guards disintegrate to the joint-fiber guards used in the
conditional decomposition.  The real-valued fiber identity is retained so
that the global joint KL can also be identified with the component average. -/
theorem jointKL_guards_of_components
    {U X Y : Type*} [MeasurableSpace U] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace.CountableOrCountablyGenerated U (X × Y)]
    [MeasurableSpace.CountableOrCountablyGenerated U X]
    [MeasurableSpace.CountableOrCountablyGenerated X Y]
    [StandardBorelSpace X] [Nonempty X]
    (μ : Measure U) [IsProbabilityMeasure μ]
    (r : Kernel U X) [IsMarkovKernel r]
    (k : Kernel (U × X) Y) [IsMarkovKernel k]
    (γ : Kernel U Y) [IsMarkovKernel γ]
    (hFin : ∀ᵐ p ∂μ.compProd r, KL (k p) (γ p.1) ≠ ∞)
    (hInt : Integrable (fun p ↦ KLReal (k p) (γ p.1)) (μ.compProd r)) :
    (∀ᵐ u ∂μ, KL ((r.compProd k) u) ((r u).prod (γ u)) ≠ ∞) ∧
    Integrable (fun u ↦ KLReal ((r.compProd k) u) ((r u).prod (γ u))) μ ∧
    KLReal (μ.compProd (r.compProd k)) (μ.compProd (r ×ₖ γ)) =
      ∫ p, KLReal (k p) (γ p.1) ∂μ.compProd r := by
  let D : U × X → ℝ := fun p ↦ KLReal (k p) (γ p.1)
  have hDis := (Measure.integrable_compProd_iff hInt.aestronglyMeasurable).1 hInt
  have hFinFiber : ∀ᵐ u ∂μ, ∀ᵐ x ∂r u, KL (k (u,x)) (γ u) ≠ ∞ :=
    Measure.ae_ae_of_ae_compProd hFin
  have hPoint : ∀ᵐ u ∂μ,
      KL ((r.compProd k) u) ((r u).prod (γ u)) ≠ ∞ ∧
      KLReal ((r.compProd k) u) ((r u).prod (γ u)) = ∫ x, D (u,x) ∂r u := by
    filter_upwards [hFinFiber, hDis.1] with u hu hui
    have hdc := V11.klDiv_compProd_same_left_of_integrable (r u)
      (Kernel.sectR k u) (Kernel.const X (γ u))
      (by simpa only [Kernel.sectR_apply, Kernel.const_apply] using hu)
      (by simpa only [D, Kernel.sectR_apply, Kernel.const_apply] using hui)
    rw [Kernel.compProd_apply_eq_compProd_sectR]
    rw [Measure.compProd_const] at hdc
    simpa only [D, Kernel.sectR_apply, Kernel.const_apply] using hdc
  have hMeas : AEMeasurable (fun u ↦ KL ((r.compProd k) u) ((r u).prod (γ u))) μ := by
    have hm := V11.RelativeEntropy.measurable_klDiv_kernel (r.compProd k) (r ×ₖ γ)
    apply hm.aemeasurable.congr
    filter_upwards [] with u
    rw [Kernel.prod_apply]
  have hAvgInt : Integrable (fun u ↦ ∫ x, D (u,x) ∂r u) μ := by
    have hnonneg : ∀ p, 0 ≤ D p := fun _ ↦ ENNReal.toReal_nonneg
    simpa only [D, Real.norm_of_nonneg (hnonneg _)] using hDis.2
  have hJointInt : Integrable (fun u ↦ KLReal ((r.compProd k) u) ((r u).prod (γ u))) μ :=
    hAvgInt.congr (hPoint.mono fun _ h ↦ h.2.symm)
  refine ⟨hPoint.mono fun _ h ↦ h.1, hJointInt, ?_⟩
  obtain ⟨_, htotal⟩ := V11.klDiv_compProd_same_left_of_integrable μ (r.compProd k)
    (r ×ₖ γ) (by simpa only [Kernel.prod_apply] using hPoint.mono fun _ h ↦ h.1)
    (by simpa only [Kernel.prod_apply] using hJointInt)
  rw [htotal, Measure.integral_compProd hInt]
  apply integral_congr_ae
  filter_upwards [hPoint] with u hu
  simpa only [Kernel.prod_apply, D] using hu.2

end GaussianZ.PosteriorReplica

namespace GaussianZ.PosteriorReplica

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal RealInnerProductSpace
open GaussianZ GaussianZ.V11

/-- Conditional mutual information only depends on the almost-everywhere
kernel, including its conditional-product reference. -/
lemma condMutualInformation_congr
    {U X Y : Type*} [MeasurableSpace U] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure U) (K L : Kernel U (X × Y)) [IsMarkovKernel K] [IsMarkovKernel L]
    (h : K =ᵐ[μ] L) :
    GaussianZ.condMutualInformation μ K = GaussianZ.condMutualInformation μ L := by
  have hp : GaussianZ.conditionalProduct K =ᵐ[μ] GaussianZ.conditionalProduct L := by
    filter_upwards [h] with u hu
    rw [GaussianZ.conditionalProduct_apply, GaussianZ.conditionalProduct_apply, hu]
  unfold GaussianZ.condMutualInformation
  rw [Measure.compProd_congr h, Measure.compProd_congr hp]

/-- Conditional mutual information is symmetric in its two conditioned
coordinates. -/
lemma condMutualInformation_swap
    {U X Y : Type*} [MeasurableSpace U] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure U) [IsProbabilityMeasure μ]
    (K : Kernel U (X × Y)) [IsMarkovKernel K] :
    GaussianZ.condMutualInformation μ (K.map Prod.swap) =
      GaussianZ.condMutualInformation μ K := by
  have hp : GaussianZ.conditionalProduct (K.map Prod.swap) =
      (GaussianZ.conditionalProduct K).map Prod.swap := by
    ext u
    simp only [GaussianZ.conditionalProduct_apply, Kernel.map_apply _ measurable_swap,
      Measure.map_map measurable_fst measurable_swap,
      Measure.map_map measurable_snd measurable_swap, Measure.prod_swap]
    rfl
  unfold GaussianZ.condMutualInformation
  rw [hp, Measure.compProd_map measurable_swap, Measure.compProd_map measurable_swap]
  exact V11.RelativeEntropy.klDiv_map_equiv _ _
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl U) MeasurableEquiv.prodComm)

/-- Swapping the two output coordinates commutes with genuine regular
conditional distributions, almost everywhere under the conditioning law. -/
lemma condDistrib_swap_pair
    {Ω U X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace U]
    [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Y] [Nonempty Y]
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (u : Ω → U) (v : Ω → X) (w : Ω → Y)
    (hu : Measurable u) (hv : Measurable v) (hw : Measurable w) :
    condDistrib (fun p ↦ (w p, v p)) u ν =ᵐ[ν.map u]
      (condDistrib (fun p ↦ (v p, w p)) u ν).map Prod.swap := by
  apply Kernel.ae_eq_of_compProd_eq
  calc
    (ν.map u).compProd (condDistrib (fun p ↦ (w p, v p)) u ν) =
        ν.map (fun p ↦ (u p, (w p, v p))) :=
      compProd_map_condDistrib hu.aemeasurable (hw.prodMk hv).aemeasurable
    _ = (ν.map (fun p ↦ (u p, (v p, w p)))).map (Prod.map id Prod.swap) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    _ = ((ν.map u).compProd (condDistrib (fun p ↦ (v p, w p)) u ν)).map
        (Prod.map id Prod.swap) := by
      rw [compProd_map_condDistrib hu.aemeasurable (hv.prodMk hw).aemeasurable]
    _ = (ν.map u).compProd ((condDistrib (fun p ↦ (v p, w p)) u ν).map Prod.swap) :=
      (Measure.compProd_map (μ := ν.map u)
        (κ := condDistrib (fun p ↦ (v p, w p)) u ν) measurable_swap).symm

end GaussianZ.PosteriorReplica

namespace GaussianZ.PosteriorReplica

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal RealInnerProductSpace
open GaussianZ GaussianZ.V11

/-- Pushing the base law through a swap commutes with composition against a
kernel that reads the corresponding original coordinate. -/
lemma compProd_swap_comap
    {X J Y : Type*} [MeasurableSpace X] [MeasurableSpace J] [MeasurableSpace Y]
    (η : Measure (X × J)) [SFinite η] (κ : Kernel X Y) [IsMarkovKernel κ] :
    (η.map Prod.swap).compProd (Kernel.comap κ Prod.snd measurable_snd) =
      (η.compProd (Kernel.comap κ Prod.fst measurable_fst)).map
        (Prod.map Prod.swap id) := by
  have hmap : Measurable (Prod.map Prod.swap id : (X × J) × Y → (J × X) × Y) := by
    fun_prop
  ext s hs
  rw [Measure.compProd_apply hs, Measure.map_apply hmap hs,
    Measure.compProd_apply (hmap hs),
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) measurable_swap]
  rfl

/-- Mutual information is invariant under exchanging the coordinates. -/
lemma mutualInformation_swap_actual
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) [IsProbabilityMeasure P] :
    mutualInformation (P.map Prod.swap) = mutualInformation P := by
  unfold mutualInformation
  have hfst : (P.map Prod.swap).map Prod.fst = P.map Prod.snd := by
    rw [Measure.map_map measurable_fst measurable_swap]
    rfl
  have hsnd : (P.map Prod.swap).map Prod.snd = P.map Prod.fst := by
    rw [Measure.map_map measurable_snd measurable_swap]
    rfl
  change klDiv _ _ = klDiv _ _
  change klDiv _ ((P.map Prod.swap).map Prod.fst |>.prod ((P.map Prod.swap).map Prod.snd)) = _
  rw [hfst, hsnd, ← Measure.prod_swap]
  exact V11.RelativeEntropy.klDiv_map_swap _ _

/-- Separate measurable equivalences on the two coordinates preserve mutual
information, including the product reference. -/
lemma mutualInformation_prod_map_equiv_actual
    {X Y X' Y' : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace X'] [MeasurableSpace Y']
    (P : Measure (X × Y)) [IsProbabilityMeasure P]
    (eX : X ≃ᵐ X') (eY : Y ≃ᵐ Y') :
    mutualInformation (P.map (Prod.map eX eY)) = mutualInformation P := by
  unfold mutualInformation
  have hfst : (P.map (Prod.map eX eY)).map Prod.fst = (P.map Prod.fst).map eX := by
    rw [Measure.map_map measurable_fst (eX.measurable.prodMap eY.measurable),
      Measure.map_map eX.measurable measurable_fst]
    rfl
  have hsnd : (P.map (Prod.map eX eY)).map Prod.snd = (P.map Prod.snd).map eY := by
    rw [Measure.map_map measurable_snd (eX.measurable.prodMap eY.measurable),
      Measure.map_map eY.measurable measurable_snd]
    rfl
  change klDiv _ _ = klDiv _ _
  rw [hfst, hsnd, Measure.map_prod_map _ _ eX.measurable eY.measurable]
  exact V11.RelativeEntropy.klDiv_map_equiv _ _ (eX.prodCongr eY)

end GaussianZ.PosteriorReplica

namespace GaussianZ.PosteriorReplica

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal RealInnerProductSpace
open GaussianZ GaussianZ.V11

/-- Two exact chain decompositions of the canonical sequential law.  The
first exposes `I(X;Y | J)` and the second exposes `I(J;X | Y)`. -/
theorem canonical_chain_decompositions
    {J X Y : Type*} [MeasurableSpace J] [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace J] [Nonempty J]
    [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Y] [Nonempty Y]
    (μ : Measure J) [IsProbabilityMeasure μ]
    (r : Kernel J X) [IsMarkovKernel r]
    (k : Kernel (J × X) Y) [IsMarkovKernel k] :
    let K := r.compProd k
    let Λ := μ.compProd K
    let T := Λ.map (fun p : J × (X × Y) ↦ ((p.1, p.2.2), p.2.1))
    let C₂ := GaussianZ.condMutualInformation (Λ.map (fun p ↦ p.2.2))
      (condDistrib (fun p : J × (X × Y) ↦ (p.1, p.2.1))
        (fun p ↦ p.2.2) Λ)
    mutualInformation T = mutualInformation (μ.compProd r) +
        GaussianZ.condMutualInformation μ K ∧
      mutualInformation T = mutualInformation (Λ.map (fun p ↦ (p.2.1, p.2.2))) + C₂ := by
  dsimp only
  let K := r.compProd k
  let Λ := μ.compProd K
  let u : J × (X × Y) → J := fun p ↦ p.1
  let v : J × (X × Y) → X := fun p ↦ p.2.1
  let w : J × (X × Y) → Y := fun p ↦ p.2.2
  have hu : Measurable u := measurable_fst
  have hv : Measurable v := measurable_fst.comp measurable_snd
  have hw : Measurable w := measurable_snd.comp measurable_snd
  have hfst : Λ.map u = μ := by
    exact Measure.fst_compProd μ K
  have hK : condDistrib (fun p ↦ (v p, w p)) u Λ =ᵐ[Λ.map u] K := by
    apply Kernel.ae_eq_of_compProd_eq
    rw [compProd_map_condDistrib hu.aemeasurable (hv.prodMk hw).aemeasurable, hfst]
    change Λ.map id = Λ
    rw [Measure.map_id]
  have hSwap : condDistrib (fun p ↦ (w p, v p)) u Λ =ᵐ[Λ.map u] K.map Prod.swap := by
    have hs := condDistrib_swap_pair Λ u v w hu hv hw
    filter_upwards [hs, hK] with j hjs hj
    rw [hjs]
    simp only [Kernel.map_apply _ measurable_swap]
    rw [hj]
  haveI : IsMarkovKernel (K.map Prod.swap) :=
    ⟨fun j ↦ by
      rw [Kernel.map_apply _ measurable_swap]
      exact Measure.isProbabilityMeasure_map measurable_swap.aemeasurable⟩
  have hCMI : GaussianZ.condMutualInformation (Λ.map u)
      (condDistrib (fun p ↦ (w p, v p)) u Λ) =
        GaussianZ.condMutualInformation (Λ.map u) K := by
    rw [condMutualInformation_congr (Λ.map u) _ _ hSwap, condMutualInformation_swap]
  have hμCMI : GaussianZ.condMutualInformation (Λ.map u) K =
      GaussianZ.condMutualInformation μ K :=
    congrArg (fun m : Measure J ↦ GaussianZ.condMutualInformation m K) hfst
  have hleft : Λ.map (fun p ↦ ((u p, w p), v p)) =
      Λ.map (fun p : J × (X × Y) ↦ ((p.1, p.2.2), p.2.1)) := rfl
  have hbaseC : Λ.map (fun p ↦ (u p, v p)) = μ.compProd r := by
    change Λ.map (Prod.map id Prod.fst) = μ.compProd r
    dsimp only [Λ]
    rw [← Measure.compProd_map measurable_fst, ← Kernel.fst_eq]
    rw [show Kernel.fst K = r from Kernel.fst_compProd r k]
  have hfirst : mutualInformation (Λ.map (fun p ↦ ((u p, w p), v p))) =
      mutualInformation (μ.compProd r) + GaussianZ.condMutualInformation μ K := by
    rw [mutualInformation_chain Λ u w v hu hw hv, hbaseC, hCMI, hμCMI]
  rw [hleft] at hfirst
  refine ⟨hfirst, ?_⟩
  have hsecond := mutualInformation_chain Λ w u v hw hu hv
  have hmaps : (Λ.map (fun p ↦ ((u p, w p), v p))).map (Prod.map Prod.swap id) =
      Λ.map (fun p ↦ ((w p, u p), v p)) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have hmi : mutualInformation (Λ.map (fun p ↦ ((w p, u p), v p))) =
      mutualInformation (Λ.map (fun p ↦ ((u p, w p), v p))) := by
    rw [← hmaps]
    exact mutualInformation_prod_map_equiv_actual _ MeasurableEquiv.prodComm
      (MeasurableEquiv.refl X)
  have hbase : mutualInformation (Λ.map (fun p ↦ (w p, v p))) =
      mutualInformation (Λ.map (fun p ↦ (v p, w p))) := by
    have hs : (Λ.map (fun p ↦ (v p, w p))).map Prod.swap =
        Λ.map (fun p ↦ (w p, v p)) := by
      rw [Measure.map_map measurable_swap (hv.prodMk hw)]
      rfl
    rw [← hs]
    exact mutualInformation_swap_actual _
  rw [hmi, hbase] at hsecond
  exact hsecond

end GaussianZ.PosteriorReplica

namespace GaussianZ.PosteriorReplica

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal RealInnerProductSpace
open GaussianZ GaussianZ.V11

/-- Canonical coordinates `(J,(Q,Y))` for the actual late law. -/
def lateCanonicalEquiv {X J Y : Type*} [MeasurableSpace X] [MeasurableSpace J]
    [MeasurableSpace Y] : ((X × J) × Y) ≃ᵐ (J × (X × Y)) :=
  MeasurableEquiv.mk
    { toFun := fun p ↦ (p.1.2, (p.1.1, p.2))
      invFun := fun p ↦ ((p.2.1, p.1), p.2.2)
      left_inv := by rintro ⟨⟨q,j⟩,y⟩; rfl
      right_inv := by rintro ⟨j,q,y⟩; rfl }
    (by
      change Measurable (fun p : (X × J) × Y ↦ (p.1.2, (p.1.1, p.2)))
      fun_prop)
    (by
      change Measurable (fun p : J × (X × Y) ↦ ((p.2.1, p.1), p.2.2))
      fun_prop)

/-- The fresh-output source Markov property in canonical coordinates. -/
theorem lateJoint_map_canonical {n : ℕ}
    (Q : Reproduction n) (ρ : Measure (Block n)) [IsProbabilityMeasure ρ]
    (κ : Kernel (Block n) (Block n)) [IsMarkovKernel κ] :
    (lateJoint Q ρ κ).map lateCanonicalEquiv =
      (centerReplicaJoint Q ρ).snd.compProd
        ((condDistrib Prod.fst Prod.snd (centerReplicaJoint Q ρ)).compProd
          (Kernel.comap κ Prod.snd measurable_snd)) := by
  let η := centerReplicaJoint Q ρ
  let μ := η.snd
  let r := condDistrib Prod.fst Prod.snd η
  let k : Kernel (Block n × Block n) (Block n) :=
    Kernel.comap κ Prod.snd measurable_snd
  have hηr : μ.compProd r = η.map Prod.swap := by
    exact compProd_map_condDistrib measurable_snd.aemeasurable measurable_fst.aemeasurable
  have hcomp : (μ.compProd (r.compProd k)).map MeasurableEquiv.prodAssoc.symm =
      (μ.compProd r).compProd k := Measure.compProd_assoc
  have hbase : (μ.compProd r).compProd k =
      (lateJoint Q ρ κ).map (Prod.map Prod.swap id) := by
    rw [hηr]
    exact compProd_swap_comap η κ
  change (lateJoint Q ρ κ).map lateCanonicalEquiv = μ.compProd (r.compProd k)
  calc
    _ = ((lateJoint Q ρ κ).map (Prod.map Prod.swap id)).map
        MeasurableEquiv.prodAssoc := by
      rw [Measure.map_map MeasurableEquiv.prodAssoc.measurable (by fun_prop)]
      rfl
    _ = ((μ.compProd (r.compProd k)).map MeasurableEquiv.prodAssoc.symm).map
        MeasurableEquiv.prodAssoc := by rw [← hbase, ← hcomp]
    _ = _ := by
      rw [Measure.map_map MeasurableEquiv.prodAssoc.measurable
        MeasurableEquiv.prodAssoc.symm.measurable]
      simp

end GaussianZ.PosteriorReplica

namespace GaussianZ.PosteriorReplica

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal RealInnerProductSpace
open GaussianZ GaussianZ.V11

/-- Exact actual-law Gaussian joint-KL decomposition, before discarding any
nonnegative information or divergence term. -/
theorem lateJoint_exact_kl_decomposition {n : ℕ}
    (Q : Reproduction n) (ρ : Measure (Block n)) [IsProbabilityMeasure ρ]
    (κ : Kernel (Block n) (Block n)) [IsMarkovKernel κ] {w : ℝ} (hw : 0 < w)
    (hPower : HasFiniteSecondMoment Q.ν)
    (hLate : HasFiniteSecondMoment (Q.ν.bind ⇑κ))
    (hEntropy : HasFiniteDifferentialEntropy (Q.ν.bind ⇑κ))
    (hInfo : mutualInformation (Q.ν.compProd κ) ≠ ⊤)
    (hMean : ∀ᵐ q ∂Q.ν, mean (κ q) = q)
    (hError : Integrable (fun p : ReplicaState n ↦ ‖p.2-p.1.1.1‖^2)
      (extendedJoint Q ρ)) :
    let η := centerReplicaJoint Q ρ
    let μ := η.snd
    let r := condDistrib Prod.fst Prod.snd η
    let k : Kernel (Block n × Block n) (Block n) := Kernel.comap κ Prod.snd measurable_snd
    let γ : Kernel (Block n) (Block n) :=
      V11.gaussianReferenceKernel (n := n) id measurable_id w
    let K := r.compProd k
    GaussianZ.condMutualInformation μ K ≠ ∞ ∧
      Integrable (fun j ↦ KLReal (K j).snd (γ j)) μ ∧
      KLReal (μ.compProd K) (μ.compProd (r ×ₖ γ)) =
        Q.averagedDiv κ w + replicaError Q ρ/(2*w) ∧
      KLReal (μ.compProd K) (μ.compProd (r ×ₖ γ)) =
        (GaussianZ.condMutualInformation μ K).toReal +
          ∫ j, KLReal (K j).snd (γ j) ∂μ := by
  dsimp only
  obtain ⟨hfin0, hint0, heq0⟩ := lateJoint_gaussian_mean_shift Q ρ κ hw
    hPower hLate hEntropy hInfo hMean hError
  let η := centerReplicaJoint Q ρ
  let μ := η.snd
  let r := condDistrib Prod.fst Prod.snd η
  let k : Kernel (Block n × Block n) (Block n) := Kernel.comap κ Prod.snd measurable_snd
  let γ : Kernel (Block n) (Block n) :=
    V11.gaussianReferenceKernel (n := n) id measurable_id w
  let K := r.compProd k
  have hηr : μ.compProd r = η.map Prod.swap := by
    exact compProd_map_condDistrib measurable_snd.aemeasurable measurable_fst.aemeasurable
  have hmKL : Measurable (fun p : Block n × Block n ↦ KL (k p) (γ p.1)) := by
    have hm := V11.RelativeEntropy.measurable_klDiv_kernel k
      (γ.comap Prod.fst measurable_fst)
    simpa only [Kernel.comap_apply] using hm
  have hms : MeasurableSet {p : Block n × Block n | KL (k p) (γ p.1) ≠ ∞} := by
    have hs : MeasurableSet ((fun p : Block n × Block n ↦ KL (k p) (γ p.1)) ⁻¹'
        {∞}) := hmKL (measurableSet_singleton _)
    exact hs.compl
  have hpre : ∀ᵐ x ∂η, KL (k (Prod.swap x)) (γ (Prod.swap x).1) ≠ ∞ := by
    filter_upwards [hfin0] with x hx
    simpa [k, γ, V11.gaussianReferenceKernel_apply] using hx
  have hfinMap : ∀ᵐ p ∂η.map Prod.swap, KL (k p) (γ p.1) ≠ ∞ :=
    (ae_map_iff measurable_swap.aemeasurable hms).2 hpre
  have hmReal : AEStronglyMeasurable (fun p : Block n × Block n ↦ KLReal (k p) (γ p.1))
      (η.map Prod.swap) := hmKL.ennreal_toReal.aestronglyMeasurable
  have hintMap : Integrable (fun p : Block n × Block n ↦ KLReal (k p) (γ p.1))
      (η.map Prod.swap) := by
    apply (integrable_map_measure hmReal measurable_swap.aemeasurable).2
    apply Integrable.congr hint0
    filter_upwards [] with x
    simp [k, γ, V11.gaussianReferenceKernel_apply]
  have hfin : ∀ᵐ p ∂μ.compProd r, KL (k p) (γ p.1) ≠ ∞ := by
    rwa [hηr]
  have hint : Integrable (fun p ↦ KLReal (k p) (γ p.1)) (μ.compProd r) := by
    rwa [hηr]
  obtain ⟨hjfin, hjint, hjavg⟩ := jointKL_guards_of_components μ r k γ hfin hint
  obtain ⟨hcne, houtint, hdecomp⟩ := jointKL_eq_condMI_add_output μ r k γ hjfin hjint
  refine ⟨hcne, houtint, ?_, hdecomp⟩
  rw [hjavg]
  calc
    (∫ p, KLReal (k p) (γ p.1) ∂μ.compProd r) =
        ∫ x, KLReal (κ x.1) (isotropicGaussian x.2 w) ∂η := by
      rw [hηr, integral_map measurable_swap.aemeasurable hmReal]
      apply integral_congr_ae
      filter_upwards [] with x
      simp [k, γ, V11.gaussianReferenceKernel_apply]
    _ = Q.averagedDiv κ w + replicaError Q ρ/(2*w) := heq0

end GaussianZ.PosteriorReplica

namespace GaussianZ.PosteriorReplica

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal RealInnerProductSpace
open GaussianZ GaussianZ.V11

/-- The actual late-receiver bound.  The second residual mutual information
and the Gaussian-reference output divergence are discarded only after the
exact chain identities have been used. -/
theorem lateInformation_le_replicaCenter {n : ℕ}
    (Q : Reproduction n) (ρ : Measure (Block n)) [IsProbabilityMeasure ρ]
    (κ : Kernel (Block n) (Block n)) [IsMarkovKernel κ] {w : ℝ} (hw : 0 < w)
    (hPower : HasFiniteSecondMoment Q.ν)
    (hLate : HasFiniteSecondMoment (Q.ν.bind ⇑κ))
    (hEntropy : HasFiniteDifferentialEntropy (Q.ν.bind ⇑κ))
    (hInfo : mutualInformation (Q.ν.compProd κ) ≠ ⊤)
    (hReplica : mutualInformation (centerReplicaJoint Q ρ) ≠ ⊤)
    (hMean : ∀ᵐ q ∂Q.ν, mean (κ q) = q)
    (hError : Integrable (fun p : ReplicaState n ↦ ‖p.2-p.1.1.1‖^2)
      (extendedJoint Q ρ)) :
    lateInformation Q κ w ≤ replicaCenterInformation Q ρ + replicaError Q ρ/(2*w) := by
  let η := centerReplicaJoint Q ρ
  let μ := η.snd
  let r := condDistrib Prod.fst Prod.snd η
  let k : Kernel (Block n × Block n) (Block n) := Kernel.comap κ Prod.snd measurable_snd
  let γ : Kernel (Block n) (Block n) :=
    V11.gaussianReferenceKernel (n := n) id measurable_id w
  let K := r.compProd k
  let Λ := μ.compProd K
  let T := Λ.map (fun p : Block n × (Block n × Block n) ↦ ((p.1, p.2.2), p.2.1))
  let C₂ := GaussianZ.condMutualInformation (Λ.map (fun p ↦ p.2.2))
    (condDistrib (fun p : Block n × (Block n × Block n) ↦ (p.1, p.2.1))
      (fun p ↦ p.2.2) Λ)
  obtain ⟨hcne, houtint, havg, hdecomp⟩ := lateJoint_exact_kl_decomposition Q ρ κ hw
    hPower hLate hEntropy hInfo hMean hError
  obtain ⟨hchain1, hchain2⟩ := canonical_chain_decompositions μ r k
  have hηr : μ.compProd r = η.map Prod.swap := by
    exact compProd_map_condDistrib measurable_snd.aemeasurable measurable_fst.aemeasurable
  have hIJ : mutualInformation (μ.compProd r) = mutualInformation η := by
    rw [hηr]
    exact mutualInformation_swap_actual η
  have hcanonical : (lateJoint Q ρ κ).map lateCanonicalEquiv = Λ :=
    lateJoint_map_canonical Q ρ κ
  have hQY : Λ.map (fun p : Block n × (Block n × Block n) ↦ (p.2.1, p.2.2)) =
      Q.ν.compProd κ := by
    calc
      _ = ((lateJoint Q ρ κ).map lateCanonicalEquiv).map
          (fun p : Block n × (Block n × Block n) ↦ (p.2.1, p.2.2)) := by rw [hcanonical]
      _ = (lateJoint Q ρ κ).map (fun p : (Block n × Block n) × Block n ↦ (p.1.1, p.2)) := by
        rw [Measure.map_map (by fun_prop) lateCanonicalEquiv.measurable]
        rfl
      _ = Q.ν.compProd κ := lateJoint_original_backward Q ρ κ
  have hTfin : mutualInformation T ≠ ∞ := by
    rw [hchain1, hIJ]
    exact ENNReal.add_ne_top.mpr ⟨hReplica, hcne⟩
  rw [hQY] at hchain2
  have hC₂fin : C₂ ≠ ∞ := by
    have hs : mutualInformation (Q.ν.compProd κ) + C₂ ≠ ∞ := by
      rw [← hchain2]
      exact hTfin
    exact (ENNReal.add_ne_top.mp hs).2
  have hchain1real : (mutualInformation T).toReal =
      replicaCenterInformation Q ρ + (GaussianZ.condMutualInformation μ K).toReal := by
    calc
      _ = (mutualInformation (μ.compProd r) + GaussianZ.condMutualInformation μ K).toReal := by
        rw [hchain1]
      _ = (mutualInformation (μ.compProd r)).toReal +
          (GaussianZ.condMutualInformation μ K).toReal := by
        rw [ENNReal.toReal_add (hIJ ▸ hReplica) hcne]
      _ = _ := by rw [hIJ]; rfl
  have hchain2real : (mutualInformation T).toReal = Q.IQ κ + C₂.toReal := by
    calc
      _ = (mutualInformation (Q.ν.compProd κ) + C₂).toReal := by rw [hchain2]
      _ = (mutualInformation (Q.ν.compProd κ)).toReal + C₂.toReal := by
        rw [ENNReal.toReal_add hInfo hC₂fin]
      _ = _ := rfl
  have hDnonneg : 0 ≤ ∫ j, KLReal (K j).snd (γ j) ∂μ :=
    integral_nonneg fun _ ↦ ENNReal.toReal_nonneg
  have hC₂nonneg : 0 ≤ C₂.toReal := ENNReal.toReal_nonneg
  unfold lateInformation
  linarith

end GaussianZ.PosteriorReplica
