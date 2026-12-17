/-
# The degraded-receiver lemma (`lem:degraded-receiver`) in abstract kernel form

The proof is the abstract version of the manuscript's Lemma `lem:degraded-receiver`:
if `J -> Q -> Y` is a Markov chain (`μ` is the law of `J`, `r` is the kernel `Q | J`,
`κ` is the kernel `Y | Q`), `Y` has conditional mean `q` given `Q = q`, and `γ_{j,w}`
is the isotropic Gaussian of mean `j` and covariance `w I`, then

    I(Q;Y) - E_Q D(P_{Y|Q} || γ_{Q,w}) ≤ I(J;Q) + E ‖J - Q‖² / (2w).

The Lean statement is `degradedReceiverBound`.  Its proof uses the generic chain
decompositions from `GaussianZ.PosteriorReplica.canonical_chain_decompositions` and
`jointKL_eq_condMI_add_output` (`GaussianZ/LateReceiver.lean`), and the Gaussian
mean-shift identity `GaussianZ.V11.gaussian_reference_mean_shift`.
-/
import GaussianZ.Hypercontractivity.ITAKLChain
import GaussianZ.V11.MeanShift
import GaussianZ.LateReceiver

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal RealInnerProductSpace
open GaussianZ GaussianZ.V11 GaussianZ.PosteriorReplica

namespace GaussianZ.ITADegraded

variable {d : ℕ}

/-- Mutual information of a joint law, in the `ITAKLChain` convention. -/
abbrev MI {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure (α × β)) : ℝ≥0∞ :=
  GaussianZ.ITAKLChain.mutualInformation P

def kernelY (κ : Kernel (Block d) (Block d)) : Kernel (Block d × Block d) (Block d) :=
  κ.comap Prod.snd measurable_snd

def kernelQY (r κ : Kernel (Block d) (Block d)) : Kernel (Block d) (Block d × Block d) :=
  r ⊗ₖ kernelY κ

instance kernelY_isMarkovKernel (κ : Kernel (Block d) (Block d)) [IsMarkovKernel κ] :
    IsMarkovKernel (kernelY κ) := by
  unfold kernelY; infer_instance

instance kernelQY_isMarkovKernel (r κ : Kernel (Block d) (Block d))
    [IsMarkovKernel r] [IsMarkovKernel κ] : IsMarkovKernel (kernelQY r κ) := by
  unfold kernelQY; infer_instance

noncomputable def jointLaw (μ : Measure (Block d)) (r κ : Kernel (Block d) (Block d)) :
    Measure (Block d × (Block d × Block d)) :=
  μ.compProd (kernelQY r κ)

noncomputable def qyLaw (μ : Measure (Block d)) (r κ : Kernel (Block d) (Block d)) :
    Measure (Block d × Block d) :=
  (jointLaw μ r κ).snd

noncomputable def replicaError (μ : Measure (Block d)) (r : Kernel (Block d) (Block d)) : ℝ :=
  ∫ p : Block d × Block d, ‖p.1 - p.2‖ ^ 2 ∂(μ.compProd r)

noncomputable def averagedDivergence (w : ℝ) (μQ : Measure (Block d))
    (κ : Kernel (Block d) (Block d)) : ℝ :=
  ∫ q, (klDiv (κ q) (isotropicGaussian q w)).toReal ∂μQ

lemma kernelQY_apply (r κ : Kernel (Block d) (Block d)) [IsMarkovKernel r] [IsMarkovKernel κ]
    (j : Block d) : kernelQY r κ j = (r j).compProd κ := by
  change (r ⊗ₖ (κ.comap Prod.snd measurable_snd)) j = (r j) ⊗ₘ κ
  ext s hs
  rw [Kernel.compProd_apply hs, Measure.compProd_apply hs]
  rfl

lemma gaussRef_apply (w : ℝ) (j : Block d) :
    gaussianReferenceKernel (id : Block d → Block d) measurable_id w j = isotropicGaussian j w :=
  gaussianReferenceKernel_apply id measurable_id w j

/-- The KL of the joint law against the Gaussian reference in `J` is the integral over
`(J,Q)` of the conditional KL of `Q`'s channel law against the Gaussian centred at `J`. -/
lemma jointKL_eq_integral (w : ℝ) (μ : Measure (Block d)) [IsProbabilityMeasure μ]
    (r : Kernel (Block d) (Block d)) [IsMarkovKernel r]
    (κ : Kernel (Block d) (Block d)) [IsMarkovKernel κ]
    (hJointFin : GaussianZ.V11.KL (jointLaw μ r κ)
      (μ.compProd (r ×ₖ gaussianReferenceKernel id measurable_id w)) ≠ ⊤)
    (hLint : Integrable (fun p : Block d × Block d =>
      (klDiv (κ p.2) (isotropicGaussian p.1 w)).toReal) (μ.compProd r)) :
    GaussianZ.V11.KLReal (jointLaw μ r κ)
      (μ.compProd (r ×ₖ gaussianReferenceKernel id measurable_id w))
      = ∫ p : Block d × Block d,
          (klDiv (κ p.2) (isotropicGaussian p.1 w)).toReal ∂(μ.compProd r) := by
  let γ : Kernel (Block d) (Block d) := gaussianReferenceKernel id measurable_id w
  let K : Kernel (Block d) (Block d × Block d) := kernelQY r κ
  have hK : jointLaw μ r κ = μ.compProd K := rfl
  have hJointFin' : klDiv (μ.compProd K) (μ.compProd (r ×ₖ γ)) ≠ ⊤ := by
    rw [← hK]; simpa [γ] using hJointFin
  have hstep := GaussianZ.ITAKLChain.klDiv_compProd_same_left_eq_integral_real
    (μ := μ) (κ := K) (η := r ×ₖ γ) hJointFin'
  -- hstep : KLReal (μ ⊗ K) (μ ⊗ (r × γ)) = ∫ j, KLReal (K j) ((r × γ) j) ∂μ
  rw [hK]
  change (klDiv (μ ⊗ₘ K) (μ ⊗ₘ (r ×ₖ γ))).toReal = _
  rw [hstep]
  -- need pointwise a.e. equality of integrands, then integrate-compProd
  have hlin : (∫⁻ j, klDiv (K j) ((r ×ₖ γ) j) ∂μ) ≠ ⊤ := by
    rw [← GaussianZ.ITAKLChain.klDiv_compProd_same_left_eq_lintegral (μ := μ) (κ := K) (η := r ×ₖ γ)]
    exact hJointFin'
  have hmeas := GaussianZ.ITAKLChain.measurable_klDiv_kernel (κ := K) (η := r ×ₖ γ)
  have hFiberFin : ∀ᵐ j ∂μ, klDiv (K j) ((r ×ₖ γ) j) ≠ ⊤ := by
    have hlt := ae_lt_top hmeas hlin
    filter_upwards [hlt] with j hj using hj.ne
  have hpoint : (fun j => (klDiv (K j) ((r ×ₖ γ) j)).toReal)
      =ᵐ[μ] fun j => ∫ q, (klDiv (κ q) (isotropicGaussian j w)).toReal ∂(r j) := by
    filter_upwards [hFiberFin] with j hj
    have hKj : K j = (r j) ⊗ₘ κ := kernelQY_apply r κ j
    have hγj : (r ×ₖ γ) j = (r j).prod (γ j) := Kernel.prod_apply r γ j
    rw [hKj, hγj] at hj ⊢
    have hγ : γ j = isotropicGaussian j w := gaussRef_apply w j
    rw [hγ] at hj ⊢
    have hbin := GaussianZ.ITAKLChain.klDiv_compProd_same_left_eq_integral_real
      (μ := r j) (κ := κ) (η := Kernel.const (Block d) (isotropicGaussian j w)) (by rwa [Measure.compProd_const])
    rwa [Measure.compProd_const] at hbin
  rw [integral_congr_ae hpoint, Measure.integral_compProd hLint]


/-- Averaging the Gaussian mean-shift identity over the law of `(J,Q)`. -/
lemma integral_klDiv_eq_averagedDivergence_add_error
    (w : ℝ) (hw : 0 < w)
    (μ : Measure (Block d)) [IsProbabilityMeasure μ]
    (r : Kernel (Block d) (Block d)) [IsMarkovKernel r]
    (κ : Kernel (Block d) (Block d)) [IsMarkovKernel κ]
    (hMean : ∀ᵐ q ∂(μ.compProd r).snd, mean (κ q) = q)
    (hMoment : ∀ᵐ q ∂(μ.compProd r).snd, HasFiniteSecondMoment (κ q))
    (hEntropy : ∀ᵐ q ∂(μ.compProd r).snd, HasFiniteDifferentialEntropy (κ q))
    (hDint : Integrable (fun q => (klDiv (κ q) (isotropicGaussian q w)).toReal)
      (μ.compProd r).snd)
    (hEint : Integrable (fun p : Block d × Block d => ‖p.1 - p.2‖ ^ 2) (μ.compProd r)) :
    (∫ p : Block d × Block d,
        (klDiv (κ p.2) (isotropicGaussian p.1 w)).toReal ∂(μ.compProd r))
      = averagedDivergence w (μ.compProd r).snd κ + replicaError μ r / (2 * w) := by
  have hMean' : ∀ᵐ p ∂(μ.compProd r), mean (κ p.2) = p.2 :=
    ae_of_ae_map measurable_snd.aemeasurable hMean
  have hMoment' : ∀ᵐ p ∂(μ.compProd r), HasFiniteSecondMoment (κ p.2) :=
    ae_of_ae_map measurable_snd.aemeasurable hMoment
  have hEntropy' : ∀ᵐ p ∂(μ.compProd r), HasFiniteDifferentialEntropy (κ p.2) :=
    ae_of_ae_map measurable_snd.aemeasurable hEntropy
  have hpoint : (fun p : Block d × Block d =>
        (klDiv (κ p.2) (isotropicGaussian p.1 w)).toReal)
      =ᵐ[μ.compProd r] fun p =>
        (klDiv (κ p.2) (isotropicGaussian p.2 w)).toReal + ‖p.2 - p.1‖ ^ 2 / (2 * w) := by
    filter_upwards [hMean', hMoment', hEntropy'] with p hm hmo he
    obtain ⟨_, _, heq⟩ := gaussian_reference_mean_shift (κ p.2) p.1 p.2 hw hmo he hm
    exact heq
  have hDint' : Integrable (fun q => (klDiv (κ q) (isotropicGaussian q w)).toReal)
      (r ∘ₘ μ) := by
    simpa only [Measure.snd_compProd] using hDint
  have hf1int : Integrable (fun p : Block d × Block d =>
      (klDiv (κ p.2) (isotropicGaussian p.2 w)).toReal) (μ.compProd r) :=
    (Measure.integrable_compProd_snd_iff (κ := r) (μ := μ)
      (f := fun q => (klDiv (κ q) (isotropicGaussian q w)).toReal)
      hDint'.aestronglyMeasurable).2 hDint'
  have hf2int : Integrable (fun p : Block d × Block d => ‖p.2 - p.1‖ ^ 2 / (2 * w))
      (μ.compProd r) := by
    have h := hEint.div_const (2 * w)
    refine h.congr ?_
    filter_upwards with p
    rw [norm_sub_rev]
  rw [integral_congr_ae hpoint, integral_add hf1int hf2int]
  have hfirst : (∫ p : Block d × Block d,
      (klDiv (κ p.2) (isotropicGaussian p.2 w)).toReal ∂(μ.compProd r))
      = ∫ q, (klDiv (κ q) (isotropicGaussian q w)).toReal ∂(μ.compProd r).snd := by
    have hDmap : AEStronglyMeasurable
        (fun q => (klDiv (κ q) (isotropicGaussian q w)).toReal)
        (Measure.map Prod.snd (μ.compProd r)) := by
      simpa only [Measure.snd] using hDint.aestronglyMeasurable
    rw [← integral_map (μ := μ.compProd r) (φ := Prod.snd)
      measurable_snd.aemeasurable hDmap]
    rfl
  have hsecond : (∫ p : Block d × Block d, ‖p.2 - p.1‖ ^ 2 / (2 * w)
      ∂(μ.compProd r)) = replicaError μ r / (2 * w) := by
    rw [integral_div]
    congr 1
    unfold replicaError
    apply integral_congr_ae
    filter_upwards with p
    rw [norm_sub_rev]
  rw [hfirst, hsecond]
  rfl


/-- **The degraded-receiver lemma** in the abstract kernel form of the manuscript:
`I(Q;Y) - E_Q D(P_{Y|Q} ‖ γ_{Q,w}) ≤ I(J;Q) + E‖J - Q‖²/(2w)`,
where `J → Q → Y` is a Markov chain. -/
theorem degradedReceiverBound
    (w : ℝ) (hw : 0 < w)
    (μ : Measure (Block d)) [IsProbabilityMeasure μ]
    (r : Kernel (Block d) (Block d)) [IsMarkovKernel r]
    (κ : Kernel (Block d) (Block d)) [IsMarkovKernel κ]
    (hMean : ∀ᵐ q ∂(μ.compProd r).snd, mean (κ q) = q)
    (hMoment : ∀ᵐ q ∂(μ.compProd r).snd, HasFiniteSecondMoment (κ q))
    (hEntropy : ∀ᵐ q ∂(μ.compProd r).snd, HasFiniteDifferentialEntropy (κ q))
    (hDint : Integrable (fun q => (klDiv (κ q) (isotropicGaussian q w)).toReal)
      (μ.compProd r).snd)
    (hEint : Integrable (fun p : Block d × Block d => ‖p.1 - p.2‖ ^ 2) (μ.compProd r))
    (hLint : Integrable (fun p : Block d × Block d =>
      (klDiv (κ p.2) (isotropicGaussian p.1 w)).toReal) (μ.compProd r))
    (hIJfin : MI (μ.compProd r) ≠ ⊤)
    (hIYfin : MI (qyLaw μ r κ) ≠ ⊤)
    (hTfin : GaussianZ.V11.mutualInformation
      (Measure.map (fun p : Block d × (Block d × Block d) =>
        ((p.1, p.2.2), p.2.1)) (jointLaw μ r κ)) ≠ ⊤)
    (hJointFin : GaussianZ.V11.KL (jointLaw μ r κ)
      (μ.compProd (r ×ₖ gaussianReferenceKernel id measurable_id w)) ≠ ⊤) :
    (MI (qyLaw μ r κ)).toReal - averagedDivergence w (μ.compProd r).snd κ
      ≤ (MI (μ.compProd r)).toReal + replicaError μ r / (2 * w) := by
  let γ : Kernel (Block d) (Block d) := gaussianReferenceKernel id measurable_id w
  let k : Kernel (Block d × Block d) (Block d) := kernelY κ
  let K : Kernel (Block d) (Block d × Block d) := kernelQY r κ
  have hKk : K = r ⊗ₖ k := rfl
  have hΛK : jointLaw μ r κ = μ.compProd K := rfl
  -- chain decomposition
  have hcan := GaussianZ.PosteriorReplica.canonical_chain_decompositions μ r k
  dsimp only at hcan
  rcases hcan with ⟨hcan1, hcan2⟩
  -- identify the three mutual informations in the chain decomposition
  have hT_eq : Measure.map (fun p : Block d × (Block d × Block d) =>
      ((p.1, p.2.2), p.2.1)) (μ.compProd (r ⊗ₖ k)) =
      Measure.map (fun p : Block d × (Block d × Block d) =>
      ((p.1, p.2.2), p.2.1)) (jointLaw μ r κ) := by rw [hΛK, hKk]
  have hIY_map : Measure.map (fun p : Block d × (Block d × Block d) =>
      (p.2.1, p.2.2)) (μ.compProd (r ⊗ₖ k)) = qyLaw μ r κ := by
    rw [show qyLaw μ r κ = (μ.compProd (r ⊗ₖ k)).snd from rfl]
    rfl
  -- finiteness of the middle mutual information
  have hTfin' : GaussianZ.V11.mutualInformation
      (Measure.map (fun p : Block d × (Block d × Block d) =>
        ((p.1, p.2.2), p.2.1)) (μ.compProd (r ⊗ₖ k))) ≠ ⊤ := by
    rwa [hT_eq]
  have hMIeq : MI (μ.compProd r) = GaussianZ.V11.mutualInformation (μ.compProd r) := rfl
  have hMIYeq : MI (qyLaw μ r κ) =
      GaussianZ.V11.mutualInformation (Measure.map (fun p : Block d × (Block d × Block d) =>
        (p.2.1, p.2.2)) (μ.compProd (r ⊗ₖ k))) := by
    rw [hIY_map]; rfl
  have hIJfin' : GaussianZ.V11.mutualInformation (μ.compProd r) ≠ ⊤ := by
    simpa only [hMIeq] using hIJfin
  have hcondFin : GaussianZ.condMutualInformation μ (r ⊗ₖ k) ≠ ⊤ := by
    have hsum : GaussianZ.V11.mutualInformation (μ.compProd r)
        + GaussianZ.condMutualInformation μ (r ⊗ₖ k) ≠ ⊤ := by
      rw [← hcan1]
      exact hTfin'
    exact (ENNReal.add_ne_top.mp hsum).2
  have hReal1 : (GaussianZ.V11.mutualInformation
        (Measure.map (fun p : Block d × (Block d × Block d) =>
          ((p.1, p.2.2), p.2.1)) (μ.compProd (r ⊗ₖ k)))).toReal
      = (MI (μ.compProd r)).toReal
        + (GaussianZ.condMutualInformation μ (r ⊗ₖ k)).toReal := by
    rw [hcan1, ENNReal.toReal_add hIJfin' hcondFin]
    rw [hMIeq]
  -- second chain decomposition: `I(Q;J,Y) = I(Q;Y) + I(Q;J|Y) ≥ I(Q;Y)`
  let C₂ := GaussianZ.condMutualInformation
      (Measure.map (fun p : Block d × (Block d × Block d) => p.2.2) (μ.compProd (r ⊗ₖ k)))
      (condDistrib (fun p : Block d × (Block d × Block d) => (p.1, p.2.1))
        (fun p => p.2.2) (μ.compProd (r ⊗ₖ k)))
  have hIYfin' : GaussianZ.V11.mutualInformation
      (Measure.map (fun p : Block d × (Block d × Block d) =>
        (p.2.1, p.2.2)) (μ.compProd (r ⊗ₖ k))) ≠ ⊤ := by
    rw [← hMIYeq]
    exact hIYfin
  have hC2Fin : C₂ ≠ ⊤ := by
    have hsum : GaussianZ.V11.mutualInformation
          (Measure.map (fun p : Block d × (Block d × Block d) =>
            (p.2.1, p.2.2)) (μ.compProd (r ⊗ₖ k))) + C₂ ≠ ⊤ := by
      rw [← hcan2]
      exact hTfin'
    exact (ENNReal.add_ne_top.mp hsum).2
  have hReal2 : (GaussianZ.V11.mutualInformation
        (Measure.map (fun p : Block d × (Block d × Block d) =>
          ((p.1, p.2.2), p.2.1)) (μ.compProd (r ⊗ₖ k)))).toReal
      = (MI (qyLaw μ r κ)).toReal + C₂.toReal := by
    rw [hcan2, ENNReal.toReal_add hIYfin' hC2Fin]
    rw [← hMIYeq]
  -- inequality from the chain
  have hKey : (MI (qyLaw μ r κ)).toReal
      ≤ (MI (μ.compProd r)).toReal
        + (GaussianZ.condMutualInformation μ (r ⊗ₖ k)).toReal := by
    have hnonneg : 0 ≤ (GaussianZ.condMutualInformation
        (Measure.map (fun p : Block d × (Block d × Block d) => p.2.2) (μ.compProd (r ⊗ₖ k)))
        (condDistrib (fun p : Block d × (Block d × Block d) => (p.1, p.2.1))
          (fun p => p.2.2) (μ.compProd (r ⊗ₖ k)))).toReal := ENNReal.toReal_nonneg
    linarith [hReal1, hReal2]
  -- joint KL equals the averaged conditional divergence plus e/(2w)
  have hLmean := integral_klDiv_eq_averagedDivergence_add_error w hw μ r κ
    hMean hMoment hEntropy hDint hEint
  have hLjoint := jointKL_eq_integral w μ r κ hJointFin hLint
  -- the conditional identity from `jointKL_eq_condMI_add_output`
  have hRefProd : ∀ j, (r ×ₖ γ) j = (r j).prod (γ j) := fun j => Kernel.prod_apply r γ j
  have hJointFinK : GaussianZ.V11.KL (μ.compProd (r ⊗ₖ k))
      (μ.compProd (r ×ₖ γ)) ≠ ⊤ := by
    simpa only [hΛK, hKk, γ] using hJointFin
  have hlin : (∫⁻ j, klDiv ((r ⊗ₖ k) j) ((r ×ₖ γ) j) ∂μ) ≠ ⊤ := by
    rw [← GaussianZ.ITAKLChain.klDiv_compProd_same_left_eq_lintegral
      (μ := μ) (κ := r ⊗ₖ k) (η := r ×ₖ γ)]
    exact hJointFinK
  have hmeas := GaussianZ.ITAKLChain.measurable_klDiv_kernel
    (κ := r ⊗ₖ k) (η := r ×ₖ γ)
  have hFiberFin : ∀ᵐ j ∂μ, klDiv ((r ⊗ₖ k) j) ((r ×ₖ γ) j) ≠ ⊤ := by
    have hlt := ae_lt_top hmeas hlin
    filter_upwards [hlt] with j hj using hj.ne
  have hDoutInt : Integrable (fun j => (klDiv ((r ⊗ₖ k) j).snd (γ j)).toReal) μ := by
    -- from `jointKL_eq_condMI_add_output` follows directly; reproduce via theorem below
    have hJ := jointKL_eq_condMI_add_output (n := d) (U := Block d) μ r k γ
      (by simpa only [hRefProd] using hFiberFin)
      (by
        have hI := GaussianZ.ITAKLChain.integrable_klDiv_kernel_real
          (μ := μ) (κ := r ⊗ₖ k) (η := r ×ₖ γ) hJointFinK
        simpa only [hRefProd, GaussianZ.V11.KLReal] using hI)
    exact hJ.2.1
  have hJKL := jointKL_eq_condMI_add_output (n := d) (U := Block d) μ r k γ
    (by simpa only [hRefProd] using hFiberFin)
    (by
      have hI := GaussianZ.ITAKLChain.integrable_klDiv_kernel_real
        (μ := μ) (κ := r ⊗ₖ k) (η := r ×ₖ γ) hJointFinK
      simpa only [hRefProd, GaussianZ.V11.KLReal] using hI)
  have hJKL_eq := hJKL.2.2
  -- rewrite `jointKL_eq_integral` left side and the conditional identity
  have hLHS_eq : GaussianZ.V11.KLReal (jointLaw μ r κ)
      (μ.compProd (r ×ₖ γ))
      = averagedDivergence w (μ.compProd r).snd κ + replicaError μ r / (2 * w) := by
    rw [jointKL_eq_integral w μ r κ hJointFin hLint, hLmean]
  have hCondLe : (GaussianZ.condMutualInformation μ (r ⊗ₖ k)).toReal
      ≤ averagedDivergence w (μ.compProd r).snd κ + replicaError μ r / (2 * w) := by
    have hDoutNonneg : 0 ≤ ∫ j, (klDiv ((r ⊗ₖ k) j).snd (γ j)).toReal ∂μ :=
      integral_nonneg fun j => ENNReal.toReal_nonneg
    have hEq : averagedDivergence w (μ.compProd r).snd κ + replicaError μ r / (2 * w)
        = (GaussianZ.condMutualInformation μ (r ⊗ₖ k)).toReal
          + ∫ j, (klDiv ((r ⊗ₖ k) j).snd (γ j)).toReal ∂μ := by
      rw [← hLHS_eq]
      have hJJ : GaussianZ.V11.KLReal (jointLaw μ r κ) (μ.compProd (r ×ₖ γ))
          = GaussianZ.V11.KLReal (μ.compProd (r ⊗ₖ k)) (μ.compProd (r ×ₖ γ)) := by
        rw [hΛK, hKk]
      rw [hJJ, hJKL_eq]
      rfl
    linarith
  linarith [hKey, hCondLe]

end GaussianZ.ITADegraded
