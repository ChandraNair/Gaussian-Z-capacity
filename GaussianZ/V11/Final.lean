import GaussianZ.V11.Part2
import GaussianZ.V11.ReproductionBridge

/-! # Main reduction with only the strengthened OU contraction remaining
All measure-theoretic parts of the rate–distortion construction, including
attainment, finiteness, posterior characterization and (7),(8),(20), have
been established. The single residual hypothesis is the unit-variance,
centered 8-subgaussian Ornstein–Uhlenbeck divergence contraction. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace GaussianZ.V11

/-- A certificate exists almost everywhere in the original auxiliary, given
only the actual unit-Gaussian OU contraction. -/
theorem reproductionCertificates_of_OUContraction (R : Reference) (n : ℕ)
    (hOU : OUContraction n) {U : Type} [MeasurableSpace U] (t : Trial n U) (hc : Centered t) :
    ∀ᵐ u ∂t.P_U, ∃ Q : Reproduction n, ReproductionCertificate R t u Q := by
  have hℓ : 0 < 8*R.a := by positivity [R.a_pos]
  have hOut := Smoothing.trial_outputsFinite t R.N₂ R.N₂_pos
  filter_upwards [t.finiteMoment_Y1_given_U_ae, t.finiteMoment_T_given_U_ae R.N₂,
    t.finiteMoment_Y2_given_U_ae R.N₂, hOut.2.2.1.1, hOut.2.2.2.1, hOut.2.1.1,
    t.conditional_output_means hc R.N₂] with u hM₁ hMT hM₂ hE₁ hET hE₂ hMean
  obtain ⟨w⟩ := exists_gibbsReproduction (t.P_Y1_given_U u) hM₁ (8*R.a) hℓ
  let Q := w.Q
  have hY : HasFiniteSecondMoment (Q.ν.bind ⇑Q.κ) := by rw [w.marginal]; exact hM₁
  have hGibbs : Q.IQ Q.κ = ∫ p, PosteriorComparison.logRatio Q.ν (8*R.a) p.1 p.2 ∂(Q.ν.compProd Q.κ) := by
    rw [w.score]
    apply integral_congr_ae
    exact ae_of_all _ fun p => by
      change Reproduction.gibbsScore Q.ν (8*R.a) p.swap = PosteriorComparison.logRatio Q.ν (8*R.a) p.1 p.2
      rw [PosteriorComparison.logRatio_eq Q.ν _ hℓ]
      simp [Reproduction.gibbsScore, Reproduction.distortion]; ring
  have hPosterior := PosteriorComparison.equation7 R Q w.finitePower hY w.subgaussian w.finiteMI hGibbs
  refine ⟨Q, ?_⟩
  exact ReproductionCertificate.of_kernel R t u hc Q w.finitePower w.marginal w.posteriorMean
    w.finiteMI hM₁ hMT hM₂ hE₁ hET hE₂ hMean.1 hMean.2.1 hMean.2.2
    hPosterior hOU w.subgaussian

/-- The full Gaussian-Z dual optimality result follows from the one remaining
unit-reference analytic inequality (11), specialized to K=8. -/
theorem gaussianOptimality_of_OUContraction (R : Reference) (n : ℕ) (hOU : OUContraction n) :
    GaussianOptimality R n :=
  gaussianOptimality_of_reproduction R n (reproductionCertificates_of_OUContraction R n hOU)

end GaussianZ.V11
