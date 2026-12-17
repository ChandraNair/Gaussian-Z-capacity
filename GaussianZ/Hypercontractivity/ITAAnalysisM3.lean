/-
# ITA 2014, Theorem 2: from attainment on mixtures to the extremal envelope inequality

This file is the *assembly* layer of the attainment argument for Theorem 2 of C. Nair,
"An extremal inequality related to hypercontractivity of Gaussian random variables"
(ITA 2014).  It contains no entropy analysis: the priced entropy is an abstract real-valued
function of a law, and the analytic input (weak upper semicontinuity of differential entropy,
weak lower semicontinuity of mutual information, compactness of the constraint set, portmanteau)
enters as named hypotheses.  What is proved is the part of the paper's proof that runs *after*
the analytic half: the linearisation of the covariance constraint through mixtures ("the
constraint is on the average, not on the support"), and the passage from an attained minimum over
mixtures to Theorem 2's pointwise inequality for the lower convex envelope.

## Table: proved / assumed / left

PROVED here, unconditionally (no `sorry`, no extra axioms; see the `#print axioms` report at the
end of the file):
* `trSecond_bary` : the second-moment trace of the barycentre of a measure `P` on laws equals the
  `P`-average of the traces, `tr(∫ ν dP) = ∫ tr ν dP`.  This is the affine (Giry monad) lemma
  that makes the covariance constraint linear in the mixture; the paper uses it silently when it
  writes the constraint of the averaged law as `∫ Cov(ν) dP ⪯ K`.
* `secondAlong_bary` : the same for every quadratic form `z ↦ ⟨v,z⟩²`, so the Loewner form
  `∫ (Cov ν + m_ν m_νᵀ) dP ⪯ K` of the constraint is linear in `P` as well.
* `isProbabilityMeasure_bary`, `bary_dirac` : the barycentre of a probability measure on laws is a
  law, and the barycentre of `δ_μ` is `μ`.
* `trSecond_of_bary_eq`, `secondAlong_of_bary_eq`, `lower_bound_on_mixtures`,
  `lower_bound_on_mixtures_loewner` : a mixture with barycentre `μ` satisfies every
  second-moment bound that `μ` satisfies, so any value bound valid for admissible mixtures applies
  to it.
* `envAt_le_value` : the envelope is at most the value at any fixed-barycentre mixture.
* `envAt_bounds`, `envAt_bounds_loewner` : the mixture envelope
  `envAt f μ = sInf {∫ f dP : P a probability measure on laws whose barycentre is μ}` satisfies
  `V ≤ envAt f μ ≤ f μ`, in the trace-constrained and in the Loewner-constrained form.
* `extremal_envelope_bound`, `extremal_envelope_bound_loewner` : **Theorem 2's inequality in
  envelope form**: if an admissible law `γ` attains the minimum `V` of the value over admissible
  mixtures, then `f γ ≤ envAt f μ` for every admissible law `μ`.
* `envAt_extremal` : at the extremal law itself the envelope is exact, `envAt f γ = V`.
* `mixture_bound_of_envelope_bound` : conversely, if the envelope at every admissible law is at
  least `V` and the value is bounded below on the admissible class, then `V` bounds the value of
  every admissible mixture.  With `envAt_bounds` this shows that Theorem 2's envelope inequality
  and the value bound for the mixture problem are the same statement — the infimum over laws of
  the envelope and the infimum over mixtures of the value coincide.
* `bary_add`, `bary_smul` : the barycentre is affine in the mixing measure, i.e. the mixture map
  `P ↦ ∫ ν dP` carries convex combinations of mixing measures to convex combinations of laws.
* `admissible_mix` : the admissible class `{P : IsProbabilityMeasure P ∧ ∫ |z|² dP ≤ c}` is convex.
* `mixLaw`, `envAt_mixLaw_le` : **the envelope is convex in the law**,
  `envAt f (a μ + b ν) ≤ a envAt f μ + b envAt f ν` for weights `a + b = 1` (given that the
  mixture envelope is bounded below, which item (D) supplies).  This is the defining property of a
  lower convex envelope, so `envAt` deserves the name.
* `envAt_const` : a sanity check, the envelope of a constant functional is that constant.
* `priced_normal_form`, `ita_theorem2`, `ita_theorem2_normal_form` : the same results written for
  the priced functional `h(Y) - λ p h(X,Y) + λ(p-1) h(X)`, using the identity
  `hY - λp hXY + λ(p-1) hX = (1-λp) hY - λ hX + λp I` when `hXY = hX + hY - I`.

ASSUMED (each an explicit hypothesis, each supplied by another item of the analytic half):
* `hAtt` : attainment of the minimum of `P ↦ ∫ f dP` over the admissible mixtures
  `{P : ∫ |z|² dP ≤ c}` — items (E) compactness and (F) portmanteau/truncation.
* `Integrable f P` : the priced entropy is integrable on the admissible class, so that its
  integral is honest — items (A) the maximum-entropy bound and (D) the sign pattern
  `1-λp < 0`, `-λ < 0`, `0 < λp`.  This hypothesis is not cosmetic: an admissible mixture may put
  mass on singular laws, at which the differential entropy is `-∞`, so for the unregularised
  functional integrability genuinely fails on part of the admissible class.  This is precisely the
  defect repaired by Anantharam–Jog–Nair, Remark 2.2 (redefine the functional as a limsup over
  Gaussian smoothing, which is finite and continuous on the covariance-constrained class); the
  hypothesis `Integrable f P` is the formal counterpart of that repair, and a development that
  takes the AJN definition would discharge it.
* `L ≤ ∫ f dP` on the admissible class (only in `mixture_bound_of_envelope_bound`) : the explicit
  lower bound of item (D).
* `f γ = V`, `tr γ ≤ c` : an admissible extremal law `γ` (in the paper the Gaussian `N(0,K')`)
  realises the attained minimum — the two-copy / Skitović–Darmois half of the paper, not part of
  the analytic half.
The hypotheses `1 < p` and `1/p < λ` in `ita_theorem2` are part of the statement of Theorem 2 but
are not needed for this implication; they enter only when the normal form `(1-λp) h(Y) - λ h(X) +
λp I` is used to read weak lower semicontinuity off the two semicontinuity properties.

LEFT (not in this file, and not derivable from what is here):
* items (A)–(C): the definitions of differential entropy and mutual information and their weak
  semicontinuity;
* items (E), (F): tightness, Prokhorov, portmanteau;
* item (G): the `|U| ≤ 4` purification.  Note that `envAt` allows *all* mixtures with barycentre
  `μ`, not only finitely supported ones, so once the value of a finitely supported mixture is
  identified with the weighted sum of the values (the standard `lintegral`/`integral` computation
  for `∑ wᵢ • δ_{νᵢ}`, not carried out here) one gets `envAt f μ ≤ K[f]_μ` for the paper's lower
  convex envelope `K[f]`; every lower bound proved here for `envAt` would then also bound the
  paper's envelope, with no convexity argument needed.  That identification, and the statement
  that finitely supported mixtures already attain the infimum, are not proved here, nor is
  the arithmetic evaluation of `envAt` at a Gaussian law.
-/
import Mathlib

open MeasureTheory
open scoped ENNReal NNReal

namespace GaussianZ.Hypercontractivity.ITAAnalysisM3

noncomputable section

/-! ### 1. Laws on `R^2`, second moments, and the barycentre of a measure on laws -/

/-- The space of laws of an `R^2`-valued random variable. -/
abbrev Law : Type := ProbabilityMeasure (Fin 2 → ℝ)

/-- The squared Euclidean norm, written out in the two coordinates. -/
def sqNorm (z : Fin 2 → ℝ) : ℝ := (z 0) ^ 2 + (z 1) ^ 2

theorem measurable_sqNorm : Measurable sqNorm := by
  unfold sqNorm; fun_prop

theorem measurable_ofReal_sqNorm :
    Measurable fun z : Fin 2 → ℝ => ENNReal.ofReal (sqNorm z) :=
  ENNReal.measurable_ofReal.comp measurable_sqNorm

/-- The second-moment trace `E |Z|^2` of a measure on `R^2`, in `R≥0∞` so that no integrability
hypothesis is needed.  The Loewner constraint `Cov ⪯ K` implies `E|Z|^2 ≤ tr K`. -/
def trSecond (μ : Measure (Fin 2 → ℝ)) : ℝ≥0∞ := ∫⁻ z, ENNReal.ofReal (sqNorm z) ∂μ

/-- The barycentre of a measure on laws: the law of `Z` obtained by first drawing `ν` from `P`
and then drawing `Z` from `ν`.  This is the mixture, i.e. `Measure.bind`. -/
def bary (P : Measure Law) : Measure (Fin 2 → ℝ) := P.bind fun ν => (ν : Measure (Fin 2 → ℝ))

theorem measurable_bary : Measurable fun ν : Law => (ν : Measure (Fin 2 → ℝ)) :=
  measurable_subtype_coe

/-- **The affine lemma.**  The second-moment trace of a barycentre is the average of the traces.
This is the linearity of the covariance constraint in the mixture, and the technical core of
this file. -/
theorem trSecond_bary (P : Measure Law) :
    trSecond (bary P) = ∫⁻ ν, trSecond ν ∂P := by
  rw [trSecond, bary, Measure.lintegral_bind measurable_bary.aemeasurable
    measurable_ofReal_sqNorm.aemeasurable]
  rfl

/-- The barycentre of a probability measure on laws is a probability measure. -/
theorem isProbabilityMeasure_bary (P : Measure Law) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (bary P) := by
  rw [bary]
  exact isProbabilityMeasure_bind measurable_bary.aemeasurable
    (Filter.Eventually.of_forall fun ν => inferInstance)

/-- The barycentre, as a law. -/
def baryLaw (P : Measure Law) [IsProbabilityMeasure P] : Law :=
  ⟨bary P, isProbabilityMeasure_bary P⟩

@[simp] theorem coe_baryLaw (P : Measure Law) [IsProbabilityMeasure P] :
    (baryLaw P : Measure (Fin 2 → ℝ)) = bary P := rfl

/-- The barycentre of a point mass at `μ` is `μ`. -/
theorem bary_dirac (μ : Law) : bary (Measure.dirac μ) = (μ : Measure (Fin 2 → ℝ)) := by
  rw [bary]
  exact Measure.dirac_bind measurable_bary μ

/-- **The barycentre is affine in the mixing measure (addition).** -/
theorem bary_add (P Q : Measure Law) : bary (P + Q) = bary P + bary Q := by
  ext s hs
  simp only [bary]
  rw [Measure.bind_apply hs measurable_bary.aemeasurable, lintegral_add_measure,
    Measure.add_apply, Measure.bind_apply hs measurable_bary.aemeasurable,
    Measure.bind_apply hs measurable_bary.aemeasurable]

/-- **The barycentre is affine in the mixing measure (scalars).** -/
theorem bary_smul (c : ℝ≥0∞) (P : Measure Law) : bary (c • P) = c • bary P := by
  ext s hs
  simp only [bary]
  rw [Measure.bind_apply hs measurable_bary.aemeasurable, lintegral_smul_measure,
    Measure.smul_apply, Measure.bind_apply hs measurable_bary.aemeasurable, smul_eq_mul]

/-- **The admissible class is convex.**  A convex combination of two probability measures on laws
with second-moment trace at most `c` is again one.  This is the convexity that is used when the
attained minimum is pushed to an extreme point of the admissible set. -/
theorem admissible_mix (c : ℝ≥0∞) {P Q : Measure Law}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hc : (∫⁻ ν, trSecond ν ∂P) ≤ c) (hc' : (∫⁻ ν, trSecond ν ∂Q) ≤ c)
    (t : ℝ≥0) (ht : t ≤ 1) :
    IsProbabilityMeasure ((t : ℝ≥0∞) • P + ((1 - t : ℝ≥0) : ℝ≥0∞) • Q) ∧
      (∫⁻ ν, trSecond ν ∂((t : ℝ≥0∞) • P + ((1 - t : ℝ≥0) : ℝ≥0∞) • Q)) ≤ c := by
  have hcoet : ((t : ℝ≥0) : ℝ≥0∞) + (((1 - t : ℝ≥0)) : ℝ≥0∞) = 1 := by
    rw [← ENNReal.coe_add, add_tsub_cancel_of_le ht, ENNReal.coe_one]
  have hmass : ((t : ℝ≥0∞) • P + ((1 - t : ℝ≥0) : ℝ≥0∞) • Q) Set.univ = 1 := by
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ, measure_univ,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one, hcoet]
  have hint : (∫⁻ ν, trSecond ν ∂((t : ℝ≥0∞) • P + ((1 - t : ℝ≥0) : ℝ≥0∞) • Q))
      = (t : ℝ≥0∞) * (∫⁻ ν, trSecond ν ∂P)
        + ((1 - t : ℝ≥0) : ℝ≥0∞) * (∫⁻ ν, trSecond ν ∂Q) := by
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      smul_eq_mul, smul_eq_mul]
  refine ⟨isProbabilityMeasure_iff.2 hmass, ?_⟩
  rw [hint]
  calc (t : ℝ≥0∞) * (∫⁻ ν, trSecond ν ∂P)
        + ((1 - t : ℝ≥0) : ℝ≥0∞) * (∫⁻ ν, trSecond ν ∂Q)
      ≤ (t : ℝ≥0∞) * c + ((1 - t : ℝ≥0) : ℝ≥0∞) * c := by gcongr
    _ = c := by rw [← add_mul, hcoet, one_mul]

/-- A mixture with barycentre `μ` has the second-moment trace of `μ`. -/
theorem trSecond_of_bary_eq (P : Measure Law) (μ : Law)
    (h : bary P = (μ : Measure (Fin 2 → ℝ))) :
    ∫⁻ ν, trSecond ν ∂P = trSecond (μ : Measure (Fin 2 → ℝ)) := by
  rw [← trSecond_bary P, h]

/-! ### 2. The Loewner form of the constraint

The second-moment matrix of `ν` is defined by its quadratic form `v ↦ ∫ ⟨v,z⟩² dν`.  Writing
`secondAlong v ν` for that quantity, `secondAlong v (bary P) = ∫ secondAlong v ν dP`, so the
matrix-valued constraint `∫ (Cov ν + m_ν m_νᵀ) dP ⪯ K` is linear in `P` componentwise. -/

/-- `∫ ⟨v,z⟩² dν`, the quadratic form of the second-moment matrix of `ν`. -/
def secondAlong (v : Fin 2 → ℝ) (μ : Measure (Fin 2 → ℝ)) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal ((∑ i, v i * z i) ^ 2) ∂μ

theorem measurable_linSq (v : Fin 2 → ℝ) :
    Measurable fun z : Fin 2 → ℝ => (∑ i, v i * z i) ^ 2 := by
  fun_prop

theorem measurable_ofReal_linSq (v : Fin 2 → ℝ) :
    Measurable fun z : Fin 2 → ℝ => ENNReal.ofReal ((∑ i, v i * z i) ^ 2) :=
  ENNReal.measurable_ofReal.comp (measurable_linSq v)

/-- **The affine lemma, Loewner form.** -/
theorem secondAlong_bary (v : Fin 2 → ℝ) (P : Measure Law) :
    secondAlong v (bary P) = ∫⁻ ν, secondAlong v ν ∂P := by
  rw [secondAlong, bary, Measure.lintegral_bind measurable_bary.aemeasurable
    (measurable_ofReal_linSq v).aemeasurable]
  rfl

/-- A mixture with barycentre `μ` has the second-moment matrix of `μ`. -/
theorem secondAlong_of_bary_eq (v : Fin 2 → ℝ) (P : Measure Law) (μ : Law)
    (h : bary P = (μ : Measure (Fin 2 → ℝ))) :
    ∫⁻ ν, secondAlong v ν ∂P = secondAlong v (μ : Measure (Fin 2 → ℝ)) := by
  rw [← secondAlong_bary v P, h]

/-! ### 3. Attainment transfers from mixtures to fixed-barycentre mixtures -/

/-- **Attainment transfers to fixed-barycentre mixtures, trace form.**  Suppose `V` is a lower
bound for the value `∫ f dP` over all admissible probability measures `P` on laws
(`∫ |z|² dP ≤ c`) — this is the conclusion of the attainment argument, `V` being the attained
minimum.  Then `V` bounds from below every mixture whose barycentre is a law `μ` with
`tr(μ) ≤ c`, because any such mixture is itself admissible. -/
theorem lower_bound_on_mixtures (f : Law → ℝ) (c : ℝ≥0∞) (V : ℝ)
    (hAtt : ∀ P : Measure Law, IsProbabilityMeasure P → Integrable f P →
      (∫⁻ ν, trSecond ν ∂P) ≤ c → V ≤ ∫ ν, f ν ∂P)
    (μ : Law) (hμ : trSecond (μ : Measure (Fin 2 → ℝ)) ≤ c)
    (P : Measure Law) [IsProbabilityMeasure P]
    (hb : bary P = (μ : Measure (Fin 2 → ℝ))) (hfint : Integrable f P) :
    V ≤ ∫ ν, f ν ∂P := by
  have hc : (∫⁻ ν, trSecond ν ∂P) ≤ c := by
    rw [trSecond_of_bary_eq P μ hb]; exact hμ
  exact hAtt P ‹IsProbabilityMeasure P› hfint hc

/-- **Attainment transfers to fixed-barycentre mixtures, Loewner form.**  Here the admissible
class is defined by the matrix inequality `∫ ⟨v,z⟩² dP ≤ ⟨v,Kv⟩` for every `v`, which is the
paper's constraint `∫ (Cov ν + m_ν m_νᵀ) dP ⪯ K`. -/
theorem lower_bound_on_mixtures_loewner (f : Law → ℝ) (K : Matrix (Fin 2) (Fin 2) ℝ) (V : ℝ)
    (hAtt : ∀ P : Measure Law, IsProbabilityMeasure P → Integrable f P →
      (∀ v : Fin 2 → ℝ, (∫⁻ ν, secondAlong v ν ∂P) ≤
        ENNReal.ofReal (∑ i, ∑ j, v i * K i j * v j)) → V ≤ ∫ ν, f ν ∂P)
    (μ : Law) (hμ : ∀ v : Fin 2 → ℝ, secondAlong v (μ : Measure (Fin 2 → ℝ)) ≤
      ENNReal.ofReal (∑ i, ∑ j, v i * K i j * v j))
    (P : Measure Law) [IsProbabilityMeasure P]
    (hb : bary P = (μ : Measure (Fin 2 → ℝ))) (hfint : Integrable f P) :
    V ≤ ∫ ν, f ν ∂P := by
  refine hAtt P ‹IsProbabilityMeasure P› hfint (fun v => ?_)
  rw [secondAlong_of_bary_eq v P μ hb]
  exact hμ v

/-! ### 4. The mixture envelope and Theorem 2 -/

/-- The set of values of mixtures with barycentre `μ`.  It is the index set of the paper's lower
convex envelope `K[f]_μ`, except that *all* mixtures are allowed and not only finitely supported
ones, so its infimum is at most the paper's envelope. -/
def envSet (f : Law → ℝ) (μ : Law) : Set ℝ :=
  {a | ∃ P : Measure Law, IsProbabilityMeasure P ∧ bary P = (μ : Measure (Fin 2 → ℝ)) ∧
      Integrable f P ∧ a = ∫ ν, f ν ∂P}

/-- The mixture envelope of `f` at the law `μ`, the formal counterpart of `K[f]_μ`. -/
def envAt (f : Law → ℝ) (μ : Law) : ℝ := sInf (envSet f μ)

/-- **The envelope is at most the value of any fixed-barycentre mixture.**  The only input beyond
the definitions is a lower bound `L` for the value functional on the mixtures with that
barycentre, which is used to make the infimum honest. -/
theorem envAt_le_value (f : Law → ℝ) (μ : Law) {L : ℝ}
    (hL : ∀ P : Measure Law, IsProbabilityMeasure P → Integrable f P →
      (∫⁻ ν, trSecond ν ∂P) ≤ trSecond (μ : Measure (Fin 2 → ℝ)) → L ≤ ∫ ν, f ν ∂P)
    (P : Measure Law) [IsProbabilityMeasure P] (hb : bary P = (μ : Measure (Fin 2 → ℝ)))
    (hfi : Integrable f P) : envAt f μ ≤ ∫ ν, f ν ∂P := by
  have hbdd : BddBelow (envSet f μ) := by
    refine ⟨L, ?_⟩
    rintro a ⟨P', hP', hb', hfi', rfl⟩
    exact hL P' hP' hfi' (le_of_eq (trSecond_of_bary_eq P' μ hb'))
  exact csInf_le hbdd ⟨P, ‹IsProbabilityMeasure P›, hb, hfi, rfl⟩


theorem envSet_nonempty (f : Law → ℝ) (hf : Measurable f) (μ : Law) :
    (envSet f μ).Nonempty := by
  refine ⟨f μ, Measure.dirac μ, inferInstance, bary_dirac μ, ?_,
    (integral_dirac' f μ hf.stronglyMeasurable).symm⟩
  exact integrable_dirac' hf.stronglyMeasurable (by simp)

/-- **The envelope is squeezed.**  Under the attainment hypothesis, for every admissible law `μ`
the mixture envelope at `μ` is bounded below by the attained value `V` and above by the value
`f μ` at the point mass `δ_μ`. -/
theorem envAt_bounds (f : Law → ℝ) (hf : Measurable f) (c : ℝ≥0∞) (V : ℝ)
    (hAtt : ∀ P : Measure Law, IsProbabilityMeasure P → Integrable f P →
      (∫⁻ ν, trSecond ν ∂P) ≤ c → V ≤ ∫ ν, f ν ∂P)
    (μ : Law) (hμ : trSecond (μ : Measure (Fin 2 → ℝ)) ≤ c) :
    V ≤ envAt f μ ∧ envAt f μ ≤ f μ := by
  have hbdd : BddBelow (envSet f μ) := by
    refine ⟨V, ?_⟩
    rintro a ⟨P, hP, hb, hfi, rfl⟩
    exact lower_bound_on_mixtures f c V hAtt μ hμ P hb hfi
  constructor
  · refine le_csInf (envSet_nonempty f hf μ) ?_
    rintro a ⟨P, hP, hb, hfi, rfl⟩
    exact lower_bound_on_mixtures f c V hAtt μ hμ P hb hfi
  · refine csInf_le hbdd ?_
    refine ⟨Measure.dirac μ, inferInstance, bary_dirac μ, ?_,
      (integral_dirac' f μ hf.stronglyMeasurable).symm⟩
    exact integrable_dirac' hf.stronglyMeasurable (by simp)

/-- **The envelope is squeezed, Loewner form.**  The same statement as `envAt_bounds` with the
paper's matrix constraint `∫ ⟨v,z⟩² dP ≤ ⟨v,Kv⟩` (all `v`) instead of the trace constraint. -/
theorem envAt_bounds_loewner (f : Law → ℝ) (hf : Measurable f) (K : Matrix (Fin 2) (Fin 2) ℝ)
    (V : ℝ)
    (hAtt : ∀ P : Measure Law, IsProbabilityMeasure P → Integrable f P →
      (∀ v : Fin 2 → ℝ, (∫⁻ ν, secondAlong v ν ∂P) ≤
        ENNReal.ofReal (∑ i, ∑ j, v i * K i j * v j)) → V ≤ ∫ ν, f ν ∂P)
    (μ : Law) (hμ : ∀ v : Fin 2 → ℝ, secondAlong v (μ : Measure (Fin 2 → ℝ)) ≤
      ENNReal.ofReal (∑ i, ∑ j, v i * K i j * v j)) :
    V ≤ envAt f μ ∧ envAt f μ ≤ f μ := by
  have hbdd : BddBelow (envSet f μ) := by
    refine ⟨V, ?_⟩
    rintro a ⟨P, hP, hb, hfi, rfl⟩
    exact lower_bound_on_mixtures_loewner f K V hAtt μ hμ P hb hfi
  constructor
  · refine le_csInf (envSet_nonempty f hf μ) ?_
    rintro a ⟨P, hP, hb, hfi, rfl⟩
    exact lower_bound_on_mixtures_loewner f K V hAtt μ hμ P hb hfi
  · refine csInf_le hbdd ?_
    refine ⟨Measure.dirac μ, inferInstance, bary_dirac μ, ?_,
      (integral_dirac' f μ hf.stronglyMeasurable).symm⟩
    exact integrable_dirac' hf.stronglyMeasurable (by simp)

/-- **Theorem 2 of ITA 2014, Loewner-constrained envelope form.** -/
theorem extremal_envelope_bound_loewner (f : Law → ℝ) (hf : Measurable f)
    (K : Matrix (Fin 2) (Fin 2) ℝ) (V : ℝ)
    (hAtt : ∀ P : Measure Law, IsProbabilityMeasure P → Integrable f P →
      (∀ v : Fin 2 → ℝ, (∫⁻ ν, secondAlong v ν ∂P) ≤
        ENNReal.ofReal (∑ i, ∑ j, v i * K i j * v j)) → V ≤ ∫ ν, f ν ∂P)
    (γ : Law) (hγval : f γ = V)
    (μ : Law) (hμ : ∀ v : Fin 2 → ℝ, secondAlong v (μ : Measure (Fin 2 → ℝ)) ≤
      ENNReal.ofReal (∑ i, ∑ j, v i * K i j * v j)) :
    f γ ≤ envAt f μ := by
  have h := (envAt_bounds_loewner f hf K V hAtt μ hμ).1
  rw [hγval]
  exact h

/-- **A sanity check: the envelope is not vacuous.**  For a constant functional the envelope is the
constant, so the definitions above have content. -/
theorem envAt_const (a : ℝ) (μ : Law) : envAt (fun _ : Law => a) μ = a := by
  have hsub : envSet (fun _ : Law => a) μ ⊆ {a} := by
    rintro x ⟨P, hP, hb, hfi, rfl⟩
    simp only [Set.mem_singleton_iff]
    rw [integral_const]
    simp
  have hmem : a ∈ envSet (fun _ : Law => a) μ := by
    refine ⟨Measure.dirac μ, inferInstance, bary_dirac μ, ?_, ?_⟩
    · exact integrable_const a
    · rw [integral_const]; simp
  have hbdd : BddBelow (envSet (fun _ : Law => a) μ) :=
    ⟨a, fun b hb => by rw [hsub hb]⟩
  refine le_antisymm (csInf_le hbdd hmem) (le_csInf ⟨a, hmem⟩ (fun b hb => ?_))
  rw [hsub hb]

/-- **Theorem 2 of ITA 2014, trace-constrained envelope form.**  Let `γ` be an admissible law
whose value is the attained minimum `V` of the priced functional over all admissible mixtures (in
the paper, `γ` is the Gaussian `N(0,K')`).  Then for every law `μ` whose second-moment trace is at
most `c`, the mixture envelope of the priced functional at `μ` is at least `f γ`.  This is
Theorem 2's inequality: the priced functional at `γ` is a lower bound for the envelope over all
admissible laws. -/
theorem extremal_envelope_bound (f : Law → ℝ) (hf : Measurable f) (c : ℝ≥0∞) (V : ℝ)
    (hAtt : ∀ P : Measure Law, IsProbabilityMeasure P → Integrable f P →
      (∫⁻ ν, trSecond ν ∂P) ≤ c → V ≤ ∫ ν, f ν ∂P)
    (γ : Law) (hγval : f γ = V)
    (μ : Law) (hμ : trSecond (μ : Measure (Fin 2 → ℝ)) ≤ c) :
    f γ ≤ envAt f μ := by
  have h := (envAt_bounds f hf c V hAtt μ hμ).1
  rw [hγval]
  exact h

/-- **The envelope is exact at the extremal law.**  If `γ` is admissible and `f γ = V` is the
attained minimum, then `envAt f γ = V`: the point mass at `γ` is optimal among mixtures with
barycentre `γ`.  This is the paper's "the minimiser is degenerate" conclusion in the one place
where it can be stated without the two-copy argument. -/
theorem envAt_extremal (f : Law → ℝ) (hf : Measurable f) (c : ℝ≥0∞) (V : ℝ)
    (hAtt : ∀ P : Measure Law, IsProbabilityMeasure P → Integrable f P →
      (∫⁻ ν, trSecond ν ∂P) ≤ c → V ≤ ∫ ν, f ν ∂P)
    (γ : Law) (hγval : f γ = V) (hγadm : trSecond (γ : Measure (Fin 2 → ℝ)) ≤ c) :
    envAt f γ = V := by
  obtain ⟨h1, h2⟩ := envAt_bounds f hf c V hAtt γ hγadm
  rw [hγval] at h2
  exact le_antisymm h2 h1

/-- **The envelope bound is equivalent to the value bound on mixtures, I.**  If `f` is bounded
below on the admissible mixtures by `L` and the envelope of `f` at every admissible law is at
least `V`, then `V` is a lower bound for the value of every admissible mixture.  Together with
`envAt_bounds` (the converse, which needs only the attainment hypothesis) this says that
Theorem 2's envelope inequality and the value bound for the mixture problem are the same
statement: the covariance constraint is on the average, so the two formulations
`inf over laws of K[f]_μ` and `inf over mixtures of ∫ f` coincide. -/
theorem mixture_bound_of_envelope_bound (f : Law → ℝ) (c : ℝ≥0∞) (V L : ℝ)
    (hL : ∀ P : Measure Law, IsProbabilityMeasure P → Integrable f P →
      (∫⁻ ν, trSecond ν ∂P) ≤ c → L ≤ ∫ ν, f ν ∂P)
    (henv : ∀ μ : Law, trSecond (μ : Measure (Fin 2 → ℝ)) ≤ c → V ≤ envAt f μ)
    (P : Measure Law) [IsProbabilityMeasure P] (hP : (∫⁻ ν, trSecond ν ∂P) ≤ c)
    (hfi : Integrable f P) : V ≤ ∫ ν, f ν ∂P := by
  have htr : trSecond ((baryLaw P : Law) : Measure (Fin 2 → ℝ)) ≤ c := by
    rw [coe_baryLaw, trSecond_bary P]; exact hP
  refine le_trans (henv (baryLaw P) htr) ?_
  refine envAt_le_value f (baryLaw P) (L := L) (fun P' hP' hfi' hle => ?_) P ?_ hfi
  · exact hL P' hP' hfi' (le_trans hle htr)
  · rw [coe_baryLaw]

/-! ### 4b. Convexity of the envelope in the law

The defining property of a lower convex envelope is convexity.  Here it is: the mixture envelope of
`f` is subadditive along convex combinations of laws.  The proof is the linearity of the barycentre
in the mixing measure (`bary_add`, `bary_smul`) together with the linearity of the integral. -/

/-- The convex combination `a μ + b ν` of two laws, for weights `a b : ℝ≥0` with `a + b = 1`. -/
def mixLaw (a b : ℝ≥0) (hab : a + b = 1) (μ ν : Law) : Law :=
  ⟨(a : ℝ≥0∞) • (μ : Measure (Fin 2 → ℝ)) + (b : ℝ≥0∞) • (ν : Measure (Fin 2 → ℝ)),
    isProbabilityMeasure_iff.2 (by
      rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ, measure_univ,
        smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.coe_add, hab, ENNReal.coe_one])⟩

@[simp] theorem coe_mixLaw (a b : ℝ≥0) (hab : a + b = 1) (μ ν : Law) :
    (mixLaw a b hab μ ν : Measure (Fin 2 → ℝ))
      = (a : ℝ≥0∞) • (μ : Measure (Fin 2 → ℝ)) + (b : ℝ≥0∞) • (ν : Measure (Fin 2 → ℝ)) := rfl

/-- **The envelope is convex in the law.**  For weights `a + b = 1`,
`envAt f (a μ + b ν) ≤ a envAt f μ + b envAt f ν`.  The boundedness hypothesis on the mixture
envelope is what makes the infimum honest; in the application it is supplied by the explicit lower
bound of item (D). -/
theorem envAt_mixLaw_le (f : Law → ℝ) (hf : Measurable f) (a b : ℝ≥0) (hab : a + b = 1)
    (μ ν : Law) (hbdd : BddBelow (envSet f (mixLaw a b hab μ ν))) :
    envAt f (mixLaw a b hab μ ν) ≤ (a : ℝ) * envAt f μ + (b : ℝ) * envAt f ν := by
  have key : ∀ a₁ ∈ envSet f μ, ∀ a₂ ∈ envSet f ν,
      envAt f (mixLaw a b hab μ ν) ≤ (a : ℝ) * a₁ + (b : ℝ) * a₂ := by
    rintro a₁ ⟨P₁, hP₁, hb₁, hfi₁, rfl⟩ a₂ ⟨P₂, hP₂, hb₂, hfi₂, rfl⟩
    have hprob : IsProbabilityMeasure ((a : ℝ≥0∞) • P₁ + (b : ℝ≥0∞) • P₂) := by
      refine isProbabilityMeasure_iff.2 ?_
      rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ, measure_univ,
        smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.coe_add, hab, ENNReal.coe_one]
    have hbary : bary ((a : ℝ≥0∞) • P₁ + (b : ℝ≥0∞) • P₂)
        = (↑(mixLaw a b hab μ ν) : Measure (Fin 2 → ℝ)) := by
      rw [bary_add, bary_smul, bary_smul, hb₁, hb₂, coe_mixLaw]
    have hA : Integrable f ((a : ℝ≥0∞) • P₁) := hfi₁.smul_measure_nnreal (c := a)
    have hB : Integrable f ((b : ℝ≥0∞) • P₂) := hfi₂.smul_measure_nnreal (c := b)
    have hint : Integrable f ((a : ℝ≥0∞) • P₁ + (b : ℝ≥0∞) • P₂) := hA.add_measure hB
    have hval : (∫ ν', f ν' ∂((a : ℝ≥0∞) • P₁ + (b : ℝ≥0∞) • P₂))
        = (a : ℝ) * (∫ ν', f ν' ∂P₁) + (b : ℝ) * (∫ ν', f ν' ∂P₂) := by
      rw [integral_add_measure hA hB, integral_smul_measure, integral_smul_measure]
      simp
    exact csInf_le hbdd ⟨_, hprob, hbary, hint, hval.symm⟩
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  obtain ⟨a₁, ha₁, hlt₁⟩ :=
    exists_lt_of_csInf_lt (envSet_nonempty f hf μ) (lt_add_of_pos_right _ hε)
  obtain ⟨a₂, ha₂, hlt₂⟩ :=
    exists_lt_of_csInf_lt (envSet_nonempty f hf ν) (lt_add_of_pos_right _ hε)
  have hk := key a₁ ha₁ a₂ ha₂
  have ha0 : (0 : ℝ) ≤ (a : ℝ) := a.2
  have hb0 : (0 : ℝ) ≤ (b : ℝ) := b.2
  have hsum : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  have hε' : (a : ℝ) * a₁ + (b : ℝ) * a₂
      ≤ (a : ℝ) * envAt f μ + (b : ℝ) * envAt f ν + ε := by
    have h₁ : (a : ℝ) * a₁ ≤ (a : ℝ) * (envAt f μ + ε) :=
      mul_le_mul_of_nonneg_left hlt₁.le ha0
    have h₂ : (b : ℝ) * a₂ ≤ (b : ℝ) * (envAt f ν + ε) :=
      mul_le_mul_of_nonneg_left hlt₂.le hb0
    nlinarith [h₁, h₂]
  linarith [hk, hε']

/-! ### 5. The priced functional of the paper -/

/-- The priced entropy `h(Y) - λ p h(X,Y) + λ(p-1) h(X)` of a law of `(X,Y)`, the functional
minimised in Theorem 2.  The three entropy functions are abstract here; the analytic half of the
proof supplies them. -/
def priced (hX hY hXY : Law → ℝ) (p lam : ℝ) : Law → ℝ :=
  fun ν => hY ν - lam * p * hXY ν + lam * (p - 1) * hX ν

/-- The normal form of the priced entropy: with the identity `h(X,Y) = h(X) + h(Y) - I(X;Y)` the
functional becomes `(1-λp) h(Y) - λ h(X) + λp I(X;Y)`, whose coefficients are `(-,-,+)` at
`1 < p`, `1/p < λ`; this is the form in which weak lower semicontinuity is read off, since `h` is
weakly upper semicontinuous and `I` is weakly lower semicontinuous. -/
theorem priced_normal_form (hX hY hXY I : Law → ℝ) (p lam : ℝ)
    (hident : ∀ ν, hXY ν = hX ν + hY ν - I ν) (ν : Law) :
    priced hX hY hXY p lam ν = (1 - lam * p) * hY ν - lam * hX ν + lam * p * I ν := by
  simp only [priced, hident ν]; ring

/-- **Theorem 2 of ITA 2014, for the priced entropy.**  Let `1 < p` and `1/p < λ`, and suppose
that the priced entropy is integrable on, and attains its minimum `V` over, the admissible
mixtures `{P : ∫ |z|² dP ≤ c}`, the minimum being attained at a law `γ` of that class.  Then for
every law `μ` with `tr(μ) ≤ c` the mixture envelope of the priced entropy at `μ` is at least the
extremal value at `γ`. -/
theorem ita_theorem2 (p lam : ℝ) (_hp : 1 < p) (_h1p : 1 / p < lam)
    (hX hY hXY : Law → ℝ) (c : ℝ≥0∞) (V : ℝ)
    (hf : Measurable (priced hX hY hXY p lam))
    (hAtt : ∀ P : Measure Law, IsProbabilityMeasure P → Integrable (priced hX hY hXY p lam) P →
      (∫⁻ ν, trSecond ν ∂P) ≤ c → V ≤ ∫ ν, priced hX hY hXY p lam ν ∂P)
    (γ : Law) (hγval : priced hX hY hXY p lam γ = V)
    (μ : Law) (hμ : trSecond (μ : Measure (Fin 2 → ℝ)) ≤ c) :
    priced hX hY hXY p lam γ ≤ envAt (priced hX hY hXY p lam) μ :=
  extremal_envelope_bound (priced hX hY hXY p lam) hf c V hAtt γ hγval μ hμ

/-- The same inequality in the normal form `(1-λp) h(Y) - λ h(X) + λp I(X;Y)` of the priced
entropy, using the identity `h(X,Y) = h(X) + h(Y) - I(X;Y)`. -/
theorem ita_theorem2_normal_form (p lam : ℝ) (hp : 1 < p) (h1p : 1 / p < lam)
    (hX hY hXY I : Law → ℝ) (hident : ∀ ν, hXY ν = hX ν + hY ν - I ν)
    (c : ℝ≥0∞) (V : ℝ)
    (hf : Measurable (priced hX hY hXY p lam))
    (hAtt : ∀ P : Measure Law, IsProbabilityMeasure P → Integrable (priced hX hY hXY p lam) P →
      (∫⁻ ν, trSecond ν ∂P) ≤ c → V ≤ ∫ ν, priced hX hY hXY p lam ν ∂P)
    (γ : Law) (hγval : priced hX hY hXY p lam γ = V)
    (μ : Law) (hμ : trSecond (μ : Measure (Fin 2 → ℝ)) ≤ c) :
    (1 - lam * p) * hY γ - lam * hX γ + lam * p * I γ
      ≤ envAt (priced hX hY hXY p lam) μ := by
  rw [← priced_normal_form hX hY hXY I p lam hident γ]
  exact ita_theorem2 p lam hp h1p hX hY hXY c V hf hAtt γ hγval μ hμ

end

end GaussianZ.Hypercontractivity.ITAAnalysisM3

#print axioms GaussianZ.Hypercontractivity.ITAAnalysisM3.trSecond_bary
#print axioms GaussianZ.Hypercontractivity.ITAAnalysisM3.bary_add
#print axioms GaussianZ.Hypercontractivity.ITAAnalysisM3.bary_smul
#print axioms GaussianZ.Hypercontractivity.ITAAnalysisM3.admissible_mix
#print axioms GaussianZ.Hypercontractivity.ITAAnalysisM3.isProbabilityMeasure_bary
#print axioms GaussianZ.Hypercontractivity.ITAAnalysisM3.bary_dirac
#print axioms GaussianZ.Hypercontractivity.ITAAnalysisM3.trSecond_of_bary_eq
#print axioms GaussianZ.Hypercontractivity.ITAAnalysisM3.secondAlong_of_bary_eq
#print axioms GaussianZ.Hypercontractivity.ITAAnalysisM3.lower_bound_on_mixtures
#print axioms GaussianZ.Hypercontractivity.ITAAnalysisM3.envAt_le_value
#print axioms GaussianZ.Hypercontractivity.ITAAnalysisM3.coe_mixLaw
#print axioms GaussianZ.Hypercontractivity.ITAAnalysisM3.envAt_mixLaw_le
#print axioms GaussianZ.Hypercontractivity.ITAAnalysisM3.secondAlong_bary
#print axioms GaussianZ.Hypercontractivity.ITAAnalysisM3.lower_bound_on_mixtures_loewner
#print axioms GaussianZ.Hypercontractivity.ITAAnalysisM3.envAt_extremal
#print axioms GaussianZ.Hypercontractivity.ITAAnalysisM3.envAt_bounds
#print axioms GaussianZ.Hypercontractivity.ITAAnalysisM3.extremal_envelope_bound_loewner
#print axioms GaussianZ.Hypercontractivity.ITAAnalysisM3.mixture_bound_of_envelope_bound
#print axioms GaussianZ.Hypercontractivity.ITAAnalysisM3.envAt_const
#print axioms GaussianZ.Hypercontractivity.ITAAnalysisM3.extremal_envelope_bound
#print axioms GaussianZ.Hypercontractivity.ITAAnalysisM3.priced_normal_form
#print axioms GaussianZ.Hypercontractivity.ITAAnalysisM3.ita_theorem2
#print axioms GaussianZ.Hypercontractivity.ITAAnalysisM3.ita_theorem2_normal_form
