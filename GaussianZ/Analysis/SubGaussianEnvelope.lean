import GaussianZ.Analysis.SubGaussianMoments
import GaussianZ.Analysis.OUThirdMoment
import Mathlib.Probability.Moments.SubGaussian

/-!
# Directional and norm tails from the frozen vector MGF

This is a bounded component of the time-uniform OU envelope audit. It uses the
actual public `OUModel.HasSubgaussianMGF` interface, not a scalar surrogate.
-/

namespace GaussianZ.OUModel

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- One-sided unit-direction Chernoff bound, inherited from the actual frozen
vector MGF by the public `hasSubgaussianMGF_inner_of_vector` construction. -/
lemma measureReal_inner_ge_le_exp {μ : Measure E} [IsProbabilityMeasure μ]
    {K : ℝ} (hK : 0 ≤ K) (h : HasSubgaussianMGF μ K)
    (t : E) (ht : ‖t‖ = 1) {R : ℝ} (hR : 0 ≤ R) :
    μ.real {x : E | R ≤ inner ℝ t x} ≤ Real.exp (-R ^ 2 / (2 * K)) := by
  convert (hasSubgaussianMGF_inner_of_vector hK h t).measure_ge_le hR using 1 <;>
    simp [ht] <;> rfl

/-- Two-sided unit-direction tail bound. The negative side is obtained by
applying the vector MGF at `-t`, so no centering assumption is introduced. -/
lemma measureReal_abs_inner_ge_le_two_mul_exp {μ : Measure E}
    [IsProbabilityMeasure μ] {K : ℝ} (hK : 0 ≤ K)
    (h : HasSubgaussianMGF μ K) (t : E) (ht : ‖t‖ = 1)
    {R : ℝ} (hR : 0 ≤ R) :
    μ.real {x : E | R ≤ |inner ℝ t x|} ≤
      2 * Real.exp (-R ^ 2 / (2 * K)) := by
  have hset : {x : E | R ≤ |inner ℝ t x|} ⊆
      {x : E | R ≤ inner ℝ t x} ∪ {x : E | R ≤ inner ℝ (-t) x} := by
    intro x hx
    simp only [Set.mem_setOf_eq] at hx
    rw [le_abs] at hx
    rcases hx with hxpos | hxneg
    · exact Or.inl hxpos
    · exact Or.inr (by simpa using hxneg)
  calc
    μ.real {x : E | R ≤ |inner ℝ t x|} ≤
        μ.real ({x : E | R ≤ inner ℝ t x} ∪ {x : E | R ≤ inner ℝ (-t) x}) :=
      measureReal_mono hset (by finiteness)
    _ ≤ μ.real {x : E | R ≤ inner ℝ t x} +
        μ.real {x : E | R ≤ inner ℝ (-t) x} := measureReal_union_le _ _
    _ ≤ Real.exp (-R ^ 2 / (2 * K)) + Real.exp (-R ^ 2 / (2 * K)) := by
      apply add_le_add
      · exact measureReal_inner_ge_le_exp hK h t ht hR
      · simpa using measureReal_inner_ge_le_exp hK h (-t) (by simp [ht]) hR
    _ = 2 * Real.exp (-R ^ 2 / (2 * K)) := by ring

/-- Finite-dimensional norm tail from a union over an orthonormal coordinate
basis. The exponent degrades only by the dimension; no centering or extra
polynomial moment is assumed. -/
lemma measureReal_norm_ge_le_two_mul_card_mul_exp {ι : Type*} [Fintype ι]
    [Nonempty ι] {μ : Measure E} [IsProbabilityMeasure μ]
    {K : ℝ} (hK : 0 ≤ K) (h : HasSubgaussianMGF μ K)
    (b : OrthonormalBasis ι ℝ E) {R : ℝ} (hR : 0 ≤ R) :
    μ.real {x : E | R ≤ ‖x‖} ≤
      2 * (Fintype.card ι : ℝ) *
        Real.exp (-R ^ 2 / (2 * K * (Fintype.card ι : ℝ))) := by
  let d : ℝ := (Fintype.card ι : ℝ)
  let ρ : ℝ := R / Real.sqrt d
  have hd : 0 < d := by
    dsimp [d]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)
  have hsqrt : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  have hρ : 0 ≤ ρ := div_nonneg hR hsqrt.le
  have hρsq : ρ ^ 2 = R ^ 2 / d := by
    dsimp [ρ]
    rw [div_pow, Real.sq_sqrt hd.le]
  have hsubset : {x : E | R ≤ ‖x‖} ⊆
      ⋃ i, {x : E | ρ ≤ |inner ℝ (b i) x|} := by
    intro x hx
    by_contra hnot
    have hcoord : ∀ i, |inner ℝ (b i) x| < ρ := by
      intro i
      exact lt_of_not_ge fun hi ↦ hnot (Set.mem_iUnion.mpr ⟨i, hi⟩)
    have hsqcoord : ∀ i ∈ Finset.univ, inner ℝ (b i) x ^ 2 < ρ ^ 2 := by
      intro i _hi
      have hi := hcoord i
      have habs : 0 ≤ |inner ℝ (b i) x| := abs_nonneg _
      rw [← sq_abs]
      nlinarith
    have hsq : ‖x‖ ^ 2 < R ^ 2 := by
      calc
        ‖x‖ ^ 2 = ∑ i, inner ℝ (b i) x ^ 2 := (b.sum_sq_inner_right x).symm
        _ < ∑ _i : ι, ρ ^ 2 := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty hsqcoord
        _ = R ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [hρsq]
          field_simp [hd.ne']
          dsimp [d]
          ring
    have hnormsq : R ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ hR hx 2
    exact (not_lt_of_ge hnormsq) hsq
  calc
    μ.real {x : E | R ≤ ‖x‖} ≤
        μ.real (⋃ i, {x : E | ρ ≤ |inner ℝ (b i) x|}) :=
      measureReal_mono hsubset (by finiteness)
    _ ≤ ∑ i, μ.real {x : E | ρ ≤ |inner ℝ (b i) x|} :=
      measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : ι, 2 * Real.exp (-R ^ 2 / (2 * K * d)) := by
      apply Finset.sum_le_sum
      intro i _hi
      have hi := measureReal_abs_inner_ge_le_two_mul_exp hK h (b i)
        (b.norm_eq_one i) hρ
      have hexp : -ρ ^ 2 / (2 * K) = -R ^ 2 / (2 * K * d) := by
        rw [hρsq]
        ring
      simpa only [hexp] using hi
    _ = 2 * (Fintype.card ι : ℝ) *
        Real.exp (-R ^ 2 / (2 * K * (Fintype.card ι : ℝ))) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp [d]
      ring

/-- Standard-basis specialization, with the actual `finrank` as the dimension. -/
lemma measureReal_norm_ge_le_two_mul_finrank_mul_exp {μ : Measure E}
    [IsProbabilityMeasure μ] {K : ℝ} (hK : 0 ≤ K)
    (h : HasSubgaussianMGF μ K) (hd : 0 < Module.finrank ℝ E)
    {R : ℝ} (hR : 0 ≤ R) :
    μ.real {x : E | R ≤ ‖x‖} ≤
      2 * (Module.finrank ℝ E : ℝ) *
        Real.exp (-R ^ 2 / (2 * K * (Module.finrank ℝ E : ℝ))) := by
  letI : Nonempty (Fin (Module.finrank ℝ E)) := Fin.pos_iff_nonempty.mp hd
  simpa only [Fintype.card_fin] using
    measureReal_norm_ge_le_two_mul_card_mul_exp hK h
      (stdOrthonormalBasis ℝ E) hR

/-- The same explicit norm tail holds at every OU time with the original
constant `K`, by public OU-MGF persistence. -/
lemma measureReal_norm_ge_ouLaw_le_two_mul_finrank_mul_exp {μ : Measure E}
    [IsProbabilityMeasure μ] {K z : ℝ} (hK : 1 ≤ K)
    (h : HasSubgaussianMGF μ K) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hd : 0 < Module.finrank ℝ E) {R : ℝ} (hR : 0 ≤ R) :
    (ouLaw μ z).real {x : E | R ≤ ‖x‖} ≤
      2 * (Module.finrank ℝ E : ℝ) *
        Real.exp (-R ^ 2 / (2 * K * (Module.finrank ℝ E : ℝ))) := by
  letI : IsProbabilityMeasure (ouLaw μ z) := by
    unfold ouLaw
    infer_instance
  exact measureReal_norm_ge_le_two_mul_finrank_mul_exp (zero_le_one.trans hK)
    (hasSubgaussianMGF_ouLaw h hK hz0 hz1) hd hR

end
end GaussianZ.OUModel

#print axioms GaussianZ.OUModel.measureReal_inner_ge_le_exp
#print axioms GaussianZ.OUModel.measureReal_abs_inner_ge_le_two_mul_exp
#print axioms GaussianZ.OUModel.measureReal_norm_ge_le_two_mul_card_mul_exp
#print axioms GaussianZ.OUModel.measureReal_norm_ge_le_two_mul_finrank_mul_exp
#print axioms GaussianZ.OUModel.measureReal_norm_ge_ouLaw_le_two_mul_finrank_mul_exp


/-!
# Exact public compositions used by the MGF envelope audit

These are deliberately bounded fixed-time and pointwise-reduction components.
No `HasInteriorCrossEntropyBound` or dissipation-chain theorem is asserted.
-/

namespace GaussianZ.OUModel.Dissipation

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set
open scoped ENNReal NNReal RealInnerProductSpace Topology ContDiff BigOperators
open GaussianZ.OUModel GaussianZ.OUModel.DeBruijn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The MGF second moment discharges the actual public fixed-time source
integrability theorem, for every output point. -/
lemma integrable_source_ouGaussianDensityDeriv_of_vectorMGF
    (μ : Measure E) [IsProbabilityMeasure μ] {K z : ℝ}
    (hK : 0 ≤ K) (h : HasSubgaussianMGF μ K)
    (hz0 : 0 < z) (hz1 : z < 1) (y : E) :
    Integrable (fun h : E ↦ ouGaussianDensityDeriv z h y) μ := by
  exact (GaussianZ.OUModel.integrable_ouGaussianDensityDeriv_and_hasDerivAt_vectorMixtureDensity_of_interior
      μ hz0 hz1 (integrable_norm_pow_of_vector_hasSubgaussianMGF hK h 2) y).1

/-- The exact public #162 noncompact weak identity, with its third source
moment supplied by #157 rather than added as a new assumption. -/
theorem noncompactWeak_of_vectorMGF
    (μ : Measure E) [IsProbabilityMeasure μ] {K z : ℝ}
    (hK : 0 ≤ K) (h : HasSubgaussianMGF μ K)
    (hz0 : 0 < z) (hz1 : z < 1)
    (s : SmoothFiniteRelativeFisherSetting μ) :
    (2 * z) * (∫ y : E, ouVolumeTimeDeriv μ z y * ouLogRatio μ z y ∂volume) =
      z * ouConditionalSourceScoreSq μ s z := by
  exact noncompactWeak_of_thirdMoment μ s hz0 hz1
    (integrable_norm_pow_of_vector_hasSubgaussianMGF hK h 3)

/-- The actual public log-ratio/product reduction with the MGF second moment.
This remains a pointwise reduction, not a uniform volume-integrable majorant. -/
theorem exists_interior_crossEntropy_pointwise_of_vectorMGF
    (μ : Measure E) [IsProbabilityMeasure μ] {K : ℝ}
    (hK : 0 ≤ K) (h : HasSubgaussianMGF μ K) {a b : ℝ}
    (ha : 0 < a) (hb : b < 1) :
    ∃ C : ℝ, ∀ w ∈ Set.Icc a b, ∀ y : E,
      ‖ouVolumeCrossEntropyDeriv μ w y‖ ≤
        |ouVolumeTimeDeriv μ w y| * (C * (1 + ‖y‖ ^ 2) + 1) := by
  exact exists_interior_crossEntropyDeriv_pointwise_bound μ
    (integrable_norm_pow_of_vector_hasSubgaussianMGF hK h 2) ha hb

end
end GaussianZ.OUModel.Dissipation

#print axioms GaussianZ.OUModel.Dissipation.integrable_source_ouGaussianDensityDeriv_of_vectorMGF
#print axioms GaussianZ.OUModel.Dissipation.noncompactWeak_of_vectorMGF
#print axioms GaussianZ.OUModel.Dissipation.exists_interior_crossEntropy_pointwise_of_vectorMGF
