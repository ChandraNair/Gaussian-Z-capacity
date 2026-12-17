/-
# The 45-degree rotation identity (`eq:rotation-identity`)

For a probability law `P` on a finite-dimensional real inner product space `E` and an
independent standard Gaussian `G ~ stdGaussian E`, put

    H_+ = (H + G) / sqrt 2,   H_- = (H - G) / sqrt 2.

This file proves the exact orthogonal rotation identity of the manuscript,

    D(P_H ‖ gamma) = 2 D(P_{H_+} ‖ gamma) + I(H_+ ; H_-),

in extended-real form (`rotation_kl_identity`) and, when `D(P_H ‖ gamma) < ∞`, in real
form (`rotation_kl_identity_real`).

The proof is the one recorded in `research/rotation-identity-check`: the map
`(h,g) ↦ ((h+g)/sqrt 2, (h-g)/sqrt 2)` is an orthogonal (self-inverse) linear map of the
Hilbert product `WithLp 2 (E × E)`, hence preserves `gamma ⊗ gamma`; `klDiv` is invariant
under a measurable equivalence; the product identity and the product-reference
decomposition of `klDiv` (from `GaussianZ.ITAKLChain`) give the display.
-/
import GaussianZ.Hypercontractivity.ITAKLChain

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped ENNReal InnerProductSpace

namespace GaussianZ.ITARotation

open GaussianZ.ITAKLChain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

section Rotation

private def c : ℝ := Real.sqrt 2 / 2

private lemma c_sq : c ^ 2 = 1 / 2 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  unfold c
  nlinarith

private lemma c_nonneg : 0 ≤ c := by unfold c; positivity

/-- The orthogonal rotation of an independent pair on the genuine Hilbert product
`WithLp 2 (E × E)`. -/
def rotateLp : WithLp 2 (E × E) ≃ₗᵢ[ℝ] WithLp 2 (E × E) where
  toFun p := WithLp.toLp 2 (c • (p.fst + p.snd), c • (p.fst - p.snd))
  invFun p := WithLp.toLp 2 (c • (p.fst + p.snd), c • (p.fst - p.snd))
  left_inv p := by
    apply (WithLp.equiv 2 (E × E)).injective
    change (c • (c • (p.fst + p.snd) + c • (p.fst - p.snd)),
      c • (c • (p.fst + p.snd) - c • (p.fst - p.snd))) = (p.fst,p.snd)
    congr 1 <;> simp only [smul_add, smul_sub, smul_smul, ← pow_two, c_sq]
    all_goals module
  right_inv p := by
    apply (WithLp.equiv 2 (E × E)).injective
    change (c • (c • (p.fst + p.snd) + c • (p.fst - p.snd)),
      c • (c • (p.fst + p.snd) - c • (p.fst - p.snd))) = (p.fst,p.snd)
    congr 1 <;> simp only [smul_add, smul_sub, smul_smul, ← pow_two, c_sq]
    all_goals module
  map_add' x y := by
    apply (WithLp.equiv 2 (E × E)).injective
    change (c • (x.fst + y.fst + (x.snd + y.snd)),
      c • (x.fst + y.fst - (x.snd + y.snd))) =
      (c • (x.fst + x.snd) + c • (y.fst + y.snd),
       c • (x.fst - x.snd) + c • (y.fst - y.snd))
    congr 1 <;> module
  map_smul' r p := by
    apply (WithLp.equiv 2 (E × E)).injective
    change (c • (r • p.fst + r • p.snd), c • (r • p.fst - r • p.snd)) =
      (r • (c • (p.fst + p.snd)), r • (c • (p.fst - p.snd)))
    congr 1 <;> module
  norm_map' p := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    change ‖c • (p.fst + p.snd)‖ ^ 2 + ‖c • (p.fst - p.snd)‖ ^ 2 =
      ‖p.fst‖ ^ 2 + ‖p.snd‖ ^ 2
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg c_nonneg, mul_pow, c_sq]
    linarith [parallelogram_law_with_norm ℝ p.fst p.snd]

/-- The same rotation as a measurable equivalence of the plain product space. -/
def rotate : (E × E) ≃ᵐ (E × E) :=
  (MeasurableEquiv.toLp 2 (E × E)).trans
    (rotateLp.toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 (E × E)).symm)

lemma rotate_apply (p : E × E) :
    rotate p = (c • (p.1 + p.2), c • (p.1 - p.2)) := rfl

/-- The independent standard Gaussian pair is a standard Gaussian on the Hilbert product. -/
lemma stdGaussian_prod_toLp :
    ((stdGaussian E).prod (stdGaussian E)).map (WithLp.toLp 2) =
      stdGaussian (WithLp 2 (E × E)) := by
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_prod, charFun_stdGaussian, charFun_stdGaussian, charFun_stdGaussian,
      ← Complex.exp_add]
  congr 1
  norm_cast
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change -‖t.fst‖ ^ 2 / 2 + -‖t.snd‖ ^ 2 / 2 = -(‖t.fst‖ ^ 2 + ‖t.snd‖ ^ 2) / 2
  ring

/-- Invariance of the standard Gaussian pair under the 45-degree rotation. -/
theorem stdGaussian_prod_rotate :
    ((stdGaussian E).prod (stdGaussian E)).map rotate =
      (stdGaussian E).prod (stdGaussian E) := by
  let e : E × E ≃ᵐ WithLp 2 (E × E) := MeasurableEquiv.toLp 2 (E × E)
  apply e.measurableEmbedding.map_injective
  rw [Measure.map_map e.measurable rotate.measurable]
  have hfun : (⇑e ∘ ⇑(rotate : (E × E) ≃ᵐ (E × E))) =
      ⇑(rotateLp : WithLp 2 (E × E) ≃ₗᵢ[ℝ] WithLp 2 (E × E)) ∘ ⇑e := rfl
  rw [hfun, ← Measure.map_map (by fun_prop) e.measurable]
  change (((stdGaussian E).prod (stdGaussian E)).map (WithLp.toLp 2)).map rotateLp =
    ((stdGaussian E).prod (stdGaussian E)).map (WithLp.toLp 2)
  rw [stdGaussian_prod_toLp, stdGaussian_map]

/-- Joint law of the rotated pair `(H_+, H_-)` for `H ~ P` and an independent standard
Gaussian `G`. -/
def rotatedPairLaw (P : Measure E) : Measure (E × E) :=
  (P.prod (stdGaussian E)).map rotate

/-- The half-noise law `H_{1/2} = (H + G) / sqrt 2`. -/
def halfSmoothing (P : Measure E) : Measure E :=
  (P.prod (stdGaussian E)).map (fun p : E × E =>
    Real.sqrt (1 / 2) • (p.1 + p.2))

instance rotatedPairLaw_isProbability (P : Measure E) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (rotatedPairLaw P) := by
  unfold rotatedPairLaw
  infer_instance

lemma rotatedPairLaw_fst (P : Measure E) :
    (rotatedPairLaw P).fst = halfSmoothing P := by
  have hc : c = Real.sqrt (1 / 2) := by
    apply (sq_eq_sq₀ c_nonneg (Real.sqrt_nonneg _)).mp
    rw [c_sq, Real.sq_sqrt (by positivity)]
  unfold Measure.fst rotatedPairLaw halfSmoothing
  rw [Measure.map_map measurable_fst rotate.measurable]
  congr 1
  funext p
  simp only [Function.comp_apply, rotate_apply]
  rw [hc]

lemma rotatedPairLaw_snd (P : Measure E) :
    (rotatedPairLaw P).snd = halfSmoothing P := by
  have hc : c = Real.sqrt (1 / 2) := by
    apply (sq_eq_sq₀ c_nonneg (Real.sqrt_nonneg _)).mp
    rw [c_sq, Real.sq_sqrt (by positivity)]
  have hg : (stdGaussian E).map (fun x : E => -x) = stdGaussian E :=
    stdGaussian_map (LinearIsometryEquiv.neg ℝ)
  have hp : (P.prod (stdGaussian E)).map (Prod.map id (fun x : E => -x)) =
      P.prod (stdGaussian E) := by
    rw [← Measure.map_prod_map P (stdGaussian E) measurable_id (by fun_prop),
      Measure.map_id, hg]
  have hfun : Prod.snd ∘ (rotate : (E × E) ≃ᵐ (E × E)) =
      (fun p : E × E => Real.sqrt (1 / 2) • (p.1 + p.2)) ∘
        Prod.map id (fun x : E => -x) := by
    funext p
    change (rotate p).2 = Real.sqrt (1 / 2) • (p.1 + -p.2)
    rw [rotate_apply, hc]
    simp [sub_eq_add_neg]
  unfold Measure.snd rotatedPairLaw halfSmoothing
  rw [Measure.map_map measurable_snd rotate.measurable, hfun,
    ← Measure.map_map (by fun_prop : Measurable (fun p : E × E =>
      Real.sqrt (1 / 2) • (p.1 + p.2))) (measurable_id.prodMap measurable_neg), hp]

/-- The two marginals of the rotated pair have the same law. -/
lemma rotatedPairLaw_fst_eq_snd (P : Measure E) :
    (rotatedPairLaw P).fst = (rotatedPairLaw P).snd := by
  rw [rotatedPairLaw_fst, rotatedPairLaw_snd]

/-- **The orthogonal rotation identity** in extended-real form:
`D(P_H ‖ gamma) = D(P_{H_+} ‖ gamma) + D(P_{H_-} ‖ gamma) + I(H_+ ; H_-)`. -/
theorem rotation_kl_identity (P : Measure E) [IsProbabilityMeasure P] :
    klDiv P (stdGaussian E) =
      klDiv (rotatedPairLaw P).fst (stdGaussian E) +
        klDiv (rotatedPairLaw P).snd (stdGaussian E) +
        mutualInformation (rotatedPairLaw P) := by
  have hmap := klDiv_map_equiv (P.prod (stdGaussian E))
    ((stdGaussian E).prod (stdGaussian E)) (rotate : (E × E) ≃ᵐ (E × E))
  rw [stdGaussian_prod_rotate, klDiv_prod_eq_add, klDiv_self, add_zero] at hmap
  have hdecomp := klDiv_joint_prod_eq_add (rotatedPairLaw P)
    (stdGaussian E) (stdGaussian E)
  calc
    klDiv P (stdGaussian E) =
        klDiv (rotatedPairLaw P)
          ((stdGaussian E).prod (stdGaussian E)) := hmap.symm
    _ = mutualInformation (rotatedPairLaw P) +
          klDiv (rotatedPairLaw P).fst (stdGaussian E) +
          klDiv (rotatedPairLaw P).snd (stdGaussian E) := hdecomp
    _ = klDiv (rotatedPairLaw P).fst (stdGaussian E) +
          klDiv (rotatedPairLaw P).snd (stdGaussian E) +
          mutualInformation (rotatedPairLaw P) := by ac_rfl

/-- **The rotation identity** in the manuscript's half-noise notation:
`D(1) = 2 D(1/2) + I(H_+ ; H_-)`. -/
theorem rotation_kl_identity_halfSmoothing (P : Measure E) [IsProbabilityMeasure P] :
    klDiv P (stdGaussian E) =
      2 * klDiv (halfSmoothing P) (stdGaussian E) +
        mutualInformation (rotatedPairLaw P) := by
  have h := rotation_kl_identity P
  rw [rotatedPairLaw_fst, rotatedPairLaw_snd] at h
  rw [← two_mul] at h
  exact h

/-- If the original divergence is finite, both rotated terms are finite and the rotation
identity holds in real form. -/
theorem rotation_kl_identity_real (P : Measure E) [IsProbabilityMeasure P]
    (h : klDiv P (stdGaussian E) ≠ ⊤) :
    (klDiv P (stdGaussian E)).toReal =
      2 * (klDiv (halfSmoothing P) (stdGaussian E)).toReal +
        (mutualInformation (rotatedPairLaw P)).toReal := by
  have heq := rotation_kl_identity_halfSmoothing P
  rw [heq] at h ⊢
  rw [ENNReal.add_ne_top] at h
  rw [ENNReal.toReal_add h.1 h.2, ENNReal.toReal_mul]
  norm_num

/-- The finiteness conclusions that come with `rotation_kl_identity_real`. -/
theorem rotation_kl_identity_finite (P : Measure E) [IsProbabilityMeasure P]
    (h : klDiv P (stdGaussian E) ≠ ⊤) :
    klDiv (halfSmoothing P) (stdGaussian E) ≠ ⊤ ∧
      mutualInformation (rotatedPairLaw P) ≠ ⊤ := by
  rw [rotation_kl_identity_halfSmoothing P] at h
  rw [ENNReal.add_ne_top] at h
  obtain ⟨h2, hM⟩ := h
  have hhalf : klDiv (halfSmoothing P) (stdGaussian E) ≠ ⊤ := by
    by_contra htop
    rw [htop] at h2
    simp at h2
  exact ⟨hhalf, hM⟩

end Rotation

end GaussianZ.ITARotation
