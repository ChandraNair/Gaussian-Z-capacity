import GaussianZ.Coding.RademacherOperational

/-!
# Two positive operational coordinates from exact-energy Rademacher codes

The public Rademacher construction puts its packed codebook at sender 1 and a
singleton zero codebook at sender 2.  This file constructs the symmetric
second-axis point, then uses the already-proved physical time-sharing theorem.
No Gaussian-support or capacity assertion is made.
-/

namespace GaussianZ.PositiveRateBase

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal InnerProductSpace
open GaussianZ.FiniteCode
open GaussianZ.FiniteCode.FiniteTwoUserBlockCode
open GaussianZ.OperationalGeometry

/-- A finite realization selected using only the first-receiver pairwise
majorant.  The sign ensemble and exact-energy codewords are unchanged. -/
lemma exists_rademacher_first_bound {M n : ℕ} [NeZero M] (t : ℝ) :
    ∃ s : Fin n → Fin M → Bool,
      firstPairwiseBound (transposedRademacherCode t s) ≤
        (M : ℝ) * coordinateMean t ^ n := by
  obtain ⟨s, _, hs⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty
    (expect_firstPairwiseBound_le (M := M) (n := n) t)
  exact ⟨s, hs⟩

/-- With a singleton zero first codebook, the joint-cloud pairwise majorant is
exactly the pairwise majorant of the second Rademacher codebook. -/
lemma jointPairwiseBound_first_singleton_zero {M n : ℕ} [NeZero M]
    (a : ℝ) (c : Fin M → Block n) :
    jointPairwiseBound a (fun _ : Fin 1 ↦ 0) c = firstPairwiseBound c := by
  unfold jointPairwiseBound firstPairwiseBound
  simp [superposedCodeword, finProdFinEquiv]
  left
  let e : Fin (1 * M) ≃ Fin M := finCongr (Nat.one_mul M)
  rw [← Equiv.sum_comp e (fun x : Fin M ↦ ∑ y : Fin M,
    Real.exp (-‖c y - c x‖ ^ 2 / 8))]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Equiv.sum_comp e (fun y : Fin M ↦
    Real.exp (-‖c y - c (e x)‖ ^ 2 / 8))]
  apply Finset.sum_congr rfl
  intro y _
  have hx : x.modNat = e x := by
    ext
    simp [e, Nat.mod_eq_of_lt (by simpa using x.isLt)]
  have hy : y.modNat = e y := by
    ext
    simp [e, Nat.mod_eq_of_lt (by simpa using y.isLt)]
  rw [hx, hy]

/-- Signs selected for the second-axis construction.  The parameter `a` only
fixes the same conservative message-cardinality exponent as the public base
construction; it does not enter the second codeword energy. -/
noncomputable def selectedSecondSigns (a t : ℝ) (n : ℕ) :
    Fin n → Fin (floorPowTwoCard (rademacherExponent a t) n) → Bool :=
  Classical.choose (exists_rademacher_first_bound
    (M := floorPowTwoCard (rademacherExponent a t) n) (n := n) t)

lemma selectedSecondSigns_spec (a t : ℝ) (n : ℕ) :
    firstPairwiseBound (transposedRademacherCode t (selectedSecondSigns a t n)) ≤
      (floorPowTwoCard (rademacherExponent a t) n : ℝ) * coordinateMean t ^ n :=
  Classical.choose_spec (exists_rademacher_first_bound
    (M := floorPowTwoCard (rademacherExponent a t) n) (n := n) t)

noncomputable def selectedSecondRademacherCode (a t : ℝ) (n : ℕ) :
    Fin (floorPowTwoCard (rademacherExponent a t) n) → Block n :=
  transposedRademacherCode t (selectedSecondSigns a t n)

lemma rademacherRate_unit_cross_gain (t : ℝ) :
    rademacherRate 1 t = -Real.log (coordinateMean t) / 2 := by
  unfold rademacherRate rademacherExponent
  simp only [one_mul, min_self]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp

/-- A concrete exact-energy Rademacher point with positive second rate.  Its
rate is independent of `a`: the first sender is zero on this axis. -/
noncomputable def gaussianZSecondRademacherRate (p : GaussianZParameters) : ℝ × ℝ :=
  (0, rademacherRate 1 (Real.sqrt p.P₂))

lemma gaussianZSecondRademacherRate_eq (p : GaussianZParameters) :
    gaussianZSecondRademacherRate p =
      (0, -Real.log (coordinateMean (Real.sqrt p.P₂)) / 2) := by
  rw [gaussianZSecondRademacherRate, rademacherRate_unit_cross_gain]

lemma gaussianZSecondRademacherRate_pos (p : GaussianZParameters) :
    0 < (gaussianZSecondRademacherRate p).2 := by
  have ht : Real.sqrt p.P₂ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr p.hP₂)
  exact mul_pos (rademacherExponent_pos one_ne_zero ht) (Real.log_pos (by norm_num))

/-- Actual positive-second-rate operational sequence.  Sender 1 has a
singleton zero codebook; sender 2 uses the selected exact-energy Rademacher
codebook.  Receiver 2 still uses the original joint-cloud decoder followed by
projection to its own message. -/
noncomputable def gaussianZSecondRademacherSequence (p : GaussianZParameters) :
    AchievableGaussianZSequence p (gaussianZSecondRademacherRate p) := by
  let t := Real.sqrt p.P₂
  let M₁ : ℕ → ℕ := fun _ ↦ 1
  let M₂ : ℕ → ℕ := fun n ↦ floorPowTwoCard (rademacherExponent 1 t) n
  let c₁ : ∀ n, Fin (M₁ n) → Block n := fun _ _ ↦ 0
  let c₂ : ∀ n, Fin (M₂ n) → Block n := fun n ↦ selectedSecondRademacherCode 1 t n
  have ht : t ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr p.hP₂)
  have hα : 0 < rademacherExponent (1 : ℝ) t := rademacherExponent_pos one_ne_zero ht
  letI : ∀ n, NeZero (M₁ n) := fun _ ↦ inferInstance
  letI : ∀ n, NeZero (M₂ n) := fun _ ↦ inferInstance
  have hdec : Tendsto (fun n ↦ (M₂ n : ℝ) * coordinateMean t ^ n) atTop (nhds 0) := by
    exact tendsto_floorPowTwoCard_mul_pow_zero hα.le (coordinateMean_pos t)
      (rademacherExponent_decay₁ one_ne_zero ht)
  have hspec (n : ℕ) : jointPairwiseBound p.a (c₁ n) (c₂ n) ≤
      (M₂ n : ℝ) * coordinateMean t ^ n := by
    rw [show jointPairwiseBound p.a (c₁ n) (c₂ n) = firstPairwiseBound (c₂ n) by
      exact jointPairwiseBound_first_singleton_zero p.a (c₂ n)]
    exact selectedSecondSigns_spec 1 t n
  apply achievableGaussianZSequence_of_pairwise_vanishing p
    (gaussianZSecondRademacherRate p) M₁ M₂ c₁ c₂
  · intro n w
    change ‖(0 : Block n)‖ ^ 2 ≤ (n : ℝ) * p.P₁
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact mul_nonneg (Nat.cast_nonneg n) p.hP₁.le
  · intro n w
    change ‖selectedSecondRademacherCode (1 : ℝ) t n w‖ ^ 2 ≤ (n : ℝ) * p.P₂
    rw [selectedSecondRademacherCode, transposedRademacherCode, rademacherCode_norm_sq]
    exact le_of_eq (congrArg ((n : ℝ) * ·) (Real.sq_sqrt p.hP₂.le))
  · simpa only [M₁, gaussianZSecondRademacherRate, Nat.cast_one, Real.log_one, zero_div] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (nhds 0))
  · simpa only [M₂, gaussianZSecondRademacherRate, rademacherRate, t] using
      floorPowTwoCard_rate hα.le
  · have hz : ∀ n, firstPairwiseBound (c₁ n) = 0 := by
      intro n
      simp [c₁, M₁, firstPairwiseBound]
    simpa only [hz] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (nhds 0))
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdec
    · exact Filter.Eventually.of_forall fun n ↦ jointPairwiseBound_nonneg p.a (c₁ n) (c₂ n)
    · exact Filter.Eventually.of_forall hspec

/-- The new second-axis point belongs to the actual physical operational
region, not to an abstract coding interface. -/
theorem gaussianZSecondRademacherRate_mem_operationalRegion
    (p : GaussianZ.Region.Params) :
    gaussianZSecondRademacherRate (toFiniteParams p) ∈ OperationalRegion p := by
  exact ⟨gaussianZSecondRademacherSequence (toFiniteParams p)⟩

/-- Any real time-sharing weight gives an operational point on the segment
between the two concrete Rademacher axis points. -/
noncomputable def gaussianZRademacherTimeShareRate
    (p : GaussianZ.Region.Params) (θ : ℝ) : ℝ × ℝ :=
  θ • gaussianZRademacherRate (toFiniteParams p) +
    (1 - θ) • gaussianZSecondRademacherRate (toFiniteParams p)

lemma gaussianZRademacherTimeShareRate_eq (p : GaussianZ.Region.Params) (θ : ℝ) :
    gaussianZRademacherTimeShareRate p θ =
      (θ * rademacherRate p.a (Real.sqrt p.P₁),
        (1 - θ) * rademacherRate 1 (Real.sqrt p.P₂)) := by
  ext <;> simp [gaussianZRademacherTimeShareRate, gaussianZRademacherRate,
    gaussianZSecondRademacherRate, toFiniteParams]

theorem gaussianZRademacherTimeShareRate_mem_operationalRegion
    (p : GaussianZ.Region.Params) {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    gaussianZRademacherTimeShareRate p θ ∈ OperationalRegion p := by
  have h := operational_convex p
    (gaussianZRademacherRate_mem_operationalRegion p)
    (gaussianZSecondRademacherRate_mem_operationalRegion p)
    hθ₀ (sub_nonneg.mpr hθ₁) (by ring)
  exact h

/-- An explicit operational vertex with both coordinates strictly positive. -/
noncomputable def gaussianZTwoPositiveRate (p : GaussianZ.Region.Params) : ℝ × ℝ :=
  gaussianZRademacherTimeShareRate p (1 / 2 : ℝ)

lemma gaussianZTwoPositiveRate_eq (p : GaussianZ.Region.Params) :
    gaussianZTwoPositiveRate p =
      (rademacherRate p.a (Real.sqrt p.P₁) / 2,
        rademacherRate 1 (Real.sqrt p.P₂) / 2) := by
  rw [gaussianZTwoPositiveRate, gaussianZRademacherTimeShareRate_eq]
  congr 1 <;> ring

theorem gaussianZTwoPositiveRate_mem_operationalRegion
    (p : GaussianZ.Region.Params) :
    gaussianZTwoPositiveRate p ∈ OperationalRegion p := by
  exact gaussianZRademacherTimeShareRate_mem_operationalRegion p
    (by norm_num) (by norm_num)

lemma gaussianZTwoPositiveRate_pos (p : GaussianZ.Region.Params) :
    0 < (gaussianZTwoPositiveRate p).1 ∧ 0 < (gaussianZTwoPositiveRate p).2 := by
  constructor
  · change 0 < (1 / 2 : ℝ) * (gaussianZRademacherRate (toFiniteParams p)).1 +
      (1 - 1 / 2 : ℝ) * 0
    have h := gaussianZRademacherRate_pos (toFiniteParams p)
    norm_num
    exact h
  · change 0 < (1 / 2 : ℝ) * 0 +
      (1 - 1 / 2 : ℝ) * (gaussianZSecondRademacherRate (toFiniteParams p)).2
    have h := gaussianZSecondRademacherRate_pos (toFiniteParams p)
    norm_num
    exact h

/-- Independent downward rate reduction turns the positive vertex into an
entire achievable closed rectangle in the nonnegative rate orthant. -/
theorem operational_mem_twoPositiveRectangle
    (p : GaussianZ.Region.Params) (r : ℝ × ℝ)
    (hr₁ : 0 ≤ r.1) (hr₂ : 0 ≤ r.2)
    (hr_le₁ : r.1 ≤ (gaussianZTwoPositiveRate p).1)
    (hr_le₂ : r.2 ≤ (gaussianZTwoPositiveRate p).2) :
    r ∈ OperationalRegion p := by
  exact operational_downwardClosed p (gaussianZTwoPositiveRate p)
    (gaussianZTwoPositiveRate_mem_operationalRegion p) r hr₁ hr₂ hr_le₁ hr_le₂

end
end GaussianZ.PositiveRateBase

#print axioms GaussianZ.PositiveRateBase.jointPairwiseBound_first_singleton_zero
#print axioms GaussianZ.PositiveRateBase.gaussianZSecondRademacherRate_pos
#print axioms GaussianZ.PositiveRateBase.gaussianZSecondRademacherSequence
#print axioms GaussianZ.PositiveRateBase.gaussianZSecondRademacherRate_mem_operationalRegion
#print axioms GaussianZ.PositiveRateBase.gaussianZRademacherTimeShareRate_mem_operationalRegion
#print axioms GaussianZ.PositiveRateBase.gaussianZTwoPositiveRate_pos
#print axioms GaussianZ.PositiveRateBase.gaussianZTwoPositiveRate_mem_operationalRegion
#print axioms GaussianZ.PositiveRateBase.operational_mem_twoPositiveRectangle
