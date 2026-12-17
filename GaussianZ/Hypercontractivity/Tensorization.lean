import GaussianZ.Hypercontractivity.RpComparison

/-!
# Tensorization of Nair's hypercontractive inequality

`nairHypercontractive μ β γ` (see `RpComparison.lean`) is the bilinear test-function
form of `(p,q)`-hypercontractivity for a finite joint law `μ` on `X × Y`. This module
proves that it tensorizes: if `μ` has it, then so does the `n`-fold product law
`prodLaw μ n` on `(Fin n → X) × (Fin n → Y)`, whose marginals are the products of the
marginals.

This is Theorem 1.6 of the `u_p ≤ r_p` proof (`.ultramath/smxn75k91/m6/upr-proof.md`
§1.4) and the first of the two formal ingredients missing from the blocklength
argument; the second is the shrinking type-counting limit.

The proof is the induction of the source: split off the last coordinate, apply the
one-coordinate inequality to the inner bracket, then the induction hypothesis to the
resulting functions of the first `n` coordinates.
-/

namespace GaussianZ.Hypercontractivity

open scoped BigOperators

noncomputable section

/-! ### The product law and its marginals -/

/-- The `n`-fold product law of a finite joint law `μ` on `(Fin n → X) × (Fin n → Y)`. -/
def prodLaw {X Y : Type} (μ : X × Y → ℝ) (n : ℕ) : (Fin n → X) × (Fin n → Y) → ℝ :=
  fun z => ∏ i, μ (z.1 i, z.2 i)

@[simp] lemma prodLaw_apply {X Y : Type} (μ : X × Y → ℝ) (n : ℕ)
    (x : Fin n → X) (y : Fin n → Y) :
    prodLaw μ n (x, y) = ∏ i, μ (x i, y i) := rfl

lemma prodLaw_nonneg {X Y : Type} {μ : X × Y → ℝ} (hμ : ∀ z, 0 ≤ μ z) (n : ℕ) :
    ∀ z, 0 ≤ prodLaw μ n z := by
  rintro ⟨x, y⟩
  exact Finset.prod_nonneg (fun i _ => hμ (x i, y i))

/-- The `X`-marginal of the product law is the product of the marginals. -/
lemma marginalX_prodLaw {X Y : Type} [Fintype X] [Fintype Y]
    (μ : X × Y → ℝ) (n : ℕ) (x : Fin n → X) :
    marginalX (prodLaw μ n) x = ∏ i, marginalX μ (x i) := by
  simp only [marginalX, prodLaw_apply]
  simpa using Finset.sum_prod_piFinset (κ := Y) (s := Finset.univ) (ι := Fin n)
    (g := fun i y => μ (x i, y))

/-- The `Y`-marginal of the product law is the product of the marginals. -/
lemma marginalY_prodLaw {X Y : Type} [Fintype X] [Fintype Y]
    (μ : X × Y → ℝ) (n : ℕ) (y : Fin n → Y) :
    marginalY (prodLaw μ n) y = ∏ i, marginalY μ (y i) := by
  simp only [marginalY, prodLaw_apply]
  simpa using Finset.sum_prod_piFinset (κ := X) (s := Finset.univ) (ι := Fin n)
    (g := fun i x => μ (x, y i))

lemma prodLaw_isFiniteProbability {X Y : Type} [Fintype X] [Fintype Y]
    {μ : X × Y → ℝ} (hμ : IsFiniteProbability μ) (n : ℕ) :
    IsFiniteProbability (prodLaw μ n) := by
  refine ⟨prodLaw_nonneg hμ.1 n, ?_⟩
  rw [Fintype.sum_prod_type]
  have hinner : ∀ x : Fin n → X, ∑ y, prodLaw μ n (x, y) = ∏ i, marginalX μ (x i) :=
    fun x => marginalX_prodLaw μ n x
  simp only [hinner]
  have houter : (∑ x : Fin n → X, ∏ i, marginalX μ (x i)) = 1 := by
    have h := Finset.sum_prod_piFinset (κ := X) (s := Finset.univ) (ι := Fin n)
      (g := fun (_ : Fin n) (xx : X) => marginalX μ xx)
    rw [show (∑ x : Fin n → X, ∏ i, marginalX μ (x i)) = (∑ j : X, marginalX μ j) ^ n from by
      simpa using h]
    rw [show (∑ j : X, marginalX μ j) = 1 from by rw [sum_marginalX, hμ.2]]
    simp
  exact houter

/-! ### Splitting off the last coordinate -/

/-- `(Fin (n+1) → X) ≃ (Fin n → X) × X`, separating out the last coordinate. -/
def finSnocEquiv (X : Type) (n : ℕ) : (Fin (n + 1) → X) ≃ (Fin n → X) × X where
  toFun f := (Fin.init f, f (Fin.last n))
  invFun p := Fin.snoc p.1 p.2
  left_inv f := by simp
  right_inv p := by
    obtain ⟨g, x⟩ := p
    simp

@[simp] lemma finSnocEquiv_apply (X : Type) (n : ℕ) (f : Fin (n + 1) → X) :
    finSnocEquiv X n f = (Fin.init f, f (Fin.last n)) := rfl

@[simp] lemma finSnocEquiv_symm_apply (X : Type) (n : ℕ)
    (p : (Fin n → X) × X) : (finSnocEquiv X n).symm p = Fin.snoc p.1 p.2 := rfl

/-- A sum over functions on `Fin (n+1)` is an iterated sum over the first `n`
coordinates and the last one. -/
lemma sum_fin_succ {X M : Type} [Fintype X] [AddCommMonoid M] {n : ℕ}
    (f : (Fin (n + 1) → X) → M) :
    (∑ x : Fin (n + 1) → X, f x) = ∑ g : Fin n → X, ∑ x : X, f (Fin.snoc g x) := by
  rw [← Fintype.sum_prod_type (f := fun p : (Fin n → X) × X => f (Fin.snoc p.1 p.2))]
  exact Fintype.sum_equiv (finSnocEquiv X n) f
    (fun p : (Fin n → X) × X => f (Fin.snoc p.1 p.2)) (fun f => by simp)

/-- Splitting the last coordinate of a product law. -/
lemma prodLaw_succ {X Y : Type} (μ : X × Y → ℝ) (n : ℕ)
    (g : Fin n → X) (g' : Fin n → Y) (x : X) (y : Y) :
    prodLaw μ (n + 1) (Fin.snoc g x, Fin.snoc g' y) = prodLaw μ n (g, g') * μ (x, y) := by
  simp only [prodLaw_apply]
  have hfun : (fun i : Fin (n + 1) => μ ((Fin.snoc g x : Fin (n + 1) → X) i,
        (Fin.snoc g' y : Fin (n + 1) → Y) i))
      = Fin.snoc (fun i : Fin n => μ (g i, g' i)) (μ (x, y)) := by
    funext i
    induction i using Fin.lastCases with
    | last => simp
    | cast j => simp
  rw [hfun, Fin.prod_snoc]

lemma marginalX_prodLaw_succ {X Y : Type} [Fintype X] [Fintype Y]
    (μ : X × Y → ℝ) (n : ℕ) (g : Fin n → X) (x : X) :
    marginalX (prodLaw μ (n + 1)) (Fin.snoc g x) =
      marginalX (prodLaw μ n) g * marginalX μ x := by
  rw [marginalX_prodLaw, marginalX_prodLaw]
  have hfun : (fun i : Fin (n + 1) =>
        marginalX μ ((Fin.snoc g x : Fin (n + 1) → X) i))
      = Fin.snoc (fun i : Fin n => marginalX μ (g i)) (marginalX μ x) := by
    funext i
    induction i using Fin.lastCases with
    | last => simp
    | cast j => simp
  rw [hfun, Fin.prod_snoc]

lemma marginalY_prodLaw_succ {X Y : Type} [Fintype X] [Fintype Y]
    (μ : X × Y → ℝ) (n : ℕ) (g : Fin n → Y) (y : Y) :
    marginalY (prodLaw μ (n + 1)) (Fin.snoc g y) =
      marginalY (prodLaw μ n) g * marginalY μ y := by
  rw [marginalY_prodLaw, marginalY_prodLaw]
  have hfun : (fun i : Fin (n + 1) =>
        marginalY μ ((Fin.snoc g y : Fin (n + 1) → Y) i))
      = Fin.snoc (fun i : Fin n => marginalY μ (g i)) (marginalY μ y) := by
    funext i
    induction i using Fin.lastCases with
    | last => simp
    | cast j => simp
  rw [hfun, Fin.prod_snoc]

/-- The reindexing that splits off the last coordinate of both variables at once. -/
def prodSnocEquiv (X Y : Type) (n : ℕ) :
    ((Fin n → X) × (Fin n → Y)) × (X × Y) ≃ (Fin (n + 1) → X) × (Fin (n + 1) → Y) where
  toFun p := ((Fin.snoc p.1.1 p.2.1 : Fin (n + 1) → X),
    (Fin.snoc p.1.2 p.2.2 : Fin (n + 1) → Y))
  invFun z := ((Fin.init z.1, Fin.init z.2), (z.1 (Fin.last n), z.2 (Fin.last n)))
  left_inv p := by
    obtain ⟨⟨g, g'⟩, ⟨x, y⟩⟩ := p
    simp
  right_inv z := by
    obtain ⟨z1, z2⟩ := z
    simp

@[simp] lemma prodSnocEquiv_apply (X Y : Type) (n : ℕ)
    (p : ((Fin n → X) × (Fin n → Y)) × (X × Y)) :
    prodSnocEquiv X Y n p = ((Fin.snoc p.1.1 p.2.1 : Fin (n + 1) → X),
      (Fin.snoc p.1.2 p.2.2 : Fin (n + 1) → Y)) := rfl

lemma prodLaw_prodSnocEquiv {X Y : Type} (μ : X × Y → ℝ) (n : ℕ)
    (p : ((Fin n → X) × (Fin n → Y)) × (X × Y)) :
    prodLaw μ (n + 1) (prodSnocEquiv X Y n p) = prodLaw μ n p.1 * μ p.2 := by
  obtain ⟨⟨g, g'⟩, ⟨x, y⟩⟩ := p
  exact prodLaw_succ μ n g g' x y

/-- A sum over the `(n+1)`-fold product splits into a sum over the `n`-fold product
and a sum over the last coordinate. -/
lemma sum_prodSnoc {X Y : Type} [Fintype X] [Fintype Y] (n : ℕ)
    (H : ((Fin (n + 1) → X) × (Fin (n + 1) → Y)) → ℝ) :
    (∑ z, H z) = ∑ q : (Fin n → X) × (Fin n → Y), ∑ w : X × Y,
      H (prodSnocEquiv X Y n (q, w)) := by
  rw [Fintype.sum_equiv (prodSnocEquiv X Y n).symm H
    (fun p => H (prodSnocEquiv X Y n p)) (fun p => by simp)]
  rw [Fintype.sum_prod_type]


/-! ### Tensorization -/

/-- **Tensorization of hypercontractivity** (m6 Theorem 1.6). If a finite joint law `μ`
on `X × Y` is `(β,γ)`-hypercontractive in the bilinear form, then so is its `n`-fold
product law `prodLaw μ n`, whose marginals are the products of the marginals. -/
theorem nairHypercontractive_tensor {X Y : Type} [Fintype X] [Fintype Y]
    {μ : X × Y → ℝ} (hμ : IsFiniteProbability μ)
    {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (h : nairHypercontractive μ β γ) :
    ∀ n : ℕ, nairHypercontractive (prodLaw μ n) β γ := by
  have hmX : ∀ x : X, 0 ≤ marginalX μ x := fun x => Finset.sum_nonneg (fun y _ => hμ.1 (x, y))
  have hmY : ∀ y : Y, 0 ≤ marginalY μ y := fun y => Finset.sum_nonneg (fun x _ => hμ.1 (x, y))
  intro n
  induction n with
  | zero =>
    intro F G hF hG
    have hL : (∑ z : (Fin 0 → X) × (Fin 0 → Y), prodLaw μ 0 z * (F z.1 * G z.2))
        = F default * G default := by
      rw [Fintype.sum_prod_type]
      have h2 : ∀ (x : Fin 0 → X) (y : Fin 0 → Y), prodLaw μ 0 (x, y) = 1 := by
        intro x y
        simp [prodLaw]
      simp only [h2, one_mul]
      have h3 : ∀ x : Fin 0 → X, (∑ y : Fin 0 → Y, F x * G y) = F x * G default := by
        intro x
        rw [← Finset.mul_sum, Fintype.sum_unique]
      simp only [h3]
      rw [Fintype.sum_unique]
    have hX : (∑ x : Fin 0 → X, marginalX (prodLaw μ 0) x * F x ^ β) = F default ^ β := by
      rw [Fintype.sum_unique]
      simp [marginalX_prodLaw]
    have hY : (∑ y : Fin 0 → Y, marginalY (prodLaw μ 0) y * G y ^ γ) = G default ^ γ := by
      rw [Fintype.sum_unique]
      simp [marginalY_prodLaw]
    have e1 : (F default ^ β) ^ (1 / β) = F default := by
      rw [one_div, Real.rpow_rpow_inv (hF default) hβ.ne']
    have e2 : (G default ^ γ) ^ (1 / γ) = G default := by
      rw [one_div, Real.rpow_rpow_inv (hG default) hγ.ne']
    rw [hL, hX, hY, e1, e2]
  | succ n ih =>
    intro F G hF hG
    set a : (Fin n → X) → ℝ :=
      fun g => (∑ x : X, marginalX μ x * F (Fin.snoc g x) ^ β) ^ (1 / β) with ha
    set b : (Fin n → Y) → ℝ :=
      fun g' => (∑ y : Y, marginalY μ y * G (Fin.snoc g' y) ^ γ) ^ (1 / γ) with hb
    have ha_apply : ∀ g : Fin n → X,
        a g = (∑ x : X, marginalX μ x * F (Fin.snoc g x) ^ β) ^ (1 / β) := fun g => by
      simp only [ha]
    have hb_apply : ∀ g' : Fin n → Y,
        b g' = (∑ y : Y, marginalY μ y * G (Fin.snoc g' y) ^ γ) ^ (1 / γ) := fun g' => by
      simp only [hb]
    have ha_nn : ∀ g, 0 ≤ a g := by
      intro g
      rw [ha_apply g]
      exact Real.rpow_nonneg
        (Finset.sum_nonneg (fun x _ => mul_nonneg (hmX x) (Real.rpow_nonneg (hF _) β))) _
    have hb_nn : ∀ g', 0 ≤ b g' := by
      intro g'
      rw [hb_apply g']
      exact Real.rpow_nonneg
        (Finset.sum_nonneg (fun y _ => mul_nonneg (hmY y) (Real.rpow_nonneg (hG _) γ))) _
    -- the one-coordinate hypercontractive inequality
    have hsingle : ∀ (g : Fin n → X) (g' : Fin n → Y),
        ∑ w : X × Y, μ w * (F (Fin.snoc g w.1) * G (Fin.snoc g' w.2)) ≤ a g * b g' := by
      intro g g'
      have hstep := h (fun x => F (Fin.snoc g x)) (fun y => G (Fin.snoc g' y))
        (fun x => hF _) (fun y => hG _)
      rw [ha_apply g, hb_apply g']
      exact hstep
    -- the powered norms of `a` and `b` are the powered norms of `F` and `G`
    have hpowA : ∀ g : Fin n → X,
        a g ^ β = ∑ x : X, marginalX μ x * F (Fin.snoc g x) ^ β := by
      intro g
      rw [ha_apply g, one_div,
        Real.rpow_inv_rpow
          (Finset.sum_nonneg (fun x _ => mul_nonneg (hmX x) (Real.rpow_nonneg (hF _) β)))
          hβ.ne']
    have hpowB : ∀ g' : Fin n → Y,
        b g' ^ γ = ∑ y : Y, marginalY μ y * G (Fin.snoc g' y) ^ γ := by
      intro g'
      rw [hb_apply g', one_div,
        Real.rpow_inv_rpow
          (Finset.sum_nonneg (fun y _ => mul_nonneg (hmY y) (Real.rpow_nonneg (hG _) γ)))
          hγ.ne']
    have hnorma : (∑ g : Fin n → X, marginalX (prodLaw μ n) g * a g ^ β)
        = ∑ x : Fin (n + 1) → X, marginalX (prodLaw μ (n + 1)) x * F x ^ β := by
      simp only [hpowA]
      rw [sum_fin_succ (f := fun x : Fin (n + 1) → X =>
        marginalX (prodLaw μ (n + 1)) x * F x ^ β)]
      refine Finset.sum_congr rfl (fun g _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [marginalX_prodLaw_succ]
      ring
    have hnormb : (∑ g' : Fin n → Y, marginalY (prodLaw μ n) g' * b g' ^ γ)
        = ∑ y : Fin (n + 1) → Y, marginalY (prodLaw μ (n + 1)) y * G y ^ γ := by
      simp only [hpowB]
      rw [sum_fin_succ (f := fun y : Fin (n + 1) → Y =>
        marginalY (prodLaw μ (n + 1)) y * G y ^ γ)]
      refine Finset.sum_congr rfl (fun g _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [marginalY_prodLaw_succ]
      ring
    have hstep1 : (∑ z : (Fin (n + 1) → X) × (Fin (n + 1) → Y),
          prodLaw μ (n + 1) z * (F z.1 * G z.2))
        = ∑ q : (Fin n → X) × (Fin n → Y), ∑ w : X × Y,
            prodLaw μ (n + 1) (prodSnocEquiv X Y n (q, w)) *
              (F (prodSnocEquiv X Y n (q, w)).1 * G (prodSnocEquiv X Y n (q, w)).2) :=
      sum_prodSnoc (X := X) (Y := Y) n
        (fun z => prodLaw μ (n + 1) z * (F z.1 * G z.2))
    have hstep2 : (∑ q : (Fin n → X) × (Fin n → Y), ∑ w : X × Y,
            prodLaw μ (n + 1) (prodSnocEquiv X Y n (q, w)) *
              (F (prodSnocEquiv X Y n (q, w)).1 * G (prodSnocEquiv X Y n (q, w)).2))
        = ∑ q : (Fin n → X) × (Fin n → Y), prodLaw μ n q *
            ∑ w : X × Y, μ w * (F (Fin.snoc q.1 w.1) * G (Fin.snoc q.2 w.2)) := by
      refine Finset.sum_congr rfl (fun q _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      rw [prodLaw_prodSnocEquiv, prodSnocEquiv_apply]
      ring
    have hstep3 : (∑ q : (Fin n → X) × (Fin n → Y), prodLaw μ n q *
            ∑ w : X × Y, μ w * (F (Fin.snoc q.1 w.1) * G (Fin.snoc q.2 w.2)))
        ≤ ∑ q : (Fin n → X) × (Fin n → Y), prodLaw μ n q * (a q.1 * b q.2) := by
      refine Finset.sum_le_sum (fun q _ => ?_)
      exact mul_le_mul_of_nonneg_left (hsingle q.1 q.2) (prodLaw_nonneg hμ.1 n q)
    have hstep4 : (∑ q : (Fin n → X) × (Fin n → Y), prodLaw μ n q * (a q.1 * b q.2))
        ≤ (∑ g : Fin n → X, marginalX (prodLaw μ n) g * a g ^ β) ^ (1 / β) *
            (∑ g' : Fin n → Y, marginalY (prodLaw μ n) g' * b g' ^ γ) ^ (1 / γ) :=
      ih a b ha_nn hb_nn
    have hstep5 : ((∑ g : Fin n → X, marginalX (prodLaw μ n) g * a g ^ β) ^ (1 / β) *
            (∑ g' : Fin n → Y, marginalY (prodLaw μ n) g' * b g' ^ γ) ^ (1 / γ))
        = (∑ x : Fin (n + 1) → X, marginalX (prodLaw μ (n + 1)) x * F x ^ β) ^ (1 / β) *
            (∑ y : Fin (n + 1) → Y, marginalY (prodLaw μ (n + 1)) y * G y ^ γ) ^
              (1 / γ) := by
      rw [hnorma, hnormb]
    rw [hstep1, hstep2, ← hstep5]
    exact le_trans hstep3 hstep4

/-- **Two-set form of hypercontractivity for the product law** (m6 Corollary 1.7):
joint probabilities of cylinder sets are bounded by the marginal probabilities. -/
theorem nairHC_twoSet_prod {X Y : Type} [Fintype X] [Fintype Y]
    {μ : X × Y → ℝ} (hμ : IsFiniteProbability μ)
    {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (h : nairHypercontractive μ β γ) (n : ℕ)
    (A : Set (Fin n → X)) (B : Set (Fin n → Y))
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] :
    (∑ z : (Fin n → X) × (Fin n → Y), prodLaw μ n z *
        ((if z.1 ∈ A then (1 : ℝ) else 0) * (if z.2 ∈ B then (1 : ℝ) else 0)))
      ≤ (∑ x : Fin n → X,
            marginalX (prodLaw μ n) x * (if x ∈ A then (1 : ℝ) else 0)) ^ (1 / β) *
        (∑ y : Fin n → Y,
            marginalY (prodLaw μ n) y * (if y ∈ B then (1 : ℝ) else 0)) ^ (1 / γ) :=
  nairHC_twoSet hβ.ne' hγ.ne' (nairHypercontractive_tensor hμ hβ hγ h n) A B

end

end GaussianZ.Hypercontractivity

/-! ### Axiom report -/

#print axioms GaussianZ.Hypercontractivity.marginalX_prodLaw
#print axioms GaussianZ.Hypercontractivity.marginalY_prodLaw
#print axioms GaussianZ.Hypercontractivity.prodLaw_isFiniteProbability
#print axioms GaussianZ.Hypercontractivity.sum_fin_succ
#print axioms GaussianZ.Hypercontractivity.prodLaw_succ
#print axioms GaussianZ.Hypercontractivity.marginalX_prodLaw_succ
#print axioms GaussianZ.Hypercontractivity.sum_prodSnoc
#print axioms GaussianZ.Hypercontractivity.nairHypercontractive_tensor
#print axioms GaussianZ.Hypercontractivity.nairHC_twoSet_prod
