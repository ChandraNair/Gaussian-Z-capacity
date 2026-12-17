import Mathlib

/-! A sequential diagonal construction for actual code-sequence closure. -/

namespace GaussianZ.OperationalGeometry

noncomputable section

open Filter Set Topology
open scoped BigOperators

/-- If the `k`-th row converges to `x k` and `x k → z`, then a sequence of
row indices tending to infinity can be chosen so that the diagonal converges
to `z`.  The proof explicitly controls the tail threshold of each row. -/
theorem exists_tendsto_diagonal {α : Type*} [PseudoMetricSpace α]
    (x : ℕ → α) (z : α) (A : ℕ → ℕ → α)
    (hx : Tendsto x atTop (nhds z))
    (hA : ∀ k, Tendsto (A k) atTop (nhds (x k))) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
      Tendsto (fun n ↦ A (k n) n) atTop (nhds z) := by
  classical
  have hδpos (j : ℕ) : (0 : ℝ) < 1 / ((j + 1 : ℕ) : ℝ) := by positivity
  have hN_exists : ∀ j : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      dist (A j n) (x j) < 1 / ((j + 1 : ℕ) : ℝ) := by
    intro j
    exact Metric.tendsto_atTop.mp (hA j) _ (hδpos j)
  choose N hN using hN_exists
  let E : ℕ → Finset ℕ := fun n ↦
    (Finset.range (n + 1)).filter (fun j ↦ N j ≤ n)
  have hE (n : ℕ) (h0 : N 0 ≤ n) : (E n).Nonempty := by
    refine ⟨0, ?_⟩
    simp [E, h0]
  let k : ℕ → ℕ := fun n ↦ if h : N 0 ≤ n then (E n).max' (hE n h) else 0
  have hk_mem (n : ℕ) (h0 : N 0 ≤ n) : k n ∈ E n := by
    simp only [k, dif_pos h0]
    exact Finset.max'_mem _ _
  have hk_le (n : ℕ) (h0 : N 0 ≤ n) : k n ≤ n := by
    have hm := (Finset.mem_filter.mp (hk_mem n h0)).1
    have hm' := Finset.mem_range.mp hm
    omega
  have hNk (n : ℕ) (h0 : N 0 ≤ n) : N (k n) ≤ n :=
    (Finset.mem_filter.mp (hk_mem n h0)).2
  have hk_top : Tendsto k atTop atTop := by
    apply tendsto_atTop.2
    intro K
    let B := (Finset.range (K + 1)).sup N
    filter_upwards [eventually_ge_atTop (max B K)] with n hn
    have hBn : B ≤ n := (le_max_left B K).trans hn
    have hKn : K ≤ n := (le_max_right B K).trans hn
    have h0mem : 0 ∈ Finset.range (K + 1) := by simp
    have hN0 : N 0 ≤ n := (Finset.le_sup (f := N) h0mem).trans hBn
    have hKmem : K ∈ E n := by
      apply Finset.mem_filter.mpr
      constructor
      · exact Finset.mem_range.mpr (by omega)
      · exact (Finset.le_sup (f := N) (Finset.self_mem_range_succ K)).trans hBn
    simp only [k, dif_pos hN0]
    exact Finset.le_max' (E n) K hKmem
  refine ⟨k, hk_top, ?_⟩
  have hδtop : Tendsto (fun j : ℕ ↦ (1 : ℝ) / ((j + 1 : ℕ) : ℝ))
      atTop (nhds 0) := by
    simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat 1)
  have hxk : Tendsto (fun n ↦ x (k n)) atTop (nhds z) := hx.comp hk_top
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨Nx, hNx⟩ := Metric.tendsto_atTop.mp hxk (ε / 2) hε2
  have hδlt : ∀ᶠ n in atTop, 1 / ((k n + 1 : ℕ) : ℝ) < ε / 2 :=
    (tendsto_order.1 (hδtop.comp hk_top)).2 _ hε2
  obtain ⟨Nδ, hNδ⟩ := eventually_atTop.1 hδlt
  refine ⟨max (N 0) (max Nx Nδ), ?_⟩
  intro n hn
  have hn0 : N 0 ≤ n := (le_max_left _ _).trans hn
  have hnx : Nx ≤ n := (le_max_of_le_right (le_max_left _ _)).trans hn
  have hnδ : Nδ ≤ n := (le_max_of_le_right (le_max_right _ _)).trans hn
  calc
    dist (A (k n) n) z ≤ dist (A (k n) n) (x (k n)) + dist (x (k n)) z :=
      dist_triangle _ _ _
    _ < (1 / ((k n + 1 : ℕ) : ℝ)) + ε / 2 :=
      add_lt_add (hN (k n) n (hNk n hn0)) (hNx n hnx)
    _ < ε / 2 + ε / 2 := by linarith [hNδ n hnδ]
    _ = ε := by ring

end

end GaussianZ.OperationalGeometry

#print axioms GaussianZ.OperationalGeometry.exists_tendsto_diagonal
