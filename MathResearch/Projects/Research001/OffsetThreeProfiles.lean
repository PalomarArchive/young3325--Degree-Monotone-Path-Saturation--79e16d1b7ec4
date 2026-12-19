module

public import MathResearch.Projects.Research001.Foundations

/-! Degree comparisons and arithmetic subcases in the offset-three exclusion. -/

@[expose] public section

namespace MathResearch.Research001

open SimpleGraph

noncomputable section

theorem degreeCount_insert {V : Type*} [Finite V] [DecidableEq V] (G : SimpleGraph V) {x y : V}
    (hne : x ≠ y) (hn : ¬ G.Adj x y) (v : V) :
    ((G ⊔ SimpleGraph.edge x y).neighborSet v).ncard =
      (G.neighborSet v).ncard + (if v = x ∨ v = y then 1 else 0) := by
  classical
  by_cases hx : v = x
  · subst v
    simpa using degreeCount_insert_left hne hn
  by_cases hy : v = y
  · subst v
    rw [SimpleGraph.edge_comm x y]
    simpa using degreeCount_insert_left hne.symm (fun hyx ↦ hn hyx.symm)
  · simp [hx, hy, neighborSet_insert_of_ne G hx hy]

/-- A descending degree comparison flips only by raising its later endpoint by one. -/
theorem new_degree_step {V : Type*} [Finite V] (G : SimpleGraph V) {x y u v : V}
    (hne : x ≠ y) (hn : ¬ G.Adj x y)
    (descending : (G.neighborSet v).ncard < (G.neighborSet u).ncard)
    (increasing : ((G ⊔ SimpleGraph.edge x y).neighborSet u).ncard ≤
      ((G ⊔ SimpleGraph.edge x y).neighborSet v).ncard) :
    (v = x ∨ v = y) ∧ u ≠ x ∧ u ≠ y ∧
      (G.neighborSet u).ncard = (G.neighborSet v).ncard + 1 := by
  classical
  rw [degreeCount_insert G hne hn, degreeCount_insert G hne hn] at increasing
  by_cases hu : u = x ∨ u = y <;> by_cases hv : v = x ∨ v = y <;>
    simp only [hu, hv, ite_true, ite_false] at increasing
  · omega
  · omega
  · exact ⟨hv, (fun hx ↦ hu (.inl hx)), (fun hy ↦ hu (.inr hy)), by omega⟩
  · omega

/-- The leafless degree-budget profiles, given the graph-theoretic counts. -/
theorem offset_three_leafless_profiles (A U W : ℕ)
    (h : 2 * A + U + W = 5) (parity : U % 2 = A % 2) :
    (A = 0 ∧ ((U = 0 ∧ W = 5) ∨ (U = 2 ∧ W = 3) ∨ (U = 4 ∧ W = 1))) ∨
    (A = 1 ∧ ((U = 1 ∧ W = 2) ∨ (U = 3 ∧ W = 0))) ∨
    (A = 2 ∧ U = 0 ∧ W = 1) := by
  have cases : A = 0 ∨ A = 1 ∨ A = 2 := by omega
  rcases cases with rfl | rfl | rfl <;> omega

/-- At one leaf, the upper excess profiles used to contradict the maximum degree. -/
theorem offset_three_leaf_profiles (A U W : ℕ) (apos : 1 ≤ A)
    (h : 2 * A + U + W = 8) (parity : U % 2 = A % 2) :
    A = 1 ∨ A = 2 ∨ (A = 3 ∧ U = 1 ∧ W = 1) ∨ (A = 4 ∧ U = 0 ∧ W = 0) := by omega

/-- Adjacent bounds and exclusion of the lower count give the attained minimum. -/
theorem isSaturationNumber_of_adjacent_bounds {n k e : ℕ}
    (lower : ∀ G : SimpleGraph (Fin n), IsDMSaturated G k → e ≤ edgeCount G)
    (exclusion : ∀ G : SimpleGraph (Fin n), IsDMSaturated G k → edgeCount G ≠ e)
    (upper : ∃ G : SimpleGraph (Fin n), IsDMSaturated G k ∧ edgeCount G = e + 1) :
    IsSaturationNumber n k (e + 1) := by
  refine ⟨upper, fun G hG ↦ ?_⟩
  have hl := lower G hG
  have he := exclusion G hG
  omega

end

end MathResearch.Research001
