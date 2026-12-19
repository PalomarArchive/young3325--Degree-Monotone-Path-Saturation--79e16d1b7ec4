module

public import MathResearch.Projects.Research001.LeafEight
public import MathResearch.Projects.Research001.LeaflessZero
public import MathResearch.Projects.Research001.LeaflessOne

/-! The universal lower bound at the target orders. -/

public section

namespace MathResearch.Research001

open SimpleGraph
open scoped BigOperators

/-- The offset-three count is impossible for any 5-DM-saturator at the target orders. -/
theorem exclude_offset_three {m : ℕ} (hm : 1 ≤ m) (G : SimpleGraph (Fin (6 * m + 2)))
    (hs : IsDMSaturated G 5) : edgeCount G ≠ 7 * m + 3 := by
  classical
  intro he
  by_cases hleaf : (leafPart G).card = 0
  · obtain ⟨_, hbudget, _, _⟩ := offset_three_incidence_budget hm G hs he
    let A := ∑ v ∈ highPart G, ((G.neighborSet v).ncard - 3)
    have hA : A = 0 ∨ A = 1 ∨ A = 2 := by
      change 2 * A + _ + _ = 5 + 3 * (leafPart G).card at hbudget
      omega
    rcases hA with h | h | h
    · exact exclude_offset_three_leafless_excess_zero hm G hs he hleaf h
    · exact exclude_offset_three_leafless_excess_one hm G hs he hleaf h
    · exact exclude_offset_three_leafless_excess_two hm G hs he hleaf h
  · obtain ⟨y,hy⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hleaf)
    have hdeg := (mem_leafPart G).mp hy
    have hm' := offset_three_leaf_forces_order_eight hm G hs he hdeg
    subst m
    exact exclude_eight_leaf G hs he hdeg


/-- Every 5-DM-saturator at order `6*m+2` has at least `7*m+4` edges. -/
theorem all_orders_lower_fin {m : ℕ} (hm : 1 ≤ m) (G : SimpleGraph (Fin (6 * m + 2)))
    (hs : IsDMSaturated G 5) : 7 * m + 4 ≤ edgeCount G := by
  have hbase := residue_two_base_lower hm G hs
  have hexclude := exclude_offset_three hm G hs
  omega

end MathResearch.Research001
