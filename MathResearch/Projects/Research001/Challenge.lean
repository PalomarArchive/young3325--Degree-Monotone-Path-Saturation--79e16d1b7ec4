module

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Operations
public import Mathlib.Combinatorics.SimpleGraph.Paths

/-! Definitions and elementary facts for degree-monotone path saturation. -/

@[expose] public section

namespace MathResearch.Research001

open SimpleGraph

noncomputable section

variable {V : Type*} [Fintype V]

/-- The order counts vertices. The walk length in Mathlib counts edges. -/
def HasDegreeMonotonePath (G : SimpleGraph V) (order : ℕ) : Prop := by
  classical
  exact ∃ (u v : V), ∃ p : G.Walk u v, p.IsPath ∧ p.support.length = order ∧
    p.support.IsChain (fun a b ↦ G.degree a ≤ G.degree b)

/-- Each witness is a path of the augmented graph and uses its degree function. -/
def IsDMSaturated (G : SimpleGraph V) (order : ℕ) : Prop :=
  ¬ HasDegreeMonotonePath G order ∧
  ∀ x y, x ≠ y → ¬ G.Adj x y → HasDegreeMonotonePath (G ⊔ SimpleGraph.edge x y) order

def edgeCount {W : Type*} (G : SimpleGraph W) : ℕ := G.edgeSet.ncard


/-- A minimum is specified by a witness and a universal lower bound. -/
def IsSaturationNumber (vertices order edges : ℕ) : Prop :=
  (∃ G : SimpleGraph (Fin vertices), IsDMSaturated G order ∧ edgeCount G = edges) ∧
  ∀ G : SimpleGraph (Fin vertices), IsDMSaturated G order → edges ≤ edgeCount G

end
end MathResearch.Research001

namespace MathResearch.Research001.Verification

/-- The minimum at order `6m + 2` and forbidden path order five. -/
theorem degree_monotone_path_saturation_residue_two (m : ℕ) (_hm : 1 ≤ m) :
    IsSaturationNumber (6 * m + 2) 5 (7 * m + 4) := by
  sorry

end MathResearch.Research001.Verification
