module

public import MathResearch.Projects.Research001.LowerBound
public import MathResearch.Projects.Research001.UpperConstruction

/-! The approved exact statement with its complete upper and lower witnesses. -/

public section

namespace MathResearch.Research001.Verification

/-- The minimum at order `6m + 2` and forbidden path order five. -/
theorem degree_monotone_path_saturation_residue_two (m : ℕ) (_hm : 1 ≤ m) :
    IsSaturationNumber (6 * m + 2) 5 (7 * m + 4) := by
  exact ⟨all_orders_upper_fin m _hm, all_orders_lower_fin _hm⟩

end MathResearch.Research001.Verification
