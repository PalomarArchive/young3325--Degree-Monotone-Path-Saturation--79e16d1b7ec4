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

omit [Fintype V] in
theorem edgeCount_eq_edgeFinset_card (G : SimpleGraph V) [Fintype G.edgeSet] :
    edgeCount G = G.edgeFinset.card := by
  exact Set.ncard_eq_toFinset_card' G.edgeSet

/-- A minimum is specified by a witness together with a universal lower bound. -/
def IsSaturationNumber (vertices order edges : ℕ) : Prop :=
  (∃ G : SimpleGraph (Fin vertices), IsDMSaturated G order ∧ edgeCount G = edges) ∧
  ∀ G : SimpleGraph (Fin vertices), IsDMSaturated G order → edges ≤ edgeCount G

theorem HasDegreeMonotonePath.order_le_card {G : SimpleGraph V} {k : ℕ}
    (h : HasDegreeMonotonePath G k) : k ≤ Fintype.card V := by
  obtain ⟨_, _, p, hp, rfl, _⟩ := h
  exact hp.support_nodup.length_le_card

theorem hasDegreeMonotonePath_iff_walk_length (G : SimpleGraph V) (k : ℕ) :
    HasDegreeMonotonePath G k ↔ by
      classical
      exact ∃ (u v : V), ∃ p : G.Walk u v, p.IsPath ∧ p.length + 1 = k ∧
        p.support.IsChain (fun a b ↦ G.degree a ≤ G.degree b) := by
  classical
  simp only [HasDegreeMonotonePath, Walk.length_support]

omit [Fintype V] in
theorem edgeCount_insert [Finite V] {G : SimpleGraph V} {x y : V} (hne : x ≠ y) (hn : ¬ G.Adj x y) :
    edgeCount (G ⊔ SimpleGraph.edge x y) = edgeCount G + 1 := by
  classical
  let := Fintype.ofFinite V
  rw [edgeCount_eq_edgeFinset_card, edgeCount_eq_edgeFinset_card]
  exact G.card_edgeFinset_sup_edge hn hne

omit [Fintype V] in
theorem neighborSet_insert_left (G : SimpleGraph V) {x y : V} (hne : x ≠ y) :
    (G ⊔ SimpleGraph.edge x y).neighborSet x = insert y (G.neighborSet x) := by
  ext v
  by_cases hv : v = y
  · subst v
    simp [SimpleGraph.edge_adj, hne]
  · simp [SimpleGraph.edge_adj, hne, hv]

omit [Fintype V] in
theorem degreeCount_insert_left [Finite V] {G : SimpleGraph V} {x y : V} (hne : x ≠ y)
    (hn : ¬ G.Adj x y) :
    ((G ⊔ SimpleGraph.edge x y).neighborSet x).ncard = (G.neighborSet x).ncard + 1 := by
  rw [neighborSet_insert_left G hne, Set.ncard_insert_of_notMem hn]

omit [Fintype V] in
theorem neighborSet_insert_of_ne (G : SimpleGraph V) {x y v : V} (hx : v ≠ x) (hy : v ≠ y) :
    (G ⊔ SimpleGraph.edge x y).neighborSet v = G.neighborSet v := by
  ext w
  simp [SimpleGraph.edge_adj, hx, hy]

theorem isDMSaturated_iff_top_of_card_lt {G : SimpleGraph V} {k : ℕ}
    (hk : Fintype.card V < k) : IsDMSaturated G k ↔ G = ⊤ := by
  constructor
  · intro h
    apply le_antisymm le_top
    intro x y hxy
    by_contra hn
    exact (Nat.not_le_of_lt hk) (h.2 x y ((top_adj x y).mp hxy) hn).order_le_card
  · rintro rfl
    exact ⟨fun h ↦ (Nat.not_le_of_lt hk) h.order_le_card,
      fun x y hne hn ↦ (hn ((top_adj x y).mpr hne)).elim⟩

theorem not_hasDegreeMonotonePath_bot {k : ℕ} (hk : 1 < k) :
    ¬ HasDegreeMonotonePath (⊥ : SimpleGraph V) k := by
  rintro ⟨_, _, p, _, hp, _⟩
  cases p with
  | nil => simp_all [Walk.support]
  | cons h _ => exact h

theorem exists_isDMSaturated (k : ℕ) (hk : 1 < k) :
    ∃ G : SimpleGraph V, IsDMSaturated G k := by
  classical
  let free := Finset.univ.filter (fun G : SimpleGraph V ↦ ¬ HasDegreeMonotonePath G k)
  have hfree : free.Nonempty := ⟨⊥, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, not_hasDegreeMonotonePath_bot hk⟩⟩
  obtain ⟨G, hG, hmax⟩ := free.exists_max_image edgeCount hfree
  refine ⟨G, (Finset.mem_filter.mp hG).2, fun x y hne hn ↦ ?_⟩
  by_contra hbad
  have hle := hmax _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad⟩)
  rw [edgeCount_insert hne hn] at hle
  omega

theorem exists_isSaturationNumber (n k : ℕ) (hk : 1 < k) :
    ∃ e, IsSaturationNumber n k e := by
  classical
  let saturated := Finset.univ.filter (fun G : SimpleGraph (Fin n) ↦ IsDMSaturated G k)
  obtain ⟨G, hG⟩ := exists_isDMSaturated (V := Fin n) k hk
  have hs : saturated.Nonempty := ⟨G, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG⟩⟩
  obtain ⟨H, hH, hmin⟩ := saturated.exists_min_image edgeCount hs
  exact ⟨edgeCount H, ⟨H, (Finset.mem_filter.mp hH).2, rfl⟩,
    fun J hJ ↦ hmin J (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ⟩)⟩

theorem isSaturationNumber_unique {n k e f : ℕ}
    (he : IsSaturationNumber n k e) (hf : IsSaturationNumber n k f) : e = f := by
  obtain ⟨G, hG, rfl⟩ := he.1
  obtain ⟨H, hH, rfl⟩ := hf.1
  exact le_antisymm (he.2 H hH) (hf.2 G hG)

theorem isSaturationNumber_two_five : IsSaturationNumber 2 5 1 := by
  classical
  have topCount : edgeCount (⊤ : SimpleGraph (Fin 2)) = 1 := by
    rw [edgeCount_eq_edgeFinset_card, SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
    decide
  have ht : Fintype.card (Fin 2) < 5 := by decide
  exact ⟨⟨⊤, (isDMSaturated_iff_top_of_card_lt ht).mpr rfl, topCount⟩,
    fun G hG ↦ by rw [(isDMSaturated_iff_top_of_card_lt ht).mp hG, topCount]⟩

/-- Algebraic form of Ranđelović's equation (1), with its counting inputs explicit. -/
theorem counting_identity (n e leaf degTwo high excess lowEdges highEdges : ℤ)
    (partition : n = leaf + degTwo + high)
    (edgePartition : e = 2 * degTwo - lowEdges + highEdges + leaf)
    (degreeSum : 2 * e = 3 * n - degTwo - 2 * leaf + excess) :
    6 * e = 7 * n - 3 * leaf - 1 + 2 * excess +
      (degTwo - 2 * lowEdges) + (2 * highEdges - high + 1) := by
  omega

theorem residue_two_excess (m offset leaf excess singles coreSlack : ℤ)
    (count : 6 * (7 * m + offset) =
      7 * (6 * m + 2) - 3 * leaf - 1 + 2 * excess + singles + coreSlack) :
    2 * excess + singles + coreSlack = 6 * offset - 13 + 3 * leaf := by
  omega

end

end MathResearch.Research001
