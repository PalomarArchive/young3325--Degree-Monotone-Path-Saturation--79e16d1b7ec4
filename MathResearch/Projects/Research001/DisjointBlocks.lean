module

public import MathResearch.Projects.Research001.InsertionObstructions
public import Mathlib.Combinatorics.SimpleGraph.Sum

/-! Transporting degree-monotone paths and internal insertions across disjoint sums. -/

@[expose] public section

namespace MathResearch.Research001

open SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

@[simp] theorem degreeCount_sum_inl (v : V) :
    ((G ⊕g H).neighborSet (Sum.inl v)).ncard = (G.neighborSet v).ncard := by
  rw [neighborSet_sum_inl, Set.ncard_image_of_injective _ Sum.inl_injective]

@[simp] theorem degreeCount_sum_inr (w : W) :
    ((G ⊕g H).neighborSet (Sum.inr w)).ncard = (H.neighborSet w).ncard := by
  rw [neighborSet_sum_inr, Set.ncard_image_of_injective _ Sum.inr_injective]

@[simp] theorem dmStep_sum_inl (a b : V) :
    DMStep (G ⊕g H) (.inl a) (.inl b) ↔ DMStep G a b := by
  unfold DMStep
  simp only [sum_adj_inl, degreeCount_sum_inl]

@[simp] theorem dmStep_sum_inr (a b : W) :
    DMStep (G ⊕g H) (.inr a) (.inr b) ↔ DMStep H a b := by
  unfold DMStep
  simp only [sum_adj_inr, degreeCount_sum_inr]

@[simp] theorem not_dmStep_sum_inl_inr (a : V) (b : W) :
    ¬ DMStep (G ⊕g H) (.inl a) (.inr b) := fun h ↦ not_adj_sum_inl_inr a b h.1

@[simp] theorem not_dmStep_sum_inr_inl (b : W) (a : V) :
    ¬ DMStep (G ⊕g H) (.inr b) (.inl a) := fun h ↦ not_adj_sum_inl_inr a b h.1.symm

theorem edgeCount_sum [Finite V] [Finite W] :
    edgeCount (G ⊕g H) = edgeCount G + edgeCount H := by
  classical
  let := Fintype.ofFinite V
  let := Fintype.ofFinite W
  simp only [edgeCount, ← Set.fintypeCard_eq_ncard, Fintype.card_congr edgeSetSumEquiv,
    Fintype.card_sum]

theorem insert_sum_left (x y : V) :
    (G ⊕g H) ⊔ SimpleGraph.edge (.inl x) (.inl y) = (G ⊔ SimpleGraph.edge x y) ⊕g H := by
  ext (a | a) (b | b) <;> simp [sup_adj, SimpleGraph.edge_adj]

theorem insert_sum_right (x y : W) :
    (G ⊕g H) ⊔ SimpleGraph.edge (.inr x) (.inr y) = G ⊕g (H ⊔ SimpleGraph.edge x y) := by
  ext (a | a) (b | b) <;> simp [sup_adj, SimpleGraph.edge_adj]

theorem hasDMPath_sum_left [Fintype V] [Fintype W] {k : ℕ} (hk : 0 < k)
    (h : HasDegreeMonotonePath G k) : HasDegreeMonotonePath (G ⊕g H) k := by
  obtain ⟨path, hlen, hn, hc⟩ := (hasDegreeMonotonePath_iff_list G hk).mp h
  apply (hasDegreeMonotonePath_iff_list _ hk).mpr
  exact ⟨path.map Sum.inl, by simpa using hlen, hn.map Sum.inl_injective,
    List.isChain_map_of_isChain Sum.inl (fun a b ↦ (dmStep_sum_inl a b).mpr) hc⟩

theorem hasDMPath_sum_right [Fintype V] [Fintype W] {k : ℕ} (hk : 0 < k)
    (h : HasDegreeMonotonePath H k) : HasDegreeMonotonePath (G ⊕g H) k := by
  obtain ⟨path, hlen, hn, hc⟩ := (hasDegreeMonotonePath_iff_list H hk).mp h
  apply (hasDegreeMonotonePath_iff_list _ hk).mpr
  exact ⟨path.map Sum.inr, by simpa using hlen, hn.map Sum.inr_injective,
    List.isChain_map_of_isChain Sum.inr (fun a b ↦ (dmStep_sum_inr a b).mpr) hc⟩

theorem dmPath_five_free_sum [Fintype V] [Fintype W]
    (hG : ¬ HasDegreeMonotonePath G 5) (hH : ¬ HasDegreeMonotonePath H 5) :
    ¬ HasDegreeMonotonePath (G ⊕g H) 5 := by
  intro h
  obtain ⟨path, hlen, hn, hc⟩ := (hasDegreeMonotonePath_iff_list _ (by decide)).mp h
  obtain ⟨a,b,c,d,e,rfl⟩ := shape_five path hlen
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hc
  rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;>
    rcases d with d | d <;> rcases e with e | e <;> simp_all
  · apply hG ((hasDegreeMonotonePath_iff_list _ (by decide)).mpr
      ⟨[a,b,c,d,e], rfl, by simpa using hn, ?_⟩)
    simpa only [List.isChain_cons_cons, List.isChain_singleton, and_true] using hc
  · apply hH ((hasDegreeMonotonePath_iff_list _ (by decide)).mpr
      ⟨[a,b,c,d,e], rfl, by simpa using hn, ?_⟩)
    simpa only [List.isChain_cons_cons, List.isChain_singleton, and_true] using hc

/-- Internal insertions are accounted for by each component's saturation proof. -/
theorem saturated_sum_of_cross [Fintype V] [Fintype W]
    (hG : IsDMSaturated G 5) (hH : IsDMSaturated H 5)
    (cross : ∀ x : V, ∀ y : W,
      HasDegreeMonotonePath ((G ⊕g H) ⊔ SimpleGraph.edge (.inl x) (.inr y)) 5) :
    IsDMSaturated (G ⊕g H) 5 := by
  refine ⟨dmPath_five_free_sum hG.1 hH.1, ?_⟩
  intro a b hne hn
  rcases a with a | a <;> rcases b with b | b
  · rw [insert_sum_left]
    exact hasDMPath_sum_left (by decide) (hG.2 _ _ (fun h ↦ hne (congrArg Sum.inl h))
      (fun h ↦ hn ((sum_adj_inl).mpr h)))
  · exact cross a b
  · rw [SimpleGraph.edge_comm]
    exact cross b a
  · rw [insert_sum_right]
    exact hasDMPath_sum_right (by decide) (hH.2 _ _ (fun h ↦ hne (congrArg Sum.inr h))
      (fun h ↦ hn ((sum_adj_inr).mpr h)))

/-- Use original edges with one designated vertex's degree label raised by one. -/
def DMRaisedStep [DecidableEq V] (G : SimpleGraph V) (v a b : V) : Prop :=
  G.Adj a b ∧ (G.neighborSet a).ncard + (if a = v then 1 else 0) ≤
    (G.neighborSet b).ncard + (if b = v then 1 else 0)

section Cross

variable [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

private theorem lift_raised_left (x : V) (y : W) {p : List V}
    (hp : p.IsChain (DMRaisedStep G x)) :
    (p.map Sum.inl).IsChain (DMStep ((G ⊕g H) ⊔ SimpleGraph.edge (.inl x) (.inr y))) := by
  apply List.isChain_map_of_isChain Sum.inl _ hp
  intro a b hab
  have hne : (Sum.inl x : V ⊕ W) ≠ Sum.inr y := by simp
  have hn : ¬ (G ⊕g H).Adj (.inl x) (.inr y) := not_adj_sum_inl_inr x y
  refine ⟨(sup_adj _ _ _ _).mpr (.inl (sum_adj_inl.mpr hab.1)), ?_⟩
  rw [degreeCount_insert _ hne hn, degreeCount_insert _ hne hn]
  simpa only [degreeCount_sum_inl, Sum.inl.injEq, reduceCtorEq, or_false] using hab.2

private theorem lift_raised_right (x : V) (y : W) {p : List W}
    (hp : p.IsChain (DMRaisedStep H y)) :
    (p.map Sum.inr).IsChain (DMStep ((G ⊕g H) ⊔ SimpleGraph.edge (.inl x) (.inr y))) := by
  apply List.isChain_map_of_isChain Sum.inr _ hp
  intro a b hab
  have hne : (Sum.inl x : V ⊕ W) ≠ Sum.inr y := by simp
  have hn : ¬ (G ⊕g H).Adj (.inl x) (.inr y) := not_adj_sum_inl_inr x y
  refine ⟨(sup_adj _ _ _ _).mpr (.inl (sum_adj_inr.mpr hab.1)), ?_⟩
  rw [degreeCount_insert _ hne hn, degreeCount_insert _ hne hn]
  simpa only [degreeCount_sum_inr, Sum.inr.injEq, reduceCtorEq, false_or] using hab.2

theorem cross_of_raised_five_right (x : V) (y : W) {p : List W}
    (hlen : p.length = 5) (hdup : p.Nodup) (hp : p.IsChain (DMRaisedStep H y)) :
    HasDegreeMonotonePath ((G ⊕g H) ⊔ SimpleGraph.edge (.inl x) (.inr y)) 5 := by
  apply (hasDegreeMonotonePath_iff_list _ (by decide)).mpr
  exact ⟨p.map Sum.inr, by simpa using hlen, hdup.map Sum.inr_injective, lift_raised_right x y hp⟩

theorem cross_of_raised_four_left (x : V) (y : W) {p : List V}
    (hlen : p.length = 4) (hdup : p.Nodup) (hp : p.IsChain (DMRaisedStep G x))
    (last : p.getLast? = some x) (hle : (G.neighborSet x).ncard ≤ (H.neighborSet y).ncard) :
    HasDegreeMonotonePath ((G ⊕g H) ⊔ SimpleGraph.edge (.inl x) (.inr y)) 5 := by
  apply (hasDegreeMonotonePath_iff_list _ (by decide)).mpr
  refine ⟨p.map Sum.inl ++ [Sum.inr y], by simp [hlen], ?_, ?_⟩
  · exact List.nodup_append'.mpr ⟨hdup.map Sum.inl_injective, by simp,
      fun _ h₁ h₂ ↦ by obtain ⟨v, _, rfl⟩ := List.mem_map.mp h₁; simp at h₂⟩
  · apply (lift_raised_left x y hp).append (by simp)
    intro a ha b hb
    have ea : Sum.inl x = a := by simpa [List.getLast?_map, last] using ha
    have eb : Sum.inr y = b := by simpa using hb
    subst a b
    have hne : (Sum.inl x : V ⊕ W) ≠ Sum.inr y := by simp
    have hn : ¬ (G ⊕g H).Adj (.inl x) (.inr y) := not_adj_sum_inl_inr x y
    refine ⟨(sup_adj _ _ _ _).mpr (.inr ((SimpleGraph.edge_adj _ _ _ _).mpr
      ⟨.inl ⟨rfl,rfl⟩,hne⟩)), ?_⟩
    rw [degreeCount_insert _ hne hn, degreeCount_insert _ hne hn]
    simp only [degreeCount_sum_inl, degreeCount_sum_inr, eq_self, true_or, or_true, ite_true]
    omega

theorem cross_of_raised_four_right (x : V) (y : W) {p : List W}
    (hlen : p.length = 4) (hdup : p.Nodup) (hp : p.IsChain (DMRaisedStep H y))
    (last : p.getLast? = some y) (hle : (H.neighborSet y).ncard ≤ (G.neighborSet x).ncard) :
    HasDegreeMonotonePath ((G ⊕g H) ⊔ SimpleGraph.edge (.inl x) (.inr y)) 5 := by
  apply (hasDegreeMonotonePath_iff_list _ (by decide)).mpr
  refine ⟨p.map Sum.inr ++ [Sum.inl x], by simp [hlen], ?_, ?_⟩
  · exact List.nodup_append'.mpr ⟨hdup.map Sum.inr_injective, by simp,
      fun _ h₁ h₂ ↦ by obtain ⟨v, _, rfl⟩ := List.mem_map.mp h₁; simp at h₂⟩
  · apply (lift_raised_right x y hp).append (by simp)
    intro a ha b hb
    have ea : Sum.inr y = a := by simpa [List.getLast?_map, last] using ha
    have eb : Sum.inl x = b := by simpa using hb
    subst a b
    have hne : (Sum.inl x : V ⊕ W) ≠ Sum.inr y := by simp
    have hn : ¬ (G ⊕g H).Adj (.inl x) (.inr y) := not_adj_sum_inl_inr x y
    refine ⟨(sup_adj _ _ _ _).mpr (.inr ((SimpleGraph.edge_adj _ _ _ _).mpr
      ⟨.inr ⟨rfl,rfl⟩,hne.symm⟩)), ?_⟩
    rw [degreeCount_insert _ hne hn, degreeCount_insert _ hne hn]
    simp only [degreeCount_sum_inl, degreeCount_sum_inr, eq_self, true_or, or_true, ite_true]
    omega

end Cross

end MathResearch.Research001
