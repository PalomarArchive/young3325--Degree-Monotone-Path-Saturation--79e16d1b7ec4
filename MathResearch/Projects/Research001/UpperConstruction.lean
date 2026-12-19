module

public import MathResearch.Projects.Research001.DisjointBlocks
public import MathResearch.Projects.Research001.FiniteBlocks

/-! Iterating the verified six-vertex block with the verified eight-vertex block. -/

@[expose] public section

namespace MathResearch.Research001

open SimpleGraph

noncomputable section

def RaisedFour {V : Type*} [DecidableEq V] (G : SimpleGraph V) (v : V) : Prop :=
  ∃ p : List V, p.length = 4 ∧ p.Nodup ∧ p.IsChain (DMRaisedStep G v) ∧ p.getLast? = some v

def RaisedFive {V : Type*} [DecidableEq V] (G : SimpleGraph V) (v : V) : Prop :=
  ∃ p : List V, p.length = 5 ∧ p.Nodup ∧ p.IsChain (DMRaisedStep G v)

def Ready {V : Type*} [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∀ v, 2 ≤ (G.neighborSet v).ncard ∧
    ((G.neighborSet v).ncard = 2 → RaisedFour G v ∨ RaisedFive G v)

private theorem six_ready_end (v : Fin 6) : RaisedFour sixBlock v := by
  obtain ⟨h,hl⟩ := six_ending_path v
  refine ⟨_,h.1,h.2.1,?_,hl⟩
  change (sixEndingPath v).IsChain
    (fun a b ↦ sixBlock.Adj a b ∧ (sixBlock.neighborSet a).ncard + _ ≤
      (sixBlock.neighborSet b).ncard + _)
  simpa only [SimpleGraph.ncard_neighborSet, raisedLabel] using h.2.2

theorem six_ready : Ready sixBlock := fun v ↦
  ⟨by simpa only [SimpleGraph.ncard_neighborSet] using (six_degree_range v).1,
    fun _ ↦ .inl (six_ready_end v)⟩

theorem eight_ready : Ready eightBlock := by
  intro v
  refine ⟨by simpa only [SimpleGraph.ncard_neighborSet] using eight_min_degree v, fun hv ↦ .inr ?_⟩
  have h := eight_raised_path v (by simpa only [SimpleGraph.ncard_neighborSet] using hv)
  refine ⟨_,h.1,h.2.1,?_⟩
  change (eightRaisedPath v).IsChain
    (fun a b ↦ eightBlock.Adj a b ∧ (eightBlock.neighborSet a).ncard + _ ≤
      (eightBlock.neighborSet b).ncard + _)
  simpa only [SimpleGraph.ncard_neighborSet, raisedLabel] using h.2.2

private theorem raised_left {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} {v : V} {p : List V}
    (h : p.IsChain (DMRaisedStep G v)) :
    (p.map Sum.inl).IsChain (DMRaisedStep (G ⊕g H) (.inl v)) := by
  apply List.isChain_map_of_isChain Sum.inl _ h
  intro a b hab
  refine ⟨sum_adj_inl.mpr hab.1, ?_⟩
  simpa only [degreeCount_sum_inl, Sum.inl.injEq] using hab.2

private theorem raised_right {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} {v : W} {p : List W}
    (h : p.IsChain (DMRaisedStep H v)) :
    (p.map Sum.inr).IsChain (DMRaisedStep (G ⊕g H) (.inr v)) := by
  apply List.isChain_map_of_isChain Sum.inr _ h
  intro a b hab
  refine ⟨sum_adj_inr.mpr hab.1, ?_⟩
  simpa only [degreeCount_sum_inr, Sum.inr.injEq] using hab.2

theorem ready_sum {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : Ready G) (hH : Ready H) : Ready (G ⊕g H) := by
  rintro (v | v)
  · refine ⟨by simpa only [degreeCount_sum_inl] using (hG v).1, fun hv ↦ ?_⟩
    obtain ⟨p,hl,hn,hc,last⟩ | ⟨p,hl,hn,hc⟩ := (hG v).2 (by simpa using hv)
    · exact .inl ⟨_,by simpa using hl,hn.map Sum.inl_injective,raised_left hc,
        by simp [List.getLast?_map,last]⟩
    · exact .inr ⟨_,by simpa using hl,hn.map Sum.inl_injective,raised_left hc⟩
  · refine ⟨by simpa only [degreeCount_sum_inr] using (hH v).1, fun hv ↦ ?_⟩
    obtain ⟨p,hl,hn,hc,last⟩ | ⟨p,hl,hn,hc⟩ := (hH v).2 (by simpa using hv)
    · exact .inl ⟨_,by simpa using hl,hn.map Sum.inr_injective,raised_right hc,
        by simp [List.getLast?_map,last]⟩
    · exact .inr ⟨_,by simpa using hl,hn.map Sum.inr_injective,raised_right hc⟩

theorem add_six_saturated {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hs : IsDMSaturated G 5) (hr : Ready G) : IsDMSaturated (sixBlock ⊕g G) 5 := by
  apply saturated_sum_of_cross six_block_saturated hs
  intro x y
  by_cases h : (sixBlock.neighborSet x).ncard ≤ (G.neighborSet y).ncard
  · obtain ⟨p,hl,hn,hc,last⟩ := six_ready_end x
    exact cross_of_raised_four_left x y hl hn hc last h
  · have hx : (sixBlock.neighborSet x).ncard ≤ 3 := by
      simpa only [SimpleGraph.ncard_neighborSet] using (six_degree_range x).2
    have hy := (hr y).1
    have hy₂ : (G.neighborSet y).ncard = 2 := by omega
    obtain ⟨p,hl,hn,hc,last⟩ | ⟨p,hl,hn,hc⟩ := (hr y).2 hy₂
    · exact cross_of_raised_four_right x y hl hn hc last (by omega)
    · exact cross_of_raised_five_right x y hl hn hc

/-- The witness family, on a finite type with the prescribed number of vertices. -/
structure UpperWitness (n e : ℕ) where
  vertices : Type
  finite : Fintype vertices
  decidableEq : DecidableEq vertices
  graph : SimpleGraph vertices
  order_eq : @Fintype.card vertices finite = n
  edges_eq : edgeCount graph = e
  saturated : @IsDMSaturated vertices finite graph 5
  ready : @Ready vertices decidableEq graph

def upperWitness (t : ℕ) : UpperWitness (6 * t + 8) (7 * t + 11) := by
  induction t with
  | zero => exact ⟨Fin 8, inferInstance, inferInstance, eightBlock, by simp,
      eight_block_size, eight_block_saturated, eight_ready⟩
  | succ t ih =>
    letI := ih.finite
    letI := ih.decidableEq
    refine ⟨Fin 6 ⊕ ih.vertices, inferInstance, inferInstance, sixBlock ⊕g ih.graph,
      ?_, ?_, add_six_saturated ih.saturated ih.ready, ready_sum six_ready ih.ready⟩
    · rw [Fintype.card_sum, Fintype.card_fin, ih.order_eq]
      omega
    · rw [edgeCount_sum, six_block_size, ih.edges_eq]
      omega

theorem all_orders_upper_witness (m : ℕ) (hm : 1 ≤ m) :
    Nonempty (UpperWitness (6 * m + 2) (7 * m + 4)) := by
  have ho : 6 * (m - 1) + 8 = 6 * m + 2 := by omega
  have he : 7 * (m - 1) + 11 = 7 * m + 4 := by omega
  exact ⟨ho ▸ he ▸ upperWitness (m - 1)⟩

private theorem degreeCount_comap {V W : Type*} (e : V ≃ W) (G : SimpleGraph W) (v : V) :
    ((G.comap e).neighborSet v).ncard = (G.neighborSet (e v)).ncard := by
  rw [SimpleGraph.neighborSet_comap]
  exact Set.ncard_preimage_of_injective_subset_range e.injective
    (by rw [e.surjective.range_eq]; exact Set.subset_univ _)

private theorem dmStep_comap {V W : Type*} (e : V ≃ W) (G : SimpleGraph W) (a b : V) :
    DMStep (G.comap e) a b ↔ DMStep G (e a) (e b) := by
  unfold DMStep
  simp only [SimpleGraph.comap_adj, degreeCount_comap]

theorem hasDMPath_comap_iff {V W : Type*} [Fintype V] [Fintype W]
    (e : V ≃ W) (G : SimpleGraph W) :
    HasDegreeMonotonePath (G.comap e) 5 ↔ HasDegreeMonotonePath G 5 := by
  rw [hasDegreeMonotonePath_iff_list _ (by decide), hasDegreeMonotonePath_iff_list _ (by decide)]
  constructor
  · rintro ⟨p,hl,hn,hp⟩
    exact ⟨p.map e,by simpa using hl,hn.map e.injective,
      List.isChain_map_of_isChain e (fun a b ↦ (dmStep_comap e G a b).mp) hp⟩
  · rintro ⟨p,hl,hn,hp⟩
    refine ⟨p.map e.symm,by simpa using hl,hn.map e.symm.injective,?_⟩
    apply List.isChain_map_of_isChain e.symm _ hp
    intro a b hab
    exact (dmStep_comap e G (e.symm a) (e.symm b)).mpr (by simpa using hab)

theorem isDMSaturated_comap {V W : Type*} [Fintype V] [Fintype W]
    (e : V ≃ W) {G : SimpleGraph W} (hG : IsDMSaturated G 5) : IsDMSaturated (G.comap e) 5 := by
  refine ⟨fun h ↦ hG.1 ((hasDMPath_comap_iff e G).mp h),fun x y hne hn ↦ ?_⟩
  have hins : (G.comap e) ⊔ SimpleGraph.edge x y =
      (G ⊔ SimpleGraph.edge (e x) (e y)).comap e := by
    ext a b
    simp [SimpleGraph.sup_adj, SimpleGraph.edge_adj]
  rw [hins]
  exact (hasDMPath_comap_iff e _).mpr (hG.2 _ _ (e.injective.ne hne) hn)

theorem all_orders_upper_fin (m : ℕ) (hm : 1 ≤ m) :
    ∃ G : SimpleGraph (Fin (6 * m + 2)), IsDMSaturated G 5 ∧ edgeCount G = 7 * m + 4 := by
  classical
  obtain ⟨w⟩ := all_orders_upper_witness m hm
  let := w.finite
  let e := (Fintype.equivFinOfCardEq w.order_eq).symm
  refine ⟨w.graph.comap e,isDMSaturated_comap e w.saturated,?_⟩
  calc
    edgeCount (w.graph.comap e) = edgeCount w.graph := by
      rw [edgeCount_eq_edgeFinset_card, edgeCount_eq_edgeFinset_card]
      exact (SimpleGraph.Iso.comap e w.graph).card_edgeFinset_eq
    _ = 7 * m + 4 := w.edges_eq

end

end MathResearch.Research001
