module

public import MathResearch.Projects.Research001.LeaflessTwo

/-! Large excess is impossible in the leaf profile of the offset-three count. -/

@[expose] public section
namespace MathResearch.Research001

open SimpleGraph
open scoped BigOperators
noncomputable section

variable {V : Type*} [Fintype V] {G : SimpleGraph V}
local notation "deg[" G "," v "]" => Set.ncard (SimpleGraph.neighborSet G v)

private theorem leaf_max_unique (hs : IsDMSaturated G 5) (hn : 4 ≤ Fintype.card V)
    {y x : V} (hy : deg[G,y] = 1) (hx : ∀ t, deg[G,t] ≤ deg[G,x])
    {z : V} (hz : z ≠ x) : deg[G,z] < deg[G,x] := by
  by_contra! h
  have h₁ := leaf_adj_maximum hs hn hy hx
  have h₂ := leaf_adj_maximum hs hn hy (fun t ↦ (hx t).trans h)
  have hsub : ({x,z} : Set V) ⊆ G.neighborSet y := by
    simp [Set.insert_subset_iff,h₁,h₂]
  have hc := Set.ncard_le_ncard hsub
  rw [Set.ncard_pair hz.symm,hy] at hc
  omega

/-- The low incidences at a leaf's maximum are paid for by singleton degree-two vertices. -/
theorem leaf_max_low_incidence_le_singletons (hs : IsDMSaturated G 5) (hn : 5 ≤ Fintype.card V)
    {y x : V} (hy : deg[G,y] = 1) (hx : ∀ t, deg[G,t] ≤ deg[G,x]) :
    degreeIn G (twoPart G) x ≤ (twoPart G).card - ∑ u ∈ twoPart G, degreeIn G (twoPart G) u := by
  classical
  have hn4 : 4 ≤ Fintype.card V := by omega
  let singles := (twoPart G).filter fun v ↦ degreeIn G (twoPart G) v = 0
  have hcard : singles.card + (∑ u ∈ twoPart G, degreeIn G (twoPart G) u) = (twoPart G).card := by
    rw [Finset.card_eq_sum_ones singles, show singles = _ from rfl, Finset.sum_filter,
      ← Finset.sum_add_distrib, Finset.card_eq_sum_ones (twoPart G)]
    apply Finset.sum_congr rfl
    intro v hv
    have hle : degreeIn G (twoPart G) v ≤ 1 := by
      change ((twoPart G).filter (G.Adj v)).card ≤ 1
      apply Finset.card_le_one.mpr
      intro a ha b hb
      obtain ⟨ha',hva⟩ := Finset.mem_filter.mp ha
      obtain ⟨hb',hvb⟩ := Finset.mem_filter.mp hb
      by_contra hab
      have hdup : [a, v, b].Nodup := by simp [hva.ne.symm,hab,hvb.ne]
      refine no_low_degree_triple hs hn4 hdup hva.symm hvb ?_ ?_ ?_
      · rw [(mem_twoPart G).mp ha']
      · rw [(mem_twoPart G).mp hv]
      · rw [(mem_twoPart G).mp hb']
    by_cases h : degreeIn G (twoPart G) v = 0
    · simp [h]
    · simp only [h,ite_false,zero_add]
      omega
  have hsub : (twoPart G).filter (G.Adj x) ⊆ singles := by
    intro v hv
    obtain ⟨hv',hxv⟩ := Finset.mem_filter.mp hv
    refine Finset.mem_filter.mpr ⟨hv',?_⟩
    by_contra! h
    have hp : 0 < ((twoPart G).filter (G.Adj v)).card :=
      show 0 < degreeIn G (twoPart G) v by omega
    obtain ⟨w,hw⟩ := Finset.card_pos.mp hp
    obtain ⟨hw',hvw⟩ := Finset.mem_filter.mp hw
    exact no_paired_neighbor_of_leaf_maximum hs hn hy hx hxv hvw
      ((mem_twoPart G).mp hv') ((mem_twoPart G).mp hw')
  have hle := Finset.card_le_card hsub
  change degreeIn G (twoPart G) x ≤ singles.card at hle
  omega

/-- A cubic vertex obstructs saturation in the leaf profile when the maximum
has degree at least five or misses that cubic vertex. -/
theorem cubic_obstructs_leaf_with_large_max (hs : IsDMSaturated G 5) (hn : 4 ≤ Fintype.card V)
    {y x z : V} (hy : deg[G,y] = 1) (hx : 4 ≤ deg[G,x]) (hz : deg[G,z] = 3)
    (hsep : 5 ≤ deg[G,x] ∨ ¬ G.Adj z x)
    (hother : ∀ t, t ≠ x → deg[G,t] ≤ 3) : False := by
  classical
  have hzne : z ≠ x := fun h ↦ by subst z; omega
  have hyne : y ≠ x := fun h ↦ by subst y; omega
  have hyz : y ≠ z := fun h ↦ by subst z; omega
  have hmax t : deg[G,t] ≤ deg[G,x] := by
    by_cases h : t = x
    · subst t; exact le_rfl
    · exact (hother t h).trans (by omega)
  have hyx := leaf_adj_maximum hs hn hy hmax
  have only_leaf_neighbor {i : V} (hi : G.Adj y i) : i = x := by
    by_contra h
    have hsub : ({i,x} : Set V) ⊆ G.neighborSet y := by simp [Set.insert_subset_iff,hi,hyx]
    have hc := Set.ncard_le_ncard hsub
    rw [Set.ncard_pair h,hy] at hc
    omega
  have hnon : ¬ G.Adj y z := fun h ↦ hzne (only_leaf_neighbor h)
  let H := G ⊔ SimpleGraph.edge y z
  have hdeg (t : V) : deg[H,t] = deg[G,t] + if t = y ∨ t = z then 1 else 0 :=
    degreeCount_insert G hyz hnon t
  have hy2 : deg[H,y] = 2 := by simp [hdeg,hy]
  have hz4 : deg[H,z] = 4 := by simp [hdeg,hz]
  have hx' : deg[H,x] = deg[G,x] := by simp [hdeg,hyne.symm,hzne.symm]
  have others {t : V} (ht : t ≠ x) (hy' : t ≠ y) (hz' : t ≠ z) : deg[H,t] ≤ 3 := by
    simpa only [hdeg,hy',hz',or_self,ite_false,Nat.add_zero] using hother t ht
  have hcases {i j : V} (h : H.Adj i j) :
      G.Adj i j ∨ (i = y ∧ j = z) ∨ (i = z ∧ j = y) := by
    rcases (sup_adj _ _ _ _).mp h with hold | hins
    · exact .inl hold
    · exact .inr ((SimpleGraph.edge_adj _ _ _ _).mp hins).1
  have no_in : ∀ {t}, ¬ DMStep H t y := by
    intro t h
    have hle := h.2
    rcases hcases h.1 with hold | ⟨_,he⟩ | ⟨rfl,_⟩
    · have ht := only_leaf_neighbor hold.symm
      subst t
      omega
    · exact hyz he
    · omega
  have go_to_x {t : V} (h : DMStep H z t) : t = x := by
    by_contra htx
    by_cases hty : t = y
    · subst t; exact no_in h
    have hall := others htx hty h.1.ne.symm
    have hle := h.2
    omega
  have sink {t : V} : ¬ DMStep H x t := by
    intro h
    have hle := h.2
    by_cases hty : t = y
    · subst t; omega
    by_cases htz : t = z
    · subst t
      rcases hsep with hbig | hmiss
      · omega
      · rcases hcases h.1 with hold | ⟨hh,_⟩ | ⟨hh,_⟩
        · exact hmiss hold.symm
        · exact hyne hh.symm
        · exact hzne hh.symm
    have hall := others h.1.ne.symm hty htz
    omega
  have old {i j : V} (h : DMStep H i j) (hold : G.Adj i j) : DMStep G i j := by
    refine ⟨hold,?_⟩
    by_contra hb
    obtain ⟨he,_,_,hg⟩ := new_degree_step G hyz hnon (Nat.lt_of_not_ge hb) h.2
    rcases he with rfl | rfl
    · have hi := only_leaf_neighbor hold.symm
      subst i
      omega
    · by_cases hi : i = x
      · subst i
        rcases hsep with hbig | hmiss
        · omega
        · exact hmiss hold.symm
      · have := hother i hi
        omega
  have late {i j k : V} (h : DMStep H i j) (h' : DMStep H j k) : DMStep G j k := by
    rcases hcases h'.1 with hold | ⟨rfl,_⟩ | ⟨_,rfl⟩
    · exact old h' hold
    · exact (no_in h).elim
    · exact (no_in h').elim
  obtain ⟨vs,hlen,hdup,hch⟩ :=
    (hasDegreeMonotonePath_iff_list H (by decide)).mp (hs.2 y z hyz hnon)
  obtain ⟨a,b,c,d,e,rfl⟩ := shape_five vs hlen
  simp only [List.isChain_cons_cons,List.isChain_singleton,and_true] at hch
  obtain ⟨hab,hbc,hcd,hde⟩ := hch
  rcases hcases hab.1 with hold | ⟨_,be⟩ | ⟨_,rfl⟩
  · apply hs.1 ((hasDegreeMonotonePath_iff_list G (by decide)).mpr ⟨_,rfl,hdup,?_⟩)
    simpa only [List.isChain_cons_cons,List.isChain_singleton,and_true] using
      ⟨old hab hold,late hab hbc,late hbc hcd,late hcd hde⟩
  · subst b
    have ce := go_to_x hbc
    subst c
    exact sink hcd
  · exact no_in hab

/-- In the offset-three leaf case the high-degree excess cannot exceed one. -/
theorem exclude_offset_three_leaf_excess_ge_two {m : ℕ} (hm : 1 ≤ m)
    (G : SimpleGraph (Fin (6 * m + 2))) (hs : IsDMSaturated G 5) (he : edgeCount G = 7 * m + 3)
    {y : Fin (6 * m + 2)} (hy : deg[G,y] = 1)
    (hA : 2 ≤ ∑ v ∈ highPart G, (deg[G,v] - 3)) : False := by
  classical
  have hn : 5 ≤ Fintype.card (Fin (6 * m + 2)) := by simp; omega
  have hn4 : 4 ≤ Fintype.card (Fin (6 * m + 2)) := by omega
  obtain ⟨hcard,hbudget,_,hleaf⟩ := offset_three_incidence_budget hm G hs he
  obtain ⟨_,_,_,_,hlow,hhigh,hpoint,_⟩ := saturation_counting_identities hs hn4
  have hL : 0 < (leafPart G).card := Finset.card_pos.mpr ⟨y,(mem_leafPart G).mpr hy⟩
  obtain ⟨x,_,hx⟩ := Finset.exists_max_image Finset.univ
    (fun v ↦ deg[G,v]) (show (Finset.univ : Finset (Fin (6 * m + 2))).Nonempty from
      ⟨y,Finset.mem_univ y⟩)
  have hxmax t := hx t (Finset.mem_univ t)
  have hx4 := maximum_degree_ge_four_of_leaf hs hn hy hxmax
  have hxmem := (mem_highPart G).mpr (show 3 ≤ deg[G,x] by omega)
  have hlx : degreeIn G (leafPart G) x ≤ 1 := (Finset.card_filter_le _ _).trans hleaf
  have htx := leaf_max_low_incidence_le_singletons hs hn hy hxmax
  have hbx := hpoint x hxmem
  have hd := degree_split_parts G (degree_positive_of_saturated hs hn4) x
  let A := ∑ v ∈ highPart G, (deg[G,v] - 3)
  have hx5 : 5 ≤ deg[G,x] := by
    by_contra! h
    have hsum : A = deg[G,x] - 3 := by
      apply Finset.sum_eq_single x
      · intro t _ htx
        have := leaf_max_unique hs hn4 hy hxmax htx
        omega
      · exact fun h' ↦ (h' hxmem).elim
    omega
  have hA2 : A = 2 := by
    dsimp only [A]
    omega
  have herase :
      (∑ v ∈ (highPart G).erase x, (deg[G,v] - 3)) + (deg[G,x] - 3) = A :=
    Finset.sum_erase_add _ _ hxmem
  have other_le (t : Fin (6 * m + 2)) (ht : t ≠ x) : deg[G,t] ≤ 3 := by
    by_contra! h
    have ht' : t ∈ (highPart G).erase x := Finset.mem_erase.mpr
      ⟨ht,(mem_highPart G).mpr (by omega)⟩
    have hle : deg[G,t] - 3 ≤ ∑ v ∈ (highPart G).erase x, (deg[G,v] - 3) :=
      Finset.single_le_sum (f := fun v ↦ deg[G,v] - 3) (fun _ _ ↦ Nat.zero_le _) ht'
    omega
  obtain ⟨z,hzm,hzne⟩ : ∃ z ∈ highPart G, z ≠ x := by
    by_contra! h
    have hle : (highPart G).card ≤ 1 :=
      Finset.card_le_one.mpr fun t ht u hu ↦ (h t ht).trans (h u hu).symm
    dsimp only [A] at hA2
    omega
  have hz3 := (mem_highPart G).mp hzm
  have hz_le := other_le z hzne
  exact cubic_obstructs_leaf_with_large_max (z := z) hs hn4 hy hx4 (by omega) (.inl hx5) other_le

/-- Any remaining offset-three leaf case has order eight. -/
theorem offset_three_leaf_forces_order_eight {m : ℕ} (hm : 1 ≤ m)
    (G : SimpleGraph (Fin (6 * m + 2))) (hs : IsDMSaturated G 5) (he : edgeCount G = 7 * m + 3)
    {y : Fin (6 * m + 2)} (hy : deg[G,y] = 1) : m = 1 := by
  classical
  have hn : 5 ≤ Fintype.card (Fin (6 * m + 2)) := by simp; omega
  have hn4 : 4 ≤ Fintype.card (Fin (6 * m + 2)) := by omega
  obtain ⟨hcard,_,_,hleaf⟩ := offset_three_incidence_budget hm G hs he
  have hL : 0 < (leafPart G).card := Finset.card_pos.mpr ⟨y,(mem_leafPart G).mpr hy⟩
  obtain ⟨x,_,hx⟩ := Finset.exists_max_image Finset.univ
    (fun v ↦ deg[G,v]) (show (Finset.univ : Finset (Fin (6 * m + 2))).Nonempty from
      ⟨y,Finset.mem_univ y⟩)
  have hxmax t := hx t (Finset.mem_univ t)
  have hx4 := maximum_degree_ge_four_of_leaf hs hn hy hxmax
  have hxmem := (mem_highPart G).mpr (show 3 ≤ deg[G,x] by omega)
  have hA : ¬ 2 ≤ ∑ v ∈ highPart G, (deg[G,v] - 3) :=
    exclude_offset_three_leaf_excess_ge_two hm G hs he hy
  have hle : deg[G,x] - 3 ≤ ∑ v ∈ highPart G, (deg[G,v] - 3) :=
    Finset.single_le_sum (f := fun v ↦ deg[G,v] - 3) (fun _ _ ↦ Nat.zero_le _) hxmem
  have hx_eq : deg[G,x] = 4 := by omega
  have hother t (ht : t ≠ x) : deg[G,t] ≤ 3 := by
    have := leaf_max_unique hs hn4 hy hxmax ht
    omega
  have hsub : insert y (highPart G : Set _) ⊆ insert x (G.neighborSet x) := by
    intro z hz
    change z = y ∨ z ∈ highPart G at hz
    change z = x ∨ G.Adj x z
    rcases hz with rfl | hz
    · exact .inr (leaf_adj_maximum hs hn4 hy hxmax).symm
    · by_cases hzx : z = x
      · exact .inl hzx
      · right
        by_contra h
        have hz3 := (mem_highPart G).mp hz
        have hzle := hother z hzx
        exact cubic_obstructs_leaf_with_large_max (z := z) hs hn4 hy hx4 (by omega)
          (.inr (fun h' ↦ h h'.symm)) hother
  have hynot : y ∉ (highPart G : Set _) := by
    intro h
    have := (mem_highPart G).mp h
    omega
  have hcount := Set.ncard_le_ncard hsub
  rw [Set.ncard_insert_of_notMem hynot,Set.ncard_insert_of_notMem (by exact G.irrefl),
    Set.ncard_coe_finset] at hcount
  omega

end
end MathResearch.Research001



