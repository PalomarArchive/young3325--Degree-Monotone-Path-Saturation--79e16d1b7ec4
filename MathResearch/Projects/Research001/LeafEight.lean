module

public import MathResearch.Projects.Research001.LeafExcess
public import Mathlib.Data.List.Sublists

/-! Kernel-checked finite exclusion for the remaining eight-vertex leaf profile. -/

@[expose] public section
namespace MathResearch.Research001

open SimpleGraph
local notation "deg[" G "," v "]" => Set.ncard (SimpleGraph.neighborSet G v)

private def blockGraph {n : ℕ} (edges : List (Fin n × Fin n)) : SimpleGraph (Fin n) where
  Adj a b := a ≠ b ∧ ((a,b) ∈ edges ∨ (b,a) ∈ edges)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private instance {n : ℕ} (edges : List (Fin n × Fin n)) : DecidableRel (blockGraph edges).Adj :=
  fun a b ↦ inferInstanceAs (Decidable (a ≠ b ∧ ((a,b) ∈ edges ∨ (b,a) ∈ edges)))

private theorem blockGraph_insert {n : ℕ} (edges : List (Fin n × Fin n)) (x y : Fin n) :
    blockGraph ((x,y) :: edges) = blockGraph edges ⊔ SimpleGraph.edge x y := by
  ext a b
  simp only [blockGraph, List.mem_cons, Prod.mk.injEq, sup_adj, SimpleGraph.edge_adj]
  grind

private theorem degreeCount_comap {V W : Type*} (e : V ≃ W) (G : SimpleGraph W) (v : V) :
    ((G.comap e).neighborSet v).ncard = (G.neighborSet (e v)).ncard := by
  rw [SimpleGraph.neighborSet_comap]
  exact Set.ncard_preimage_of_injective_subset_range e.injective
    (by rw [e.surjective.range_eq]; exact Set.subset_univ _)

private theorem dmStep_comap {V W : Type*} (e : V ≃ W) (G : SimpleGraph W) (a b : V) :
    DMStep (G.comap e) a b ↔ DMStep G (e a) (e b) := by
  unfold DMStep
  simp only [SimpleGraph.comap_adj, degreeCount_comap]

private theorem hasDMPath_comap_iff {V W : Type*} [Fintype V] [Fintype W]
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

private theorem isDMSaturated_comap {V W : Type*} [Fintype V] [Fintype W]
    (e : V ≃ W) {G : SimpleGraph W} (hG : IsDMSaturated G 5) : IsDMSaturated (G.comap e) 5 := by
  refine ⟨fun h ↦ hG.1 ((hasDMPath_comap_iff e G).mp h),fun x y hne hn ↦ ?_⟩
  have hins : (G.comap e) ⊔ SimpleGraph.edge x y =
      (G ⊔ SimpleGraph.edge (e x) (e y)).comap e := by
    ext a b
    simp [SimpleGraph.sup_adj, SimpleGraph.edge_adj]
  rw [hins]
  exact (hasDMPath_comap_iff e _).mpr (hG.2 _ _ (e.injective.ne hne) hn)


private theorem comap_degree {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph W) (f : V ≃ W) (v : V) : deg[G.comap f,v] = deg[G,f v] := by
  change (f ⁻¹' G.neighborSet (f v)).ncard = _
  exact Set.ncard_preimage_of_injective_subset_range f.injective (by simp [f.surjective.range_eq])

private def fixedEdges : List (Fin 8 × Fin 8) := [(0,1), (1,2), (1,3), (1,4)]

private def optionalEdges : List (Fin 8 × Fin 8) :=
  (List.finRange 8).flatMap fun a ↦ (List.finRange 8).filterMap fun b ↦
    if 2 ≤ a.val ∧ a < b then some (a,b) else none

private def labels (v : Fin 8) : ℕ :=
  if v = 0 then 1 else if v = 1 then 4 else if v.val ≤ 4 then 3 else 2

private def degreeFast (edges : List (Fin 8 × Fin 8)) (v : Fin 8) : ℕ :=
  (List.finRange 8).countP fun u ↦ decide ((blockGraph edges).Adj v u)

private theorem degreeFast_eq (edges : List (Fin 8 × Fin 8)) (v : Fin 8) :
    degreeFast edges v = (blockGraph edges).degree v := by
  rw [degreeFast,List.countP_eq_length_filter,← List.toFinset_card_of_nodup
    ((List.nodup_finRange 8).sublist List.filter_sublist),← card_neighborFinset_eq_degree]
  congr 1
  ext u
  simp

private def checkDM (edges : List (Fin 8 × Fin 8)) : Bool :=
  let G := blockGraph edges
  let vertices := List.finRange 8
  let d := (vertices.map (degreeFast edges)).toArray
  let step := fun (a b : Fin 8) ↦ decide (G.Adj a b) && decide (d[a.val]! ≤ d[b.val]!)
  vertices.any fun a ↦ vertices.any fun b ↦
    step a b && (vertices.any fun c ↦ step b c && (vertices.any fun d ↦
      step c d && (vertices.any fun e ↦ step d e && decide [a,b,c,d,e].Nodup)))

private theorem checkDM_spec (edges : List (Fin 8 × Fin 8)) :
    checkDM edges = true ↔ HasDegreeMonotonePath (blockGraph edges) 5 := by
  have harray (v : Fin 8) :
      ((List.finRange 8).map (degreeFast edges)).toArray[v.val]! =
        (blockGraph edges).degree v := by
    rw [getElem!_pos]; · simp [degreeFast_eq]
    · simp
  simp only [checkDM, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
    decide_eq_true_eq, harray]
  rw [hasDegreeMonotonePath_iff_list _ (by decide)]
  constructor
  · rintro ⟨a,b,hab,c,hbc,d,hcd,e,hde,hn⟩
    refine ⟨[a,b,c,d,e],rfl,hn,?_⟩
    simpa only [List.isChain_cons_cons,List.isChain_singleton,and_true,
      DMStep,SimpleGraph.ncard_neighborSet] using
      ⟨hab,hbc,hcd,hde⟩
  · rintro ⟨vs,hlen,hn,hc⟩
    obtain ⟨a,b,c,d,e,rfl⟩ := shape_five vs hlen
    simp only [List.isChain_cons_cons,List.isChain_singleton,and_true,
      DMStep,SimpleGraph.ncard_neighborSet] at hc
    exact ⟨a,b,hc.1,c,hc.2.1,d,hc.2.2.1,e,hc.2.2.2,hn⟩


private def degreeListed (edges : List (Fin 8 × Fin 8)) (v : Fin 8) : ℕ :=
  edges.countP fun p ↦ decide (p.1 = v ∨ p.2 = v)

private theorem degreeListed_eq (edges : List (Fin 8 × Fin 8)) (v : Fin 8)
    (hnd : edges.Nodup) (ho : ∀ p ∈ edges, p.1 < p.2) :
    degreeListed edges v = (blockGraph edges).degree v := by
  classical
  rw [degreeListed,List.countP_eq_length_filter,← List.toFinset_card_of_nodup
    (hnd.sublist List.filter_sublist),← card_neighborFinset_eq_degree]
  apply Finset.card_bij (fun p _ ↦ if p.1 = v then p.2 else p.1)
  · intro p hp
    obtain ⟨hm,hi⟩ := List.mem_filter.mp (List.mem_toFinset.mp hp)
    have hlt := ho p hm
    have he : p.1 = v ∨ p.2 = v := of_decide_eq_true hi
    apply (mem_neighborFinset _ _ _).mpr
    rcases p with ⟨a,b⟩
    rcases he with ha | hb
    · change a = v at ha
      subst a
      simpa only [ite_true] using (show (blockGraph edges).Adj v b from ⟨hlt.ne,.inl hm⟩)
    · change b = v at hb
      subst b
      have hne : a ≠ v := hlt.ne
      simp only [hne,ite_false]
      exact ⟨hne.symm,.inr hm⟩
  · rintro ⟨a,b⟩ hp ⟨c,d⟩ hq he
    obtain ⟨hp,hpv⟩ := List.mem_filter.mp (List.mem_toFinset.mp hp)
    obtain ⟨hq,hqv⟩ := List.mem_filter.mp (List.mem_toFinset.mp hq)
    have hab := ho (a,b) hp
    have hcd := ho (c,d) hq
    change a < b at hab
    change c < d at hcd
    have hp' : a = v ∨ b = v := of_decide_eq_true hpv
    have hq' : c = v ∨ d = v := of_decide_eq_true hqv
    change (if a = v then b else a) = (if c = v then d else c) at he
    split at he <;> split at he <;> grind
  · intro u hu
    have h : (blockGraph edges).Adj v u := (mem_neighborFinset _ _ _).mp hu
    rcases h.2 with hx | hx
    · exact ⟨(v,u),List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hx,by simp⟩),by simp⟩
    · exact ⟨(u,v),List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hx,by simp⟩),by simp [h.ne.symm]⟩

-- It suffices to test these three nonedge insertions after the relabeling.
private def leafInsertions : List (Fin 8 × Fin 8) := [(0,2), (0,5), (0,6)]

private def leafTest (rest : List (Fin 8 × Fin 8)) : Bool :=
  let edges := fixedEdges ++ rest
  let G := blockGraph edges
  !((List.finRange 8).drop 2).all (fun v ↦ degreeListed rest v == 2) ||
    checkDM edges ||
    leafInsertions.any fun p ↦
      decide (p.1 < p.2 ∧ ¬ G.Adj p.1 p.2) && !checkDM (p :: edges)

private theorem leafTest_sound (rest : List (Fin 8 × Fin 8)) (ht : leafTest rest = true)
    (hd : ∀ v ∈ (List.finRange 8).drop 2, degreeListed rest v = 2) :
    ¬ IsDMSaturated (blockGraph (fixedEdges ++ rest)) 5 := by
  intro hs
  have htrue : ((List.finRange 8).drop 2).all (fun v ↦ degreeListed rest v == 2) = true :=
    List.all_eq_true.mpr fun v hv ↦ by simp [hd v hv]
  simp only [leafTest,htrue,Bool.not_true,Bool.false_or,Bool.or_eq_true,List.any_eq_true,
    Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at ht
  rcases ht with h | ⟨⟨a,b⟩,_,⟨hab,hn⟩,hf⟩
  · exact hs.1 ((checkDM_spec _).mp h)
  · have hh := hs.2 a b (ne_of_lt hab) hn
    rw [← blockGraph_insert] at hh
    have := (checkDM_spec _).mpr hh
    simp_all

private theorem mem_optional (a b : Fin 8) :
    (a,b) ∈ optionalEdges ↔ 2 ≤ a.val ∧ a < b := by
  simp only [optionalEdges,List.mem_flatMap,List.mem_finRange,true_and,List.mem_filterMap]
  constructor
  · rintro ⟨i,j,h⟩
    split at h
    · simp only [Option.some.injEq,Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl⟩
      assumption
    · contradiction
  · exact fun h ↦ ⟨a,b,by simp [h]⟩

private theorem fixed_ordered (p : Fin 8 × Fin 8) (hp : p ∈ fixedEdges) : p.1 < p.2 :=
  (by decide : ∀ p, p ∈ fixedEdges → p.1 < p.2) p hp

private theorem ordered_block_size (es : List (Fin 8 × Fin 8)) (hn : es.Nodup)
    (hord : ∀ p ∈ es, p.1 < p.2) : edgeCount (blockGraph es) = es.length := by
  classical
  rw [edgeCount_eq_edgeFinset_card,← List.toFinset_card_of_nodup hn]
  symm
  apply Finset.card_bij (fun p _ ↦ s(p.1,p.2))
  · intro p hp
    have hm := List.mem_toFinset.mp hp
    exact mem_edgeFinset.mpr ⟨(hord p hm).ne,.inl hm⟩
  · intro i hi j hj he
    rcases Sym2.eq_iff.mp he with h | h
    · exact Prod.ext h.1 h.2
    · have h₁ := hord i (List.mem_toFinset.mp hi)
      have h₂ := hord j (List.mem_toFinset.mp hj)
      exact (asymm h₁ (by rwa [h.1,h.2])).elim
  · intro e he
    induction e using Sym2.inductionOn with
    | mk a b =>
      have ha : (blockGraph es).Adj a b := mem_edgeFinset.mp he
      rcases ha.2 with h | h
      · exact ⟨(a,b),List.mem_toFinset.mpr h,rfl⟩
      · exact ⟨(b,a),List.mem_toFinset.mpr h,Sym2.eq_swap⟩

private theorem comap_edgeCount (G : SimpleGraph (Fin 8)) (f : Fin 8 ≃ Fin 8) :
    edgeCount (G.comap f) = edgeCount G := by
  classical
  have h : (∑ v, deg[G.comap f,v]) = ∑ v, deg[G,v] := by
    simp only [comap_degree]
    exact Equiv.sum_comp f (fun v ↦ deg[G,v])
  rw [sum_degrees_eq_two_edgeCount,sum_degrees_eq_two_edgeCount] at h
  omega


-- Vertex 2 is incident to exactly two of the five optional edges in its row.
private def leafCandidates : List (List (Fin 8 × Fin 8)) :=
  ((optionalEdges.take 5).sublistsLen 2).flatMap fun initial ↦
    ((optionalEdges.drop 5).sublistsLen 4).map (initial ++ ·)

private theorem leafCandidates_complete (rest : List (Fin 8 × Fin 8))
    (hs : rest.Sublist optionalEdges) (hlen : rest.length = 6) (hd : degreeListed rest 2 = 2) :
    rest ∈ leafCandidates := by
  have hsplit : rest.Sublist (optionalEdges.take 5 ++ optionalEdges.drop 5) := by
    simpa using hs
  obtain ⟨initial,final,rfl,hi,hf⟩ := List.sublist_append_iff.mp hsplit
  have ha : degreeListed initial 2 = initial.length := by
    rw [degreeListed,List.countP_eq_length_filter,List.filter_eq_self.mpr]
    intro pair hp
    exact (by decide : ∀ pair ∈ optionalEdges.take 5, decide (pair.1 = (2 : Fin 8) ∨ pair.2 = 2) = true)
      pair (hi.subset hp)
  have hb : degreeListed final 2 = 0 := by
    rw [degreeListed,List.countP_eq_length_filter,List.filter_eq_nil_iff.mpr]
    · rfl
    · intro pair hp
      exact (by decide : ∀ pair ∈ optionalEdges.drop 5, ¬ decide (pair.1 = (2 : Fin 8) ∨ pair.2 = 2) = true)
        pair (hf.subset hp)
  have hsum : degreeListed (initial ++ final) 2 = degreeListed initial 2 + degreeListed final 2 := by
    simp [degreeListed]
  have hl : initial.length = 2 := by omega
  have hr : final.length = 4 := by simp only [List.length_append] at hlen; omega
  exact List.mem_flatMap.mpr ⟨initial,List.mem_sublistsLen.mpr ⟨hi,hl⟩,
    List.mem_map.mpr ⟨final,List.mem_sublistsLen.mpr ⟨hf,hr⟩,rfl⟩⟩


private theorem certifyLeafCandidates : leafCandidates.all leafTest = true := by
  decide +kernel

private theorem normalized_eight_leaf_exclusion (G : SimpleGraph (Fin 8))
    (hG : IsDMSaturated G 5) (hcount : edgeCount G = 10) (hdegree : ∀ v, deg[G,v] = labels v)
    (hstar : ∀ a b, (a.val < 2 ∨ b.val < 2) → (G.Adj a b ↔ (blockGraph fixedEdges).Adj a b)) :
    False := by
  classical
  let rest := optionalEdges.filter fun p ↦ G.Adj p.1 p.2
  have hrest : List.Sublist rest optionalEdges := List.filter_sublist
  have he : blockGraph (fixedEdges ++ rest) = G := by
    ext a b
    by_cases hlow : a.val < 2 ∨ b.val < 2
    · have hn₁ : (a,b) ∉ rest := by
        intro hp
        have := (mem_optional a b).mp (hrest.subset hp)
        omega
      have hn₂ : (b,a) ∉ rest := by
        intro hp
        have := (mem_optional b a).mp (hrest.subset hp)
        omega
      simpa only [blockGraph,List.mem_append,hn₁,hn₂,or_false] using (hstar a b hlow).symm
    · have hval : 2 ≤ a.val ∧ 2 ≤ b.val := by omega
      have horient (a b : Fin 8) (ha : 2 ≤ a.val) (hab : a < b) : (a,b) ∈ optionalEdges := by
        exact List.mem_flatMap.mpr ⟨a,List.mem_finRange a,List.mem_filterMap.mpr
          ⟨b,List.mem_finRange b,by simp [ha,hab]⟩⟩
      have hfalse (u v : Fin 8) (hu : 2 ≤ u.val) (hv : 2 ≤ v.val) : (u,v) ∉ fixedEdges := by
        simp [fixedEdges]
        omega
      simp only [blockGraph,List.mem_append,hfalse a b hval.1 hval.2,
        hfalse b a hval.2 hval.1,false_or,rest,List.mem_filter,decide_eq_true_eq]
      constructor
      · rintro ⟨_, h | h⟩
        · exact h.2
        · exact h.2.symm
      · intro h
        refine ⟨h.ne,?_⟩
        rcases lt_or_gt_of_ne h.ne with hab | hba
        · exact .inl ⟨horient a b hval.1 hab,h⟩
        · exact .inr ⟨horient b a hval.2 hba,h.symm⟩
  have hn : (fixedEdges ++ rest).Nodup := by
    rw [List.nodup_append']
    refine ⟨by decide,(by decide : optionalEdges.Nodup).sublist hrest,?_⟩
    intro p hp hpr
    have hpo := (mem_optional p.1 p.2).mp (hrest.subset hpr)
    have hsmall : p.1.val < 2 := (by decide : ∀ p, p ∈ fixedEdges → p.1.val < 2) p hp
    omega
  have ho : ∀ p ∈ fixedEdges ++ rest, p.1 < p.2 := by
    intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact fixed_ordered p h
    · exact ((mem_optional p.1 p.2).mp (hrest.subset h)).2
  have hlen := ordered_block_size _ hn ho
  rw [he,hcount,List.length_append] at hlen
  have hrlen : rest.length = 6 := by change 10 = 4 + rest.length at hlen; omega
  have hd (v : Fin 8) (hv : v ∈ (List.finRange 8).drop 2) : degreeListed rest v = 2 := by
    have hfull : degreeListed (fixedEdges ++ rest) v = labels v := by
      rw [degreeListed_eq _ _ hn ho]
      simpa only [← SimpleGraph.ncard_neighborSet,he] using hdegree v
    have hfixed := (by decide : ∀ v ∈ (List.finRange 8).drop 2,
      degreeListed fixedEdges v + 2 = labels v) v hv
    simp only [degreeListed,List.countP_append] at hfull hfixed ⊢
    omega
  have hc := leafCandidates_complete rest hrest hrlen (hd 2 (by decide))
  exact leafTest_sound rest (List.all_eq_true.mp certifyLeafCandidates rest hc) hd (he.symm ▸ hG)

/-- No 5-DM-saturated graph on eight vertices with ten edges has a leaf. -/
theorem exclude_eight_leaf (G : SimpleGraph (Fin 8)) (hs : IsDMSaturated G 5)
    (he : edgeCount G = 10) {y : Fin 8} (hy : deg[G,y] = 1) : False := by
  classical
  obtain ⟨x,_,hx⟩ := Finset.exists_max_image Finset.univ
    (fun v ↦ deg[G,v]) (show (Finset.univ : Finset (Fin 8)).Nonempty from ⟨y,Finset.mem_univ y⟩)
  have hxmax t := hx t (Finset.mem_univ t)
  have hx4 := maximum_degree_ge_four_of_leaf hs (by decide) hy hxmax
  have hxmem := (mem_highPart G).mpr (show 3 ≤ deg[G,x] by omega)
  have hA : ¬ 2 ≤ ∑ v ∈ highPart G, (deg[G,v] - 3) :=
    exclude_offset_three_leaf_excess_ge_two (m := 1) (by decide) G hs he hy
  have hle : deg[G,x] - 3 ≤ ∑ v ∈ highPart G, (deg[G,v] - 3) :=
    Finset.single_le_sum (f := fun v ↦ deg[G,v] - 3) (fun _ _ ↦ Nat.zero_le _) hxmem
  have hx_eq : deg[G,x] = 4 := by omega
  have hother t (ht : t ≠ x) : deg[G,t] ≤ 3 := by
    by_contra! hb
    have ht' : t ∈ (highPart G).erase x := Finset.mem_erase.mpr ⟨ht,(mem_highPart G).mpr (by omega)⟩
    have hpart := Finset.sum_erase_add (highPart G) (fun v ↦ deg[G,v] - 3) hxmem
    have hl : deg[G,t] - 3 ≤ ∑ v ∈ (highPart G).erase x, (deg[G,v] - 3) :=
      Finset.single_le_sum (f := fun v ↦ deg[G,v] - 3) (fun _ _ ↦ Nat.zero_le _) ht'
    omega
  have hyx := leaf_adj_maximum hs (by decide) hy hxmax
  obtain ⟨hcard,_,_,hl⟩ := offset_three_incidence_budget (m := 1) (by decide) G hs he
  obtain ⟨hpart,_,_,_,_,_,_,_⟩ := saturation_counting_identities hs (by decide)
  have hL : 0 < (leafPart G).card := Finset.card_pos.mpr ⟨y,(mem_leafPart G).mpr hy⟩
  have hBc : (highPart G).card = 4 := by omega
  have hTc : (twoPart G).card = 3 := by rw [Fintype.card_fin] at hpart; omega
  obtain ⟨a,b,c,hab,hac,hbc,hB⟩ := Finset.card_eq_three.mp (show ((highPart G).erase x).card = 3 by
    have h := Finset.card_erase_add_one hxmem
    omega)
  obtain ⟨p,q,r,hpq,hpr,hqr,hT⟩ := Finset.card_eq_three.mp hTc
  have hmemB : ∀ t ∈ ({a,b,c} : Finset (Fin 8)), t ≠ x ∧ t ∈ highPart G := by
    intro t ht
    rw [← hB] at ht
    exact Finset.mem_erase.mp ht
  have hdB : ∀ t ∈ ({a,b,c} : Finset (Fin 8)), deg[G,t] = 3 := by
    intro t ht
    obtain ⟨hne,hh⟩ := hmemB t ht
    have := hother t hne
    have := (mem_highPart G).mp hh
    omega
  have hdT : ∀ t ∈ ({p,q,r} : Finset (Fin 8)), deg[G,t] = 2 :=
    fun t ht ↦ (mem_twoPart G).mp (hT.symm ▸ ht)
  have hda := hdB a (by simp)
  have hdb := hdB b (by simp)
  have hdc := hdB c (by simp)
  have hdp := hdT p (by simp)
  have hdq := hdT q (by simp)
  have hdr := hdT r (by simp)
  have hax (t) (ht : t ∈ ({a,b,c} : Finset (Fin 8))) : G.Adj x t := by
    by_contra h
    exact cubic_obstructs_leaf_with_large_max hs (by decide) hy hx4 (hdB t ht)
      (.inr (fun h' ↦ h h'.symm)) hother
  have hnodup : [y,x,a,b,c,p,q,r].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,
      and_true,not_false_eq_true]
    grind
  let f₀ : Fin 8 → Fin 8 := [y,x,a,b,c,p,q,r].get
  have hf : Function.Bijective f₀ := (Fintype.bijective_iff_injective_and_card f₀).mpr
    ⟨List.nodup_iff_injective_get.mp hnodup,rfl⟩
  let f := Equiv.ofBijective f₀ hf
  let H := G.comap f
  have htest (v : Fin 8) : deg[H,v] = labels v := by
    rw [comap_degree G f]
    fin_cases v
    · exact hy
    · exact hx_eq
    · exact hda
    · exact hdb
    · exact hdc
    · exact hdp
    · exact hdq
    · exact hdr
  have hzero : ({1} : Set (Fin 8)) = H.neighborSet 0 := by
    apply Set.eq_of_subset_of_ncard_le (ht := Set.toFinite _)
    · rw [Set.singleton_subset_iff]; exact hyx
    · rw [htest,Set.ncard_singleton]
      decide
  have hone : ({0,2,3,4} : Set (Fin 8)) = H.neighborSet 1 := by
    apply Set.eq_of_subset_of_ncard_le (ht := Set.toFinite _)
    · have h₀ : H.Adj 1 0 := hyx.symm
      have h₂ : H.Adj 1 2 := hax a (by simp)
      have h₃ : H.Adj 1 3 := hax b (by simp)
      have h₄ : H.Adj 1 4 := hax c (by simp)
      simpa only [Set.insert_subset_iff,Set.singleton_subset_iff] using ⟨h₀,h₂,h₃,h₄⟩
    · have h : ({0,2,3,4} : Set (Fin 8)) = (↑({0,2,3,4} : Finset (Fin 8)) : Set (Fin 8)) := by
        ext; simp
      rw [htest,h,Set.ncard_coe_finset]
      decide
  have hstar₀ (v : Fin 8) : H.Adj 0 v ↔ (blockGraph fixedEdges).Adj 0 v := by
    change v ∈ H.neighborSet 0 ↔ _
    rw [← hzero]
    exact (by decide : ∀ v, v ∈ ({1} : Set (Fin 8)) ↔ (blockGraph fixedEdges).Adj 0 v) v
  have hstar₁ (v : Fin 8) : H.Adj 1 v ↔ (blockGraph fixedEdges).Adj 1 v := by
    change v ∈ H.neighborSet 1 ↔ _
    rw [← hone]
    exact (by decide : ∀ v, v ∈ ({0,2,3,4} : Set (Fin 8)) ↔ (blockGraph fixedEdges).Adj 1 v) v
  have hsmall (v : Fin 8) (hv : v.val < 2) : v = 0 ∨ v = 1 := by
    have ht : v.val = 0 ∨ v.val = 1 := by omega
    rcases ht with h | h
    · exact .inl (Fin.ext h)
    · exact .inr (Fin.ext h)
  apply normalized_eight_leaf_exclusion H (isDMSaturated_comap f hs) ((comap_edgeCount G f).trans he) htest
  intro u v huv
  rcases huv with h | h
  · rcases hsmall u h with rfl | rfl
    · exact hstar₀ v
    · exact hstar₁ v
  · rw [H.adj_comm, (blockGraph fixedEdges).adj_comm]
    rcases hsmall v h with rfl | rfl
    · exact hstar₀ u
    · exact hstar₁ u

end MathResearch.Research001
