module

public import MathResearch.Projects.Research001.HighCoreWitness

/-! The cubic leafless profile in the offset-three lower bound.

The sum of the positive excesses of the high-core degrees over one excludes a
four-vertex core path. The remaining argument uses local neighborhoods and counts
the incidences of degree-two vertices with no degree-two neighbor.
-/

@[expose] public section
namespace MathResearch.Research001

open SimpleGraph
open scoped BigOperators
noncomputable section

variable {V : Type*} [Fintype V] {G : SimpleGraph V}
local notation "deg[" G "," v "]" => Set.ncard (SimpleGraph.neighborSet G v)

private abbrev coreNbrs (G : SimpleGraph V) (v : V) : Finset V := by
  classical exact (highPart G).filter (G.Adj v)

private theorem mem_coreNbrs {v u : V} :
    u ∈ coreNbrs G v ↔ 3 ≤ deg[G,u] ∧ G.Adj v u := by
  classical simp [coreNbrs]

private theorem core_card {v : V} : (coreNbrs G v).card = degreeIn G (highPart G) v :=
  rfl

private theorem degree_of_neighbors (S : Finset V) {v : V}
    (h : ∀ u, u ∈ S → G.Adj v u) : S.card ≤ deg[G,v] := by
  classical
  rw [Set.ncard_eq_toFinset_card]
  exact Finset.card_le_card (by intro u hu; simpa using h u hu)

private theorem high_path_three_no_pair (hs : IsDMSaturated G 5) {a b c p q : V}
    (ha : deg[G,a] = 3) (hb : deg[G,b] = 3) (hc : deg[G,c] = 3)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hac : a ≠ c)
    (hp : deg[G,p] = 2) (hq : deg[G,q] = 2) (hpq : G.Adj p q) (hqa : G.Adj q a) :
    False := by
  classical
  have hne (u v : V) (hu : deg[G,u] = 2) (hv : deg[G,v] = 3) : u ≠ v := by
    intro e
    subst v
    omega
  apply hs.1 ((hasDegreeMonotonePath_iff_list G (by decide)).mpr
    ⟨[p,q,a,b,c],rfl,?_,?_⟩)
  · simp [hpq.ne, hne p a hp ha, hne p b hp hb, hne p c hp hc,
      hne q a hq ha, hne q b hq hb, hne q c hq hc, hab.ne, hbc.ne, hac]
  · simpa only [List.isChain_cons_cons,List.isChain_singleton,and_true,DMStep] using
      (show (G.Adj p q ∧ deg[G,p] ≤ deg[G,q]) ∧
         (G.Adj q a ∧ deg[G,q] ≤ deg[G,a]) ∧
         (G.Adj a b ∧ deg[G,a] ≤ deg[G,b]) ∧
         (G.Adj b c ∧ deg[G,b] ≤ deg[G,c]) from
        ⟨⟨hpq,by omega⟩,⟨hqa,by omega⟩,⟨hab,by omega⟩,⟨hbc,by omega⟩⟩)

private theorem cubic_four_core_saturated (hs : IsDMSaturated G 5)
    {a b c d : V} (ha : deg[G,a] = 3) (hb : deg[G,b] = 3)
    (hc : deg[G,c] = 3) (hd : deg[G,d] = 3)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d) :
    ∀ t, G.Adj a t → t = b ∨ t = c ∨ t = d := by
  intro t hat
  by_contra! h
  have ht : deg[G,t] ≤ 3 := by
    by_contra! ht
    apply hs.1 ((hasDegreeMonotonePath_iff_list G (by decide)).mpr
      ⟨[d,c,b,a,t],rfl,?_,?_⟩)
    · simp [hcd.ne.symm,hbd.symm,had.symm,h.2.2.symm,hbc.ne.symm,hac.symm,
        h.2.1.symm,hab.ne.symm,h.1.symm,hat.ne]
    · simp [DMStep, hcd.symm,hbc.symm,hab.symm,hat,ha,hb,hc,hd,show 3 ≤ deg[G,t] by omega]
  apply hs.1 ((hasDegreeMonotonePath_iff_list G (by decide)).mpr
    ⟨[t,a,b,c,d],rfl,?_,?_⟩)
  · simp [hat.ne.symm,h.1,h.2.1,h.2.2,hab.ne,hac,had,hbc.ne,hbd,hcd.ne]
  · simp [DMStep,hat.symm,hab,hbc,hcd,ha,hb,hc,hd,ht]

private theorem no_cubic_four_core (hs : IsDMSaturated G 5)
    (hbudget : (∑ v ∈ highPart G, (degreeIn G (highPart G) v - 1)) ≤ 5)
    {a b c d : V} (ha : deg[G,a] = 3) (hb : deg[G,b] = 3)
    (hc : deg[G,c] = 3) (hd : deg[G,d] = 3)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d) : False := by
  classical
  have complete {x y z w : V} (hx : deg[G,x] = 3) (hy : x ≠ y) (hz : x ≠ z)
      (hw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w)
      (hne : ∀ t, G.Adj x t → t = y ∨ t = z ∨ t = w) :
      G.Adj x y ∧ G.Adj x z ∧ G.Adj x w := by
    have heq : (G.neighborSet x).toFinset = {y,z,w} := by
      apply Finset.eq_of_subset_of_card_le
      · intro t ht
        simpa using hne t (by simpa using ht)
      · have hn : (G.neighborSet x).toFinset.card = 3 := by
          rw [← Set.ncard_eq_toFinset_card' (G.neighborSet x), hx]
        rw [hn]
        simp [hyz,hyw,hzw]
    have mem (t : V) (ht : t ∈ ({y,z,w} : Finset V)) : G.Adj x t := by
      rw [← heq] at ht
      simpa using ht
    exact ⟨mem y (by simp),mem z (by simp),mem w (by simp)⟩
  have hA := complete ha hab.ne hac had hbc.ne hbd hcd.ne
    (cubic_four_core_saturated hs ha hb hc hd hab hbc hcd hac had hbd)
  have hD := complete hd hcd.ne.symm hbd.symm had.symm hbc.ne.symm hac.symm hab.ne.symm
    (cubic_four_core_saturated hs hd hc hb ha hcd.symm hbc.symm hab.symm
      hbd.symm had.symm hac.symm)
  have three {x y z w : V} (hy : deg[G,y] = 3) (hz : deg[G,z] = 3)
      (hw : deg[G,w] = 3) (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w)
      (hxy : G.Adj x y) (hxz : G.Adj x z) (hxw : G.Adj x w) :
      3 ≤ degreeIn G (highPart G) x := by
    rw [← core_card]
    have hsub : ({y,z,w} : Finset V) ⊆ coreNbrs G x := by
      intro t ht
      simp only [Finset.mem_insert,Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> exact mem_coreNbrs.mpr ⟨by omega, by assumption⟩
    simpa [hyz,hyw,hzw] using Finset.card_le_card hsub
  have ha' := three hb hc hd hbc.ne hbd hcd.ne hab hA.2.1 hA.2.2
  have hb' := three ha hc hd hac had hcd.ne hab.symm hbc hD.2.1.symm
  have hc' := three ha hb hd hab.ne had hbd hA.2.1.symm hbc.symm hcd
  have hd' := three ha hb hc hab.ne hac hbc.ne hD.2.2 hD.2.1 hcd.symm
  let S : Finset V := {a,b,c,d}
  have hSc : S.card = 4 := by simp [S,hab.ne,hac,had,hbc.ne,hbd,hcd.ne]
  have hsSub : S ⊆ highPart G := by
    intro t ht
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> exact (mem_highPart G).mpr (by omega)
  have hval (t : V) (ht : t ∈ S) : 2 ≤ degreeIn G (highPart G) t - 1 := by
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> omega
  have hsum := Finset.sum_le_sum (s := S) hval
  have hmono := Finset.sum_le_sum_of_subset hsSub
    (f := fun t ↦ degreeIn G (highPart G) t - 1)
  simp [hSc] at hsum
  omega

private theorem deficient_of_core_leaves {x : V}
    (hs : IsDMSaturated G 5) (hn : 4 ≤ Fintype.card V)
    (hmin : ∀ v, 2 ≤ deg[G,v])
    (hleaf : ∀ c, G.Adj x c → 3 ≤ deg[G,c] →
      (∀ t, G.Adj c t → 3 ≤ deg[G,t] → t = x) ∧
      (∀ p q, deg[G,p] = 2 → deg[G,q] = 2 → G.Adj p q → G.Adj q c → False)) :
    DMDeficient G x := by
  intro a b c hd hc
  simp only [List.isChain_cons_cons,List.isChain_singleton,and_true] at hc
  obtain ⟨hab,hbc,hcx⟩ := hc
  by_cases hhc : 3 ≤ deg[G,c]
  · obtain ⟨hcore,hpair⟩ := hleaf c hcx.1.symm hhc
    have hbx : b ≠ x := by simpa using fun h : b = x ↦ (List.nodup_cons.mp (List.nodup_cons.mp hd).2).1 (by simp [h])
    have hb : deg[G,b] = 2 := by
      have := hmin b
      by_contra h
      exact hbx (hcore b hbc.1.symm (by omega))
    exact hpair a b (by have := hab.2; have := hmin a; omega) hb hab.1 hbc.1
  · exact no_low_degree_triple hs hn (hd.sublist (by simp)) hab.1 hbc.1
      (by have := hab.2.trans hbc.2; omega) (by have := hbc.2; omega) (by omega)

private theorem cubic_changed_four_obstruction
    (hs : IsDMSaturated G 5) (hn : 4 ≤ Fintype.card V)
    {x r : V} (hne : x ≠ r) (hnon : ¬ G.Adj x r)
    (S : Finset V) (hS : S.card = 4) (hx : x ∈ S) (hr : r ∈ S)
    (hr3 : deg[G,r] = 3) (hx2 : deg[G,x] = 2) (hmax : ∀ t, deg[G,t] ≤ 3)
    (hclosed : ∀ t ∈ S, ∀ u, G.Adj t u →
      (3 ≤ deg[G,u] ∨ t ≠ r) → u ∈ S) : False := by
  classical
  let H := G ⊔ SimpleGraph.edge x r
  have hd (t : V) : deg[H,t] = deg[G,t] + if t = x ∨ t = r then 1 else 0 :=
    degreeCount_insert G hne hnon t
  have hkeep (t : V) (ht : t ∉ S) : deg[H,t] = deg[G,t] := by
    simp [hd,show t ≠ x from fun e ↦ ht (e ▸ hx),show t ≠ r from fun e ↦ ht (e ▸ hr)]
  have hR : deg[H,r] = 4 := by simp [hd,hr3]
  have hother (t : V) (ht : t ≠ r) : deg[H,t] ≤ 3 := by
    by_cases htx : t = x
    · subst t; simp [hd,hx2]
    · simpa [hd,htx,ht] using hmax t
  have hold {t u : V} (htu : H.Adj t u) (hu : u ∉ S) : G.Adj t u := by
    rcases (sup_adj _ _ _ _).mp htu with he | he
    · exact he
    · rcases ((SimpleGraph.edge_adj _ _ _ _).mp he).1 with ⟨_,e⟩ | ⟨_,e⟩
      · exact (hu (e ▸ hr)).elim
      · exact (hu (e ▸ hx)).elim
  have hstep {t u : V} (htu : DMStep H t u) (ht : t ∉ S) (hu : u ∉ S) :
      DMStep G t u := ⟨hold htu.1 hu,by simpa [hkeep t ht,hkeep u hu] using htu.2⟩
  have forward {t u : V} (htu : DMStep H t u) (ht : t ∈ S) : u ∈ S := by
    by_contra hu
    apply hu
    apply hclosed t ht u (hold htu.1 hu)
    by_cases htr : t = r
    · left; have hh := htu.2; rw [htr,hR,hkeep u hu] at hh; omega
    · exact Or.inr htr
  have backward {t u : V} (htu : DMStep H t u) (hu : u ∈ S) (hur : u ≠ r) :
      t ∈ S := by
    by_contra ht
    exact ht (hclosed u hu t (hold htu.1.symm ht) (.inr hur))
  obtain ⟨vs,hlen,hnod,hch⟩ :=
    (hasDegreeMonotonePath_iff_list H (by decide)).mp (hs.2 x r hne hnon)
  obtain ⟨a,b,c,d,e,rfl⟩ := shape_five vs hlen
  simp only [List.isChain_cons_cons,List.isChain_singleton,and_true] at hch
  obtain ⟨hab,hbc,hcd,hde⟩ := hch
  have he : e ∈ S := by
    by_contra he
    have hd' : d ∉ S := fun h ↦ he (forward hde h)
    have hc : c ∉ S := fun h ↦ hd' (forward hcd h)
    have hb : b ∉ S := fun h ↦ hc (forward hbc h)
    have ha : a ∉ S := fun h ↦ hb (forward hab h)
    apply hs.1 ((hasDegreeMonotonePath_iff_list G (by decide)).mpr ⟨_,rfl,hnod,?_⟩)
    simpa only [List.isChain_cons_cons,List.isChain_singleton,and_true] using
      ⟨hstep hab ha hb,hstep hbc hb hc,hstep hcd hc hd',hstep hde hd' he⟩
  have before {t u : V} (htu : DMStep H t u) : t ≠ r := by
    intro h
    subst t
    have hle := hother u htu.1.ne.symm
    have hge := htu.2
    omega
  by_cases hds : d ∈ S
  · have hc := backward hcd hds (before hde)
    have hb := backward hbc hc (before hcd)
    have ha := backward hab hb (before hbc)
    have hsub : [a,b,c,d,e].toFinset ⊆ S := by
      intro t ht
      simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl <;> assumption
    have hle := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnod,hS] at hle
    simp at hle
  · have her : e = r := by by_contra h; exact hds (backward hde he h)
    have hc : c ∉ S := fun h ↦ hds (forward hcd h)
    have hb : b ∉ S := fun h ↦ hc (forward hbc h)
    have ha : a ∉ S := fun h ↦ hb (forward hab h)
    have hdl : deg[G,d] ≤ 2 := by
      by_contra! hh
      exact hds (hclosed e he d (hold hde.1.symm hds) (.inl (by omega)))
    have hbc' := hstep hbc hb hc
    have hab' := hstep hab ha hb
    have hcd' := hstep hcd hc hds
    exact no_low_degree_triple hs hn (hnod.sublist (by simp)) hab'.1 hbc'.1
      (hab'.2.trans (hbc'.2.trans (hcd'.2.trans hdl))) (hbc'.2.trans (hcd'.2.trans hdl))
      (hcd'.2.trans hdl)



private theorem cubic_neighbors_closed {x y z w : V}
    (hx : deg[G,x] = 3) (hxy : G.Adj x y) (hxz : G.Adj x z) (hxw : G.Adj x w)
    (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w) :
    ∀ {t}, G.Adj x t → t = y ∨ t = z ∨ t = w := by
  classical
  intro t ht
  by_contra! h
  have hc := degree_of_neighbors (G := G) ({t,y,z,w} : Finset V) (v := x) (by
    intro u hu
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> assumption)
  simp [h.1,h.2.1,h.2.2,hyz,hyw,hzw,hx] at hc

private theorem cubic_triangle_insert
    (hs : IsDMSaturated G 5) (hn : 4 ≤ Fintype.card V)
    {p q r x : V} (hp : deg[G,p] = 3) (hq : deg[G,q] = 3) (hr : deg[G,r] = 3)
    (hx : deg[G,x] = 2) (hpq : G.Adj p q) (hqr : G.Adj q r) (hrp : G.Adj r p)
    (hpx : G.Adj p x) (hqx : G.Adj q x) (hmax : ∀ t, deg[G,t] ≤ 3)
    (hcore : ∀ t, G.Adj r t → 3 ≤ deg[G,t] → t = p ∨ t = q) : False := by
  classical
  have hxr : x ≠ r := by intro e; subst r; omega
  have hnon : ¬ G.Adj x r := by
    intro h
    rcases exactly_two_neighbors hpx.symm hqx.symm hpq.ne (by omega) h with e | e
    · exact hrp.ne e
    · exact hqr.ne.symm e
  apply cubic_changed_four_obstruction hs hn hxr hnon ({x,r,p,q} : Finset V)
    (by simp [hxr,hpx.ne.symm,hqx.ne.symm,hrp.ne,hqr.ne.symm,hpq.ne]) (by simp) (by simp)
    hr hx hmax
  intro t ht u htu hu
  simp only [Finset.mem_insert,Finset.mem_singleton] at ht ⊢
  rcases ht with rfl | rfl | rfl | rfl
  · have hc := exactly_two_neighbors hpx.symm hqx.symm hpq.ne (by omega) htu
    tauto
  · have hc := hcore u htu (hu.resolve_right (fun h ↦ h rfl))
    tauto
  · have hc := cubic_neighbors_closed hp hpq hrp.symm hpx hqr.ne hqx.ne hxr.symm htu
    tauto
  · have hc := cubic_neighbors_closed hq hpq.symm hqr hqx hrp.ne.symm hpx.ne hxr.symm htu
    tauto

private theorem core_card_eq_one {v u : V} (hu : u ∈ coreNbrs G v)
    (h : ∀ t ∈ coreNbrs G v, t = u) : degreeIn G (highPart G) v = 1 := by
  classical
  rw [← core_card, Finset.card_eq_one]
  exact ⟨u,Finset.ext fun t ↦ ⟨fun ht ↦ Finset.mem_singleton.mpr (h t ht),fun ht ↦
    (Finset.mem_singleton.mp ht).symm ▸ hu⟩⟩

private theorem core_card_eq_zero {v : V} :
    degreeIn G (highPart G) v = 0 ↔ ∀ t, G.Adj v t → deg[G,t] ≤ 2 := by
  classical
  rw [← core_card,Finset.card_eq_zero]
  constructor
  · intro h t ht
    by_contra! hn
    have ht' := (mem_coreNbrs (G := G)).mpr ⟨show 3 ≤ deg[G,t] by omega,ht⟩
    rw [h] at ht'
    simp at ht'
  · intro h
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro t ht
    obtain ⟨hh,ha⟩ := mem_coreNbrs.mp ht
    have := h t ha
    omega

private theorem core_card_one_neighbor {v u : V} (h : degreeIn G (highPart G) v = 1)
    (hu : u ∈ coreNbrs G v) (t : V) (ht : t ∈ coreNbrs G v) : t = u := by
  classical
  exact Finset.card_le_one.mp (by rw [core_card,h]) t ht u hu

private theorem core_card_le_three {v : V} (hmax : deg[G,v] ≤ 3) :
    degreeIn G (highPart G) v ≤ 3 := by
  rw [← core_card]
  exact (degree_of_neighbors (coreNbrs G v) fun _ hu ↦ (mem_coreNbrs.mp hu).2).trans hmax

private theorem low_incidence_count
    (hs : IsDMSaturated G 5) (hn : 4 ≤ Fintype.card V)
    (hmin : ∀ t, 2 ≤ deg[G,t]) :
    let S : Finset V := by classical exact (twoPart G).filter fun v ↦ degreeIn G (twoPart G) v = 0
    S.card = (twoPart G).card - ∑ v ∈ twoPart G, degreeIn G (twoPart G) v ∧
    ∀ v ∈ S, degreeIn G (highPart G) v = 2 := by
  classical
  dsimp only
  have cle (v : V) (hv : v ∈ twoPart G) : degreeIn G (twoPart G) v ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    by_contra h
    obtain ⟨ha2,hva⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb2,hvb⟩ := Finset.mem_filter.mp hb
    exact no_low_degree_triple hs hn (show [a,v,b].Nodup by simp [hva.ne.symm,h,hvb.ne])
      hva.symm hvb (by have := (mem_twoPart G).mp ha2; omega)
      (by have := (mem_twoPart G).mp hv; omega) (by have := (mem_twoPart G).mp hb2; omega)
  constructor
  · have hc : ((twoPart G).filter fun v ↦ degreeIn G (twoPart G) v = 0).card +
        (∑ v ∈ twoPart G, degreeIn G (twoPart G) v) = (twoPart G).card := by
      classical
      rw [Finset.card_filter, ← Finset.sum_add_distrib, Finset.card_eq_sum_ones]
      apply Finset.sum_congr rfl
      intro v hv
      have h := cle v hv
      split <;> omega
    omega
  · intro v hv
    obtain ⟨hv,hv0⟩ := Finset.mem_filter.mp hv
    have hv2 := (mem_twoPart G).mp hv
    have hh := degree_split_parts G (fun t ↦ by have := hmin t; omega) v
    have hleaf : leafPart G = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun t ht ↦ by
      have := (mem_leafPart G).mp ht
      have := hmin t
      omega
    have hz : degreeIn G (leafPart G) v = 0 := by simp [degreeIn,hleaf]
    omega

private theorem cubic_matched_single_deficient
    (hs : IsDMSaturated G 5) (hn : 4 ≤ Fintype.card V)
    (hmin : ∀ t, 2 ≤ deg[G,t]) {a b s : V}
    (ha : deg[G,a] = 3) (hb : deg[G,b] = 3) (hab : G.Adj a b) (has : G.Adj a s)
    (hs2 : deg[G,s] = 2) (hs0 : degreeIn G (twoPart G) s = 0)
    (ha1 : degreeIn G (highPart G) a = 1)
    (hb1 : degreeIn G (highPart G) b = 1) : DMDeficient G b := by
  classical
  have hcoreA (t : V) (hat : G.Adj a t) (ht : 3 ≤ deg[G,t]) : t = b :=
    core_card_one_neighbor ha1 (mem_coreNbrs.mpr ⟨by omega,hab⟩) t (mem_coreNbrs.mpr ⟨ht,hat⟩)
  have hcoreB (t : V) (hbt : G.Adj b t) (ht : 3 ≤ deg[G,t]) : t = a :=
    core_card_one_neighbor hb1 (mem_coreNbrs.mpr ⟨by omega,hab.symm⟩) t (mem_coreNbrs.mpr ⟨ht,hbt⟩)
  have hnoS {t : V} (ht : deg[G,t] = 2) : ¬ G.Adj s t := by
    intro h
    have hpos : 0 < degreeIn G (twoPart G) s :=
      Finset.card_pos.mpr ⟨t,Finset.mem_filter.mpr ⟨(mem_twoPart G).mpr ht,h⟩⟩
    omega
  have hp (p v : V) (hp : deg[G,p] = 2) (hv : deg[G,v] = 2)
      (hpv : G.Adj p v) (hva : G.Adj v a) : False := by
    have hsv : s ≠ v := by
      intro e
      subst v
      exact hnoS hp hpv.symm
    have hbs : b ≠ s := by intro e; subst s; omega
    have hbv : b ≠ v := by intro e; subst v; omega
    apply matched_high_edge_obstruction hs hn hab hva.symm hpv.symm
      (by omega) (by omega) hv hp hcoreA hcoreB
    right
    intro p' q' hp' hq' hqv hpq hqa
    have hh := cubic_neighbors_closed ha hab has hva.symm hbs hbv hsv hqa.symm
    rcases hh with h | rfl | h
    · subst q'; omega
    · exact hnoS (by have := hmin p'; omega) hpq.symm
    · exact hqv h
  exact deficient_of_core_leaves hs hn hmin fun c hbc hc ↦ by
    have e := hcoreB c hbc hc
    subst c
    exact ⟨hcoreA,hp⟩



/-- The leafless cubic profile cannot attain the offset-three edge count. -/
theorem exclude_offset_three_leafless_excess_zero {m : ℕ} (hm : 1 ≤ m)
    (G : SimpleGraph (Fin (6 * m + 2))) (hs : IsDMSaturated G 5) (he : edgeCount G = 7 * m + 3)
    (hL : (leafPart G).card = 0)
    (hA : (∑ v ∈ highPart G, (deg[G,v] - 3)) = 0) : False := by
  classical
  have hn : 4 ≤ Fintype.card (Fin (6 * m + 2)) := by simp; omega
  have hmin t : 2 ≤ deg[G,t] := by
    have hp := degree_positive_of_saturated hs hn (v := t)
    by_contra! hh
    have hm : t ∈ leafPart G := (mem_leafPart G).mpr (by omega)
    exact (Finset.card_eq_zero.mp hL ▸ hm : t ∈ (∅ : Finset _)) |> Finset.notMem_empty _
  have hmax t : deg[G,t] ≤ 3 := by
    by_contra! hh
    have hmem : t ∈ highPart G := (mem_highPart G).mpr (by omega)
    have hh' := Finset.single_le_sum (f := fun t ↦ deg[G,t] - 3)
      (fun t _ ↦ Nat.zero_le _) hmem
    omega
  have cubic {t} (ht : 3 ≤ deg[G,t]) : deg[G,t] = 3 := by have := hmax t; omega
  have localMax {t} (ht : 3 ≤ deg[G,t]) : DMLocalMaximum G t := fun u _ ↦
    (hmax u).trans ht
  let B := highPart G
  let C := degreeIn G B
  let S := (twoPart G).filter fun v ↦ degreeIn G (twoPart G) v = 0
  let I := B.filter fun v ↦ C v = 0
  let weight := ∑ v ∈ B, (C v - 1)
  have hIs {v} : v ∈ I ↔ 3 ≤ deg[G,v] ∧ C v = 0 := by simp [I,B]
  have hI : I.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦
    high_core_isolate_unique hs hn (hIs.mp ha).1 (hIs.mp hb).1
      (core_card_eq_zero.mp (hIs.mp ha).2) (core_card_eq_zero.mp (hIs.mp hb).2)
  obtain ⟨hSc,hScHi⟩ := low_incidence_count hs hn hmin
  change S.card = _ at hSc
  change ∀ v ∈ S, degreeIn G B v = 2 at hScHi
  obtain ⟨_,hbudget,hparity,_⟩ := offset_three_incidence_budget hm G hs he
  obtain ⟨_,_,_,_,_,hcount,_,_⟩ := saturation_counting_identities hs hn
  have hbalance : (∑ v ∈ B, C v) + I.card = B.card + weight := by
    simp only [I,weight,Finset.card_filter,Finset.card_eq_sum_ones B,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t ht
    split <;> omega
  change B.card ≤ (∑ v ∈ B, C v) + 1 at hcount
  change 2 * _ + _ + ((∑ v ∈ B, C v) + 1 - B.card) = _ at hbudget
  have hW : S.card + weight = 4 + I.card := by omega
  have hEven : S.card % 2 = 0 := by omega
  have hWt : weight ≤ 5 := by omega
  have noFour {a b c d} (ha : 3 ≤ deg[G,a]) (hb : 3 ≤ deg[G,b])
      (hc : 3 ≤ deg[G,c]) (hd : 3 ≤ deg[G,d]) (hab : G.Adj a b)
      (hbc : G.Adj b c) (hcd : G.Adj c d) (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d) :
      False := no_cubic_four_core hs hWt (cubic ha) (cubic hb) (cubic hc) (cubic hd)
        hab hbc hcd hac had hbd
  have singles_of_path {a b c x} (ha : 3 ≤ deg[G,a]) (hb : 3 ≤ deg[G,b])
      (hc : 3 ≤ deg[G,c]) (hab : G.Adj a b) (hbc : G.Adj b c) (hac : a ≠ c)
      (hax : G.Adj a x) (hx : deg[G,x] = 2) : x ∈ S := by
    apply Finset.mem_filter.mpr ⟨(mem_twoPart G).mpr hx,?_⟩
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨hy, hxy⟩ := Finset.mem_filter.mp hy
    exact high_path_three_no_pair hs (cubic ha) (cubic hb) (cubic hc) hab hbc hac
      ((mem_twoPart G).mp hy) hx hxy.symm hax.symm
  have capacity (T : Finset _) (hT : T ⊆ B)
      (hS : ∀ v ∈ T, ∀ x, G.Adj v x → deg[G,x] = 2 → x ∈ S) :
      (∑ v ∈ T, (3 - C v)) = ∑ x ∈ S, degreeIn G T x := by
    rw [← sum_degreeIn_swap]
    apply Finset.sum_congr rfl
    intro v hv
    have hd := degree_split_parts G (fun t ↦ by have := hmin t; omega) v
    have hh : deg[G,v] = 3 := cubic ((mem_highPart G).mp (hT hv))
    have hz : degreeIn G (leafPart G) v = 0 := by simp [degreeIn, Finset.card_eq_zero.mp hL]
    have heq : degreeIn G (twoPart G) v = degreeIn G S v := by
      unfold degreeIn
      congr 1
      ext x
      simp only [S,Finset.mem_filter]
      exact ⟨fun hx ↦ ⟨⟨hx.1,(Finset.mem_filter.mp (hS v hv x hx.2
          ((mem_twoPart G).mp hx.1))).2⟩,hx.2⟩,fun hx ↦ ⟨hx.1.1,hx.2⟩⟩
    change 3 - degreeIn G (highPart G) v = _
    omega
  have capUpper (T : Finset _) (hT : T ⊆ B) :
      (∑ x ∈ S, degreeIn G T x) ≤ 2 * S.card := by
    have hb (x) (hx : x ∈ S) : degreeIn G T x ≤ 2 := by
      calc
        degreeIn G T x ≤ degreeIn G B x :=
          Finset.card_le_card fun y hy ↦ Finset.mem_filter.mpr
            ⟨hT (Finset.mem_filter.mp hy).1,(Finset.mem_filter.mp hy).2⟩
        _ = 2 := hScHi x hx
    simpa [Nat.mul_comm] using Finset.sum_le_sum (s := S) hb
  by_cases htri : ∃ a b c, 3 ≤ deg[G,a] ∧ 3 ≤ deg[G,b] ∧ 3 ≤ deg[G,c] ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c a
  · obtain ⟨a,b,c,ha,hb,hc,hab,hbc,hca⟩ := htri
    -- The triangle costs three units of core excess, leaving at most two singles
    -- to supply three incidences.
    let T : Finset _ := {a,b,c}
    have hTcard : T.card = 3 := by simp [T,hab.ne,hbc.ne,hca.ne.symm]
    have hTsub : T ⊆ B := by
      intro t ht
      simp only [T,Finset.mem_insert,Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> exact (mem_highPart G).mpr (by assumption)
    have triAdj {u v} (hu : u ∈ T) (hv : v ∈ T) (h : u ≠ v) : G.Adj u v := by
      simp only [T,Finset.mem_insert,Finset.mem_singleton] at hu hv
      grind [SimpleGraph.Adj.symm]
    have triClosed {u v} (hu : u ∈ T) (huv : G.Adj u v) (hv : 3 ≤ deg[G,v]) : v ∈ T := by
      by_contra h
      have ha' : v ≠ a := fun e ↦ h (e ▸ (by simp [T] : a ∈ T))
      have hb' : v ≠ b := fun e ↦ h (e ▸ (by simp [T] : b ∈ T))
      have hc' : v ≠ c := fun e ↦ h (e ▸ (by simp [T] : c ∈ T))
      simp only [T,Finset.mem_insert,Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact noFour hv ha hb hc huv.symm hab hbc hb' hc' hca.ne.symm
      · exact noFour hv hb hc ha huv.symm hbc hca hc' ha' hab.ne.symm
      · exact noFour hv hc ha hb huv.symm hca hab ha' hb' hbc.ne.symm
    have triCore (v) (hv : v ∈ T) : coreNbrs G v = T.erase v := by
      ext u
      rw [mem_coreNbrs,Finset.mem_erase]
      exact ⟨fun h ↦ ⟨h.2.ne.symm,triClosed hv h.2 h.1⟩,
        fun h ↦ ⟨(mem_highPart G).mp (hTsub h.2),triAdj hv h.2 h.1.symm⟩⟩
    have triTwo (v) (hv : v ∈ T) : C v = 2 := by
      rw [show C v = (coreNbrs G v).card from rfl,triCore v hv,Finset.card_erase_of_mem hv,hTcard]
    have htriS (v) (hv : v ∈ T) (x) (hvx : G.Adj v x) (hx : deg[G,x] = 2) : x ∈ S := by
      simp only [T,Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact singles_of_path ha hb hc hab hbc hca.ne.symm hvx hx
      · exact singles_of_path hb hc ha hbc hca hab.ne.symm hvx hx
      · exact singles_of_path hc ha hb hca hab hbc.ne.symm hvx hx
    have hcap := capacity T hTsub htriS
    have hval : (∑ v ∈ T, (3 - C v)) = 3 := by
      trans ∑ _ ∈ T, (1 : ℕ)
      · exact Finset.sum_congr rfl fun v hv ↦ by rw [triTwo v hv]
      · simp [hTcard]
    have hwt : 3 ≤ weight := by
      have hq : (∑ v ∈ T, (C v - 1)) = 3 := by
        trans ∑ _ ∈ T, (1 : ℕ)
        · exact Finset.sum_congr rfl fun v hv ↦ by rw [triTwo v hv]
        · simp [hTcard]
      rw [← hq]
      exact Finset.sum_le_sum_of_subset hTsub
    have hSle : S.card ≤ 2 := by omega
    obtain ⟨x,hx,hxT⟩ : ∃ x ∈ S, 1 < degreeIn G T x := by
      by_contra! hh
      have hh' := Finset.sum_le_sum (s := S) hh
      simp at hh'
      omega
    obtain ⟨p,q,hp,hq,hpq⟩ := Finset.one_lt_card_iff.mp hxT
    obtain ⟨hp,hxp⟩ := Finset.mem_filter.mp hp
    obtain ⟨hq,hxq⟩ := Finset.mem_filter.mp hq
    have hrpos : 0 < ((T.erase p).erase q).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpq.symm,hq⟩),
        Finset.card_erase_of_mem hp,hTcard]
      decide
    obtain ⟨r,hr⟩ := Finset.card_pos.mp hrpos
    obtain ⟨hrq,hr⟩ := Finset.mem_erase.mp hr
    obtain ⟨hrp,hr⟩ := Finset.mem_erase.mp hr
    have hTeq : T = {r,p,q} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro t ht
        simp only [Finset.mem_insert,Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl <;> assumption
      · simp [hTcard,hrp,hrq,hpq]
    apply cubic_triangle_insert hs hn
      (cubic ((mem_highPart G).mp (hTsub hp))) (cubic ((mem_highPart G).mp (hTsub hq)))
      (cubic ((mem_highPart G).mp (hTsub hr))) ((mem_twoPart G).mp (Finset.mem_filter.mp hx).1)
      (triAdj hp hq hpq) (triAdj hq hr hrq.symm) (triAdj hr hp hrp) hxp.symm hxq.symm hmax
    intro t hrt ht
    have hmem := triClosed hr hrt ht
    simpa [hTeq,hrt.ne.symm] using hmem
  · have otherNbr (v a : Fin (6 * m + 2)) (ha : a ∈ coreNbrs G v) (hv : 2 ≤ C v) :
        ∃ b ∈ coreNbrs G v, a ≠ b := by
      by_contra! hh
      have he := core_card_eq_one ha fun t ht ↦ (hh t ht).symm
      change C v = 1 at he
      omega
    have centerLeaf (v : Fin (6 * m + 2)) (hv : 3 ≤ deg[G,v]) (hv2 : 2 ≤ C v)
        (a : Fin (6 * m + 2)) (hva : G.Adj v a) (ha : 3 ≤ deg[G,a]) :
        (∀ t, G.Adj a t → 3 ≤ deg[G,t] → t = v) ∧
        (∀ x, G.Adj a x → deg[G,x] = 2 → x ∈ S) := by
      obtain ⟨b,hb,hab⟩ := otherNbr v a (mem_coreNbrs.mpr ⟨ha,hva⟩) hv2
      obtain ⟨hb,hvb⟩ := mem_coreNbrs.mp hb
      constructor
      · intro t hat ht
        by_contra htv
        have htb : t ≠ b := by
          rintro rfl
          exact htri ⟨a,v,t,ha,hv,ht,hva.symm,hvb,hat.symm⟩
        exact noFour ht ha hv hb hat.symm hva.symm hvb htv htb hab
      · exact fun x hax hx ↦ singles_of_path ha hv hb hva.symm hvb hab hax hx
    have centerDef (v : Fin (6 * m + 2)) (hv : 3 ≤ deg[G,v]) (hv2 : 2 ≤ C v) :
        DMDeficient G v := by
      apply deficient_of_core_leaves hs hn hmin
      intro c hvc hc
      obtain ⟨hcore,hS⟩ := centerLeaf v hv hv2 c hvc hc
      refine ⟨hcore,?_⟩
      intro p q hp hq hpq hqc
      have hqS := (Finset.mem_filter.mp (hS q hqc.symm hq)).2
      have hh : 0 < degreeIn G (twoPart G) q :=
        Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr ⟨(mem_twoPart G).mpr hp,hpq.symm⟩⟩
      omega
    by_cases hcenter : ∃ v ∈ B, 2 ≤ C v
    · obtain ⟨v,hv,hv2⟩ := hcenter
      -- The center is deficient and incompatible with a second center or an isolate.
      have hv3 := (mem_highPart G).mp hv
      have hnames (a : Fin (6 * m + 2)) (ha : a ∈ B) (ha2 : 2 ≤ C a) : a = v := by
        by_contra hne
        have hva := deficient_localMaxima_adj hs (Ne.symm hne) (localMax hv3)
          (localMax ((mem_highPart G).mp ha)) (centerDef v hv3 hv2)
          (centerDef a ((mem_highPart G).mp ha) ha2)
        have hle := (centerLeaf v hv3 hv2 a hva ((mem_highPart G).mp ha)).1
        have hC := core_card_eq_one (mem_coreNbrs.mpr ⟨hv3,hva.symm⟩) fun t ht ↦
          hle t (mem_coreNbrs.mp ht).2 (mem_coreNbrs.mp ht).1
        change C a = 1 at hC
        omega
      have hIz : I.card = 0 := by
        apply Finset.card_eq_zero.mpr
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro a ha
        obtain ⟨ha3,haz⟩ := hIs.mp ha
        have hh : v ≠ a := by intro e; subst a; omega
        have haLow := core_card_eq_zero.mp haz
        have hdef := deficient_of_low_neighbors (fun _ _ _ ↦ no_low_degree_triple hs hn) haLow
        have hva := deficient_localMaxima_adj hs hh (localMax hv3) (localMax ha3)
          (centerDef v hv3 hv2) hdef
        have := haLow v hva.symm
        omega
      have hw : weight = C v - 1 := by
        apply Finset.sum_eq_single v
        · intro t ht hne
          by_contra hz
          exact hne (hnames t ht (by omega))
        · exact fun hn ↦ (hn hv).elim
      have hCv : C v ≤ 3 := core_card_le_three (hmax v)
      have hvEq : C v = 3 := by omega
      have hTwo : S.card = 2 := by omega
      let T := coreNbrs G v
      have hTc : T.card = 3 := hvEq
      have hTsub : T ⊆ B := fun t ht ↦ (mem_highPart G).mpr (mem_coreNbrs.mp ht).1
      have hTS (a) (ha : a ∈ T) := centerLeaf v hv3 hv2 a
        (mem_coreNbrs.mp ha).2 (mem_coreNbrs.mp ha).1
      have hcap := capacity T hTsub fun a ha ↦ (hTS a ha).2
      have hsum : (∑ a ∈ T, (3 - C a)) = 6 := by
        trans ∑ _ ∈ T, (2 : ℕ)
        · apply Finset.sum_congr rfl
          intro a ha
          have hC := core_card_eq_one (mem_coreNbrs.mpr ⟨hv3,(mem_coreNbrs.mp ha).2.symm⟩)
            fun t ht ↦ (hTS a ha).1 t (mem_coreNbrs.mp ht).2 (mem_coreNbrs.mp ht).1
          change C a = 1 at hC
          rw [hC]
        · simp [hTc]
      have hlim := capUpper T hTsub
      omega
    · have hw : weight = 0 := Finset.sum_eq_zero fun v hv ↦ by
        by_contra hh
        exact hcenter ⟨v,hv,by omega⟩
      have hIz : I.card = 0 := by omega
      have hScard : S.card = 4 := by omega
      have matched (a : Fin (6 * m + 2)) (ha : 3 ≤ deg[G,a]) : C a = 1 := by
        have ha' := (mem_highPart G).mpr ha
        have hle : ¬ 2 ≤ C a := fun h ↦ hcenter ⟨a,ha',h⟩
        have hpos : C a ≠ 0 := fun h ↦ Finset.notMem_empty a
          (Finset.card_eq_zero.mp hIz ▸ hIs.mpr ⟨ha,h⟩)
        omega
      have mate (a : Fin (6 * m + 2)) (ha : 3 ≤ deg[G,a]) :
          ∃ b, 3 ≤ deg[G,b] ∧ G.Adj a b := by
        have hp : 0 < (coreNbrs G a).card := by
          change 0 < C a
          rw [matched a ha]
          decide
        obtain ⟨b,hb⟩ := Finset.card_pos.mp hp
        exact ⟨b,mem_coreNbrs.mp hb⟩
      have twoSupports (x) (hx : x ∈ S) :
          ∃ a b, 3 ≤ deg[G,a] ∧ 3 ≤ deg[G,b] ∧ G.Adj a x ∧ G.Adj b x ∧ a ≠ b := by
        have hc : 1 < (coreNbrs G x).card := by rw [core_card,hScHi x hx]; decide
        obtain ⟨a,b,ha,hb,hab⟩ := Finset.one_lt_card_iff.mp hc
        exact ⟨a,b,(mem_coreNbrs.mp ha).1,(mem_coreNbrs.mp hb).1,
          (mem_coreNbrs.mp ha).2.symm,(mem_coreNbrs.mp hb).2.symm,hab⟩
      have supportMate {x a b} (hx : x ∈ S) (ha : 3 ≤ deg[G,a]) (hb : 3 ≤ deg[G,b])
          (hab : G.Adj a b) (hax : G.Adj a x) : DMDeficient G b :=
        cubic_matched_single_deficient hs hn hmin (cubic ha) (cubic hb) hab hax
          ((mem_twoPart G).mp (Finset.mem_filter.mp hx).1) (Finset.mem_filter.mp hx).2
          (matched a ha) (matched b hb)
      have uniqueMate {a b c} (ha : 3 ≤ deg[G,a]) (hb : 3 ≤ deg[G,b])
          (hc : 3 ≤ deg[G,c]) (hab : G.Adj a b) (hac : G.Adj a c) : c = b :=
        core_card_one_neighbor (matched a ha) (mem_coreNbrs.mpr ⟨hb,hab⟩) _
          (mem_coreNbrs.mpr ⟨hc,hac⟩)
      obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
      -- The mates of the two supports of x are deficient, so the supports are
      -- matched to each other. Any other single has the same two supports.
      obtain ⟨a,b,ha,hb,hax,hbx,hab⟩ := twoSupports x hx
      obtain ⟨p,hp,hap⟩ := mate a ha
      obtain ⟨q,hq,hbq⟩ := mate b hb
      have hpd := supportMate hx ha hp hap hax
      have hqd := supportMate hx hb hq hbq hbx
      have hpq : p ≠ q := by
        intro e
        subst q
        exact hab (uniqueMate hp ha hb hap.symm hbq.symm).symm
      have hpqAdj := deficient_localMaxima_adj hs hpq (localMax hp) (localMax hq) hpd hqd
      have hqa : q = a := uniqueMate hp ha hq hap.symm hpqAdj
      have hpb : p = b := uniqueMate hq hb hp hbq.symm hpqAdj.symm
      subst q
      subst p
      have supportPair {y c} (hy : y ∈ S) (hc : 3 ≤ deg[G,c]) (hcy : G.Adj c y) :
          c = a ∨ c = b := by
        obtain ⟨d,hd,hcd⟩ := mate c hc
        have hdd := supportMate hy hc hd hcd hcy
        by_cases hda : d = a
        · subst d
          exact .inr (uniqueMate ha hb hc hap hcd.symm)
        · have had := deficient_localMaxima_adj hs (Ne.symm hda) (localMax ha) (localMax hd) hqd hdd
          have hdb := uniqueMate ha hb hd hap had
          subst d
          exact .inl (uniqueMate hb ha hc hap.symm hcd.symm)
      have hsAdj (y) (hy : y ∈ S) : G.Adj a y := by
        obtain ⟨c,d,hc,hd,hcy,hdy,hcd⟩ := twoSupports y hy
        have hc' := supportPair hy hc hcy
        have hd' := supportPair hy hd hdy
        grind
      have hle := degree_of_neighbors S hsAdj
      have := hmax a
      omega

end
end MathResearch.Research001
