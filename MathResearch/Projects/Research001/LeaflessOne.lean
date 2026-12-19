module

public import MathResearch.Projects.Research001.HighCoreWitness

/-! Exclusion of the offset-three leafless profile of high-degree excess one. -/

@[expose] public section
namespace MathResearch.Research001

open SimpleGraph
open scoped BigOperators
noncomputable section

variable {V : Type*} [Fintype V] {G : SimpleGraph V}
local notation "deg[" G "," v "]" => Set.ncard (SimpleGraph.neighborSet G v)

private def singles (G : SimpleGraph V) : Finset V := by
  classical exact (twoPart G).filter fun t ↦ degreeIn G (twoPart G) t = 0

private theorem mem_singles {t : V} :
    t ∈ singles G ↔ deg[G,t] = 2 ∧ ∀ u, G.Adj t u → deg[G,u] ≠ 2 := by
  classical
  simp only [singles, Finset.mem_filter, mem_twoPart, degreeIn, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff, mem_twoPart]
  constructor
  · rintro ⟨ht,hzero⟩
    exact ⟨ht,fun u hu hu2 ↦ hzero hu2 hu⟩
  · rintro ⟨ht,hzero⟩
    exact ⟨ht,fun u hu2 hu ↦ hzero u hu hu2⟩

private theorem singles_card (hs : IsDMSaturated G 5) (hn : 4 ≤ Fintype.card V) :
    (singles G).card + ∑ v ∈ twoPart G, degreeIn G (twoPart G) v = (twoPart G).card := by
  classical
  have hle (t : V) (ht : t ∈ twoPart G) : degreeIn G (twoPart G) t ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha,hta⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb,htb⟩ := Finset.mem_filter.mp hb
    by_contra hab
    have hdup : [a,t,b].Nodup := by simp [hta.ne.symm, hab, htb.ne]
    exact no_low_degree_triple hs hn hdup hta.symm htb
      ((mem_twoPart G).mp ha |>.le) ((mem_twoPart G).mp ht |>.le)
      ((mem_twoPart G).mp hb |>.le)
  have hpart := Finset.card_filter_add_card_filter_not (s := twoPart G)
    (fun v ↦ degreeIn G (twoPart G) v = 0)
  have hsum : ((twoPart G).filter fun v ↦ degreeIn G (twoPart G) v ≠ 0).card =
      ∑ v ∈ twoPart G, degreeIn G (twoPart G) v := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v hv
    have := hle v hv
    split <;> omega
  exact hsum ▸ hpart

private theorem low_is_two (hs : IsDMSaturated G 5) (hn : 4 ≤ Fintype.card V)
    (hL : (leafPart G).card = 0) {v : V} (hv : deg[G,v] ≤ 2) : deg[G,v] = 2 := by
  have hp := degree_positive_of_saturated hs hn v
  by_contra! he
  have hm := (mem_leafPart G).mpr (show deg[G,v] = 1 by omega)
  rw [Finset.card_eq_zero.mp hL] at hm
  exact Finset.notMem_empty v hm

private theorem neighbor_eq_of_core_one {a b : V}
    (hcore : degreeIn G (highPart G) a = 1) (hab : G.Adj a b) (hb : 3 ≤ deg[G,b])
    (t : V) (hat : G.Adj a t) (ht : 3 ≤ deg[G,t]) : t = b := by
  classical
  have hc : ((highPart G).filter (G.Adj a)).card ≤ 1 := by
    change degreeIn G (highPart G) a ≤ 1
    omega
  exact Finset.card_le_one.mp hc t (Finset.mem_filter.mpr ⟨(mem_highPart G).mpr ht,hat⟩)
    b (Finset.mem_filter.mpr ⟨(mem_highPart G).mpr hb,hab⟩)

/-- A matched cubic vertex adjacent to a singleton has two singleton neighbors. -/
private theorem matched_cubic_singles (hs : IsDMSaturated G 5) (hn : 4 ≤ Fintype.card V)
    (hL : (leafPart G).card = 0) {a b s : V}
    (ha3 : deg[G,a] = 3) (hb3 : 3 ≤ deg[G,b]) (hab : G.Adj a b)
    (ha : degreeIn G (highPart G) a = 1) (hb : degreeIn G (highPart G) b = 1)
    (hsing : s ∈ singles G) (has : G.Adj a s) :
    ∃ x, s ≠ x ∧ x ∈ singles G ∧ G.Adj a x ∧ ∀ t, G.Adj a t → t = b ∨ t = s ∨ t = x := by
  classical
  have hz : degreeIn G (leafPart G) a = 0 := by simp [degreeIn,Finset.card_eq_zero.mp hL]
  have hsplit := degree_split_parts G (degree_positive_of_saturated hs hn) a
  have hlo : 1 < ((twoPart G).filter (G.Adj a)).card := by
    change 1 < degreeIn G (twoPart G) a
    omega
  have hs2 := (mem_singles.mp hsing).1
  have hs_mem : s ∈ (twoPart G).filter (G.Adj a) :=
    Finset.mem_filter.mpr ⟨(mem_twoPart G).mpr hs2,has⟩
  have hne : ((twoPart G).filter (G.Adj a)).Nontrivial := Finset.one_lt_card_iff_nontrivial.mp hlo
  obtain ⟨x,hx,hxs⟩ := hne.exists_ne s
  have hax := (Finset.mem_filter.mp hx).2
  have hx2 := (mem_twoPart G).mp (Finset.mem_filter.mp hx).1
  have hlow_eq (t : V) (hat : G.Adj a t) (ht : deg[G,t] = 2) : t = s ∨ t = x := by
    by_contra! h
    let S := (twoPart G).filter (G.Adj a)
    have hc : S.card = 2 := by change degreeIn G (twoPart G) a = 2; omega
    have hsub : {t,s,x} ⊆ S := by
      simp [Finset.insert_subset_iff, Finset.singleton_subset_iff, S, hat, ht, has, hs2, hax, hx2]
    have hh := Finset.card_le_card hsub
    simp [h.1,h.2,hxs.symm] at hh
    omega
  have hxsing : x ∈ singles G := by
    apply mem_singles.mpr ⟨hx2,?_⟩
    intro w hxw hw2
    apply matched_high_edge_obstruction hs hn hab hax hxw ha3.ge hb3 hx2 hw2
      (neighbor_eq_of_core_one ha hab hb3) (neighbor_eq_of_core_one hb hab.symm ha3.ge)
    right
    intro p q hp hq hqx hpq hqa
    obtain rfl | he := hlow_eq q hqa.symm (low_is_two hs hn hL hq)
    · exact (mem_singles.mp hsing).2 p hpq.symm (low_is_two hs hn hL hp)
    · exact hqx he
  refine ⟨x,hxs.symm,hxsing,hax,?_⟩
  intro t hat
  by_cases ht : 3 ≤ deg[G,t]
  · exact .inl (neighbor_eq_of_core_one ha hab hb3 t hat ht)
  · exact .inr (hlow_eq t hat (low_is_two hs hn hL (by omega)))

/-- If a cubic vertex of an isolated core edge has a singleton, its mate is deficient. -/
private theorem matched_cubic_mate_deficient (hs : IsDMSaturated G 5) (hn : 4 ≤ Fintype.card V)
    (hL : (leafPart G).card = 0) {a b s : V}
    (ha3 : deg[G,a] = 3) (hb3 : 3 ≤ deg[G,b]) (hab : G.Adj a b)
    (ha : degreeIn G (highPart G) a = 1) (hb : degreeIn G (highPart G) b = 1)
    (hsing : s ∈ singles G) (has : G.Adj a s) : DMDeficient G b := by
  obtain ⟨x,_,hx,_,hneigh⟩ := matched_cubic_singles hs hn hL ha3 hb3 hab ha hb hsing has
  intro p q r hd hc
  simp only [List.isChain_cons_cons,List.isChain_singleton,and_true] at hc
  obtain ⟨hpq,hqr,hrb⟩ := hc
  by_cases hr : 3 ≤ deg[G,r]
  · have he := neighbor_eq_of_core_one hb hab.symm ha3.ge r hrb.1.symm hr
    subst r
    have hqb : q ≠ b := fun e ↦ (List.nodup_cons.mp (List.nodup_cons.mp hd).2).1 (by simp [e])
    rcases hneigh q hqr.1.symm with he | rfl | rfl
    · exact hqb he
    · exact (mem_singles.mp hsing).2 p hpq.1.symm (low_is_two hs hn hL
        (hpq.2.trans (mem_singles.mp hsing).1.le))
    · exact (mem_singles.mp hx).2 p hpq.1.symm (low_is_two hs hn hL
        (hpq.2.trans (mem_singles.mp hx).1.le))
  · have hr2 : deg[G,r] ≤ 2 := by omega
    exact no_low_degree_triple hs hn (hd.sublist (by simp)) hpq.1 hqr.1
      (hpq.2.trans (hqr.2.trans hr2)) (hqr.2.trans hr2) hr2

/-- Under a singleton budget of one, the start of a nondecreasing cubic three-path
has at least two high neighbors. -/
private theorem cubic_path_start_core_ge_two (hs : IsDMSaturated G 5) (hn : 4 ≤ Fintype.card V)
    (hL : (leafPart G).card = 0) (hU : (singles G).card = 1) {a b c : V}
    (ha : deg[G,a] = 3) (hab : G.Adj a b) (hbc : G.Adj b c) (hac : a ≠ c)
    (hle : deg[G,a] ≤ deg[G,b]) (hle' : deg[G,b] ≤ deg[G,c]) :
    2 ≤ degreeIn G (highPart G) a := by
  classical
  have only_single (t : V) (hat : G.Adj a t) (ht : deg[G,t] = 2) : t ∈ singles G := by
    refine mem_singles.mpr ⟨ht,?_⟩
    intro u htu hu
    apply hs.1 ((hasDegreeMonotonePath_iff_list G (by decide)).mpr ⟨[u,t,a,b,c],rfl,?_,?_⟩)
    · have hua : u ≠ a := fun e ↦ by subst u; omega
      have hub : u ≠ b := fun e ↦ by subst u; omega
      have huc : u ≠ c := fun e ↦ by subst u; omega
      have htb : t ≠ b := fun e ↦ by subst t; omega
      have htc : t ≠ c := fun e ↦ by subst t; omega
      simp [htu.ne.symm,hua,hub,huc,hat.ne.symm,htb,htc,hab.ne,hac,hbc.ne]
    · simp only [List.isChain_cons_cons,List.isChain_singleton,and_true,DMStep]
      exact ⟨⟨htu.symm,by omega⟩,⟨hat.symm,by omega⟩,⟨hab,hle⟩,⟨hbc,hle'⟩⟩
  have hlo : degreeIn G (twoPart G) a ≤ 1 := Finset.card_le_one.mpr fun p hp q hq ↦
    Finset.card_le_one.mp hU.le p
      (only_single p (Finset.mem_filter.mp hp).2 ((mem_twoPart G).mp (Finset.mem_filter.mp hp).1)) q
      (only_single q (Finset.mem_filter.mp hq).2 ((mem_twoPart G).mp (Finset.mem_filter.mp hq).1))
  have hz : degreeIn G (leafPart G) a = 0 := by simp [degreeIn,Finset.card_eq_zero.mp hL]
  have := degree_split_parts G (degree_positive_of_saturated hs hn) a
  omega

/-- The insertion at the four-valent center cannot create a five-vertex witness. -/
private theorem centered_high_path_obstruction
    (hs : IsDMSaturated G 5) (hn : 4 ≤ Fintype.card V)
    (hL : (leafPart G).card = 0) {a z d s x w : V}
    (hz : deg[G,z] = 4)
    (ha : deg[G,a] = 3) (hd : deg[G,d] = 3) (haz : G.Adj a z) (hzd : G.Adj z d)
    (had : a ≠ d) (hsing : s ∈ singles G) (hax : G.Adj a x)
    (hx : deg[G,x] = 2) (hxw : G.Adj x w) (hw : deg[G,w] = 2)
    (hsx : s ≠ x)
    (haN : ∀ t, G.Adj a t → t = z ∨ t = s ∨ t = x)
    (hdN : ∀ t, G.Adj d t → 3 ≤ deg[G,t] → t = z)
    (hzN : ∀ t, G.Adj z t → 3 ≤ deg[G,t] → t = a ∨ t = d) : False := by
  classical
  have hxz : x ≠ z := fun e ↦ by subst x; omega
  have hxa : x ≠ a := hax.ne.symm
  have hxd : x ≠ d := fun e ↦ by subst x; omega
  have hwa : w ≠ a := fun e ↦ by subst w; omega
  have hwz : w ≠ z := fun e ↦ by subst w; omega
  have hs2 := (mem_singles.mp hsing).1
  have xN {t : V} (ht : G.Adj x t) : t = a ∨ t = w :=
    exactly_two_neighbors hax.symm hxw hwa.symm hx.le ht
  have hnxz : ¬ G.Adj x z := fun he ↦ (xN he).elim haz.ne.symm hwz.symm
  let H := G ⊔ SimpleGraph.edge x z
  have degH (t : V) : deg[H,t] = deg[G,t] + if t = x ∨ t = z then 1 else 0 :=
    degreeCount_insert G hxz hnxz t
  have hxH : deg[H,x] = 3 := by simp [degH,hx]
  have hzH : deg[H,z] = 5 := by simp [degH,hz]
  have haH : deg[H,a] = 3 := by simp [degH,hxa.symm,haz.ne,ha]
  have hwH : deg[H,w] = 2 := by simp [degH,hxw.ne.symm,hwz,hw]
  have hsH : deg[H,s] = 2 := by
    have hsz : s ≠ z := fun e ↦ by subst s; omega
    simp [degH,hsx,hsz,hs2]
  have hdH : deg[H,d] = 3 := by simp [degH,hxd.symm,hzd.ne.symm,hd]
  let P : V → Prop := fun t ↦ t = x ∨ t = z ∨ t = a ∨ t = d
  have highP {t : V} (ht : P t) : 3 ≤ deg[H,t] := by
    rcases ht with rfl | rfl | rfl | rfl <;> omega
  have old_adj {t u : V} (h : H.Adj t u) (htx : t ≠ x) (htz : t ≠ z) : G.Adj t u := by
    rcases (sup_adj _ _ _ _).mp h with hold | hins
    · exact hold
    · rcases ((SimpleGraph.edge_adj _ _ _ _).mp hins).1 with ⟨he,_⟩ | ⟨he,_⟩
      · exact (htx he).elim
      · exact (htz he).elim
  have closed {t u : V} (ht : P t) (htu : H.Adj t u) (hu : 3 ≤ deg[H,u]) : P u := by
    change u = x ∨ u = z ∨ u = a ∨ u = d
    by_contra! he
    have hu' : 3 ≤ deg[G,u] := by simpa [degH,he.1,he.2.1] using hu
    have hold := (old_adj htu.symm he.1 he.2.1).symm
    rcases ht with rfl | rfl | rfl | rfl
    · rcases xN hold with rfl | rfl
      · exact he.2.2.1 rfl
      · omega
    · exact (hzN u hold hu').elim he.2.2.1 he.2.2.2
    · rcases haN u hold with rfl | rfl | rfl
      · exact he.2.1 rfl
      · omega
      · exact he.1 rfl
    · exact he.2.1 (hdN u hold hu')
  have high_step {t u : V} (ht : P t) (htu : DMStep H t u) :
      t ≠ z ∧ (u = z ∨ (t = x ∧ u = a) ∨ (t = a ∧ u = x)) := by
    have htu' := htu.2
    have hu := (highP ht).trans htu'
    have hp := closed ht htu.1 hu
    have htz : t ≠ z := by
      rintro rfl
      rcases hp with rfl | rfl | rfl | rfl
      · omega
      · exact htu.1.ne rfl
      · omega
      · omega
    refine ⟨htz,?_⟩
    by_cases huz : u = z
    · exact .inl huz
    right
    have hold : G.Adj t u := by
      rcases (sup_adj _ _ _ _).mp htu.1 with ho | hi
      · exact ho
      · rcases ((SimpleGraph.edge_adj _ _ _ _).mp hi).1 with ⟨_,he⟩ | ⟨he,_⟩
        · exact (huz he).elim
        · exact (htz he).elim
    rcases ht with rfl | rfl | rfl | rfl
    · rcases xN hold with rfl | rfl
      · exact .inl ⟨rfl,rfl⟩
      · omega
    · exact (htz rfl).elim
    · rcases haN u hold with rfl | rfl | rfl
      · exact (huz rfl).elim
      · omega
      · exact .inr ⟨rfl,rfl⟩
    · have hux : u ≠ x := fun e ↦ by
        subst u
        rcases xN hold.symm with e | e
        · exact had e.symm
        · subst w; omega
      have hu' : 3 ≤ deg[G,u] := by simpa [degH,hux,huz] using hu
      exact (huz (hdN u hold hu')).elim
  obtain ⟨vs,hlen,hdup,hch⟩ := (hasDegreeMonotonePath_iff_list H (by decide)).mp
    (hs.2 x z hxz hnxz)
  obtain ⟨p,q,r,t,u,rfl⟩ := shape_five vs hlen
  simp only [List.isChain_cons_cons,List.isChain_singleton,and_true] at hch
  obtain ⟨hpq,hqr,hrt,htu⟩ := hch
  have keep {b c : V} (h : DMStep H b c) (hb : ¬ P b) (hc : ¬ P c) : DMStep G b c := by
    have hn1 : b ≠ x := fun e ↦ hb (.inl e)
    have hn2 : b ≠ z := fun e ↦ hb (.inr (.inl e))
    have hn3 : c ≠ x := fun e ↦ hc (.inl e)
    have hn4 : c ≠ z := fun e ↦ hc (.inr (.inl e))
    exact ⟨old_adj h.1 hn1 hn2, by simpa [degH,hn1,hn2,hn3,hn4] using h.2⟩
  have forward {b c : V} (h : DMStep H b c) (hb : P b) : P c :=
    closed hb h.1 ((highP hb).trans h.2)
  have huP : P u := by
    by_contra hu
    have ht : ¬ P t := fun he ↦ hu (forward htu he)
    have hr : ¬ P r := fun he ↦ ht (forward hrt he)
    have hq : ¬ P q := fun he ↦ hr (forward hqr he)
    have hp : ¬ P p := fun he ↦ hq (forward hpq he)
    apply hs.1 ((hasDegreeMonotonePath_iff_list G (by decide)).mpr ⟨_,rfl,hdup,?_⟩)
    simpa only [List.isChain_cons_cons,List.isChain_singleton,and_true] using
      ⟨keep hpq hp hq,keep hqr hq hr,keep hrt hr ht,keep htu ht hu⟩
  have low_old {b : V} (h : deg[H,b] ≤ 2) : deg[G,b] ≤ 2 := by rw [degH] at h; omega
  have low_adj {b c : V} (hb : deg[H,b] ≤ 2) (he : H.Adj b c) : G.Adj b c :=
    old_adj he (fun e ↦ by subst b; omega) (fun e ↦ by subst b; omega)
  have hr3 : 3 ≤ deg[H,r] := by
    by_contra! hr
    have hq := hqr.2
    have hp := hpq.2
    exact no_low_degree_triple hs hn (hdup.sublist (by simp)) (low_adj (by omega) hpq.1)
      (low_adj (by omega) hqr.1) (low_old (by omega)) (low_old (by omega)) (low_old (by omega))
  have htP := closed huP htu.1.symm (hr3.trans hrt.2)
  have hrP := closed htP hrt.1.symm hr3
  have hrt' := high_step hrP hrt
  have htu' := high_step htP htu
  have hru : r ≠ u := by
    have h := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hdup).2).2).1
    exact fun e ↦ h (by simp [e])
  have hpath : (r = x ∨ r = a) ∧ u = z := by
    rcases hrt'.2 with he | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (htu'.1 he).elim
    · rcases htu'.2 with e | ⟨e,_⟩ | ⟨_,e⟩
      · exact ⟨.inl rfl,e⟩
      · exact (hxa e.symm).elim
      · exact (hru e.symm).elim
    · rcases htu'.2 with e | ⟨_,e⟩ | ⟨e,_⟩
      · exact ⟨.inr rfl,e⟩
      · exact (hru e.symm).elim
      · exact (hxa e).elim
  have hq2 : deg[H,q] ≤ 2 := by
    by_contra! hq
    have hqP := closed hrP hqr.1.symm hq
    have he := (high_step hqP hqr).2
    have hqt : q ≠ t := by
      have h := (List.nodup_cons.mp (List.nodup_cons.mp hdup).2).1
      exact fun e ↦ h (by simp [e])
    rcases hrt'.2 with e | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact htu'.1 e
    · exact he.elim hxz (fun h ↦ h.elim (fun h ↦ hxa h.2) (fun h ↦ hqt h.1))
    · exact he.elim haz.ne (fun h ↦ h.elim (fun h ↦ hqt h.1) (fun h ↦ hxa h.2.symm))
  have hp2 := hpq.2.trans hq2
  have hpqG := low_adj hp2 hpq.1
  have hqrG := low_adj hq2 hqr.1
  rcases hpath.1 with rfl | rfl
  · exact no_low_degree_triple hs hn (hdup.sublist (by simp)) hpqG hqrG
      (low_old hp2) (low_old hq2) (by omega)
  · have hqG := low_old hq2
    rcases haN q hqrG.symm with rfl | rfl | rfl
    · omega
    · exact (mem_singles.mp hsing).2 p hpqG.symm (low_is_two hs hn hL (low_old hp2))
    · omega

/-- The leafless case with high-degree excess one cannot realize the offset-three count. -/
theorem exclude_offset_three_leafless_excess_one {m : ℕ} (hm : 1 ≤ m)
    (G : SimpleGraph (Fin (6 * m + 2))) (hs : IsDMSaturated G 5) (he : edgeCount G = 7 * m + 3)
    (hL : (leafPart G).card = 0)
    (hA : (∑ v ∈ highPart G, (deg[G,v] - 3)) = 1) : False := by
  classical
  let B := highPart G
  let C := degreeIn G B
  let I := B.filter fun v ↦ C v = 0
  let E := ∑ v ∈ B, (C v - 1)
  have hn : 4 ≤ Fintype.card (Fin (6 * m + 2)) := by simp; omega
  have hp := degree_positive_of_saturated hs hn
  have hzL t : degreeIn G (leafPart G) t = 0 := by simp [degreeIn,Finset.card_eq_zero.mp hL]
  have splitdeg t : deg[G,t] = degreeIn G (twoPart G) t + C t := by
    simpa [hzL,C,B] using degree_split_parts G hp t
  obtain ⟨_,hbgt,hpar,_⟩ := offset_three_incidence_budget hm G hs he
  obtain ⟨_,_,_,_,_,hcount,_,_⟩ := saturation_counting_identities hs hn
  have hsc := singles_card hs hn
  -- Each nonisolated core vertex supplies a baseline incidence.
  have hcountE : B.card + E = (∑ v ∈ B, C v) + I.card := by
    unfold E I
    rw [Finset.card_eq_sum_ones B, Finset.card_eq_sum_ones (B.filter _),
      Finset.sum_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t ht
    by_cases hc : C t = 0 <;> simp [hc] <;> omega
  have hU : (singles G).card = 1 ∨ (singles G).card = 3 := by omega
  have support_bound (S : Finset (Fin (6 * m + 2))) (hS : S ⊆ B) :
      (∑ v ∈ S, (C v - 1)) ≤ E :=
    Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ ↦ Nat.zero_le _)
  have hpt t (ht : t ∈ B) : C t - 1 ≤ E := by simpa using support_bound {t} (by simp [ht])
  have memB (t : Fin (6 * m + 2)) : t ∈ B ↔ 3 ≤ deg[G,t] := mem_highPart G
  have hcontrib t (ht : t ∈ B) : deg[G,t] - 3 ≤ 1 := by
    rw [← hA]
    exact Finset.single_le_sum (f := fun t ↦ deg[G,t] - 3) (fun _ _ ↦ Nat.zero_le _) ht
  obtain ⟨z,hz4⟩ : ∃ z, 4 ≤ deg[G,z] := by
    by_contra! he
    have hzero : (∑ v ∈ highPart G, (deg[G,v] - 3)) = 0 :=
      Finset.sum_eq_zero fun t _ ↦ by have := he t; omega
    omega
  have hzB := (memB z).mpr (by omega)
  have hz : deg[G,z] = 4 := by have := hcontrib z hzB; omega
  have maxOther t (ht : t ≠ z) : deg[G,t] ≤ 3 := by
    by_contra! h
    have htB := (memB t).mpr (by omega)
    have hsub : {t,z} ⊆ B := Finset.insert_subset_iff.mpr ⟨htB,Finset.singleton_subset_iff.mpr hzB⟩
    have hh := Finset.sum_le_sum_of_subset_of_nonneg (f := fun t ↦ deg[G,t] - 3)
      hsub (fun _ _ _ ↦ Nat.zero_le _)
    rw [hA] at hh
    simp only [Finset.sum_insert,Finset.mem_singleton,ht,not_false_eq_true,Finset.sum_singleton,hz] at hh
    omega
  have cubic t (ht : t ∈ B) (hne : t ≠ z) : deg[G,t] = 3 := by
    have := (memB t).mp ht
    have := maxOther t hne
    omega
  have coreMem {a t} (hat : G.Adj a t) (ht : t ∈ B) : t ∈ B.filter (G.Adj a) :=
    Finset.mem_filter.mpr ⟨ht,hat⟩
  have corePos {a t} (hat : G.Adj a t) (ht : t ∈ B) : 0 < C a :=
    Finset.card_pos.mpr ⟨t,coreMem hat ht⟩
  have coreNeighbors {a} (ha : 0 < C a) : ∃ t ∈ B, G.Adj a t := by
    obtain ⟨t,ht⟩ := Finset.card_pos.mp (show 0 < (B.filter (G.Adj a)).card from ha)
    exact ⟨t,(Finset.mem_filter.mp ht).1,(Finset.mem_filter.mp ht).2⟩
  have coreTwo {a} (ha : 2 ≤ C a) : ∃ t ∈ B, ∃ u ∈ B, G.Adj a t ∧ G.Adj a u ∧ t ≠ u := by
    obtain ⟨t,u,ht,hu,hne⟩ := Finset.one_lt_card_iff.mp
      (show 1 < (B.filter (G.Adj a)).card from ha)
    exact ⟨t,(Finset.mem_filter.mp ht).1,u,(Finset.mem_filter.mp hu).1,
      (Finset.mem_filter.mp ht).2,(Finset.mem_filter.mp hu).2,hne⟩
  have onlyIsolate t (ht : t ∈ I) : t = z := by
    obtain ⟨htB,htC⟩ := Finset.mem_filter.mp ht
    have hlow u (htu : G.Adj t u) : deg[G,u] ≤ 2 := by
      by_contra! h
      have := corePos htu ((memB u).mpr (by omega))
      omega
    have hmax u : deg[G,u] ≤ deg[G,z] := by
      by_cases e : u = z
      · simp [e]
      · have := maxOther u e
        omega
    have hge := core_isolate_is_maximum hs (fun _ _ _ ↦ no_low_degree_triple hs hn)
      ((memB t).mp htB) hlow hmax
    by_contra hne
    have := cubic t htB hne
    omega
  have hI : I.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦
    (onlyIsolate a ha).trans (onlyIsolate b hb).symm
  have budgetE : E + (singles G).card = 2 + I.card := by
    change (highPart G).card + E = (∑ v ∈ highPart G, degreeIn G (highPart G) v) + I.card at hcountE
    omega
  have hex (h : 0 < E) : ∃ a ∈ B, 2 ≤ C a := by
    by_contra! hf
    have hzE : E = 0 := Finset.sum_eq_zero fun t ht ↦ by have := hf t ht; omega
    omega
  have onlyMate {a b} (ha : a ∈ B) (hb : b ∈ B) (hab : G.Adj a b)
      (hu : (singles G).card = 1) (hca : C a = 1) (hcb : C b = 1)
      (hane : a ≠ z) {s} (hsing : s ∈ singles G) (has : G.Adj a s) : False := by
    obtain ⟨x,hne,hxs,_,_⟩ := matched_cubic_singles hs hn hL (cubic a ha hane)
      ((memB b).mp hb) hab hca hcb hsing has
    exact hne (Finset.card_le_one.mp hu.le s hsing x hxs)
  have mateAtSingle {s} (hsing : s ∈ singles G) : ∃ a ∈ B, G.Adj s a ∧ a ≠ z := by
    have hs2 := (mem_singles.mp hsing).1
    have hsL : degreeIn G (twoPart G) s = 0 := by
      change ((twoPart G).filter (G.Adj s)).card = 0
      simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff, mem_twoPart]
      intro t h2 hsa
      exact (mem_singles.mp hsing).2 t hsa h2
    have hsdeg := splitdeg s
    obtain ⟨a,ha,b,hb,hsa,hsb,hab⟩ := coreTwo (a := s) (by omega)
    by_cases h : a = z
    · exact ⟨b,hb,hsb,fun e ↦ hab (h.trans e.symm)⟩
    · exact ⟨a,ha,hsa,h⟩
  obtain ⟨s,hsing⟩ := Finset.card_pos.mp (show 0 < (singles G).card by omega)
  obtain ⟨a,ha,hsa,haz⟩ := mateAtSingle hsing
  by_cases hi : I.Nonempty
  · obtain ⟨v,hv⟩ := hi
    have hi1 : I.card = 1 := by have := Finset.card_pos.mpr ⟨v,hv⟩; omega
    have hz0 := (Finset.mem_filter.mp ((onlyIsolate v hv) ▸ hv)).2
    have not_adj_z {t} (ht : t ∈ B) : ¬ G.Adj z t := fun h ↦ by
      have := corePos h ht
      omega
    by_cases hU1 : (singles G).card = 1
    · obtain ⟨b,hb,hbC⟩ := hex (by omega)
      obtain ⟨c,hc,d,hd,hbc,hbd,hcd⟩ := coreTwo hbC
      have hbz : b ≠ z := fun e ↦ not_adj_z hc (e ▸ hbc)
      have hcz : c ≠ z := fun e ↦ not_adj_z hb (e ▸ hbc.symm)
      have hdz : d ≠ z := fun e ↦ not_adj_z hb (e ▸ hbd.symm)
      have hb3 := cubic b hb hbz
      have hc3 := cubic c hc hcz
      have hd3 := cubic d hd hdz
      -- Both endpoints also have positive excess, exceeding the budget with the center.
      have hcC := cubic_path_start_core_ge_two hs hn hL hU1 hc3 hbc.symm hbd hcd (by omega) (by omega)
      have hdC := cubic_path_start_core_ge_two hs hn hL hU1 hd3 hbd.symm hbc hcd.symm (by omega) (by omega)
      change 2 ≤ C c at hcC
      change 2 ≤ C d at hdC
      have hle := support_bound {b,c,d} (Finset.insert_subset_iff.mpr ⟨hb,
        Finset.insert_subset_iff.mpr ⟨hc,Finset.singleton_subset_iff.mpr hd⟩⟩)
      simp [hbc.ne,hbd.ne,hcd] at hle
      omega
    · have hU3 := hU.resolve_left hU1
      have hE0 : E = 0 := by omega
      have coreOne t (ht : t ∈ B) (hne : t ≠ z) : C t = 1 := by
        have hle := hpt t ht
        by_contra! h
        have hzC : C t = 0 := by omega
        exact hne (onlyIsolate t (Finset.mem_filter.mpr ⟨ht,hzC⟩))
      obtain ⟨b,hb,hab⟩ := coreNeighbors (a := a) (by rw [coreOne a ha haz]; decide)
      have hbz : b ≠ z := fun e ↦ not_adj_z ha (e ▸ hab.symm)
      have hb3 := (memB b).mp hb
      have hloc : DMLocalMaximum G b := by
        intro t hbt
        by_cases ht : 3 ≤ deg[G,t]
        · have he := neighbor_eq_of_core_one (coreOne b hb hbz) hab.symm
            (cubic a ha haz).ge t hbt ht
          subst t
          have := cubic a ha haz
          omega
        · omega
      have hdef := matched_cubic_mate_deficient hs hn hL (cubic a ha haz) hb3 hab
        (coreOne a ha haz) (coreOne b hb hbz) hsing hsa.symm
      have hzlow t (hzt : G.Adj z t) : deg[G,t] ≤ 2 := by
        by_contra! h
        exact not_adj_z ((memB t).mpr (by omega)) hzt
      exact not_adj_z hb (deficient_localMaxima_adj hs hbz hloc
        (fun t hzt ↦ (hzlow t hzt).trans (by omega)) hdef
        (deficient_of_low_neighbors (fun _ _ _ ↦ no_low_degree_triple hs hn) hzlow)).symm
  · have hi0 := Finset.not_nonempty_iff_eq_empty.mp hi
    have hb2 : E + (singles G).card = 2 := by simpa only [hi0,Finset.card_empty,Nat.add_zero] using budgetE
    have hu : (singles G).card = 1 := hU.resolve_right fun h3 ↦ by omega
    have hE1 : E = 1 := Nat.add_right_cancel (show E + 1 = 1 + 1 by simpa only [hu] using hb2)
    have corePositive t (ht : t ∈ B) : 0 < C t := by
      by_contra! h
      have hmem : t ∈ I := Finset.mem_filter.mpr ⟨ht,by omega⟩
      simp [hi0] at hmem
    obtain ⟨b,hb,hbC⟩ := hex (by omega)
    have otherCoreOne t (ht : t ∈ B) (htb : t ≠ b) : C t = 1 := by
      have hle := support_bound {t,b} (Finset.insert_subset_iff.mpr ⟨ht,Finset.singleton_subset_iff.mpr hb⟩)
      simp [htb] at hle
      have := corePositive t ht
      omega
    obtain ⟨c,hc,d,hd,hbc,hbd,hcd⟩ := coreTwo hbC
    -- If the center were cubic, a nondecreasing orientation would have a cubic endpoint.
    have hbz : b = z := by
      by_contra hne
      have hb3 := cubic b hb hne
      have path (r t : Fin (6 * m + 2)) (hr : r ∈ B) (ht : t ∈ B) (hbr : G.Adj b r)
          (hbt : G.Adj b t) (hrt : r ≠ t) (hrz : r ≠ z) : False := by
        have hr3 := cubic r hr hrz
        have ht3 := (memB t).mp ht
        have hh := cubic_path_start_core_ge_two hs hn hL hu hr3 hbr.symm hbt hrt (by omega) (by omega)
        change 2 ≤ C r at hh
        have := otherCoreOne r hr hbr.ne.symm
        omega
      by_cases hcz : c = z
      · exact path d c hd hc hbd hbc hcd.symm (fun e ↦ hcd (hcz.trans e.symm))
      · exact path c d hc hd hbc hbd hcd hcz
    subst b
    have haC := otherCoreOne a ha haz
    obtain ⟨v,hv,hav⟩ := coreNeighbors (a := a) (by omega)
    have hvz : v = z := by
      by_contra hne
      exact onlyMate ha hv hav hu haC (otherCoreOne v hv hne) haz hsing hsa.symm
    subst v
    have hzC : C z = 2 := by have := hpt z hzB; omega
    have hz_neighbors (t : Fin (6 * m + 2)) (hzt : G.Adj z t) (ht : 3 ≤ deg[G,t]) :
        t = c ∨ t = d := by
      by_contra! h
      have hs' : {t,c,d} ⊆ B.filter (G.Adj z) := Finset.insert_subset_iff.mpr
        ⟨coreMem hzt ((memB t).mpr ht),Finset.insert_subset_iff.mpr
          ⟨coreMem hbc hc,Finset.singleton_subset_iff.mpr (coreMem hbd hd)⟩⟩
      have hle := Finset.card_le_card hs'
      simp [h.1,h.2,hcd] at hle
      change 3 ≤ C z at hle
      omega
    have haAlt : a = c ∨ a = d := hz_neighbors a hav.symm ((memB a).mp ha)
    obtain ⟨j,hj,hzj,haj,hnz⟩ :
        ∃ j ∈ B, G.Adj z j ∧ a ≠ j ∧ ∀ t, G.Adj z t → 3 ≤ deg[G,t] → t = a ∨ t = j := by
      rcases haAlt with rfl | rfl
      · exact ⟨d,hd,hbd,hcd,hz_neighbors⟩
      · exact ⟨c,hc,hbc,hcd.symm,fun t ht h3 ↦ (hz_neighbors t ht h3).symm⟩
    have hja := otherCoreOne j hj hzj.ne.symm
    have ha3 := cubic a ha haz
    have hja3 := cubic j hj hzj.ne.symm
    have htwo : ((twoPart G).filter (G.Adj a)).card = 2 := by
      have := splitdeg a
      change degreeIn G (twoPart G) a = 2
      omega
    have hs2 := (mem_singles.mp hsing).1
    have hnontriv := Finset.one_lt_card_iff_nontrivial.mp (show 1 < ((twoPart G).filter (G.Adj a)).card by omega)
    obtain ⟨x,hx,hxs⟩ := hnontriv.exists_ne s
    obtain ⟨hx,hax⟩ := Finset.mem_filter.mp hx
    have hx2 := (mem_twoPart G).mp hx
    obtain ⟨w,hxw,hw2⟩ : ∃ w, G.Adj x w ∧ deg[G,w] = 2 := by
      by_contra! he
      exact hxs (Finset.card_le_one.mp hu.le x (mem_singles.mpr ⟨hx2,he⟩) s hsing)
    have haN (t : Fin (6 * m + 2)) (hat : G.Adj a t) : t = z ∨ t = s ∨ t = x := by
      by_cases ht : 3 ≤ deg[G,t]
      · exact .inl (neighbor_eq_of_core_one haC hav ((memB z).mp hzB) t hat ht)
      right
      by_contra! h
      have ht2 := low_is_two hs hn hL (show deg[G,t] ≤ 2 by omega)
      have hsub : {t,s,x} ⊆ (twoPart G).filter (G.Adj a) := by
        simp [Finset.insert_subset_iff,Finset.singleton_subset_iff,ht2,hs2,hx2,hat,hsa.symm,hax]
      have hle := Finset.card_le_card hsub
      simp [h.1,h.2,hxs.symm,htwo] at hle
    exact centered_high_path_obstruction hs hn hL hz ha3 hja3 hav hzj haj hsing
      hax hx2 hxw hw2 hxs.symm haN (neighbor_eq_of_core_one hja hzj.symm ((memB z).mp hzB)) hnz

end
end MathResearch.Research001
