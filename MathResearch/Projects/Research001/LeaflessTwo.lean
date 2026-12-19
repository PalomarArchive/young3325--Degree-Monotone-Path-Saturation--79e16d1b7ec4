module

public import MathResearch.Projects.Research001.HighCoreWitness

/-! Exclusion of the offset-three leafless profile of high-degree excess two. -/

@[expose] public section
namespace MathResearch.Research001

open SimpleGraph
open scoped BigOperators
noncomputable section

local notation "deg[" G "," v "]" => Set.ncard (SimpleGraph.neighborSet G v)

/-- The leafless case with high-degree excess two cannot have the offset-three edge count. -/
theorem exclude_offset_three_leafless_excess_two {m : ℕ} (hm : 1 ≤ m)
    (G : SimpleGraph (Fin (6 * m + 2))) (hs : IsDMSaturated G 5) (he : edgeCount G = 7 * m + 3)
    (hL : (leafPart G).card = 0)
    (hA : (∑ v ∈ highPart G, (deg[G,v] - 3)) = 2) : False := by
  classical
  have hn : 4 ≤ Fintype.card (Fin (6 * m + 2)) := by simp; omega
  obtain ⟨_,hbudget,hparity,_⟩ := offset_three_incidence_budget hm G hs he
  obtain ⟨_,_,_,_,hlow,hhigh,hpoint,htight⟩ := saturation_counting_identities hs hn
  have hu : (∑ v ∈ twoPart G, degreeIn G (twoPart G) v) = (twoPart G).card := by omega
  have hc : (∑ v ∈ highPart G, degreeIn G (highPart G) v) = (highPart G).card := by omega
  have hnone : leafPart G = ∅ := Finset.card_eq_zero.mp hL
  have core_le_two (t : Fin (6 * m + 2)) (ht : t ∈ highPart G) :
      degreeIn G (highPart G) t ≤ 2 := by
    have := hpoint t ht
    omega
  have low_of_degree (a : Fin (6 * m + 2)) (ha : a ∈ highPart G) :
      ∃ v, G.Adj a v ∧ deg[G,v] = 2 := by
    have hds := degree_split_parts G (degree_positive_of_saturated hs hn) a
    have ha3 := (mem_highPart G).mp ha
    have hcore := core_le_two a ha
    have hzero : degreeIn G (leafPart G) a = 0 := by simp [degreeIn,hnone]
    have hd : 0 < ((twoPart G).filter (G.Adj a)).card :=
      show 0 < degreeIn G (twoPart G) a by omega
    obtain ⟨v,hv⟩ := Finset.card_pos.mp hd
    exact ⟨v,(Finset.mem_filter.mp hv).2,(mem_twoPart G).mp (Finset.mem_filter.mp hv).1⟩
  have mate (v : Fin (6 * m + 2)) (hv : deg[G,v] = 2) :
      ∃ w, G.Adj v w ∧ deg[G,w] = 2 ∧ ∃ b, G.Adj w b ∧ 3 ≤ deg[G,b] := by
    have hv' := (mem_twoPart G).mpr hv
    have hmate := htight hu v hv'
    have hvpos : 0 < ((twoPart G).filter (G.Adj v)).card :=
      show 0 < degreeIn G (twoPart G) v by omega
    obtain ⟨w,hw⟩ := Finset.card_pos.mp hvpos
    obtain ⟨hw',hvw⟩ := Finset.mem_filter.mp hw
    have hw2 := (mem_twoPart G).mp hw'
    have hwmate := htight hu w hw'
    have hds := degree_split_parts G (degree_positive_of_saturated hs hn) w
    have hz : degreeIn G (leafPart G) w = 0 := by simp [degreeIn,hnone]
    have hwpos : 0 < ((highPart G).filter (G.Adj w)).card :=
      show 0 < degreeIn G (highPart G) w by omega
    obtain ⟨b,hb⟩ := Finset.card_pos.mp hwpos
    exact ⟨w,hvw,hw2,b,(Finset.mem_filter.mp hb).2,
      (mem_highPart G).mp (Finset.mem_filter.mp hb).1⟩
  obtain ⟨y,hy⟩ : ∃ y, 4 ≤ deg[G,y] := by
    by_contra! h
    have hz : (∑ v ∈ highPart G, (deg[G,v] - 3)) = 0 :=
      Finset.sum_eq_zero fun v _ ↦ by have := h v; omega
    omega
  obtain ⟨x,_,hx⟩ := Finset.exists_max_image Finset.univ
    (fun v ↦ deg[G,v]) (show (Finset.univ : Finset (Fin (6 * m + 2))).Nonempty from
      ⟨y,Finset.mem_univ y⟩)
  have hxmax t := hx t (Finset.mem_univ t)
  have hx4 := hy.trans (hxmax y)
  have hxmem := (mem_highPart G).mpr (show 3 ≤ deg[G,x] by omega)
  have cubic (a : Fin (6 * m + 2)) (ha : a ∈ highPart G) (hne : a ≠ x) : deg[G,a] = 3 := by
    have ha3 := (mem_highPart G).mp ha
    by_contra hbad
    obtain ⟨v,hav,hv⟩ := low_of_degree a ha
    obtain ⟨w,hvw,hw,b,hwb,hb⟩ := mate v hv
    have he := paired_high_neighbor_is_only_maximum hs hvw hav.symm hwb hv hw (by omega) hb hxmax
    exact hne he.symm
  have zero_core (a : Fin (6 * m + 2)) (h : degreeIn G (highPart G) a = 0) :
      ∀ t, G.Adj a t → deg[G,t] ≤ 2 := by
    intro t hat
    by_contra! ht
    have hpos : 0 < ((highPart G).filter (G.Adj a)).card :=
      Finset.card_pos.mpr ⟨t,Finset.mem_filter.mpr ⟨(mem_highPart G).mpr (by omega),hat⟩⟩
    change 0 < degreeIn G (highPart G) a at hpos
    omega
  by_cases hiso : ∃ a ∈ highPart G, degreeIn G (highPart G) a = 0
  · obtain ⟨z,hz,hz0⟩ := hiso
    have hmax := core_isolate_is_maximum hs (fun _ _ _ ↦ no_low_degree_triple hs hn)
      ((mem_highPart G).mp hz) (zero_core z hz0) hxmax
    have hzx : z = x := by
      by_contra h
      have := cubic z hz h
      omega
    subst z
    obtain ⟨a,ha,ha2⟩ : ∃ a ∈ highPart G, 1 < degreeIn G (highPart G) a := by
      by_contra! h
      have hl : (∑ v ∈ highPart G, degreeIn G (highPart G) v) < (highPart G).card := by
        rw [Finset.card_eq_sum_ones (highPart G)]
        exact Finset.sum_lt_sum h ⟨x,hxmem,by omega⟩
      omega
    change 1 < ((highPart G).filter (G.Adj a)).card at ha2
    obtain ⟨b,c,hb,hc,hbc⟩ := Finset.one_lt_card_iff.mp ha2
    obtain ⟨hb',hab⟩ := Finset.mem_filter.mp hb
    obtain ⟨hc',hac⟩ := Finset.mem_filter.mp hc
    have no_x (t : Fin (6 * m + 2)) (ht : t ∈ highPart G) : ¬ G.Adj x t := fun h ↦
      Nat.not_le_of_lt (by have := (mem_highPart G).mp ht; omega) (zero_core x hz0 t h)
    have hax : a ≠ x := fun e ↦ no_x b hb' (e ▸ hab)
    have hbx : b ≠ x := fun e ↦ no_x a ha (e ▸ hab.symm)
    have hcx : c ≠ x := fun e ↦ no_x a ha (e ▸ hac.symm)
    have ha3 := cubic a ha hax
    have hb3 := cubic b hb' hbx
    have hc3 := cubic c hc' hcx
    obtain ⟨v,hbv,hv⟩ := low_of_degree b hb'
    obtain ⟨w,hvw,hw,_,_,_⟩ := mate v hv
    have hwa : w ≠ a := fun e ↦ by subst a; omega
    have hwb : w ≠ b := fun e ↦ by subst b; omega
    have hwc : w ≠ c := fun e ↦ by subst c; omega
    have hva : v ≠ a := fun e ↦ by subst a; omega
    have hvc : v ≠ c := fun e ↦ by subst c; omega
    apply hs.1 ((hasDegreeMonotonePath_iff_list G (by decide)).mpr
      ⟨[w, v, b, a, c],rfl,?_,?_⟩)
    · simp [hvw.ne.symm,hwb,hwa,hwc,hbv.ne.symm,hva,hvc,hab.ne.symm,hbc,hac.ne]
    · simp only [List.isChain_cons_cons,List.isChain_singleton,and_true,DMStep]
      exact ⟨⟨hvw.symm,by omega⟩,⟨hbv.symm,by omega⟩,⟨hab.symm,by omega⟩,⟨hac,by omega⟩⟩
  · push Not at hiso
    have eq_one (t : Fin (6 * m + 2)) (ht : t ∈ highPart G) :
        degreeIn G (highPart G) t = 1 := by
      by_contra h
      have hp u (hu : u ∈ highPart G) : 1 ≤ degreeIn G (highPart G) u := by
        have := hiso u hu
        omega
      have hl : (highPart G).card < ∑ v ∈ highPart G, degreeIn G (highPart G) v := by
        rw [Finset.card_eq_sum_ones (highPart G)]
        exact Finset.sum_lt_sum hp ⟨t,ht,by have := hp t ht; omega⟩
      omega
    have core_one (a b : Fin (6 * m + 2)) (ha : a ∈ highPart G) (hb : b ∈ highPart G)
        (hab : G.Adj a b) (t : Fin (6 * m + 2)) (hat : G.Adj a t) (ht : 3 ≤ deg[G,t]) : t = b :=
      Finset.card_le_one.mp (by rw [show ((highPart G).filter (G.Adj a)).card =
        degreeIn G (highPart G) a from rfl, eq_one a ha]) t
        (Finset.mem_filter.mpr ⟨(mem_highPart G).mpr ht,hat⟩) b (Finset.mem_filter.mpr ⟨hb,hab⟩)
    have hbpos : 0 < ((highPart G).filter (G.Adj x)).card :=
      show 0 < degreeIn G (highPart G) x by rw [eq_one x hxmem]; decide
    obtain ⟨b,hb⟩ := Finset.card_pos.mp hbpos
    obtain ⟨hb',hxb⟩ := Finset.mem_filter.mp hb
    obtain ⟨v,hxv,hv⟩ := low_of_degree x hxmem
    obtain ⟨w,hvw,hw,_,_,_⟩ := mate v hv
    exact matched_high_edge_obstruction hs hn hxb hxv hvw (by omega) ((mem_highPart G).mp hb')
      hv hw (core_one x b hxmem hb' hxb) (core_one b x hb' hxmem hxb.symm) (.inl hx4)

end
end MathResearch.Research001

