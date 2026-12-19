module

public import MathResearch.Projects.Research001.LowerCounting

/-! Insertions at a low vertex and a larger maximum. -/

@[expose] public section
namespace MathResearch.Research001

open SimpleGraph
noncomputable section

variable {V : Type*} [Fintype V] {G : SimpleGraph V}
local notation "deg[" G "," v "]" => Set.ncard (SimpleGraph.neighborSet G v)

/-- A nonedge from a vertex without an incoming one-degree gap to a strictly larger
global maximum gives an old four-vertex prefix ending at the smaller vertex. -/
theorem insert_prefix_at_larger_maximum (hs : IsDMSaturated G 5) {v x : V}
    (hn : ¬ G.Adj v x) (hgt : deg[G,v] < deg[G,x]) (hx : ∀ t, deg[G,t] ≤ deg[G,x])
    (hgap : ∀ t, G.Adj t v → deg[G,t] ≠ deg[G,v] + 1) :
    ∃ a b c, [a, b, c, v, x].Nodup ∧ [a, b, c, v].IsChain (DMStep G) ∧
      DMStep (G ⊔ SimpleGraph.edge v x) c v := by
  classical
  have hne : v ≠ x := fun e ↦ by subst x; omega
  let H := G ⊔ SimpleGraph.edge v x
  have degH (t : V) : deg[H,t] = deg[G,t] + if t = v ∨ t = x then 1 else 0 :=
    degreeCount_insert G hne hn t
  have sink : ∀ {i j}, DMStep H i j → i ≠ x := by
    intro i j h e
    subst i
    have hj : j ≠ x := h.1.ne.symm
    have hd := h.2
    have hjmax := hx j
    by_cases hjv : j = v
    · subst j
      simp only [degH,or_true,true_or,ite_true] at hd
      omega
    · simp only [degH,or_true,ite_true,hj,hjv,or_self,ite_false,Nat.add_zero] at hd
      omega
  have old : ∀ {i j}, G.Adj i j → DMStep H i j → DMStep G i j := by
    intro i j hij h
    refine ⟨hij,?_⟩
    by_contra hb
    obtain ⟨he,_,_,hg⟩ := new_degree_step G hne hn (Nat.lt_of_not_ge hb) h.2
    rcases he with rfl | rfl
    · exact hgap i hij (by omega)
    · have := hx i
      omega
  have before_end : ∀ {i j k}, DMStep H i j → DMStep H j k → DMStep G i j := by
    intro i j k hij hjk
    rcases (sup_adj _ _ _ _).mp hij.1 with ha | ha
    · exact old ha hij
    · rcases ((SimpleGraph.edge_adj _ _ _ _).mp ha).1 with ⟨_,rfl⟩ | ⟨rfl,_⟩
      · exact (sink hjk rfl).elim
      · exact (sink hij rfl).elim
  obtain ⟨vs,hlen,hdup,hchain⟩ :=
    (hasDegreeMonotonePath_iff_list H (by decide)).mp (hs.2 v x hne hn)
  obtain ⟨a,b,c,d,e,rfl⟩ := shape_five vs hlen
  simp only [List.isChain_cons_cons,List.isChain_singleton,and_true] at hchain
  obtain ⟨hab,hbc,hcd,hde⟩ := hchain
  have hab' := before_end hab hbc
  have hbc' := before_end hbc hcd
  have hcd' := before_end hcd hde
  rcases (sup_adj _ _ _ _).mp hde.1 with ha | ha
  · exfalso
    apply hs.1 ((hasDegreeMonotonePath_iff_list G (by decide)).mpr ⟨_,rfl,hdup,?_⟩)
    simpa only [List.isChain_cons_cons,List.isChain_singleton,and_true] using
      ⟨hab',hbc',hcd',old ha hde⟩
  · rcases ((SimpleGraph.edge_adj _ _ _ _).mp ha).1 with ⟨rfl,rfl⟩ | ⟨rfl,_⟩
    · refine ⟨a,b,c,hdup,?_,hcd⟩
      simpa only [List.isChain_cons_cons,List.isChain_singleton,and_true] using ⟨hab',hbc',hcd'⟩
    · exact (sink hde rfl).elim

/-- If a degree-two pair touches a vertex of degree at least four, that vertex
is the only possible global maximum. -/
theorem paired_high_neighbor_is_only_maximum (hs : IsDMSaturated G 5) {v w a b x : V}
    (hvw : G.Adj v w) (hva : G.Adj v a) (hwb : G.Adj w b)
    (hv : deg[G,v] = 2) (hw : deg[G,w] = 2) (ha : 4 ≤ deg[G,a]) (hb : 3 ≤ deg[G,b])
    (hx : ∀ t, deg[G,t] ≤ deg[G,x]) : x = a := by
  classical
  by_contra hxa
  have hx4 := ha.trans (hx a)
  have hwa : w ≠ a := fun e ↦ by subst a; omega
  have hvb : v ≠ b := fun e ↦ by subst b; omega
  have hxw : x ≠ w := fun e ↦ by subst x; omega
  have hvx : v ≠ x := fun e ↦ by subst x; omega
  have hvw' : v ≠ w := hvw.ne
  have hnon : ¬ G.Adj v x :=
    fun h ↦ (exactly_two_neighbors hvw hva hwa (by omega) h).elim hxw hxa
  have hgap (t : V) (ht : G.Adj t v) : deg[G,t] ≠ deg[G,v] + 1 := by
    rcases exactly_two_neighbors hvw hva hwa (by omega) ht.symm with rfl | rfl <;> omega
  obtain ⟨p,q,r,hdup,hch,hstep⟩ :=
    insert_prefix_at_larger_maximum hs hnon (by omega) hx hgap
  simp only [List.isChain_cons_cons,List.isChain_singleton,and_true] at hch
  obtain ⟨hpq,hqr,hrv⟩ := hch
  have eqw : r = w := by
    rcases exactly_two_neighbors hvw hva hwa (by omega) hrv.1.symm with hw' | h'
    · exact hw'
    · subst r
      have := hrv.2
      omega
  subst r
  rcases exactly_two_neighbors hvw.symm hwb hvb (by omega) hqr.1.symm with rfl | rfl
  · have hd := (List.nodup_cons.mp (List.nodup_cons.mp hdup).2).1
    exact hd (by simp)
  · have := hqr.2
    omega

end
end MathResearch.Research001
