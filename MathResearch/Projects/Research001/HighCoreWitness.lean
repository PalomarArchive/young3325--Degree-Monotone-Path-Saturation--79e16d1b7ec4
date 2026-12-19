module

public import MathResearch.Projects.Research001.LowerObstructions

/-! Path-shape reduction when insertion affects a high core on three vertices. -/

@[expose] public section
namespace MathResearch.Research001

open SimpleGraph
noncomputable section

variable {V : Type*} [Fintype V] {G : SimpleGraph V}
local notation "deg[" G "," v "]" => Set.ncard (SimpleGraph.neighborSet G v)

/-- If the changed vertices become part of a three-vertex high component, a new witness
has two low vertices followed by all three vertices of that component. -/
theorem three_high_component_witness (hs : IsDMSaturated G 5) (horder : 4 ≤ Fintype.card V)
    {x y z : V} (hne : x ≠ y) (hn : ¬ G.Adj x y)
    (hclosed : let H := G ⊔ SimpleGraph.edge x y
      ∀ t u, t = x ∨ t = y ∨ t = z → H.Adj t u → 3 ≤ deg[H,u] → u = x ∨ u = y ∨ u = z)
    (hhigh : let H := G ⊔ SimpleGraph.edge x y
      3 ≤ deg[H,x] ∧ 3 ≤ deg[H,y] ∧ 3 ≤ deg[H,z]) :
    let H := G ⊔ SimpleGraph.edge x y
    ∃ a b c d e : V, [a, b, c, d, e].Nodup ∧ [a, b, c, d, e].IsChain (DMStep H) ∧
      deg[H,a] ≤ 2 ∧ deg[H,b] ≤ 2 ∧
      (c = x ∨ c = y ∨ c = z) ∧ (d = x ∨ d = y ∨ d = z) ∧ (e = x ∨ e = y ∨ e = z) := by
  classical
  let H := G ⊔ SimpleGraph.edge x y
  let P : V → Prop := fun t ↦ t = x ∨ t = y ∨ t = z
  have hP : ∀ {t}, P t → 3 ≤ deg[H,t] := by
    rintro t (rfl | rfl | rfl)
    · exact hhigh.1
    · exact hhigh.2.1
    · exact hhigh.2.2
  have degH (t : V) : deg[H,t] = deg[G,t] + if t = x ∨ t = y then 1 else 0 :=
    degreeCount_insert G hne hn t
  have lower t : deg[G,t] ≤ deg[H,t] := by rw [degH]; omega
  have keep : ∀ {a b}, DMStep H a b → ¬ P a → ¬ P b → DMStep G a b := by
    intro a b h ha hb
    have hax : a ≠ x := fun e ↦ ha (.inl e)
    have hay : a ≠ y := fun e ↦ ha (.inr (.inl e))
    have hbx : b ≠ x := fun e ↦ hb (.inl e)
    have hby : b ≠ y := fun e ↦ hb (.inr (.inl e))
    refine ⟨?_,?_⟩
    · rcases (sup_adj _ _ _ _).mp h.1 with hold | hins
      · exact hold
      · rcases ((SimpleGraph.edge_adj _ _ _ _).mp hins).1 with ⟨he,_⟩ | ⟨he,_⟩
        · exact (hax he).elim
        · exact (hay he).elim
    · have hu := h.2
      simp only [degH,hax,hay,hbx,hby,or_self,ite_false,Nat.add_zero] at hu
      exact hu
  have forward : ∀ {a b}, DMStep H a b → P a → P b :=
    fun h ha ↦ hclosed _ _ ha h.1 ((hP ha).trans h.2)
  have backward : ∀ {a b}, DMStep H a b → P b → 3 ≤ deg[H,a] → P a :=
    fun h hb hh ↦ hclosed _ _ hb h.1.symm hh
  obtain ⟨vs,hlen,hdup,hchain⟩ :=
    (hasDegreeMonotonePath_iff_list H (by decide)).mp (hs.2 x y hne hn)
  obtain ⟨a,b,c,d,e,rfl⟩ := shape_five vs hlen
  have hsteps := hchain
  simp only [List.isChain_cons_cons,List.isChain_singleton,and_true] at hsteps
  obtain ⟨hab,hbc,hcd,hde⟩ := hsteps
  have he : P e := by
    by_contra he
    have hd : ¬ P d := fun h ↦ he (forward hde h)
    have hc : ¬ P c := fun h ↦ hd (forward hcd h)
    have hb : ¬ P b := fun h ↦ hc (forward hbc h)
    have ha : ¬ P a := fun h ↦ hb (forward hab h)
    apply hs.1 ((hasDegreeMonotonePath_iff_list G (by decide)).mpr ⟨_,rfl,hdup,?_⟩)
    simpa only [List.isChain_cons_cons,List.isChain_singleton,and_true] using
      ⟨keep hab ha hb,keep hbc hb hc,keep hcd hc hd,keep hde hd he⟩
  have hb : deg[H,b] ≤ 2 := by
    by_contra! h
    have hb3 : 3 ≤ deg[H,b] := by omega
    have hd := backward hde he (hb3.trans (hbc.2.trans hcd.2))
    have hc := backward hcd hd (hb3.trans hbc.2)
    have hb := backward hbc hc hb3
    have hnodup : [b, c, d, e].Nodup := (List.nodup_cons.mp hdup).2
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
      List.nodup_nil,and_true,not_false_eq_true] at hnodup
    dsimp only [P] at hb hc hd he
    grind
  have ha := hab.2.trans hb
  have hc : 3 ≤ deg[H,c] := by
    by_contra! h
    have la : ¬ P a := fun e ↦ by have := hP e; omega
    have lb : ¬ P b := fun e ↦ by have := hP e; omega
    have lc : ¬ P c := fun e ↦ by have := hP e; omega
    exact no_low_degree_triple hs horder (hdup.sublist (by simp)) (keep hab la lb).1
      (keep hbc lb lc).1 ((lower a).trans ha) ((lower b).trans hb) ((lower c).trans (by omega))
  have hd := backward hde he (hc.trans hcd.2)
  exact ⟨a,b,c,d,e,hdup,hchain,ha,hb,backward hcd hd hc,hd,he⟩

/-- A high-core edge with no other high neighbors cannot support the specified entry
profile: a paired neighbor at one end, and either degree ≥ 4 there or no other
two-low-vertex entrance there. -/
theorem matched_high_edge_obstruction (hs : IsDMSaturated G 5) (horder : 4 ≤ Fintype.card V)
    {a b v w : V} (hab : G.Adj a b) (hav : G.Adj a v) (hvw : G.Adj v w)
    (ha : 3 ≤ deg[G,a]) (hb : 3 ≤ deg[G,b]) (hv : deg[G,v] = 2) (hw : deg[G,w] = 2)
    (ha_core : ∀ t, G.Adj a t → 3 ≤ deg[G,t] → t = b)
    (hb_core : ∀ t, G.Adj b t → 3 ≤ deg[G,t] → t = a)
    (hentry : 4 ≤ deg[G,a] ∨ ∀ p q, deg[G,p] ≤ 2 → deg[G,q] ≤ 2 →
      q ≠ v → G.Adj p q → G.Adj q a → False) : False := by
  classical
  have hvb : v ≠ b := fun e ↦ by subst b; omega
  have hva : v ≠ a := fun e ↦ by subst a; omega
  have hwa : w ≠ a := fun e ↦ by subst a; omega
  have hwb : w ≠ b := fun e ↦ by subst b; omega
  have hn : ¬ G.Adj v b := fun h ↦
    (exactly_two_neighbors hav.symm hvw hwa.symm (by omega) h).elim hab.ne.symm hwb.symm
  let H := G ⊔ SimpleGraph.edge v b
  have degH (t : V) : deg[H,t] = deg[G,t] + if t = v ∨ t = b then 1 else 0 :=
    degreeCount_insert G hvb hn t
  have hV : deg[H,v] = 3 := by simp [degH,hv]
  have hB : deg[H,b] = deg[G,b] + 1 := by simp [degH]
  have hA : deg[H,a] = deg[G,a] := by simp [degH,hva.symm,hab.ne]
  have hW : deg[H,w] = 2 := by simp [degH,hvw.ne.symm,hwb,hw]
  have hclosed (t u : V) (ht : t = v ∨ t = b ∨ t = a) (htu : H.Adj t u) (hu : 3 ≤ deg[H,u]) :
      u = v ∨ u = b ∨ u = a := by
    by_contra! h
    have hdu : 3 ≤ deg[G,u] := by
      simpa only [degH,h.1,h.2.1,or_self,ite_false,Nat.add_zero] using hu
    have hold : G.Adj t u := by
      rcases (sup_adj _ _ _ _).mp htu with he | he
      · exact he
      · rcases ((SimpleGraph.edge_adj _ _ _ _).mp he).1 with ⟨_,he⟩ | ⟨_,he⟩
        · exact (h.2.1 he).elim
        · exact (h.1 he).elim
    rcases ht with rfl | rfl | rfl
    · rcases exactly_two_neighbors hav.symm hvw hwa.symm (by omega) hold with rfl | rfl
      · exact h.2.2 rfl
      · omega
    · exact h.2.2 (hb_core u hold hdu)
    · exact h.2.1 (ha_core u hold hdu)
  obtain ⟨p,q,r,s,t,hd,hch,hp,hq,hr,hs',ht⟩ :=
    three_high_component_witness hs horder hvb hn hclosed (by
      change 3 ≤ deg[H,v] ∧ 3 ≤ deg[H,b] ∧ 3 ≤ deg[H,a]
      omega)
  change deg[H,p] ≤ 2 at hp
  change deg[H,q] ≤ 2 at hq
  have hple : deg[G,p] ≤ 2 := by rw [degH] at hp; omega
  have hqle : deg[G,q] ≤ 2 := by rw [degH] at hq; omega
  have hpv : p ≠ v := fun e ↦ by subst p; omega
  have hqv : q ≠ v := fun e ↦ by subst q; omega
  have hqb : q ≠ b := fun e ↦ by subst q; omega
  have hpb : p ≠ b := fun e ↦ by subst p; omega
  simp only [List.isChain_cons_cons,List.isChain_singleton,and_true] at hch
  obtain ⟨hpq,hqr,hrs,hst⟩ := hch
  have hpq' : G.Adj p q := ((sup_adj _ _ _ _).mp hpq.1).resolve_right fun h ↦
    (((SimpleGraph.edge_adj _ _ _ _).mp h).1).elim (fun e ↦ hpv e.1) (fun e ↦ hpb e.1)
  have hqr' : G.Adj q r := ((sup_adj _ _ _ _).mp hqr.1).resolve_right fun h ↦
    (((SimpleGraph.edge_adj _ _ _ _).mp h).1).elim (fun e ↦ hqv e.1) (fun e ↦ hqb e.1)
  have distinct : r ≠ s ∧ r ≠ t ∧ s ≠ t := by
    have hd' := (List.nodup_cons.mp (List.nodup_cons.mp hd).2).2
    simpa only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
      List.nodup_nil,and_true,not_false_eq_true, and_assoc] using hd'
  have v_used : r = v ∨ s = v ∨ t = v := by grind
  rcases hr with er | er | er
  · subst r
    exact no_low_degree_triple hs horder (hd.sublist (by simp)) hpq' hqr' hple hqle (by omega)
  · subst r
    have hr' : deg[H,b] ≤ deg[H,s] := hrs.2
    have ht' : deg[H,b] ≤ deg[H,t] := hrs.2.trans hst.2
    rcases v_used with he | rfl | rfl
    · exact hvb he.symm
    · omega
    · omega
  · subst r
    rcases hentry with he | haEntry
    · have hsdeg : deg[H,a] ≤ deg[H,s] := hrs.2
      have htdeg : deg[H,a] ≤ deg[H,t] := hrs.2.trans hst.2
      rcases v_used with he' | rfl | rfl
      · exact hva he'.symm
      · omega
      · omega
    · exact haEntry p q hple hqle hqv hpq' hqr'

end
end MathResearch.Research001


