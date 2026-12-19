module

public import MathResearch.Projects.Research001.OffsetThreeProfiles

/-! Ordered paths and the insertion argument at local degree maxima. -/

@[expose] public section

namespace MathResearch.Research001

open SimpleGraph

noncomputable section

variable {V : Type*}

/-- A step of an increasing path, with both degrees taken in the ambient graph. -/
def DMStep (G : SimpleGraph V) (a b : V) : Prop :=
  G.Adj a b ∧ (G.neighborSet a).ncard ≤ (G.neighborSet b).ncard

private theorem chain_and {R S : V → V → Prop} (vs : List V)
    (hR : vs.IsChain R) (hS : vs.IsChain S) : vs.IsChain (fun a b ↦ R a b ∧ S a b) := by
  induction vs using List.twoStepInduction with
  | nil => simp
  | singleton a => simp
  | cons_cons a b vs _ ih =>
    exact List.isChain_cons_cons.mpr
      ⟨⟨(List.isChain_cons_cons.mp hR).1, (List.isChain_cons_cons.mp hS).1⟩,
        ih b (List.isChain_cons_cons.mp hR).2 (List.isChain_cons_cons.mp hS).2⟩

private theorem walk_of_chain (G : SimpleGraph V) (a : V) (vs : List V)
    (h : (a :: vs).IsChain G.Adj) : ∃ b, ∃ p : G.Walk a b, p.support = a :: vs := by
  induction vs generalizing a with
  | nil => exact ⟨a, .nil, rfl⟩
  | cons x xs ih =>
    obtain ⟨b, p, hp⟩ := ih x (List.isChain_cons_cons.mp h).2
    exact ⟨b, .cons (List.isChain_cons_cons.mp h).1 p, by simp [hp]⟩

/-- The list presentation of the same paths as the Challenge's walk presentation. -/
theorem hasDegreeMonotonePath_iff_list [Fintype V] (G : SimpleGraph V) {k : ℕ} (hk : 0 < k) :
    HasDegreeMonotonePath G k ↔
      ∃ vs : List V, vs.length = k ∧ vs.Nodup ∧ vs.IsChain (DMStep G) := by
  classical
  constructor
  · rintro ⟨a, b, p, hp, hlen, hdeg⟩
    refine ⟨p.support, hlen, hp.support_nodup, chain_and _ p.isChain_adj_support ?_⟩
    simpa only [SimpleGraph.ncard_neighborSet] using hdeg
  · rintro ⟨vs, hlen, hdup, hstep⟩
    cases vs with
    | nil => simp at hlen; omega
    | cons a vs =>
      obtain ⟨b, p, hp⟩ := walk_of_chain G a vs (hstep.imp fun _ _ h ↦ h.1)
      refine ⟨a, b, p, Walk.IsPath.mk' (hp.symm ▸ hdup), hp.symm ▸ hlen, ?_⟩
      have hc := hstep.imp (fun _ _ h ↦ h.2)
      rw [← hp] at hc
      simpa only [SimpleGraph.ncard_neighborSet] using hc

theorem shape_five : ∀ vs : List V, vs.length = 5 →
    ∃ a b c d e, vs = [a, b, c, d, e]
  | [a,b,c,d,e], _ => ⟨a,b,c,d,e,rfl⟩
  | [], h | [_], h | [_,_], h | [_,_,_], h | [_,_,_,_], h => by simp at h
  | _::_::_::_::_::_::_, h => by simp at h

/-- A local maximum is measured in the original ambient graph. -/
def DMLocalMaximum (G : SimpleGraph V) (v : V) : Prop :=
  ∀ w, G.Adj v w → (G.neighborSet w).ncard ≤ (G.neighborSet v).ncard

/-- No increasing four-vertex path ends at this vertex. -/
def DMDeficient (G : SimpleGraph V) (v : V) : Prop :=
  ∀ a b c : V, [a,b,c,v].Nodup → ¬ [a,b,c,v].IsChain (DMStep G)

variable {G : SimpleGraph V} {x y : V}

private theorem old_step_of_local_maxima [Finite V] (hne : x ≠ y) (hn : ¬ G.Adj x y)
    (hx : DMLocalMaximum G x) (hy : DMLocalMaximum G y) {a b : V}
    (hold : G.Adj a b) (h : DMStep (G ⊔ SimpleGraph.edge x y) a b) : DMStep G a b := by
  refine ⟨hold, ?_⟩
  by_contra hbad
  obtain ⟨hb, _, _, hgap⟩ := new_degree_step G hne hn (Nat.lt_of_not_ge hbad) h.2
  rcases hb with rfl | rfl
  · exact (Nat.not_lt_of_ge (hx a hold.symm)) (by omega)
  · exact (Nat.not_lt_of_ge (hy a hold.symm)) (by omega)

private theorem augmented_step_from_maximum [Finite V] (hne : x ≠ y) (hn : ¬ G.Adj x y)
    (hx : DMLocalMaximum G x) (hy : DMLocalMaximum G y) {a b : V}
    (ha : a = x ∨ a = y) (h : DMStep (G ⊔ SimpleGraph.edge x y) a b) :
    (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  classical
  rcases (sup_adj _ _ _ _).mp h.1 with hold | inserted
  · have hb : b ≠ x ∧ b ≠ y := by
      rcases ha with rfl | rfl
      · exact ⟨fun h ↦ by subst b; exact G.irrefl hold, fun h ↦ hn (h ▸ hold)⟩
      · exact ⟨fun h ↦ hn (h ▸ hold.symm), fun h ↦ by subst b; exact G.irrefl hold⟩
    have hm : (G.neighborSet b).ncard ≤ (G.neighborSet a).ncard := by
      rcases ha with rfl | rfl
      · exact hx _ hold
      · exact hy _ hold
    have hu := h.2
    rw [degreeCount_insert G hne hn, degreeCount_insert G hne hn] at hu
    have hbn : ¬ (b = x ∨ b = y) := fun h ↦ h.elim hb.1 hb.2
    simp only [ha, hbn, ite_true, ite_false, Nat.add_zero] at hu
    omega
  · exact (SimpleGraph.edge_adj _ _ _ _).mp inserted |>.1

private theorem old_step_if_followed [Finite V] (hne : x ≠ y) (hn : ¬ G.Adj x y)
    (hx : DMLocalMaximum G x) (hy : DMLocalMaximum G y) {a b c : V} (hd : a ≠ c)
    (h₁ : DMStep (G ⊔ SimpleGraph.edge x y) a b)
    (h₂ : DMStep (G ⊔ SimpleGraph.edge x y) b c) : DMStep G a b := by
  rcases (sup_adj _ _ _ _).mp h₁.1 with hold | he
  · exact old_step_of_local_maxima hne hn hx hy hold h₁
  · obtain ⟨h, _⟩ := (SimpleGraph.edge_adj _ _ _ _).mp he
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases augmented_step_from_maximum hne hn hx hy (.inr rfl) h₂ with ⟨h, _⟩ | ⟨_, rfl⟩
      · exact (hne h.symm).elim
      · exact (hd rfl).elim
    · rcases augmented_step_from_maximum hne hn hx hy (.inl rfl) h₂ with ⟨_, rfl⟩ | ⟨h, _⟩
      · exact (hd rfl).elim
      · exact (hne h).elim

/-- At two local maxima, the old prefix of a saturated witness ends at the new edge. -/
theorem localMaxima_insert_prefix_distinct [Fintype V] (hs : IsDMSaturated G 5) (hne : x ≠ y)
    (hn : ¬ G.Adj x y) (hx : DMLocalMaximum G x) (hy : DMLocalMaximum G y) :
    ∃ a b c d e : V, [a,b,c,d,e].Nodup ∧ [a,b,c,d].IsChain (DMStep G) ∧
      ((d = x ∧ e = y) ∨ (d = y ∧ e = x)) ∧ DMStep (G ⊔ SimpleGraph.edge x y) d e := by
  classical
  obtain ⟨vs, hlen, hnvs, hvs⟩ :=
    (hasDegreeMonotonePath_iff_list _ (by decide)).mp (hs.2 x y hne hn)
  obtain ⟨a,b,c,d,e,rfl⟩ := shape_five vs hlen
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hvs
  have ac : a ≠ c := fun h ↦ (List.nodup_cons.mp hnvs).1 (by simp [h])
  have bd : b ≠ d := fun h ↦ (List.nodup_cons.mp (List.nodup_cons.mp hnvs).2).1 (by simp [h])
  have hn₃ := (List.nodup_cons.mp (List.nodup_cons.mp hnvs).2).2
  have ce : c ≠ e := fun h ↦ (List.nodup_cons.mp hn₃).1 (by simp [h])
  have hab := old_step_if_followed hne hn hx hy ac hvs.1 hvs.2.1
  have hbc := old_step_if_followed hne hn hx hy bd hvs.2.1 hvs.2.2.1
  have hcd := old_step_if_followed hne hn hx hy ce hvs.2.2.1 hvs.2.2.2
  rcases (sup_adj _ _ _ _).mp hvs.2.2.2.1 with hde | hins
  · have hde' := old_step_of_local_maxima hne hn hx hy hde hvs.2.2.2
    exfalso
    apply hs.1 ((hasDegreeMonotonePath_iff_list _ (by decide)).mpr ⟨_,rfl,hnvs,?_⟩)
    simpa only [List.isChain_cons_cons, List.isChain_singleton, and_true] using ⟨hab,hbc,hcd,hde'⟩
  · obtain ⟨hd, _⟩ := (SimpleGraph.edge_adj _ _ _ _).mp hins
    have h₄ : [a,b,c,d].IsChain (DMStep G) := by
      simpa only [List.isChain_cons_cons, List.isChain_singleton, and_true] using ⟨hab,hbc,hcd⟩
    exact ⟨a,b,c,d,e,hnvs,h₄,hd,hvs.2.2.2⟩

/-- The prefix alone is distinct, without requiring an explicit distinctness witness
for its appended endpoint. -/
theorem localMaxima_insert_prefix [Fintype V] (hs : IsDMSaturated G 5) (hne : x ≠ y)
    (hn : ¬ G.Adj x y) (hx : DMLocalMaximum G x) (hy : DMLocalMaximum G y) :
    ∃ a b c d e : V, [a,b,c,d].Nodup ∧ [a,b,c,d].IsChain (DMStep G) ∧
      ((d = x ∧ e = y) ∨ (d = y ∧ e = x)) ∧ DMStep (G ⊔ SimpleGraph.edge x y) d e := by
  obtain ⟨a,b,c,d,e,h,hs,he,hd⟩ := localMaxima_insert_prefix_distinct hs hne hn hx hy
  exact ⟨a,b,c,d,e,h.sublist (by simp),hs,he,hd⟩

/-- Two distinct deficient local maxima of a 5-DM-saturated graph must be adjacent. -/
theorem deficient_localMaxima_adj [Fintype V] (hs : IsDMSaturated G 5) (hne : x ≠ y)
    (hx : DMLocalMaximum G x) (hy : DMLocalMaximum G y)
    (dx : DMDeficient G x) (dy : DMDeficient G y) : G.Adj x y := by
  classical
  by_contra hn
  obtain ⟨a,b,c,d,e,hd,hp,ho,_⟩ := localMaxima_insert_prefix hs hne hn hx hy
  rcases ho with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact dx a b c hd hp
  · exact dy a b c hd hp

/-- If paths in the low-degree induced graph have order at most two, a vertex
whose neighbors are all low is deficient. -/
theorem deficient_of_low_neighbors {v : V}
    (low : ∀ a b c : V, [a,b,c].Nodup → G.Adj a b → G.Adj b c →
      (G.neighborSet a).ncard ≤ 2 → (G.neighborSet b).ncard ≤ 2 →
      (G.neighborSet c).ncard ≤ 2 → False)
    (neighbors : ∀ u, G.Adj v u → (G.neighborSet u).ncard ≤ 2) : DMDeficient G v := by
  intro a b c hd hc
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hc
  have hd₃ : [a,b,c].Nodup := hd.sublist (by simp)
  have hc₂ := neighbors c hc.2.2.1.symm
  have hb₂ := hc.2.1.2.trans hc₂
  exact low a b c hd₃ hc.1.1 hc.2.1.1 (hc.1.2.trans hb₂) hb₂ hc₂

/-- An isolated vertex in the high core has degree at least that of any
global maximum, given the absence of three-vertex paths in the low induced graph. -/
theorem core_isolate_is_maximum [Fintype V] (hs : IsDMSaturated G 5)
    (low : ∀ a b c : V, [a,b,c].Nodup → G.Adj a b → G.Adj b c →
      (G.neighborSet a).ncard ≤ 2 → (G.neighborSet b).ncard ≤ 2 →
      (G.neighborSet c).ncard ≤ 2 → False)
    (high : 3 ≤ (G.neighborSet x).ncard)
    (isolated : ∀ u, G.Adj x u → (G.neighborSet u).ncard ≤ 2)
    (maximum : ∀ v, (G.neighborSet v).ncard ≤ (G.neighborSet y).ncard) :
    (G.neighborSet y).ncard ≤ (G.neighborSet x).ncard := by
  classical
  by_contra h
  have hlt := Nat.lt_of_not_ge h
  have hne : x ≠ y := fun he ↦ by subst y; omega
  have hn : ¬ G.Adj x y := fun hxy ↦ by have := isolated y hxy; omega
  have hx : DMLocalMaximum G x := fun u hxu ↦ (isolated u hxu).trans (by omega)
  obtain ⟨a,b,c,d,e,hd,hp,ho,step⟩ :=
    localMaxima_insert_prefix hs hne hn hx (fun v _ ↦ maximum v)
  rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact deficient_of_low_neighbors low isolated _ _ _ hd hp
  · have hdg := step.2
    rw [degreeCount_insert G hne hn, degreeCount_insert G hne hn] at hdg
    simp only [or_true, true_or, ite_true] at hdg
    omega

end

end MathResearch.Research001

