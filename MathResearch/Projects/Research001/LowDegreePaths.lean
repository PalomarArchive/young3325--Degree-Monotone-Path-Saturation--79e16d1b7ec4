module

public import MathResearch.Projects.Research001.InsertionObstructions

/-! Short low-degree paths and closed vertex sets in saturated graphs. -/

@[expose] public section
namespace MathResearch.Research001

open SimpleGraph
noncomputable section

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

local notation "deg[" G "," v "]" => Set.ncard (SimpleGraph.neighborSet G v)

omit [Fintype V] in private theorem two_neighbors [Finite V]
    {v a b : V} (ha : G.Adj v a) (hb : G.Adj v b)
    (hab : a ≠ b) : 2 ≤ deg[G,v] := by
  classical
  calc
    2 = ({a, b} : Set V).ncard := by simp [hab]
    _ ≤ deg[G,v] := Set.ncard_le_ncard (by simpa [Set.insert_subset_iff] using ⟨ha,hb⟩)

omit [Fintype V] in
/-- Two distinct neighbors exhaust the neighborhood of a vertex of degree at most two. -/
theorem exactly_two_neighbors [Finite V]
    {v a b w : V}
    (ha : G.Adj v a) (hb : G.Adj v b) (hab : a ≠ b)
    (hd : deg[G,v] ≤ 2) (hw : G.Adj v w) : w = a ∨ w = b := by
  classical
  by_contra h
  push Not at h
  have hsub : ({w, a, b} : Set V) ⊆ G.neighborSet v := by
    simpa [Set.insert_subset_iff] using And.intro hw (And.intro ha hb)
  have hn := Set.ncard_le_ncard hsub
  have hnmem : w ∉ ({a,b} : Set V) := by simp [h.1, h.2]
  rw [Set.ncard_insert_of_notMem hnmem] at hn
  simp only [Set.ncard_pair hab] at hn
  omega

/-- A closed set on at most four vertices must be a clique: filling an internal nonedge
would leave every five-vertex path outside the set and unchanged. -/
theorem small_closed_adj (hs : IsDMSaturated G 5) (S : Finset V) (hcard : S.card ≤ 4)
    (hclosed : ∀ u ∈ S, ∀ v, G.Adj u v → v ∈ S)
    {x y : V} (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) : G.Adj x y := by
  classical
  by_contra hn
  let H := G ⊔ SimpleGraph.edge x y
  have closed : ∀ {u v}, u ∈ S → H.Adj u v → v ∈ S := by
    intro u v hu ha
    rcases (sup_adj _ _ _ _).mp ha with h | h
    · exact hclosed u hu v h
    · rcases ((SimpleGraph.edge_adj _ _ _ _).mp h).1 with ⟨_,rfl⟩ | ⟨_,rfl⟩
      · exact hy
      · exact hx
  have outside : ∀ {u v}, u ∉ S → H.Adj u v → v ∉ S :=
    fun hu huv hv ↦ hu (closed hv huv.symm)
  have old : ∀ {u v}, u ∉ S → v ∉ S → DMStep H u v → DMStep G u v := by
    intro u v hu hv h
    have hux : u ≠ x := fun e ↦ hu (e.symm ▸ hx)
    have huy : u ≠ y := fun e ↦ hu (e.symm ▸ hy)
    have hvx : v ≠ x := fun e ↦ hv (e.symm ▸ hx)
    have hvy : v ≠ y := fun e ↦ hv (e.symm ▸ hy)
    refine ⟨?_, ?_⟩
    · rcases (sup_adj _ _ _ _).mp h.1 with ha | ha
      · exact ha
      · have he := ((SimpleGraph.edge_adj _ _ _ _).mp ha).1
        exact (he.elim (fun h ↦ hux h.1) (fun h ↦ huy h.1)).elim
    · have hd := h.2
      change deg[G ⊔ SimpleGraph.edge x y,u] ≤ deg[G ⊔ SimpleGraph.edge x y,v] at hd
      simpa only [degreeCount_insert G hne hn, hux, huy, hvx, hvy, or_self,
        ite_false, Nat.add_zero] using hd
  obtain ⟨vs, hlen, hdup, hsteps⟩ :=
    (hasDegreeMonotonePath_iff_list H (by decide)).mp (hs.2 x y hne hn)
  obtain ⟨a,b,c,d,e,rfl⟩ := shape_five vs hlen
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hsteps
  obtain ⟨hab,hbc,hcd,hde⟩ := hsteps
  by_cases ha : a ∈ S
  · have hb := closed ha hab.1
    have hc := closed hb hbc.1
    have hd := closed hc hcd.1
    have he := closed hd hde.1
    have hsub : [a, b, c, d, e].toFinset ⊆ S := by
      intro v hv
      simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption
    have hle := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hdup] at hle
    omega
  · have hb := outside ha hab.1
    have hc := outside hb hbc.1
    have hd := outside hc hcd.1
    have he := outside hd hde.1
    apply hs.1 ((hasDegreeMonotonePath_iff_list G (by decide)).mpr ⟨_,rfl,hdup,?_⟩)
    simpa only [List.isChain_cons_cons, List.isChain_singleton, and_true] using
      ⟨old ha hb hab, old hb hc hbc, old hc hd hcd, old hd he hde⟩

omit [Fintype V] in private theorem at_least_one_neighbor [Finite V]
    {i j : V} (h : G.Adj i j) : 1 ≤ deg[G,i] := by
  classical
  have hsub : ({j} : Set V) ⊆ G.neighborSet i := by simpa using h
  simpa only [Set.ncard_singleton] using Set.ncard_le_ncard hsub

omit [Fintype V] in private theorem exactly_one_neighbor [Finite V]
    {i j t : V} (h : G.Adj i j) (ht : G.Adj i t)
    (hd : deg[G,i] ≤ 1) : t = j := by
  by_contra hn
  have := two_neighbors ht h hn
  omega

/-- Closing a leaf-to-degree-two path into a triangle cannot saturate when the
only exterior neighbor of the new degree-three vertex is low. -/
private theorem leaf_triangle_obstruction (hs : IsDMSaturated G 5) {x y z w : V}
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hzw : G.Adj z w)
    (hx : deg[G,x] ≤ 1) (hy : deg[G,y] ≤ 2) (hz : deg[G,z] = 2)
    (hw : deg[G,w] ≤ 2) (hxz : x ≠ z) (hyw : y ≠ w) : False := by
  classical
  have hn : ¬ G.Adj x z := fun h ↦ hyz.ne (exactly_one_neighbor hxy h hx).symm
  have hwx : w ≠ x := fun h ↦ hn (h ▸ hzw.symm)
  let H := G ⊔ SimpleGraph.edge x z
  let P : V → Prop := fun a ↦ a = x ∨ a = y
  have sink : ∀ {i j}, DMStep H i j → i ≠ z := by
    intro i j h hi
    subst i
    have hx1 := at_least_one_neighbor hxy
    have hdeg := h.2
    change deg[G ⊔ SimpleGraph.edge x z,z] ≤ deg[G ⊔ SimpleGraph.edge x z,j] at hdeg
    rw [degreeCount_insert G hxz hn, degreeCount_insert G hxz hn] at hdeg
    rcases (sup_adj _ _ _ _).mp h.1 with hold | hnew
    · rcases exactly_two_neighbors hyz.symm hzw hyw (by omega) hold with rfl | rfl
      · simp only [or_true, ite_true, Ne.symm hxy.ne, hyz.ne, or_self, ite_false,
          Nat.add_zero] at hdeg
        omega
      · simp only [or_true, ite_true, hwx, Ne.symm hzw.ne, or_self, ite_false,
          Nat.add_zero] at hdeg
        omega
    · rcases ((SimpleGraph.edge_adj _ _ _ _).mp hnew).1 with ⟨he,_⟩ | ⟨_,rfl⟩
      · exact hxz he.symm
      · simp only [or_true, true_or, ite_true] at hdeg
        omega
  have adjacent_pair : ∀ {i j}, P i → H.Adj i j → P j ∨ j = z := by
    rintro i j (rfl | rfl) h
    · rcases (sup_adj _ _ _ _).mp h with hold | hnew
      · exact .inl (.inr (exactly_one_neighbor hxy hold hx))
      · rcases ((SimpleGraph.edge_adj _ _ _ _).mp hnew).1 with ⟨_,e⟩ | ⟨e,_⟩
        · exact .inr e
        · exact (hxz e).elim
    · rcases (sup_adj _ _ _ _).mp h with hold | hnew
      · rcases exactly_two_neighbors hxy.symm hyz hxz hy hold with e | e
        · exact .inl (.inl e)
        · exact .inr e
      · rcases ((SimpleGraph.edge_adj _ _ _ _).mp hnew).1 with ⟨e,_⟩ | ⟨e,_⟩
        · exact (hxy.ne e.symm).elim
        · exact (hyz.ne e).elim
  have forward : ∀ {i j}, DMStep H i j → P i → P j ∨ j = z :=
    fun h hi ↦ adjacent_pair hi h.1
  have backward : ∀ {i j}, DMStep H i j → P j → P i :=
    fun h hj ↦ (adjacent_pair hj h.1.symm).resolve_right (sink h)
  have old : ∀ {i j}, DMStep H i j → ¬ P i → ¬ P j → DMStep G i j := by
    intro i j h hi hj
    have hold : G.Adj i j := by
      rcases (sup_adj _ _ _ _).mp h.1 with ha | ha
      · exact ha
      · rcases ((SimpleGraph.edge_adj _ _ _ _).mp ha).1 with ⟨e,_⟩ | ⟨_,e⟩
        · exact (hi (.inl e)).elim
        · exact (hj (.inl e)).elim
    refine ⟨hold, ?_⟩
    by_contra hb
    obtain ⟨hend,_,_,hgap⟩ := new_degree_step G hxz hn (Nat.lt_of_not_ge hb) h.2
    rcases hend with rfl | rfl
    · exact hj (.inl rfl)
    · rcases exactly_two_neighbors hyz.symm hzw hyw (by omega) hold.symm with rfl | rfl
      · exact hi (.inr rfl)
      · omega
  obtain ⟨vs,hlen,hdup,hchain⟩ :=
    (hasDegreeMonotonePath_iff_list H (by decide)).mp (hs.2 x z hxz hn)
  obtain ⟨a,b,c,d,e,rfl⟩ := shape_five vs hlen
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hchain
  obtain ⟨hab,hbc,hcd,hde⟩ := hchain
  have not_a : ¬ P a := by
    intro ha
    have hb := (forward hab ha).resolve_right (sink hbc)
    have hc := (forward hbc hb).resolve_right (sink hcd)
    simp only [P] at ha hb hc
    have hn3 : [a, b, c].Nodup := hdup.sublist (by simp)
    simp [List.nodup_cons] at hn3
    grind
  have not_b : ¬ P b := fun h ↦ not_a (backward hab h)
  have not_c : ¬ P c := fun h ↦ not_b (backward hbc h)
  have not_d : ¬ P d := fun h ↦ not_c (backward hcd h)
  have not_e : ¬ P e := fun h ↦ not_d (backward hde h)
  apply hs.1 ((hasDegreeMonotonePath_iff_list G (by decide)).mpr ⟨_,rfl,hdup,?_⟩)
  simpa only [List.isChain_cons_cons, List.isChain_singleton, and_true] using
    ⟨old hab not_a not_b, old hbc not_b not_c, old hcd not_c not_d, old hde not_d not_e⟩

/-- If a degree-two vertex has two low-degree neighbors, joining it to a maximum
produces an original four-vertex prefix ending at that vertex. -/
private theorem low_prefix {v x : V} (hs : IsDMSaturated G 5)
    (hv : deg[G,v] = 2) (hx : 3 ≤ deg[G,x])
    (hmax : ∀ u, deg[G,u] ≤ deg[G,x])
    (hlow : ∀ u, G.Adj v u → deg[G,u] ≤ 2) :
    ∃ a b c, [a, b, c, v].Nodup ∧ [a, b, c, v].IsChain (DMStep G) := by
  classical
  have hne : v ≠ x := fun e ↦ by subst x; omega
  have hn : ¬ G.Adj v x := fun h ↦ by have := hlow x h; omega
  have hvmax : DMLocalMaximum G v := fun u hu ↦ (hlow u hu).trans (by omega)
  obtain ⟨a,b,c,d,e,hh,hc,he,hd⟩ :=
    localMaxima_insert_prefix hs hne hn hvmax (fun u _ ↦ hmax u)
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨a,b,c,hh,hc⟩
  · have h := hd.2
    rw [degreeCount_insert G hne hn, degreeCount_insert G hne hn] at h
    simp only [or_true, true_or, ite_true] at h
    omega

/-- Low neighbors of a degree-two vertex cannot form a three-vertex path. -/
theorem no_low_triple_of_maximum (hs : IsDMSaturated G 5) {x u v w : V}
    (hx : 3 ≤ deg[G,x]) (hmax : ∀ t, deg[G,t] ≤ deg[G,x])
    (huv : G.Adj u v) (hvw : G.Adj v w) (huw : u ≠ w)
    (hu : deg[G,u] ≤ 2) (hv : deg[G,v] ≤ 2) (hw : deg[G,w] ≤ 2) : False := by
  classical
  have hv2 : deg[G,v] = 2 := by
    have := two_neighbors huv.symm hvw huw
    omega
  have hlow : ∀ t, G.Adj v t → deg[G,t] ≤ 2 := by
    intro t ht
    rcases exactly_two_neighbors huv.symm hvw huw hv ht with rfl | rfl <;> omega
  obtain ⟨a,b,c,hd,hc⟩ := low_prefix hs hv2 hx hmax hlow
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hc
  obtain ⟨hab,hbc,hcv⟩ := hc
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or, List.nodup_nil, and_true, not_false_eq_true] at hd
  obtain ⟨⟨habne,hac,hav⟩,⟨hbcne,hbv⟩,hcvne⟩ := hd
  obtain ⟨z,hvz,hcz,hz⟩ : ∃ z, G.Adj v z ∧ c ≠ z ∧ deg[G,z] ≤ 2 := by
    rcases exactly_two_neighbors huv.symm hvw huw hv hcv.1.symm with rfl | rfl
    · exact ⟨w,hvw,huw,hw⟩
    · exact ⟨u,huv.symm,huw.symm,hu⟩
  have hzv := hvz.ne.symm
  have hcd := hlow c hcv.1.symm
  have hbd := hbc.2.trans hcd
  have had := hab.2.trans hbd
  by_cases hzb : z = b
  · subst z
    rcases exactly_two_neighbors hab.1.symm hbc.1 hac hbd hvz.symm with h | h
    · exact hav h.symm
    · exact hcvne h.symm
  by_cases hza : z = a
  · subst z
    have hclosed : ∀ i ∈ ({a,b,c,v} : Finset V), ∀ j, G.Adj i j → j ∈ ({a,b,c,v} : Finset V) := by
      intro i hi j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢
      rcases hi with rfl | rfl | rfl | rfl
      · rcases exactly_two_neighbors hab.1 hvz.symm hbv had hj with rfl | rfl <;> simp
      · rcases exactly_two_neighbors hab.1.symm hbc.1 hac hbd hj with rfl | rfl <;> simp
      · rcases exactly_two_neighbors hbc.1.symm hcv.1 hbv hcd hj with rfl | rfl <;> simp
      · rcases exactly_two_neighbors hcv.1.symm hvz (Ne.symm hac) hv hj with rfl | rfl <;> simp
    have hcard : ({a,b,c,v} : Finset V).card ≤ 4 := by
      simp [habne,hac,hav,hbcne,hbv,hcvne]
    have hacadj := small_closed_adj hs _ hcard hclosed (by simp) (by simp) hac
    rcases exactly_two_neighbors hab.1 hvz.symm hbv had hacadj with h | h
    · exact hbcne h.symm
    · exact hcvne h
  have hc2 : deg[G,c] = 2 := by
    have := two_neighbors hbc.1.symm hcv.1 hbv
    omega
  by_cases hz1 : deg[G,z] ≤ 1
  · exact leaf_triangle_obstruction hs hvz.symm hcv.1.symm hbc.1.symm hz1 hv hc2 hbd
      hcz.symm (Ne.symm hbv)
  apply hs.1 ((hasDegreeMonotonePath_iff_list G (by decide)).mpr
    ⟨[a, b, c, v, z],rfl,?_,?_⟩)
  · simp [habne,hac,hav,Ne.symm hza,hbcne,hbv,Ne.symm hzb,hcvne,hcz,hzv.symm]
  · have hvzstep : DMStep G v z := ⟨hvz, by omega⟩
    simpa only [List.isChain_cons_cons, List.isChain_singleton, and_true] using
      ⟨hab,hbc,hcv,hvzstep⟩

omit [Fintype V] in private theorem exists_second_neighbor [Finite V]
    {v a : V} (hd : 2 ≤ deg[G,v]) :
    ∃ b, a ≠ b ∧ G.Adj v b := by
  classical
  by_contra! h
  have hsub : G.neighborSet v ⊆ ({a} : Set V) := by
    intro t ht
    exact (Set.mem_singleton_iff).mpr (by_contra fun hne ↦ h t (Ne.symm hne) ht)
  have := Set.ncard_le_ncard hsub
  rw [Set.ncard_singleton] at this
  omega

private theorem open_path_with_leaf (hs : IsDMSaturated G 5) (hmax : ∀ t, deg[G,t] ≤ 2)
    {x y z : V} (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : x ≠ z)
    (hn : ¬ G.Adj x z) (hx : deg[G,x] ≤ 1) : False := by
  classical
  by_cases hz : deg[G,z] ≤ 1
  · have hclosed : ∀ i ∈ ({x,y,z} : Finset V), ∀ j, G.Adj i j → j ∈ ({x,y,z} : Finset V) := by
      intro i hi j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · simp [exactly_one_neighbor hxy hj hx]
      · rcases exactly_two_neighbors hxy.symm hyz hxz (hmax _) hj with rfl | rfl <;> simp
      · simp [exactly_one_neighbor hyz.symm hj hz]
    exact hn (small_closed_adj hs _ (by simp [hxy.ne,hxz,hyz.ne]) hclosed (by simp) (by simp) hxz)
  · obtain ⟨w,hyw,hzw⟩ := exists_second_neighbor (G := G) (v := z) (a := y) (by omega)
    exact leaf_triangle_obstruction hs hxy hyz hzw hx (hmax _) (by have := hmax z; omega)
      (hmax _) hxz hyw

private theorem finish_open_path_prefix (hs : IsDMSaturated G 5) {a b c x z y : V}
    (hdup : [a, b, c, x, z].Nodup) (hp : [a, b, c, x].IsChain (DMStep G))
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hdy : deg[G,y] ≤ 2)
    (hmono : deg[G,x] ≤ deg[G,y]) : False := by
  classical
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hp
  obtain ⟨hab,hbc,hcx⟩ := hp
  have hdist := hdup
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
    List.nodup_nil,and_true,not_false_eq_true] at hdist
  have hxz : x ≠ z := hdist.2.2.2
  have hneigh : ∀ t, G.Adj y t → t = x ∨ t = z :=
    fun t ht ↦ exactly_two_neighbors hxy.symm hyz hxz hdy ht
  have hay : a ≠ y := by
    intro h
    subst a
    rcases hneigh b hab.1 with h | h
    · exact hdist.2.1.2.1 h
    · exact hdist.2.1.2.2 h
  have hby : b ≠ y := by
    intro h
    subst b
    rcases hneigh a hab.1.symm with h | h
    · exact hdist.1.2.2.1 h
    · exact hdist.1.2.2.2 h
  have hcy : c ≠ y := by
    intro h
    subst c
    rcases hneigh b hbc.1.symm with h | h
    · exact hdist.2.1.2.1 h
    · exact hdist.2.1.2.2 h
  apply hs.1 ((hasDegreeMonotonePath_iff_list G (by decide)).mpr ⟨[a, b, c, x, y],rfl,?_,?_⟩)
  · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
      List.nodup_nil,and_true,not_false_eq_true]
    exact ⟨⟨hdist.1.1,hdist.1.2.1,hdist.1.2.2.1,hay⟩,
      ⟨hdist.2.1.1,hdist.2.1.2.1,hby⟩,⟨hdist.2.2.1.1,hcy⟩,hxy.ne⟩
  · simpa only [List.isChain_cons_cons, List.isChain_singleton, and_true] using
      ⟨hab,hbc,hcx, show DMStep G x y from ⟨hxy,hmono⟩⟩

private theorem adj_of_two_step_of_max_two (hs : IsDMSaturated G 5)
    (hmax : ∀ t, deg[G,t] ≤ 2) {x y z : V} (hxy : G.Adj x y) (hyz : G.Adj y z)
    (hxz : x ≠ z) : G.Adj x z := by
  by_contra hn
  by_cases hx : deg[G,x] ≤ 1
  · exact open_path_with_leaf hs hmax hxy hyz hxz hn hx
  by_cases hz : deg[G,z] ≤ 1
  · exact open_path_with_leaf hs hmax hyz.symm hxy.symm hxz.symm
      (fun h ↦ hn h.symm) hz
  have hxmax : DMLocalMaximum G x := fun t _ ↦ (hmax t).trans (by omega)
  have hzmax : DMLocalMaximum G z := fun t _ ↦ (hmax t).trans (by omega)
  have hy2 := two_neighbors hxy.symm hyz hxz
  obtain ⟨a,b,c,d,e,hdup,hch,hends,_⟩ :=
    localMaxima_insert_prefix_distinct hs hxz hn hxmax hzmax
  rcases hends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact finish_open_path_prefix hs hdup hch hxy hyz (hmax _) ((hmax _).trans hy2)
  · exact finish_open_path_prefix hs hdup hch hyz.symm hxy.symm (hmax _) ((hmax _).trans hy2)

/-- A 5-DM-saturated graph on at least four vertices has a vertex of degree ≥ 3. -/
theorem exists_high_degree (hs : IsDMSaturated G 5) (hn : 4 ≤ Fintype.card V) :
    ∃ x, 3 ≤ deg[G,x] := by
  classical
  by_contra! h
  have hmax : ∀ x, deg[G,x] ≤ 2 := fun x ↦ by have := h x; omega
  let S (x : V) := insert x (G.neighborSet x).toFinset
  have smem (x t : V) : t ∈ S x ↔ t = x ∨ G.Adj x t := by simp [S]
  have scard_eq (x : V) : (S x : Set V).ncard = deg[G,x] + 1 := by
    have he : (S x : Set V) = insert x (G.neighborSet x) := by
      ext t
      exact smem x t
    rw [he,Set.ncard_insert_of_notMem (by exact G.irrefl)]
  have scard (x : V) : (S x).card ≤ 3 := by
    rw [← Set.ncard_coe_finset, scard_eq]
    have := hmax x
    omega
  have closed {x u v : V} (hu : u ∈ S x) (huv : G.Adj u v) : v ∈ S x := by
    rw [smem] at hu ⊢
    rcases hu with rfl | hu
    · exact .inr huv
    · by_cases he : v = x
      · exact .inl he
      · exact .inr (adj_of_two_step_of_max_two hs hmax hu huv (Ne.symm he))
  have loc (x : V) : DMLocalMaximum G x := by
    intro t ht
    have hsub : G.neighborSet t ⊆ S x := fun v hv ↦ closed ((smem x t).mpr (.inr ht)) hv
    have ht' : insert t (G.neighborSet t) ⊆ (S x : Set V) :=
      Set.insert_subset ((smem x t).mpr (.inr ht)) hsub
    have hc := Set.ncard_le_ncard ht'
    rw [Set.ncard_insert_of_notMem (by exact G.irrefl)] at hc
    rw [scard_eq] at hc
    omega
  have prefix_impossible {a b c d : V} (hd : [a, b, c, d].Nodup)
      (hp : [a, b, c, d].IsChain (DMStep G)) : False := by
    simp only [List.isChain_cons_cons,List.isChain_singleton,and_true] at hp
    have h₄ : d ∈ S d := (smem d d).mpr (.inl rfl)
    have h₃ := closed h₄ hp.2.2.1.symm
    have h₂ := closed h₃ hp.2.1.1.symm
    have h₁ := closed h₂ hp.1.1.symm
    have hsub : [a, b, c, d].toFinset ⊆ S d := by
      intro v hv
      simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> assumption
    have hc := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hd] at hc
    change 4 ≤ (S d).card at hc
    have := scard d
    omega
  obtain ⟨x⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have houtside : ∃ y, y ∉ S x := by
    by_contra! hall
    have he : S x = Finset.univ := Finset.eq_univ_of_forall hall
    have := scard x
    rw [he, Finset.card_univ] at this
    omega
  obtain ⟨y,hy⟩ := houtside
  rw [smem, not_or] at hy
  obtain ⟨a,b,c,d,_,hd,hp,_,_⟩ :=
    localMaxima_insert_prefix hs (Ne.symm hy.1) hy.2 (loc x) (loc y)
  exact prefix_impossible hd hp

/-- At order at least four, no simple three-vertex path has all ambient degrees ≤ 2. -/
theorem no_low_degree_triple (hs : IsDMSaturated G 5) (hn : 4 ≤ Fintype.card V)
    {a b c : V} (hd : [a, b, c].Nodup) (hab : G.Adj a b) (hbc : G.Adj b c)
    (ha : deg[G,a] ≤ 2) (hb : deg[G,b] ≤ 2) (hc : deg[G,c] ≤ 2) : False := by
  classical
  obtain ⟨v,hv⟩ := exists_high_degree hs hn
  obtain ⟨x,_,hx⟩ := Finset.exists_max_image Finset.univ
    (fun v ↦ deg[G,v]) (show (Finset.univ : Finset V).Nonempty from ⟨v,Finset.mem_univ v⟩)
  have hac : a ≠ c := fun h ↦ (List.nodup_cons.mp hd).1 (by simp [h])
  refine no_low_triple_of_maximum hs (hv.trans (hx v (Finset.mem_univ v))) ?_
    hab hbc hac ha hb hc
  exact fun u ↦ hx u (Finset.mem_univ u)

/-- Two vertices with no high neighbor cannot both have degree at least three. -/
theorem high_isolates_adj (hs : IsDMSaturated G 5) (hn : 4 ≤ Fintype.card V) {x y : V}
    (hne : x ≠ y) (hx : 3 ≤ deg[G,x]) (hy : 3 ≤ deg[G,y])
    (nx : ∀ u, G.Adj x u → deg[G,u] ≤ 2)
    (ny : ∀ u, G.Adj y u → deg[G,u] ≤ 2) : G.Adj x y := by
  exact deficient_localMaxima_adj hs hne
    (fun u h ↦ (nx u h).trans (by omega)) (fun u h ↦ (ny u h).trans (by omega))
    (deficient_of_low_neighbors (fun _ _ _ ↦ no_low_degree_triple hs hn) nx)
    (deficient_of_low_neighbors (fun _ _ _ ↦ no_low_degree_triple hs hn) ny)

/-- The high induced subgraph has at most one isolated vertex. -/
theorem high_core_isolate_unique (hs : IsDMSaturated G 5) (hn : 4 ≤ Fintype.card V) {x y : V}
    (hx : 3 ≤ deg[G,x]) (hy : 3 ≤ deg[G,y])
    (nx : ∀ u, G.Adj x u → deg[G,u] ≤ 2)
    (ny : ∀ u, G.Adj y u → deg[G,u] ≤ 2) : x = y := by
  by_contra hne
  have h := nx y (high_isolates_adj hs hn hne hx hy nx ny)
  omega

/-- No vertex is isolated in a 5-DM-saturated graph at order at least four. -/
theorem degree_positive_of_saturated (hs : IsDMSaturated G 5) (hn : 4 ≤ Fintype.card V)
    (v : V) : 0 < deg[G,v] := by
  classical
  by_contra! hz
  obtain ⟨w,hw⟩ := exists_high_degree hs hn
  obtain ⟨x,_,hx⟩ := Finset.exists_max_image Finset.univ
    (fun v ↦ deg[G,v]) (show (Finset.univ : Finset V).Nonempty from ⟨w,Finset.mem_univ w⟩)
  have hx3 := hw.trans (hx w (Finset.mem_univ w))
  have hne : v ≠ x := fun e ↦ by subst x; omega
  have no_adj (u : V) : ¬ G.Adj v u := fun h ↦ by
    have := at_least_one_neighbor h
    omega
  have hnon := no_adj x
  obtain ⟨a,b,c,d,e,_,hp,he,hstep⟩ := localMaxima_insert_prefix hs hne hnon
    (fun u h ↦ (no_adj u h).elim) (fun u _ ↦ hx u (Finset.mem_univ u))
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · simp only [List.isChain_cons_cons,List.isChain_singleton,and_true] at hp
    exact no_adj c hp.2.2.1.symm
  · have h := hstep.2
    rw [degreeCount_insert G hne hnon, degreeCount_insert G hne hnon] at h
    simp only [or_true,true_or,ite_true] at h
    omega

/-- Every leaf is adjacent to every global maximum. -/
theorem leaf_adj_maximum (hs : IsDMSaturated G 5) (hn : 4 ≤ Fintype.card V) {y x : V}
    (hy : deg[G,y] = 1) (hx : ∀ t, deg[G,t] ≤ deg[G,x]) : G.Adj y x := by
  classical
  by_contra hnon
  obtain ⟨w,hw⟩ := exists_high_degree hs hn
  have hx3 := hw.trans (hx w)
  have hne : y ≠ x := fun e ↦ by subst x; omega
  let H := G ⊔ SimpleGraph.edge y x
  have degreeH (v : V) : deg[H,v] = deg[G,v] + if v = y ∨ v = x then 1 else 0 :=
    degreeCount_insert G hne hnon v
  have hmonow (v : V) : deg[G,v] ≤ deg[H,v] := by rw [degreeH]; omega
  have sink : ∀ {i j}, DMStep H i j → i ≠ x := by
    intro i j h hi
    subst i
    have hj : j ≠ x := h.1.ne.symm
    have hh := h.2
    have hjmax := hx j
    by_cases hjy : j = y
    · subst j
      rw [degreeH,degreeH] at hh
      simp only [or_true,true_or,ite_true] at hh
      omega
    · rw [degreeH,degreeH] at hh
      simp only [or_true,ite_true,hj,hjy,or_self,ite_false,Nat.add_zero] at hh
      omega
  have without_final : ∀ {i j k}, DMStep H i j → DMStep H j k → G.Adj i j := by
    intro i j k hij hjk
    rcases (sup_adj _ _ _ _).mp hij.1 with h | h
    · exact h
    · rcases ((SimpleGraph.edge_adj _ _ _ _).mp h).1 with ⟨_,rfl⟩ | ⟨rfl,_⟩
      · exact (sink hjk rfl).elim
      · exact (sink hij rfl).elim
  have repaired : ∀ {i j}, G.Adj i j → DMStep H i j → ¬ DMStep G i j → j = y := by
    intro i j hij h hh
    have hbad : ¬ deg[G,i] ≤ deg[G,j] := fun hle ↦ hh ⟨hij,hle⟩
    obtain ⟨he,_,_,hg⟩ := new_degree_step G hne hnon (Nat.lt_of_not_ge hbad) h.2
    rcases he with rfl | rfl
    · rfl
    · have := hx i
      omega
  have old_if_followed : ∀ {i j k}, G.Adj i j → DMStep H i j → G.Adj j k → i ≠ k →
      DMStep G i j := by
    intro i j k hij h hjk hik
    by_contra hh
    have he := repaired hij h hh
    subst j
    exact hik (exactly_one_neighbor hij.symm hjk (by omega)).symm
  obtain ⟨vs,hlen,hdup,hchain⟩ :=
    (hasDegreeMonotonePath_iff_list H (by decide)).mp (hs.2 y x hne hnon)
  obtain ⟨a,b,c,d,e,rfl⟩ := shape_five vs hlen
  simp only [List.isChain_cons_cons,List.isChain_singleton,and_true] at hchain
  obtain ⟨hab,hbc,hcd,hde⟩ := hchain
  have ac : a ≠ c := fun h ↦ (List.nodup_cons.mp hdup).1 (by simp [h])
  have bd : b ≠ d := fun h ↦ (List.nodup_cons.mp (List.nodup_cons.mp hdup).2).1 (by simp [h])
  have ce : c ≠ e :=
    fun h ↦ (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hdup).2).2).1 (by simp [h])
  have hab' := without_final hab hbc
  have hbc' := without_final hbc hcd
  have hcd' := without_final hcd hde
  have habold := old_if_followed hab' hab hbc' ac
  have hbcold := old_if_followed hbc' hbc hcd' bd
  have no_low_head (hc : deg[G,c] ≤ 2) : False :=
    no_low_degree_triple hs hn (hdup.sublist (by simp)) hab' hbc'
      (habold.2.trans (hbcold.2.trans hc)) (hbcold.2.trans hc) hc
  have hy2 : deg[H,y] = 2 := by rw [degreeH]; simp [hy]
  rcases (sup_adj _ _ _ _).mp hde.1 with hold | hnew
  · have hcdold := old_if_followed hcd' hcd hold ce
    by_cases hdeold : DMStep G d e
    · apply hs.1 ((hasDegreeMonotonePath_iff_list G (by decide)).mpr ⟨_,rfl,hdup,?_⟩)
      simpa only [List.isChain_cons_cons,List.isChain_singleton,and_true] using
        ⟨habold,hbcold,hcdold,hdeold⟩
    · have he := repaired hold hde hdeold
      subst e
      exact no_low_head ((hmonow c).trans (hcd.2.trans (hde.2.trans (by omega))))
  · rcases ((SimpleGraph.edge_adj _ _ _ _).mp hnew).1 with ⟨rfl,rfl⟩ | ⟨rfl,_⟩
    · exact no_low_head ((hmonow c).trans (hcd.2.trans (by omega)))
    · exact sink hde rfl

/-- A finite saturated graph of order at least four has at most one leaf. -/
theorem leaf_unique_of_saturated (hs : IsDMSaturated G 5) (hn : 4 ≤ Fintype.card V)
    {y z : V} (hy : deg[G,y] = 1) (hz : deg[G,z] = 1) : y = z := by
  classical
  by_contra hne
  obtain ⟨w,hw⟩ := exists_high_degree hs hn
  obtain ⟨x,_,hx⟩ := Finset.exists_max_image Finset.univ
    (fun v ↦ deg[G,v]) (show (Finset.univ : Finset V).Nonempty from ⟨w,Finset.mem_univ w⟩)
  have hxmax (u : V) := hx u (Finset.mem_univ u)
  have hx3 := hw.trans (hxmax w)
  have hyx := leaf_adj_maximum hs hn hy hxmax
  have hzx := leaf_adj_maximum hs hn hz hxmax
  have hunique : ∀ {u}, u ≠ x → deg[G,u] < deg[G,x] := by
    intro u hu
    by_contra! h
    have hu' := leaf_adj_maximum hs hn hy (fun t ↦ (hxmax t).trans h)
    exact hu (exactly_one_neighbor hyx hu' (by omega))
  have hnon : ¬ G.Adj y z := fun h ↦ hzx.ne (exactly_one_neighbor hyx h (by omega))
  let H := G ⊔ SimpleGraph.edge y z
  have hdeg (v : V) : deg[H,v] = deg[G,v] + if v = y ∨ v = z then 1 else 0 :=
    degreeCount_insert G hne hnon v
  have hy2 : deg[H,y] = 2 := by rw [hdeg]; simp [hy]
  have hz2 : deg[H,z] = 2 := by rw [hdeg]; simp [hz]
  have hx' : deg[H,x] = deg[G,x] := by simp [hdeg,hyx.ne.symm,hzx.ne.symm]
  have leaf_neighbor : ∀ {i j}, i = y ∨ i = z → G.Adj i j → j = x := by
    rintro i j (rfl | rfl) h
    · exact exactly_one_neighbor hyx h (by omega)
    · exact exactly_one_neighbor hzx h (by omega)
  have sink : ∀ {i}, ¬ DMStep H x i := by
    intro i h
    have hle := h.2
    rw [hx'] at hle
    by_cases hyi : i = y
    · subst i; omega
    by_cases hzi : i = z
    · subst i; omega
    simp only [hdeg,hyi,hzi,or_self,ite_false,Nat.add_zero] at hle
    have := hunique h.1.ne.symm
    omega
  have old : ∀ {i j}, G.Adj i j → DMStep H i j → DMStep G i j := by
    intro i j hij h
    refine ⟨hij,?_⟩
    by_contra hb
    obtain ⟨he,_,_,hg⟩ := new_degree_step G hne hnon (Nat.lt_of_not_ge hb) h.2
    have hi := leaf_neighbor he hij.symm
    subst i
    rcases he with rfl | rfl <;> omega
  have no_incoming : ∀ {i j}, i = y ∨ i = z → DMStep H j i → ¬ G.Adj j i := by
    intro i j hi h ha
    have he := leaf_neighbor hi ha.symm
    subst j
    exact sink h
  have old_after : ∀ {i j k}, i ≠ k → DMStep H i j → DMStep H j k → DMStep G j k := by
    intro i j k hik hij hjk
    rcases (sup_adj _ _ _ _).mp hjk.1 with hold | hins
    · exact old hold hjk
    · obtain ⟨he,_⟩ := (SimpleGraph.edge_adj _ _ _ _).mp hins
      have hp : j = y ∨ j = z := he.elim (fun h ↦ .inl h.1) (fun h ↦ .inr h.1)
      have hins' := ((sup_adj _ _ _ _).mp hij.1).resolve_left (no_incoming hp hij)
      obtain ⟨hf,_⟩ := (SimpleGraph.edge_adj _ _ _ _).mp hins'
      grind
  obtain ⟨vs,hlen,hdup,hchain⟩ :=
    (hasDegreeMonotonePath_iff_list H (by decide)).mp (hs.2 y z hne hnon)
  obtain ⟨a,b,c,d,e,rfl⟩ := shape_five vs hlen
  simp only [List.isChain_cons_cons,List.isChain_singleton,and_true] at hchain
  obtain ⟨hab,hbc,hcd,hde⟩ := hchain
  have ac : a ≠ c := fun h ↦ (List.nodup_cons.mp hdup).1 (by simp [h])
  have bd : b ≠ d := fun h ↦ (List.nodup_cons.mp (List.nodup_cons.mp hdup).2).1 (by simp [h])
  have ce : c ≠ e :=
    fun h ↦ (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hdup).2).2).1 (by simp [h])
  have hbc' := old_after ac hab hbc
  have hcd' := old_after bd hbc hcd
  have hde' := old_after ce hcd hde
  rcases (sup_adj _ _ _ _).mp hab.1 with hold | hins
  · apply hs.1 ((hasDegreeMonotonePath_iff_list G (by decide)).mpr ⟨_,rfl,hdup,?_⟩)
    simpa only [List.isChain_cons_cons,List.isChain_singleton,and_true] using
      ⟨old hold hab,hbc',hcd',hde'⟩
  · obtain ⟨he,_⟩ := (SimpleGraph.edge_adj _ _ _ _).mp hins
    have hb : b = y ∨ b = z := he.elim (fun h ↦ .inr h.2) (fun h ↦ .inl h.2)
    have hc := leaf_neighbor hb hbc'.1
    subst c
    exact sink hcd

/-- A graph of order at least five with a leaf has maximum degree at least four. -/
theorem maximum_degree_ge_four_of_leaf (hs : IsDMSaturated G 5) (hn : 5 ≤ Fintype.card V)
    {y x : V} (hy : deg[G,y] = 1) (hx : ∀ t, deg[G,t] ≤ deg[G,x]) :
    4 ≤ deg[G,x] := by
  classical
  by_contra! h
  have hn4 : 4 ≤ Fintype.card V := by omega
  obtain ⟨w,hw⟩ := exists_high_degree hs hn4
  have hx3 := hw.trans (hx w)
  have hyx := leaf_adj_maximum hs hn4 hy hx
  have low (u : V) (hu : u ≠ x) : deg[G,u] ≤ 2 := by
    by_contra! h'
    have hmax := leaf_adj_maximum hs hn4 hy (show ∀ t, deg[G,t] ≤ deg[G,u] from
      fun t ↦ by have := hx t; omega)
    exact hu (exactly_one_neighbor hyx hmax (by omega))
  have all : (Set.univ : Set V) ⊆ insert x (G.neighborSet x) := by
    intro v _
    change v = x ∨ G.Adj x v
    by_contra! hh
    have hv2 := low v hh.1
    have hv1 := degree_positive_of_saturated hs hn4 v
    have hyne : v ≠ y := fun e ↦ hh.2 (e.symm ▸ hyx.symm)
    have hv : deg[G,v] = 2 := by
      by_contra hv
      exact hyne (leaf_unique_of_saturated hs hn4 (by omega) hy)
    obtain ⟨a,ha⟩ := (Set.ncard_pos (s := G.neighborSet v)).mp hv1
    change G.Adj v a at ha
    obtain ⟨b,hab,hvb⟩ := exists_second_neighbor (G := G) (v := v) (a := a) (by omega)
    have hax : a ≠ x := fun e ↦ hh.2 (e ▸ ha.symm)
    have hbx : b ≠ x := fun e ↦ hh.2 (e ▸ hvb.symm)
    have hdup : [a, v, b].Nodup := by simp [ha.symm.ne,hab,hvb.ne]
    exact no_low_degree_triple hs hn4 hdup ha.symm hvb (low a hax) hv2 (low b hbx)
  have hc := Set.ncard_le_ncard all
  rw [Set.ncard_univ,Nat.card_eq_fintype_card,Set.ncard_insert_of_notMem (by exact G.irrefl)] at hc
  omega

/-- A leaf cannot be adjacent to a vertex of degree two. -/
theorem no_leaf_to_degree_two (hs : IsDMSaturated G 5) (hn : 4 ≤ Fintype.card V)
    {y z : V} (hy : deg[G,y] = 1) (hz : deg[G,z] = 2) : ¬ G.Adj y z := by
  classical
  intro hyz
  obtain ⟨w,hw⟩ := exists_high_degree hs hn
  obtain ⟨x,_,hx⟩ := Finset.exists_max_image Finset.univ
    (fun v ↦ deg[G,v]) (show (Finset.univ : Finset V).Nonempty from ⟨w,Finset.mem_univ w⟩)
  have hx3 := hw.trans (hx w (Finset.mem_univ w))
  have he := exactly_one_neighbor hyz
    (leaf_adj_maximum hs hn hy (fun t ↦ hx t (Finset.mem_univ t))) (by omega)
  subst x
  omega

/-- The neighbor of a leaf cannot have a degree-two neighbor in a low pair. -/
theorem no_paired_neighbor_of_leaf_maximum (hs : IsDMSaturated G 5) (hn : 5 ≤ Fintype.card V)
    {y x v w : V} (hy : deg[G,y] = 1) (hx : ∀ t, deg[G,t] ≤ deg[G,x])
    (hxv : G.Adj x v) (hvw : G.Adj v w) (hv : deg[G,v] = 2) (hw : deg[G,w] = 2) : False := by
  classical
  have hn4 : 4 ≤ Fintype.card V := by omega
  have hx4 := maximum_degree_ge_four_of_leaf hs hn hy hx
  have hyx := leaf_adj_maximum hs hn4 hy hx
  have hxw : x ≠ w := fun e ↦ by subst w; omega
  have hyv : y ≠ v := fun e ↦ by subst v; omega
  have hyw : y ≠ w := fun e ↦ by subst w; omega
  have hn' := no_leaf_to_degree_two hs hn4 hy hv
  let H := G ⊔ SimpleGraph.edge y v
  have degH (t : V) : deg[H,t] = deg[G,t] + if t = y ∨ t = v then 1 else 0 :=
    degreeCount_insert G hyv hn' t
  have hy2 : deg[H,y] = 2 := by simp [degH,hy]
  have hv3 : deg[H,v] = 3 := by simp [degH,hv]
  have hw2 : deg[H,w] = 2 := by simp [degH,hyw.symm,hvw.ne.symm,hw]
  have hx' : deg[H,x] = deg[G,x] := by simp [degH,hyx.ne.symm,hxv.ne]
  have old : ∀ {i j}, G.Adj i j → DMStep H i j → DMStep G i j := by
    intro i j hij h
    refine ⟨hij,?_⟩
    by_contra hb
    obtain ⟨he,_,_,hg⟩ := new_degree_step G hyv hn' (Nat.lt_of_not_ge hb) h.2
    rcases he with rfl | rfl
    · have hi := exactly_one_neighbor hyx hij.symm (by omega)
      subst i
      omega
    · rcases exactly_two_neighbors hxv.symm hvw hxw (by omega) hij.symm with rfl | rfl <;> omega
  have no_incoming : ∀ {t}, ¬ DMStep H t y := by
    intro t h
    have hle := h.2
    rw [hy2] at hle
    rcases (sup_adj _ _ _ _).mp h.1 with hold | hins
    · have he := exactly_one_neighbor hyx hold.symm (by omega)
      subst t
      omega
    · rcases ((SimpleGraph.edge_adj _ _ _ _).mp hins).1 with ⟨_,he⟩ | ⟨rfl,_⟩
      · exact hyv he
      · omega
  have from_pair : ∀ {t}, DMStep H v t → t = x := by
    intro t h
    have hle := h.2
    rw [hv3] at hle
    rcases (sup_adj _ _ _ _).mp h.1 with hold | hins
    · rcases exactly_two_neighbors hxv.symm hvw hxw (by omega) hold with he | rfl
      · exact he
      · omega
    · exact (no_incoming (show DMStep H v y from
        (((SimpleGraph.edge_adj _ _ _ _).mp hins).1.elim
          (fun he ↦ (hyv he.1.symm).elim) (fun he ↦ he.2.symm ▸ h)))).elim
  have sink : ∀ {t}, ¬ DMStep H x t := by
    intro t h
    have hle := h.2
    rw [hx'] at hle
    by_cases hty : t = y
    · subst t; omega
    by_cases htv : t = v
    · subst t; omega
    simp only [degH,hty,htv,or_self,ite_false,Nat.add_zero] at hle
    have hy_t := leaf_adj_maximum hs hn4 hy (fun u ↦ (hx u).trans hle)
    exact h.1.ne.symm (exactly_one_neighbor hyx hy_t (by omega))
  have orient : ∀ {i j}, DMStep H i j → ¬ G.Adj i j → i = y ∧ j = v := by
    intro i j h hb
    rcases ((SimpleGraph.edge_adj _ _ _ _).mp (((sup_adj _ _ _ _).mp h.1).resolve_left hb)).1
      with he | ⟨rfl,rfl⟩
    · exact he
    · exact (no_incoming h).elim
  have after : ∀ {i j k}, DMStep H i j → DMStep H j k → DMStep G j k := by
    intro i j k h₁ h₂
    by_cases hold : G.Adj j k
    · exact old hold h₂
    · obtain ⟨rfl,_⟩ := orient h₂ hold
      exact (no_incoming h₁).elim
  obtain ⟨vs,hlen,hdup,hchain⟩ :=
    (hasDegreeMonotonePath_iff_list H (by decide)).mp (hs.2 y v hyv hn')
  obtain ⟨a,b,c,d,e,rfl⟩ := shape_five vs hlen
  simp only [List.isChain_cons_cons,List.isChain_singleton,and_true] at hchain
  obtain ⟨hab,hbc,hcd,hde⟩ := hchain
  by_cases hold : G.Adj a b
  · apply hs.1 ((hasDegreeMonotonePath_iff_list G (by decide)).mpr ⟨_,rfl,hdup,?_⟩)
    simpa only [List.isChain_cons_cons,List.isChain_singleton,and_true] using
      ⟨old hold hab,after hab hbc,after hbc hcd,after hcd hde⟩
  · obtain ⟨rfl,rfl⟩ := orient hab hold
    have he := from_pair hbc
    subst c
    exact sink hcd

end
end MathResearch.Research001















