module

public import MathResearch.Projects.Research001.InsertionObstructions

/-! Finite witness tables for the six- and eight-vertex construction blocks. -/

@[expose] public section

namespace MathResearch.Research001

open SimpleGraph

def blockGraph {n : ℕ} (edges : List (Fin n × Fin n)) : SimpleGraph (Fin n) where
  Adj a b := a ≠ b ∧ ((a,b) ∈ edges ∨ (b,a) ∈ edges)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance {n : ℕ} (edges : List (Fin n × Fin n)) : DecidableRel (blockGraph edges).Adj :=
  fun a b ↦ inferInstanceAs (Decidable (a ≠ b ∧ ((a,b) ∈ edges ∨ (b,a) ∈ edges)))

def sixEdges : List (Fin 6 × Fin 6) := [(0,1),(1,2),(2,3),(3,4),(4,5),(0,5),(0,3)]

def eightEdges : List (Fin 8 × Fin 8) :=
  [(0,4),(0,6),(1,4),(1,6),(2,5),(2,6),(3,5),(3,7),(4,7),(5,7),(6,7)]

def sixBlock : SimpleGraph (Fin 6) := blockGraph sixEdges
def eightBlock : SimpleGraph (Fin 8) := blockGraph eightEdges

theorem blockGraph_insert {n : ℕ} (edges : List (Fin n × Fin n)) (x y : Fin n) :
    blockGraph ((x,y) :: edges) = blockGraph edges ⊔ SimpleGraph.edge x y := by
  ext a b
  simp only [blockGraph, List.mem_cons, Prod.mk.injEq, sup_adj, SimpleGraph.edge_adj]
  grind

instance : DecidableRel sixBlock.Adj := inferInstanceAs (DecidableRel (blockGraph _).Adj)
instance : DecidableRel eightBlock.Adj := inferInstanceAs (DecidableRel (blockGraph _).Adj)

def ListedPath {n : ℕ} (G : SimpleGraph (Fin n)) (labels : Fin n → ℕ)
    (k : ℕ) (path : List (Fin n)) : Prop :=
  path.length = k ∧ path.Nodup ∧ path.IsChain (fun a b ↦ G.Adj a b ∧ labels a ≤ labels b)

instance {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (labels : Fin n → ℕ)
    (k : ℕ) (path : List (Fin n)) : Decidable (ListedPath G labels k path) := by
  unfold ListedPath
  infer_instance

theorem listedPath_iff_dmList {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (path : List (Fin n)) : ListedPath G (fun v ↦ G.degree v) k path ↔
    path.length = k ∧ path.Nodup ∧ path.IsChain (DMStep G) := by
  change _ ↔ path.length = k ∧ path.Nodup ∧ path.IsChain
    (fun a b ↦ G.Adj a b ∧ (G.neighborSet a).ncard ≤ (G.neighborSet b).ncard)
  simp only [ListedPath, SimpleGraph.ncard_neighborSet]

def lookupPath {n : ℕ} (rows : List ((Fin n × Fin n) × List (Fin n)))
    (x y : Fin n) : List (Fin n) :=
  ((rows.find? (fun r ↦ r.1 == (x,y) || r.1 == (y,x))).map Prod.snd).getD []

def sixInsertionRows : List ((Fin 6 × Fin 6) × List (Fin 6)) :=
  [((0,2),[5,4,3,2,0]), ((0,4),[1,2,3,4,0]), ((1,3),[4,5,0,1,3]),
   ((1,4),[2,1,0,3,4]), ((1,5),[2,1,5,0,3]), ((2,4),[1,0,3,2,4]),
   ((2,5),[1,0,3,2,5]), ((3,5),[2,1,0,5,3])]

def eightInsertionRows : List ((Fin 8 × Fin 8) × List (Fin 8)) :=
  [((0,1),[0,1,4,7,6]), ((0,2),[0,2,5,7,6]), ((0,3),[0,3,5,7,6]),
   ((0,5),[1,4,0,5,7]), ((0,7),[1,4,0,6,7]), ((1,2),[0,4,1,2,5]),
   ((1,3),[0,4,1,3,5]), ((1,5),[0,4,1,5,7]), ((1,7),[0,4,1,6,7]),
   ((2,3),[2,3,5,7,6]), ((2,4),[3,5,2,4,7]), ((2,7),[3,5,2,6,7]),
   ((3,4),[2,5,3,4,7]), ((3,6),[2,5,3,7,6]), ((4,5),[0,4,5,7,6]),
   ((4,6),[2,5,7,4,6]), ((5,6),[0,4,7,5,6])]

def raisedLabel {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v x : Fin n) : ℕ :=
  G.degree x + if x = v then 1 else 0

def sixEndingPath (v : Fin 6) : List (Fin 6) :=
  ([[1,2,3,0], [2,3,0,1], [1,0,3,2], [2,1,0,3], [1,0,3,4], [2,1,0,5]] :
    List (List (Fin 6)))[v.val]?.getD []

def eightRaisedPath (v : Fin 8) : List (Fin 8) :=
  ([[1,4,0,6,7], [0,4,1,6,7], [3,5,2,6,7], [2,5,3,7,6]] :
    List (List (Fin 8)))[v.val]?.getD []

theorem six_ending_path : ∀ v, ListedPath sixBlock (raisedLabel sixBlock v) 4 (sixEndingPath v) ∧
    (sixEndingPath v).getLast? = some v := by decide

theorem eight_raised_path : ∀ v, eightBlock.degree v = 2 →
    ListedPath eightBlock (raisedLabel eightBlock v) 5 (eightRaisedPath v) := by decide

theorem six_insertion_paths : ∀ x y, x ≠ y → ¬ sixBlock.Adj x y →
    ListedPath (blockGraph ((x,y) :: sixEdges))
      (fun v ↦ (blockGraph ((x,y) :: sixEdges)).degree v) 5 (lookupPath sixInsertionRows x y) := by decide

theorem eight_insertion_paths : ∀ x y, x ≠ y → ¬ eightBlock.Adj x y →
    ListedPath (blockGraph ((x,y) :: eightEdges))
      (fun v ↦ (blockGraph ((x,y) :: eightEdges)).degree v) 5 (lookupPath eightInsertionRows x y) := by decide

theorem six_block_size : edgeCount sixBlock = 7 := by
  rw [edgeCount_eq_edgeFinset_card]
  decide

theorem eight_block_size : edgeCount eightBlock = 11 := by
  rw [edgeCount_eq_edgeFinset_card]
  decide

theorem six_degree_range : ∀ v, 2 ≤ sixBlock.degree v ∧ sixBlock.degree v ≤ 3 := by decide

theorem eight_min_degree : ∀ v, 2 ≤ eightBlock.degree v := by decide

private theorem free_of_five_test {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h : ∀ a b c d e, ¬ ListedPath G (fun v ↦ G.degree v) 5 [a,b,c,d,e]) :
    ¬ HasDegreeMonotonePath G 5 := by
  intro hm
  obtain ⟨vs, hlen, hn, hc⟩ := (hasDegreeMonotonePath_iff_list G (by decide)).mp hm
  obtain ⟨a,b,c,d,e,rfl⟩ := shape_five vs hlen
  exact h a b c d e ((listedPath_iff_dmList G _).mpr ⟨rfl,hn,hc⟩)

theorem six_block_free : ¬ HasDegreeMonotonePath sixBlock 5 := by
  apply free_of_five_test
  decide

theorem eight_block_free : ¬ HasDegreeMonotonePath eightBlock 5 := by
  apply free_of_five_test
  decide

theorem six_block_saturated : IsDMSaturated sixBlock 5 := by
  refine ⟨six_block_free, fun x y hxy hn ↦ (hasDegreeMonotonePath_iff_list _ (by decide)).mpr ?_⟩
  have h := (listedPath_iff_dmList _ _).mp (six_insertion_paths x y hxy hn)
  exact ⟨_, (blockGraph_insert sixEdges x y) ▸ h⟩

theorem eight_block_saturated : IsDMSaturated eightBlock 5 := by
  refine ⟨eight_block_free, fun x y hxy hn ↦ (hasDegreeMonotonePath_iff_list _ (by decide)).mpr ?_⟩
  have h := (listedPath_iff_dmList _ _).mp (eight_insertion_paths x y hxy hn)
  exact ⟨_, (blockGraph_insert eightEdges x y) ▸ h⟩

end MathResearch.Research001
