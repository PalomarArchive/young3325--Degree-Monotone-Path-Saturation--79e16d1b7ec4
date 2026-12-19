module

public import MathResearch.Projects.Research001.LowDegreePaths
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! Incidence counts for the leaf, degree-two, and high parts of a saturated graph. -/

@[expose] public section
namespace MathResearch.Research001

open SimpleGraph
open scoped BigOperators
noncomputable section

variable {V : Type*} [Fintype V] (G : SimpleGraph V)
local notation "deg[" G "," v "]" => Set.ncard (SimpleGraph.neighborSet G v)

/-- The number of neighbors of a vertex in a designated part. -/
def degreeIn (s : Finset V) (v : V) : ℕ := by
  classical exact (s.filter (G.Adj v)).card

def leafPart : Finset V := by
  classical exact Finset.univ.filter fun v ↦ deg[G,v] = 1

def twoPart : Finset V := by
  classical exact Finset.univ.filter fun v ↦ deg[G,v] = 2

def highPart : Finset V := by
  classical exact Finset.univ.filter fun v ↦ 3 ≤ deg[G,v]

@[simp] theorem mem_leafPart {v : V} : v ∈ leafPart G ↔ deg[G,v] = 1 := by
  classical simp [leafPart]

@[simp] theorem mem_twoPart {v : V} : v ∈ twoPart G ↔ deg[G,v] = 2 := by
  classical simp [twoPart]

@[simp] theorem mem_highPart {v : V} : v ∈ highPart G ↔ 3 ≤ deg[G,v] := by
  classical simp [highPart]

private theorem sum_split_parts {M : Type*} [AddCommMonoid M]
    (hpos : ∀ v, 0 < deg[G,v]) (f : V → M) :
    (∑ v, f v) = (∑ v ∈ leafPart G, f v) +
      (∑ v ∈ twoPart G, f v) + (∑ v ∈ highPart G, f v) := by
  classical
  simp only [leafPart,twoPart,highPart,Finset.sum_filter,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  have hp := hpos v
  by_cases h₁ : deg[G,v] = 1
  · simp [h₁]
  by_cases h₂ : deg[G,v] = 2
  · simp [h₂]
  · have h₃ : 3 ≤ deg[G,v] := by omega
    simp only [h₁,h₂,h₃,ite_true,ite_false,add_zero,zero_add]

omit [Fintype V] in private theorem degreeIn_eq_sum (S : Finset V) (v : V) :
    degreeIn G S v = (by classical exact ∑ t ∈ S, if G.Adj v t then (1 : ℕ) else 0) := by
  classical simp [degreeIn]

private theorem degree_eq_degreeIn_univ (v : V) : deg[G,v] = degreeIn G Finset.univ v := by
  classical
  rw [Set.ncard_eq_toFinset_card]
  unfold degreeIn
  congr 1
  ext v'
  simp

theorem degree_split_parts (hpos : ∀ v, 0 < deg[G,v]) (v : V) :
    deg[G,v] = degreeIn G (leafPart G) v + degreeIn G (twoPart G) v +
      degreeIn G (highPart G) v := by
  classical
  rw [degree_eq_degreeIn_univ, degreeIn_eq_sum, degreeIn_eq_sum, degreeIn_eq_sum, degreeIn_eq_sum]
  exact sum_split_parts G hpos _

omit [Fintype V] in
/-- Counting the same incidences in the opposite orientation. -/
theorem sum_degreeIn_swap (S T : Finset V) :
    (∑ v ∈ S, degreeIn G T v) = ∑ v ∈ T, degreeIn G S v := by
  classical
  simp only [degreeIn_eq_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro w _
  rw [G.adj_comm v w]

omit [Fintype V] in private theorem degreeIn_eq_zero {S : Finset V} {v : V}
    (h : ∀ t ∈ S, ¬ G.Adj v t) : degreeIn G S v = 0 := by
  classical
  rw [degreeIn_eq_sum]
  exact Finset.sum_eq_zero fun t ht ↦ by simp [h t ht]

omit [Fintype V] in private theorem degreeIn_le_one {S : Finset V} {v : V}
    (h : ∀ a b, a ∈ S → b ∈ S → G.Adj v a → G.Adj v b → a = b) :
    degreeIn G S v ≤ 1 := by
  classical
  exact Finset.card_le_one.mpr fun a ha b hb ↦ h a b
    (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1
    (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2

theorem sum_degrees_eq_two_edgeCount : (∑ v, deg[G,v]) = 2 * edgeCount G := by
  classical
  simp only [SimpleGraph.ncard_neighborSet, edgeCount_eq_edgeFinset_card]
  exact G.sum_degrees_eq_twice_card_edges

variable {G}

/-- The high-low edge identities and the two degree budgets, in terms of ambient incidences. -/
theorem saturation_counting_identities (hs : IsDMSaturated G 5) (hn : 4 ≤ Fintype.card V) :
    let l := (leafPart G).card
    let t := (twoPart G).card
    let b := (highPart G).card
    let A := ∑ v ∈ highPart G, (deg[G,v] - 3)
    let a₂ := ∑ v ∈ twoPart G, degreeIn G (twoPart G) v
    let c₂ := ∑ v ∈ highPart G, degreeIn G (highPart G) v
    Fintype.card V = l + t + b ∧
    2 * edgeCount G + a₂ = 4 * t + c₂ + 2 * l ∧
    2 * edgeCount G = l + 2 * t + 3 * b + A ∧
    l ≤ 1 ∧ a₂ ≤ t ∧ b ≤ c₂ + 1 ∧
    (∀ x ∈ highPart G, b + degreeIn G (highPart G) x ≤ c₂ + 2) ∧
    (a₂ = t → ∀ v ∈ twoPart G, degreeIn G (twoPart G) v = 1) := by
  classical
  dsimp only
  have hpos := degree_positive_of_saturated hs hn
  have partition := sum_split_parts (M := ℕ) G hpos (fun _ ↦ 1)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] at partition
  have hleaf : (leafPart G).card ≤ 1 :=
    Finset.card_le_one.mpr fun _ ha _ hb ↦ leaf_unique_of_saturated hs hn
      (mem_leafPart G |>.mp ha) (mem_leafPart G |>.mp hb)
  have hds (v : V) := degree_split_parts G hpos v
  have hleaf_low (v : V) (hv : v ∈ leafPart G) : degreeIn G (twoPart G) v = 0 :=
    degreeIn_eq_zero G fun _ hu ↦ no_leaf_to_degree_two hs hn
      (mem_leafPart G |>.mp hv) (mem_twoPart G |>.mp hu)
  have hleaf_leaf (v : V) (hv : v ∈ leafPart G) : degreeIn G (leafPart G) v = 0 := by
    apply degreeIn_eq_zero G
    intro u hu ha
    exact ha.ne (leaf_unique_of_saturated hs hn (mem_leafPart G |>.mp hv)
      (mem_leafPart G |>.mp hu))
  have hl := sum_degreeIn_swap G (leafPart G) (highPart G)
  have hls : (∑ v ∈ leafPart G, degreeIn G (highPart G) v) = (leafPart G).card := by
    rw [Finset.card_eq_sum_ones (leafPart G)]
    apply Finset.sum_congr rfl
    intro v hv
    have h1 := (mem_leafPart G).mp hv
    have h := hds v
    rw [hleaf_leaf v hv, hleaf_low v hv] at h
    omega
  have hts : (∑ v ∈ twoPart G, degreeIn G (leafPart G) v) = 0 := by
    rw [sum_degreeIn_swap]
    exact Finset.sum_eq_zero hleaf_low
  have htl : (∑ v ∈ twoPart G, deg[G,v]) = 2 * (twoPart G).card := by
    rw [Nat.mul_comm]
    exact Finset.sum_const_nat (fun v hv ↦ (mem_twoPart G).mp hv)
  have hll : (∑ v ∈ leafPart G, deg[G,v]) = (leafPart G).card := by
    simpa using (Finset.sum_const_nat (fun v hv ↦ (mem_leafPart G).mp hv))
  have hhigh : (∑ v ∈ highPart G, deg[G,v]) =
      3 * (highPart G).card + ∑ v ∈ highPart G, (deg[G,v] - 3) := by
    have hconst : (∑ _ ∈ highPart G, (3 : ℕ)) = 3 * (highPart G).card := by
      simp [Nat.mul_comm]
    rw [← hconst, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v hv
    have := (mem_highPart G).mp hv
    omega
  have hsplit := sum_split_parts G hpos (fun v ↦ deg[G,v])
  rw [sum_degrees_eq_two_edgeCount, hll, htl] at hsplit
  have hcount2 : (∑ v ∈ twoPart G, deg[G,v]) = (∑ v ∈ twoPart G, degreeIn G (twoPart G) v) +
      (∑ v ∈ twoPart G, degreeIn G (highPart G) v) := by
    calc
      _ = ∑ v ∈ twoPart G, (degreeIn G (leafPart G) v + degreeIn G (twoPart G) v +
        degreeIn G (highPart G) v) := Finset.sum_congr rfl (fun v _ ↦ hds v)
      _ = _ := by simp only [Finset.sum_add_distrib, hts, zero_add]
  have hcountH : (∑ v ∈ highPart G, deg[G,v]) =
      (leafPart G).card + (∑ v ∈ twoPart G, degreeIn G (highPart G) v) +
      (∑ v ∈ highPart G, degreeIn G (highPart G) v) := by
    calc
      _ = ∑ v ∈ highPart G, (degreeIn G (leafPart G) v + degreeIn G (twoPart G) v +
        degreeIn G (highPart G) v) := Finset.sum_congr rfl (fun v _ ↦ hds v)
      _ = _ := by simp only [Finset.sum_add_distrib, ← hl, hls,
        sum_degreeIn_swap G (highPart G) (twoPart G)]
  have low_le_one : ∀ v ∈ twoPart G, degreeIn G (twoPart G) v ≤ 1 := by
    intro v hv
    apply degreeIn_le_one G
    intro a b ha hb hva hvb
    by_contra hab
    have hdup : [a, v, b].Nodup := by simp [hva.ne.symm,hab,hvb.ne]
    exact no_low_degree_triple hs hn hdup hva.symm hvb
      (by have := (mem_twoPart G).mp ha; omega)
      (by have := (mem_twoPart G).mp hv; omega)
      (by have := (mem_twoPart G).mp hb; omega)
  have hlownumber : (∑ v ∈ twoPart G, degreeIn G (twoPart G) v) ≤ (twoPart G).card := by
    rw [Finset.card_eq_sum_ones (twoPart G)]
    exact Finset.sum_le_sum low_le_one
  have tightLow (h : (∑ v ∈ twoPart G, degreeIn G (twoPart G) v) = (twoPart G).card)
      (v : V) (hv : v ∈ twoPart G) : degreeIn G (twoPart G) v = 1 := by
    by_contra! hbad
    have hlt : (∑ v ∈ twoPart G, degreeIn G (twoPart G) v) < (twoPart G).card := by
      rw [Finset.card_eq_sum_ones (twoPart G)]
      exact Finset.sum_lt_sum low_le_one ⟨v,hv,by have := low_le_one v hv; omega⟩
    omega
  let Z := (highPart G).filter fun v ↦ degreeIn G (highPart G) v = 0
  have hZ v (hv : v ∈ Z) : ∀ u, G.Adj v u → deg[G,u] ≤ 2 := by
    intro u hu
    by_contra! h
    have hm : u ∈ (highPart G).filter (G.Adj v) := Finset.mem_filter.mpr
      ⟨(mem_highPart G).mpr (by omega),hu⟩
    have he := (Finset.mem_filter.mp hv).2
    have hp := Finset.card_pos.mpr ⟨u,hm⟩
    change 0 < degreeIn G (highPart G) v at hp
    omega
  have hzcard : Z.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy ↦
    high_core_isolate_unique hs hn (mem_highPart G |>.mp (Finset.mem_filter.mp hx).1)
      (mem_highPart G |>.mp (Finset.mem_filter.mp hy).1) (hZ x hx) (hZ y hy)
  let nz := (highPart G).filter fun v ↦ degreeIn G (highPart G) v ≠ 0
  have hpartition : Z.card + nz.card = (highPart G).card :=
    Finset.card_filter_add_card_filter_not (s := highPart G) (fun v ↦ degreeIn G (highPart G) v = 0)
  have hle (v : V) (hv : v ∈ nz) : 1 ≤ degreeIn G (highPart G) v := by
    have h := (Finset.mem_filter.mp hv).2
    omega
  have hsum : (∑ v ∈ nz, degreeIn G (highPart G) v) =
      ∑ v ∈ highPart G, degreeIn G (highPart G) v := by
    simp only [nz,Finset.sum_filter]
    exact Finset.sum_congr rfl fun v _ ↦ by split <;> omega
  have hcard_le : nz.card ≤ ∑ v ∈ highPart G, degreeIn G (highPart G) v := by
    rw [← hsum,Finset.card_eq_sum_ones nz]
    exact Finset.sum_le_sum hle
  have hHbound : (highPart G).card ≤ (∑ v ∈ highPart G, degreeIn G (highPart G) v) + 1 := by
    omega
  have hpoint (x : V) (hx : x ∈ highPart G) :
      (highPart G).card + degreeIn G (highPart G) x ≤
        (∑ v ∈ highPart G, degreeIn G (highPart G) v) + 2 := by
    by_cases hz : degreeIn G (highPart G) x = 0
    · omega
    have hxnz : x ∈ nz := Finset.mem_filter.mpr ⟨hx,hz⟩
    have hle' : (nz.erase x).card ≤ ∑ v ∈ nz.erase x, degreeIn G (highPart G) v := by
      rw [Finset.card_eq_sum_ones (nz.erase x)]
      exact Finset.sum_le_sum fun v hv ↦ hle v (Finset.mem_of_mem_erase hv)
    have hcs := Finset.card_erase_add_one hxnz
    have hss := Finset.sum_erase_add nz (degreeIn G (highPart G)) hxnz
    omega
  exact ⟨partition, by omega, by omega, hleaf, hlownumber, hHbound, hpoint, tightLow⟩

/-- With a leaf, the low and high incidence bounds cannot both be tight. -/
theorem tight_incidence_impossible_of_leaf (hs : IsDMSaturated G 5) (hn : 5 ≤ Fintype.card V)
    {y : V} (hy : deg[G,y] = 1)
    (hloEq : (∑ v ∈ twoPart G, degreeIn G (twoPart G) v) = (twoPart G).card)
    (hhiEq : (highPart G).card = (∑ v ∈ highPart G, degreeIn G (highPart G) v) + 1) : False := by
  classical
  have hn4 : 4 ≤ Fintype.card V := by omega
  obtain ⟨_,_,_,hleaf,_,_,hpoint,htight⟩ := saturation_counting_identities hs hn4
  obtain ⟨x,_,hx⟩ := Finset.exists_max_image Finset.univ
    (fun v ↦ deg[G,v]) (show (Finset.univ : Finset V).Nonempty from ⟨y,Finset.mem_univ y⟩)
  have hxmax t := hx t (Finset.mem_univ t)
  have hx4 := maximum_degree_ge_four_of_leaf hs hn hy hxmax
  have hxmem := (mem_highPart G).mpr (show 3 ≤ deg[G,x] by omega)
  have hhighx := hpoint x hxmem
  have hlowx : degreeIn G (twoPart G) x = 0 := by
    apply degreeIn_eq_zero G
    intro v hv hxv
    have h := htight hloEq v hv
    change ((twoPart G).filter (G.Adj v)).card = 1 at h
    obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0 < ((twoPart G).filter (G.Adj v)).card by omega)
    obtain ⟨hw',hvw⟩ := Finset.mem_filter.mp hw
    exact no_paired_neighbor_of_leaf_maximum hs hn hy hxmax hxv hvw
      ((mem_twoPart G).mp hv) ((mem_twoPart G).mp hw')
  have hleafx : degreeIn G (leafPart G) x ≤ 1 :=
    (Finset.card_filter_le _ _).trans hleaf
  have hd := degree_split_parts G (degree_positive_of_saturated hs hn4) x
  omega

/-- At the low edge threshold the leaf case would force every degree-two vertex
to be paired and every high vertex to have at most one high neighbor. -/
theorem residue_two_base_lower {m : ℕ} (hm : 1 ≤ m) (G : SimpleGraph (Fin (6 * m + 2)))
    (hs : IsDMSaturated G 5) : 7 * m + 3 ≤ edgeCount G := by
  classical
  have hn : 5 ≤ Fintype.card (Fin (6 * m + 2)) := by simp; omega
  have hn4 : 4 ≤ Fintype.card (Fin (6 * m + 2)) := by omega
  obtain ⟨hpart,hedge,hdeg,hleaf,hlow,hhi,_,_⟩ := saturation_counting_identities hs hn4
  rw [Fintype.card_fin] at hpart
  by_contra! hsmall
  have hl : (leafPart G).card = 1 := by omega
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < (leafPart G).card by omega)
  have hy1 := (mem_leafPart G).mp hy
  obtain ⟨x,_,hx⟩ := Finset.exists_max_image Finset.univ
    (fun v ↦ deg[G,v]) (show (Finset.univ : Finset (Fin (6 * m + 2))).Nonempty from
      ⟨y,Finset.mem_univ y⟩)
  have hxmax t := hx t (Finset.mem_univ t)
  have hx4 := maximum_degree_ge_four_of_leaf hs hn hy1 hxmax
  have hxmem := (mem_highPart G).mpr (show 3 ≤ deg[G,x] by omega)
  have hA : deg[G,x] - 3 ≤ ∑ v ∈ highPart G, (deg[G,v] - 3) :=
    Finset.single_le_sum (f := fun v ↦ deg[G,v] - 3) (fun _ _ ↦ Nat.zero_le _) hxmem
  have hloEq : (∑ v ∈ twoPart G, degreeIn G (twoPart G) v) = (twoPart G).card := by omega
  have hhiEq : (highPart G).card = (∑ v ∈ highPart G, degreeIn G (highPart G) v) + 1 := by
    omega
  exact tight_incidence_impossible_of_leaf hs hn hy1 hloEq hhiEq

omit [Fintype V] in
/-- Twice-counted internal incidences have even total. -/
theorem even_internal_incidences [Finite V] (G : SimpleGraph V) (S : Finset V) :
    Even (∑ v ∈ S, degreeIn G S v) := by
  classical
  letI := Fintype.ofFinite V
  let H : SimpleGraph V :=
    { Adj := fun a b ↦ a ∈ S ∧ b ∈ S ∧ G.Adj a b
      symm := ⟨fun _ _ h ↦ ⟨h.2.1,h.1,h.2.2.symm⟩⟩
      loopless := ⟨fun _ h ↦ G.irrefl h.2.2⟩ }
  have hs (v : V) : deg[H,v] = if v ∈ S then degreeIn G S v else 0 := by
    by_cases hv : v ∈ S
    · simp only [hv,ite_true]
      rw [Set.ncard_eq_toFinset_card]
      unfold degreeIn
      congr 1
      ext u
      simp [H,hv,mem_neighborSet]
    · simp only [hv,ite_false]
      rw [Set.ncard_eq_zero]
      ext u
      simp [H,hv,mem_neighborSet]
  have hh := sum_degrees_eq_two_edgeCount H
  simp only [hs,← Finset.sum_filter] at hh
  have hfilter : (Finset.univ.filter fun v ↦ v ∈ S) = S := by ext; simp
  rw [hfilter] at hh
  exact ⟨edgeCount H,by omega⟩

/-- The exact offset-three budgets and singleton parity, derived from graph incidences. -/
theorem offset_three_incidence_budget {m : ℕ} (hm : 1 ≤ m) (G : SimpleGraph (Fin (6 * m + 2)))
    (hs : IsDMSaturated G 5) (he : edgeCount G = 7 * m + 3) :
    let l := (leafPart G).card
    let t := (twoPart G).card
    let b := (highPart G).card
    let A := ∑ v ∈ highPart G, (deg[G,v] - 3)
    let U := t - ∑ v ∈ twoPart G, degreeIn G (twoPart G) v
    let W := (∑ v ∈ highPart G, degreeIn G (highPart G) v) + 1 - b
    b + A = 2 * m + 2 + l ∧ 2 * A + U + W = 5 + 3 * l ∧
    U % 2 = A % 2 ∧ l ≤ 1 := by
  dsimp only
  have hn : 4 ≤ Fintype.card (Fin (6 * m + 2)) := by simp; omega
  obtain ⟨hp,h₁,h₂,hl,hu,hw,_,_⟩ := saturation_counting_identities hs hn
  rw [Fintype.card_fin] at hp
  obtain ⟨k,hk⟩ := even_internal_incidences G (twoPart G)
  exact ⟨by omega,by omega,by omega,hl⟩

/-- The leaf profile with high-degree excess four cannot realize the offset-three budget. -/
theorem exclude_offset_three_leaf_excess_four {m : ℕ} (hm : 1 ≤ m)
    (G : SimpleGraph (Fin (6 * m + 2))) (hs : IsDMSaturated G 5) (he : edgeCount G = 7 * m + 3)
    {y : Fin (6 * m + 2)} (hy : deg[G,y] = 1)
    (hA : (∑ v ∈ highPart G, (deg[G,v] - 3)) = 4) : False := by
  classical
  have hn : 5 ≤ Fintype.card (Fin (6 * m + 2)) := by simp; omega
  obtain ⟨_,hb,_,hl⟩ := offset_three_incidence_budget hm G hs he
  have hpos : 0 < (leafPart G).card := Finset.card_pos.mpr ⟨y,(mem_leafPart G).mpr hy⟩
  obtain ⟨_,_,_,_,ht,hh,_,_⟩ := saturation_counting_identities hs (by omega)
  exact tight_incidence_impossible_of_leaf hs hn hy (by omega) (by omega)

end
end MathResearch.Research001








