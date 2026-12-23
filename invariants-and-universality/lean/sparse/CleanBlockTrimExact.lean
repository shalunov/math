module
public import DeletingArtificialLeavesExact

@[expose] public section
open scoped Cardinal Classical
open SimpleGraph SimpleGraph.Walk
universe u
namespace IU.Root.BlockIncidence.AdjoinedLeaves
open OrdinaryBlocks InternalSparse.SparseConnector
noncomputable section
variable {V : Type u} {G K : SimpleGraph V}
variable (s : Set V)

theorem outside_bridge_support (hs : LeafOutside (G:=G) s)
    (hG : K ≤ G) (hK : Nonseparable K) {x y : V} (hx : x ∉ s) (hxy : K.Adj x y) :
    K.support ⊆ {x,y} := by
  intro z hz
  by_cases hzx : z = x
  · simp [hzx]
  by_cases hzy : z = y
  · simp [hzy]
  have h := hK.deletion hxy.left_mem_support hz hxy.ne hzy
  obtain ⟨p⟩ := h
  cases p with
  | nil => exact (hzx rfl).elim
  | cons hd p =>
    have he := hs x hx (hG hxy) (hG hd.1)
    exact (hd.2.2 he.symm).elim

def incl : s ↪ V := ⟨Subtype.val,Subtype.val_injective⟩

theorem mapped_support (B : SimpleGraph s) :
    (B.map (incl s)).support ⊆ s := by
  rintro x ⟨y,h⟩
  obtain ⟨z,_,_,rfl,_⟩ := (SimpleGraph.map_adj (incl s) _ _ _).mp h
  exact z.property

theorem map_mem_adj_iff (B : SimpleGraph s) (u v : s) :
    (B.map (incl s)).Adj u.val v.val ↔ B.Adj u v := by
  exact (SimpleGraph.map_adj (incl s) _ _ _).trans
    ⟨fun ⟨x,y,he,hx,hy⟩ => (Subtype.ext hx) ▸ (Subtype.ext hy) ▸ he,
      fun h => ⟨u,v,h,rfl,rfl⟩⟩

theorem maximal_from_core (hs : LeafOutside (G:=G) s)
    (B : SimpleGraph s) (hB : IsMaximalBlock (G.induce s) B) :
    IsMaximalBlock G (B.map (incl s)) := by
  have hBG : B.map (incl s) ≤ G := by
    intro x y h
    obtain ⟨u,v,hh,rfl,rfl⟩ := (SimpleGraph.map_adj (incl s) _ _ _).mp h
    exact hB.1 hh
  have hBN := InternalSparse.SplitCompletion.nonseparable_map (incl s) hB.2.1
  refine ⟨hBG,hBN,?_⟩
  intro U hUG hBU hUN
  have hC : U.support ⊆ s := by
    intro x hx
    by_contra hX
    obtain ⟨y,hy⟩ := hx
    have hBound := outside_bridge_support s hs hUG hUN hX hy
    obtain ⟨u,v,h⟩ := hBN.hasEdge
    have hu := mapped_support s B h.left_mem_support
    have hv := mapped_support s B h.right_mem_support
    have heu := hBound (hBU h).left_mem_support
    have hev := hBound (hBU h).right_mem_support
    have hu' : u = y := (Set.mem_insert_iff.mp heu).resolve_left (fun he => hX (he ▸ hu))
    have hv' : v = y := (Set.mem_insert_iff.mp hev).resolve_left (fun he => hX (he ▸ hv))
    exact h.ne (hu'.trans hv'.symm)
  have h : U.induce s ≤ B := hB.2.2 _
    (by intro x y h; exact hUG h) (by intro x y h; exact hBU ((map_mem_adj_iff s B x y).mpr h))
    (nonseparable_induce_of_support_subset hC hUN)
  intro x y he
  exact (map_mem_adj_iff s B ⟨x,hC he.left_mem_support⟩ ⟨y,hC he.right_mem_support⟩).mpr (h he)

theorem maximal_to_core (B : SimpleGraph s) (hB : IsMaximalBlock G (B.map (incl s))) :
    IsMaximalBlock (G.induce s) B := by
  refine ⟨fun {_ _} h => hB.1 ((map_mem_adj_iff s B _ _).mpr h),?_,?_⟩
  · let hI : (B.map (incl s)).induce s ≃g B :=
      { toEquiv := Equiv.refl s,
        map_rel_iff' := fun {x y} => (map_mem_adj_iff s B x y).symm }
    exact nonseparable_iso hI (nonseparable_induce_of_support_subset (mapped_support s B) hB.2.1)
  · intro U hU hBU hN
    have hUG : U.map (incl s) ≤ G := by
      intro x y h
      obtain ⟨u,v,hh,rfl,rfl⟩ := (SimpleGraph.map_adj (incl s) _ _ _).mp h
      exact hU hh
    have hBU' : B.map (incl s) ≤ U.map (incl s) := by
      intro x y h
      obtain ⟨u,v,hh,rfl,rfl⟩ := (SimpleGraph.map_adj (incl s) _ _ _).mp h
      exact (map_mem_adj_iff s U u v).mpr (hBU hh)
    have h := hB.2.2 _ hUG hBU' (InternalSparse.SplitCompletion.nonseparable_map (incl s) hN)
    intro x y hh
    exact (map_mem_adj_iff s B _ _).mp (h ((map_mem_adj_iff s U _ _).mpr hh))

#print axioms maximal_from_core
#print axioms maximal_to_core
end
end IU.Root.BlockIncidence.AdjoinedLeaves
