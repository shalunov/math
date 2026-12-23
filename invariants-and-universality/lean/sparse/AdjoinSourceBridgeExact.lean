module
public import CleanBlockTrimExact
public import LegalBankAssemblyExact
public import VariableCellConesExact

@[expose] public section
open scoped Cardinal Classical
open SimpleGraph SimpleGraph.Walk
universe u
namespace IU.Root.BlockIncidence.ArtificialSource
open OrdinaryBlocks MenuNormalization AdjoinedLeaves
open InternalSparse.SparseConnector PacketCut MenuCut ActualVariableCut
noncomputable section
variable {V : Type u} (G : SimpleGraph V) (r : V)

def graph : SimpleGraph (Option V) where
  Adj
    | some x, some y => G.Adj x y
    | none, some y | some y, none => y = r
    | none, none => False
  symm.symm := by rintro (x|x) (y|y) <;> intro h <;> first | exact h | exact h.symm
  loopless.irrefl := by rintro (x|x) h; exact h; exact h.ne rfl

def old : V ↪ Option V := ⟨some,fun _ _ h => Option.some.inj h⟩
def oldIn : G ↪g graph G r := ⟨old,Iff.rfl⟩
def kept : Set (Option V) := Set.range (old (V:=V))

theorem leafOutside : LeafOutside (G:=graph G r) (kept (V:=V)) := by
  rintro (x|x) hx (y|y) (z|z) hy hz
  · exact hy.elim
  · exact hy.elim
  · exact hz.elim
  · exact congrArg some ((show y = r from hy).trans ((show z = r from hz).symm))
  all_goals exact (hx ⟨x,rfl⟩).elim

theorem new_leaf_degree : valency (graph G r) none = 1 := by
  have he : (graph G r).neighborSet none = {some r} := by
    ext x
    rcases x with (_|x)
    · exact ⟨False.elim,fun h => by have hh := Set.mem_singleton_iff.mp h; cases hh⟩
    · exact ⟨congrArg some,Option.some.inj⟩
  rw [valency,he,Cardinal.mk_singleton]

theorem old_degree_ge (x : V) :
    valency G x ≤ valency (graph G r) (some x) :=
  Cardinal.mk_le_of_injective ((oldIn G r).mapNeighborSet x).injective

theorem old_degree_le_plus_one (x : V) :
    valency (graph G r) (some x) ≤ valency G x + 1 := by
  let f (z : (graph G r).neighborSet (some x)) : G.neighborSet x ⊕ ULift.{u} Unit :=
    match z with
    | ⟨none,_⟩ => .inr ⟨()⟩
    | ⟨some y,h⟩ => .inl ⟨y,h⟩
  have hf : Function.Injective f := by
    rintro ⟨(u|u),hu⟩ ⟨(v|v),hv⟩ h
    · rfl
    · cases h
    · cases h
    · exact Subtype.ext (congrArg some (congrArg Subtype.val (Sum.inl.inj h)))
  simpa only [valency,Cardinal.mk_sum,Cardinal.lift_id,Cardinal.mk_uLift,Cardinal.mk_unit,Cardinal.lift_one]
    using (Cardinal.mk_le_of_injective hf)

theorem artificial_cap {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hCap : ∀ x, valency G x < κ) (x : Option V) :
    valency (graph G r) x < κ := by
  rcases x with (_|x)
  · rw [new_leaf_degree G r]
    exact Cardinal.one_lt_aleph0.trans_le hκ
  · exact (old_degree_le_plus_one G r x).trans_lt
      (Cardinal.add_lt_of_lt hκ (hCap x) (Cardinal.one_lt_aleph0.trans_le hκ))

theorem graph_conn (hG : G.Preconnected) : (graph G r).Preconnected := by
  have h (x : Option V) : (graph G r).Reachable (some r) x := by
    cases x with
    | none => exact (show (graph G r).Adj (some r) none from rfl).reachable
    | some x => exact (hG r x).map (oldIn G r).toHom
  exact fun x y => (h x).symm.trans (h y)

abbrev sys := OrdinaryBlocks.system (graph G r)

theorem inc_conn (hG : G.Preconnected) : (sys G r).incidence.Preconnected :=
  WitnessDecoder.incidence_preconnected (sys G r)
    ((system_graph (graph G r)).symm ▸ graph_conn G r hG)
    (fun b => by obtain ⟨x,y,hx,hy,h⟩ := tag_two_points (graph G r) b; exact ⟨x,hx⟩)

def leafEdge : (graph G r).edgeSet := ⟨s(none,some r),rfl⟩
def leafTag : Tag (graph G r) := tag (graph G r) (leafEdge G r)

theorem leaf_root_mem : none ∈ (sys G r).members (leafTag G r) :=
  ⟨some r,⟨rfl,rfl⟩⟩

theorem leaf_tag_unique (t : Tag (graph G r)) (h : none ∈ (sys G r).members t) : t = leafTag G r := by
  obtain ⟨y,⟨hy,ht⟩⟩ := h
  rcases y with (_|y)
  · exact hy.elim
  · change y = r at hy
    subst y
    exact ht.symm

theorem leaf_support : (sys G r).members (leafTag G r) = {none,some r} := by
  apply le_antisymm
  · exact outside_bridge_support (kept (V:=V)) (leafOutside G r)
      (piece_le _ _) (piece_nonseparable _ _) (by rintro ⟨x,hx⟩; cases hx)
      (show (piece (graph G r) (leafTag G r)).Adj none (some r) from ⟨rfl,rfl⟩)
  · rintro x hx
    rcases Set.mem_insert_iff.mp hx with rfl|hx
    · exact leaf_root_mem G r
    · rw [Set.mem_singleton_iff.mp hx]
      exact ⟨none,(show (piece (graph G r) (leafTag G r)).Adj none (some r) from ⟨rfl,rfl⟩).symm⟩

theorem leaf_size : Cardinal.mk ((sys G r).members (leafTag G r)) = 2 := by
  rw [leaf_support]
  rw [Cardinal.mk_insert (by simp),Cardinal.mk_singleton,one_add_one_eq_two]

def bridge (hG : G.Preconnected) : VariableSourcePacket.RootBridge (sys G r) none (inc_conn G r hG) where
  first := leafTag G r
  forward := by
    rcases full_root_edge_direction (sys G r).incidence (.inl none) (inc_conn G r hG)
      (incidence_cycleFree (graph G r)) ((sys G r).pointPiece (leaf_root_mem G r)) with h|h
    · exact h
    · exact (VariableSourcePacket.root_no_predecessor (sys G r) none
        (inc_conn G r hG) (incidence_cycleFree (graph G r)) ⟨_,h⟩).elim
  unique := leaf_tag_unique G r
  size := leaf_size G r
  degree := (congrArg (fun H => valency H none) (system_graph (graph G r))).trans (new_leaf_degree G r)

theorem source_shape {P : Palette.{u}} {m : Cardinal.{u}} (h₂ : 2 ≤ m)
    (hShape : Shape G P m) : Shape (graph G r) P m := by
  intro K hK
  by_cases hN : none ∈ K.support
  · have he := (maximal_iff_piece (graph G r) K).mp hK
    obtain ⟨t,ht⟩ := he
    have hR : none ∈ (sys G r).members t := by
      change none ∈ (piece (graph G r) t).support
      rwa [← ht]
    have hb : t = leafTag G r := leaf_tag_unique G r t hR
    rw [ht,hb]
    have hS := leaf_size G r
    refine ⟨P.bridges (piece_nonseparable _ _) hS.le,fun _ => hS.trans_le h₂,
      fun x _ => ⟨hS.trans_le (h₂.trans (le_max_left _ _)),?_⟩⟩
    intro hd
    have hD : valency (piece (graph G r) (leafTag G r)) x ≤ 2 :=
      (Cardinal.mk_le_mk_of_subset (fun _ (h : (piece (graph G r) (leafTag G r)).Adj _ _) =>
        h.right_mem_support)).trans_eq hS
    exact hD.trans_lt (h₂.trans_lt hd)
  · have hC : K.support ⊆ Set.range (old (V:=V)) := by
      rintro (x|x) hx
      · exact (hN hx).elim
      · exact ⟨x,rfl⟩
    let A := K.comap (old (V:=V))
    have hMap : A.map (old (V:=V)) = K := map_eq_of_support_range _ hC
    have hAM : IsMaximalBlock G A := by
      refine ⟨fun {_ _} h => hK.1 h,nonseparable_comap_of_support_range _ hC hK.2.1,?_⟩
      intro L hL hAL hLN
      have hmL : L.map (old (V:=V)) ≤ graph G r := by
        intro x y h
        obtain ⟨x,y,hh,rfl,rfl⟩ := (map_adj (old (V:=V)) _ _ _).mp h
        exact hL hh
      have hmAL : K ≤ L.map (old (V:=V)) := by
        rw [← hMap]
        intro x y h
        obtain ⟨u,v,hu,rfl,rfl⟩ := (map_adj (old (V:=V)) _ _ _).mp h
        exact (map_adj (old (V:=V)) _ _ _).mpr ⟨u,v,hAL hu,rfl,rfl⟩
      exact fun {x y} h => hK.2.2 _ hmL hmAL (InternalSparse.SplitCompletion.nonseparable_map _ hLN)
        ((map_adj (old (V:=V)) _ _ _).mpr ⟨x,y,h,rfl,rfl⟩)
    have h := hShape _ hAM
    have hIso := OpenReceiver.Bank.supportRename A (old (V:=V))
    rw [← hMap]
    have hS := Cardinal.mk_congr hIso.toEquiv
    refine ⟨(P.invariant hIso).mp h.1,fun hf => hS.symm.trans_le (h.2.1 hf),?_⟩
    intro y hy
    obtain ⟨z,hz⟩ := hy
    obtain ⟨x,w,he,hx,hw⟩ := (map_adj (old (V:=V)) _ _ _).mp hz
    subst y
    have hB := h.2.2 x he.left_mem_support
    refine ⟨hS.symm.trans_le (hB.1.trans (max_le_max le_rfl (old_degree_ge G r x))),?_⟩
    intro hHi
    have hV : valency A x = valency (A.map (old (V:=V))) (old x) :=
      Cardinal.mk_congr (OpenReceiver.Bank.neighborRename A (old (V:=V)) x)
    rw [← hV]
    by_cases hH : m < valency G x
    · exact (hB.2 hH).trans_le (old_degree_ge G r x)
    · exact (Cardinal.mk_le_mk_of_subset (fun _ hh => hAM.1 hh)).trans_lt ((le_of_not_gt hH).trans_lt hHi)

theorem laws {P : Palette.{u}} {κ m : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) (h₂ : 2 ≤ m) (hD : ∀ x, valency G x < κ) (hS : Shape G P m) :
    ConeCoding.Laws (sys G r) P κ m where
  whole := piece_nonseparable _
  clears := fun _ => rfl
  legal := by
    intro b
    rw [system_graph]
    exact source_shape G r h₂ hS _ (piece_maximal _ _)
  valency_lt := by rw [system_graph]; exact artificial_cap G r hκ hD

#print axioms bridge
#print axioms laws
end
end IU.Root.BlockIncidence.ArtificialSource
