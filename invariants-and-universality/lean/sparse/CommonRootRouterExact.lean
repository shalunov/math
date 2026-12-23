module
public import AdjoinSourceBridgeExact
public import DefaultBridgeBankExact
public import LegalBankAssemblyExact

@[expose] public section
open scoped Cardinal Classical
open SimpleGraph
universe u
namespace IU.Root.BlockIncidence.CommonRootRouter
open OrdinaryBlocks MenuNormalization MenuCut OpenMenu PacketCut PacketJoin CountablePackets
open IU.ValencyUpper
noncomputable section
variable {κ k : Cardinal.{u}}
abbrev J := BridgePacket.Tail κ k
abbrev Vert := Option (Option (J (κ:=κ) (k:=k)))
def center : Vert (κ:=κ) (k:=k) := some none
def marker (d : J (κ:=κ) (k:=k)) : Vert (κ:=κ) (k:=k) := some (some d)

def star : SimpleGraph (Option (J (κ:=κ) (k:=k))) where
  Adj x y := x ≠ y ∧ (x = none ∨ y = none)
  symm.symm := fun _ _ h => ⟨h.1.symm,h.2.symm⟩
  loopless.irrefl := fun _ h => h.1 rfl

abbrev graph := ArtificialSource.graph (star (κ:=κ) (k:=k)) none
abbrev sys := OrdinaryBlocks.system (graph (κ:=κ) (k:=k))

theorem star_conn : (star (κ:=κ) (k:=k)).Preconnected := by
  have hh (x : Option (J (κ:=κ) (k:=k))) : (star (κ:=κ) (k:=k)).Reachable none x := by
    cases x with
    | none => exact Reachable.refl _
    | some x =>
      exact (show (star (κ:=κ) (k:=k)).Adj none (some x) from ⟨fun h => Option.some_ne_none _ h.symm,Or.inl rfl⟩).reachable
  exact fun x y => (hh x).symm.trans (hh y)

abbrev conn := ArtificialSource.inc_conn (star (κ:=κ) (k:=k)) none star_conn
abbrev acyclic := incidence_cycleFree (graph (κ:=κ) (k:=k))

theorem edge_center {x y : Vert (κ:=κ) (k:=k)} (h : (graph).Adj x y) :
    x = center ∨ y = center := by
  rcases x with (_|x) <;> rcases y with (_|y)
  · exact h.elim
  · exact Or.inr (congrArg some h)
  · exact Or.inl (congrArg some h)
  · exact h.2.imp (congrArg some) (congrArg some)

theorem leafs : AdjoinedLeaves.LeafOutside (G:=graph (κ:=κ) (k:=k)) {center} := by
  intro z hz x y hx hy
  have h := fun {w} (h : (graph (κ:=κ) (k:=k)).Adj z w) =>
    (edge_center h).resolve_left (fun h => hz (Set.mem_singleton_iff.mpr h))
  exact (h hx).trans (h hy).symm

theorem center_adj (x : Vert (κ:=κ) (k:=k)) (h : x ≠ center) :
    (graph).Adj x center := by
  cases x with
  | none => rfl
  | some x => exact ⟨fun he => h (congrArg some he),Or.inr rfl⟩

def edgeIndex (x : {x : Vert (κ:=κ) (k:=k) // x ≠ center}) : Tag (graph (κ:=κ) (k:=k)) :=
  tag graph ⟨s(x.val,center),center_adj x.val x.property⟩

theorem edgeIndex_surj : Function.Surjective (edgeIndex (κ:=κ) (k:=k)) := by
  intro t
  obtain ⟨⟨e,h⟩,he⟩ := tag_representative graph t
  induction e using Sym2.inductionOn with
  | hf x y =>
    have ha := (graph (κ:=κ) (k:=k)).mem_edgeSet.mp h
    rcases edge_center ha with hX|hY
    · subst x
      exact ⟨⟨y,ha.ne.symm⟩,by simpa [edgeIndex,Sym2.eq_swap] using he⟩
    · subst y
      exact ⟨⟨x,ha.ne⟩,he⟩

theorem tag_pairs (t : Tag (graph (κ:=κ) (k:=k))) :
    ∃ x : Vert (κ:=κ) (k:=k), x ≠ center ∧ (sys).members t = {x,center} := by
  obtain ⟨x,rfl⟩ := edgeIndex_surj t
  have h : (piece graph (edgeIndex x)).Adj x.val center := ⟨center_adj x.val x.property,rfl⟩
  refine ⟨x.val,x.property,le_antisymm ?_ ?_⟩
  · exact AdjoinedLeaves.outside_bridge_support {center} leafs (piece_le _ _) (piece_nonseparable _ _)
      (by simpa using x.property) h
  · rintro y hY
    rcases Set.mem_insert_iff.mp hY with rfl|hY
    · exact h.left_mem_support
    · rw [Set.mem_singleton_iff.mp hY]
      exact h.right_mem_support

theorem tag_size (t : Tag (graph (κ:=κ) (k:=k))) : Cardinal.mk ((sys).members t) = 2 := by
  obtain ⟨x,hx,he⟩ := tag_pairs t
  have hn : x ∉ ({center} : Set (Vert (κ:=κ) (k:=k))) := by simpa using hx
  have hI := Cardinal.mk_insert hn
  have hS := Cardinal.mk_singleton (center (κ:=κ) (k:=k))
  rw [he]
  exact hI.trans (by rw [hS,one_add_one_eq_two])

theorem node_mem_unique (x : Vert (κ:=κ) (k:=k)) (hx : x ≠ center)
    (t : Tag (graph (κ:=κ) (k:=k))) (h : x ∈ (sys).members t) : t = edgeIndex ⟨x,hx⟩ := by
  obtain ⟨y,⟨hy,ht⟩⟩ := h
  have hY := (edge_center hy).resolve_left hx
  subst y
  exact ht.symm

theorem vertex_small {χ : Cardinal.{u}} (hI : ℵ₀ ≤ χ)
    (hC : Cardinal.mk (J (κ:=κ) (k:=k)) ≤ χ) : Cardinal.mk (Vert (κ:=κ) (k:=k)) ≤ χ := by
  simp only [Vert,Cardinal.mk_option]
  have h1 : Cardinal.mk (J (κ:=κ) (k:=k)) + 1 ≤ χ :=
    (add_le_add hC le_rfl).trans_eq (Cardinal.add_one_eq hI)
  exact (add_le_add h1 le_rfl).trans_eq (Cardinal.add_one_eq hI)

theorem tags_small {χ : Cardinal.{u}} (hI : ℵ₀ ≤ χ)
    (hC : Cardinal.mk (J (κ:=κ) (k:=k)) ≤ χ) : Cardinal.mk (Tag (graph (κ:=κ) (k:=k))) ≤ χ :=
  (Cardinal.mk_le_of_surjective edgeIndex_surj).trans
    ((Cardinal.mk_subtype_le _).trans (vertex_small hI hC))

theorem marker_no_outgoing (d : J (κ:=κ) (k:=k)) :
    outgoingWeight sys (incoming (root:=(none : Vert (κ:=κ) (k:=k))) (hConn:=conn)) (marker d) = 0 := by
  have hp : (marker d : Vert) ≠ none := Option.some_ne_none _
  obtain ⟨x,hx⟩ := rootOrientation_parent_exists (sys (κ:=κ) (k:=k)).incidence
    (.inl none) conn acyclic (fun h => hp (Sum.inl.inj h))
  have hm : marker d ≠ center := fun h => Option.some_ne_none _ (Option.some.inj h)
  cases x with
  | inl x => exact (show False from actual_wrapper_adj _ _ _ hx).elim
  | inr t =>
    have ht := actual_parent_iff.mpr hx
    have hE : IsEmpty (Outgoing sys (incoming (root:=(none : Vert)) (hConn:=conn)) (marker d)) := by
      constructor
      rintro ⟨⟨b,y⟩,hb⟩
      have hb' := node_mem_unique (marker d) hm b ((sys).supported y.property).1
      have ht' := node_mem_unique (marker d) hm t ((actual_wrapper_adj _ _ _ hx) :
        (marker d) ∈ (sys).members t)
      exact hb ((congrArg some (hb'.trans ht'.symm)).trans ht)
    exact Cardinal.mk_eq_zero _


structure Chart (P : Palette.{u}) (m χ : Cardinal.{u}) where
  pkt : Packet P κ m k
  center : pkt.points
  mark : J (κ:=κ) (k:=k) ↪ pkt.points
  distinct : center ≠ pkt.parent
  centerClear : pkt.exit center = none
  centerBound : pkt.wanted center ≤ χ
  markExit : ∀ d, pkt.exit (mark d) = some d.val
  firstBridge : Cardinal.mk (pkt.sys.members pkt.first) = 2
  markBridge : ∀ d, ∃ t, (pkt.sys.piece t).Adj center (mark d) ∧ Cardinal.mk (pkt.sys.members t) = 2

def chart (P : Palette.{u}) (m χ : Cardinal.{u})
    (h2 : 2 ≤ m) (hInf : ℵ₀ ≤ χ) (hCut : χ < k)
    (hC : Cardinal.mk (J (κ:=κ) (k:=k)) ≤ χ) :
    Chart (κ:=κ) (k:=k) P m χ := by
  let S := sys (κ:=κ) (k:=k)
  let E := Relabel.asSmall ((vertex_small hInf hC).trans hCut.le)
  let F := Relabel.asSmall ((tags_small hInf hC).trans hCut.le)
  let U := Relabel.system S E F
  let dTag (x : Vert (κ:=κ) (k:=k)) : Option (DegreeCode κ) :=
    match x with
    | some (some d) => some d.val
    | _ => none
  let B := ArtificialSource.leafTag (star (κ:=κ) (k:=k)) none
  have hSize (t : Tag (graph (κ:=κ) (k:=k))) : Cardinal.mk (U.members (F t)) = 2 :=
    (Cardinal.mk_congr (Relabel.memberEquiv S E F t)).symm.trans (tag_size t)
  have hU (x : _) : valency U.graph x ≤ χ :=
    (Cardinal.mk_subtype_le _).trans (((Cardinal.mk_congr E).symm).trans_le (vertex_small hInf hC))
  have hClear (t : Tag (graph (κ:=κ) (k:=k))) : U.members (F t) = (U.piece (F t)).support := by
    ext x
    obtain ⟨y,rfl⟩ := E.surjective x
    exact (Relabel.member_iff S E F t y).trans (Relabel.support_iff (Relabel.pieceIso S E F t) y).symm
  let A : Packet P κ m k :=
    { points := _
      tags := _
      sys := U
      parent := E none
      first := F B
      exit := fun x => dTag (E.symm x)
      connected := Relabel.connected S E F conn
      acyclic := Relabel.acyclic S E F acyclic
      whole := by
        intro t
        obtain ⟨t,rfl⟩ := F.surjective t
        exact InternalSparse.SparseConnector.nonseparable_iso (Relabel.pieceIso S E F t)
          (piece_nonseparable _ _)
      clears := by
        intro t
        obtain ⟨t,rfl⟩ := F.surjective t
        ext x
        obtain ⟨y,rfl⟩ := E.surjective x
        exact (Relabel.member_iff S E F t y).trans
          (Relabel.support_iff (Relabel.pieceIso S E F t) y).symm
      palette := by
        intro t
        obtain ⟨t,rfl⟩ := F.surjective t
        exact (P.invariant (Relabel.supportIso (Relabel.pieceIso S E F t))).mp
          (P.bridges (piece_nonseparable _ _) (tag_size t).le)
      parentOnly := by
        intro t
        obtain ⟨t,rfl⟩ := F.surjective t
        constructor
        · intro h
          exact congrArg F (ArtificialSource.leaf_tag_unique _ _ t ((Relabel.member_iff S E F t none).mp h))
        · intro h
          rcases F.injective h with rfl
          exact (Relabel.member_iff S E F B none).mpr (ArtificialSource.leaf_root_mem _ _)
      parentBelow := (hU _).trans_lt hCut
      parentLabel := by simp [dTag]
      exitAbove := by
        intro x d h
        obtain ⟨x,rfl⟩ := E.surjective x
        change dTag (E.symm (E x)) = some d at h
        rw [E.symm_apply_apply] at h
        rcases x with (_|(_|x)) <;> try cases h
        · exact x.property
      exitTerminal := by
        intro x d h
        obtain ⟨x,rfl⟩ := E.surjective x
        change dTag (E.symm (E x)) = some d at h
        rw [E.symm_apply_apply] at h
        rcases x with (_|(_|x)) <;> try cases h
        · exact (Relabel.weight S E F (marker x) none conn acyclic).symm.trans (marker_no_outgoing x)
      insideBelow := fun x _ _ => ((outgoing_le_degree U (Relabel.acyclic S E F acyclic) _ x).trans (hU x)).trans_lt hCut
      finiteCut := by
        intro _ t
        obtain ⟨t,rfl⟩ := F.surjective t
        exact (hSize t).trans_le h2
      legal := by
        intro t x _ _
        obtain ⟨t,rfl⟩ := F.surjective t
        refine ⟨(hSize t).trans_le (h2.trans (le_max_left _ _)),?_⟩
        intro h
        have hVal : valency (U.piece (F t)) x ≤ Cardinal.mk (U.members (F t)) := by
          apply Cardinal.mk_le_mk_of_subset
          intro y hy
          rw [hClear t]
          exact hy.right_mem_support
        exact (hVal.trans_eq (hSize t)).trans_lt (h2.trans_lt h) }
  refine ⟨A,E center,⟨fun d => E (marker d),fun _ _ h => Option.some.inj (Option.some.inj (E.injective h))⟩,
    fun h => Option.some_ne_none _ (E.injective h),?_,?_,?_,hSize B,?_⟩
  · change dTag (E.symm (E center)) = none
    rw [E.symm_apply_apply]
    rfl
  · change (dTag (E.symm (E center))).elim (valency U.graph (E center)) DegreeCode.value ≤ χ
    rw [E.symm_apply_apply]
    exact hU _
  · intro d
    change dTag (E.symm (E (marker d))) = some d.val
    rw [E.symm_apply_apply]
    rfl
  · intro d
    have hn : marker d ≠ center := fun h => Option.some_ne_none _ (Option.some.inj h)
    let t := edgeIndex ⟨marker d,hn⟩
    have h := (show (piece graph t).Adj (marker d) center
      from ⟨center_adj (marker d) hn,rfl⟩).symm
    exact ⟨F t,(Relabel.pieceIso S E F t).toHom.map_adj h,hSize t⟩

#print axioms chart

#print axioms marker_no_outgoing
#print axioms tag_size
end
end IU.Root.BlockIncidence.CommonRootRouter
