module
public import RelabeledPacketSystemExact
public import SparseConnectedRealLower
public import MixedReceiverExact

@[expose] public section
open scoped Cardinal Classical
open SimpleGraph
universe u
namespace IU.Root.BlockIncidence.BridgePacket
open PacketCut PacketJoin MenuCut Unfold MenuNormalization OpenMenu OpenReceiver MenuTail
open IU.ValencyUpper
noncomputable section
abbrev V : Type u := ULift.{u} Bool
abbrev B : Type u := ULift.{u} Unit

def zero : V := ⟨false⟩
def one : V := ⟨true⟩
def tag : B := ⟨()⟩

def base : System V B where
  members := fun _ => Set.univ
  piece := fun _ => ⊤
  supported := fun _ => ⟨Set.mem_univ _,Set.mem_univ _⟩

theorem base_graph : base.graph = ⊤ := by
  ext x y
  exact ⟨fun h => (top_adj _ _).mpr h.ne,fun h => iSup_adj.mpr ⟨tag,h⟩⟩

theorem base_connected : base.incidence.Preconnected := by
  have h (x : V ⊕ B) : base.incidence.Reachable (.inr tag) x := by
    rcases x with (x|b)
    · exact (show base.incidence.Adj (.inr tag) (.inl x) from Set.mem_univ x).reachable
    · have he : b = tag := Subsingleton.elim _ _
      rw [he]
  intro x y
  exact (h x).symm.trans (h y)

theorem base_acyclic : CycleFree base.incidence := by
  apply InternalSparse.ConnectedRealLower.cycleFree_of_lower_unique (Sum.elim (fun _ => 1) (fun _ => 0))
  rintro (v|v) (x|x) (y|y) hx hy hdx hdy
  all_goals first | exact hx.elim | exact hy.elim | exact (Nat.not_succ_le_zero 0 hdx).elim |
    exact congrArg Sum.inr (Subsingleton.elim _ _)

theorem base_whole (a : B) : OrdinaryBlocks.Nonseparable (base.piece a) := by
  refine ⟨⟨zero,one,show (⊤ : SimpleGraph V).Adj zero one by decide⟩,?_,?_⟩
  · intro x y _ _
    by_cases he : x = y
    · exact he ▸ Reachable.refl x
    · exact (show (base.piece a).Adj x y from (top_adj _ _).mpr he).reachable
  · intro x y z _ _ hx hy
    by_cases he : x = y
    · exact he ▸ Reachable.refl x
    · exact (show (OrdinaryBlocks.restrictEdges (base.piece a) (· ≠ z)).Adj x y from
        ⟨(top_adj _ _).mpr he,hx,hy⟩).reachable

theorem base_clear (a : B) : base.members a = (base.piece a).support := by
  ext x
  constructor
  · intro _
    rcases x with ⟨v⟩
    cases v
    · exact ⟨one,(top_adj _ _).mpr (by decide)⟩
    · exact ⟨zero,(top_adj _ _).mpr (by decide)⟩
  · exact fun _ => Set.mem_univ _

theorem base_size : Cardinal.mk (V.{u}) = 2 := by
  rw [Cardinal.mk_uLift,Cardinal.mk_bool]
  simp

theorem tag_size : Cardinal.mk (B.{u}) = 1 := by simp [B]

def defaultPacket (P : Palette.{u}) (κ m b : Cardinal.{u})
    (hm : 2 ≤ m) (hb : ℵ₀ ≤ b) : Packet P κ m b := by
  let e := Relabel.asSmall ((base_size : Cardinal.mk (V.{u}) = 2).trans_le ((by simp : (2 : Cardinal.{u}) ≤ ℵ₀).trans hb))
  let t := Relabel.asSmall ((tag_size : Cardinal.mk (B.{u}) = 1).trans_le ((by simp : (1 : Cardinal.{u}) ≤ ℵ₀).trans hb))
  let F := Relabel.system base e t
  have hSize (a : B) : Cardinal.mk (F.members (t a)) = 2 :=
    (Cardinal.mk_congr (Relabel.memberEquiv base e t a)).symm.trans (by
      change Cardinal.mk (↑(Set.univ : Set V)) = 2
      rw [Cardinal.mk_univ,base_size])
  have hCap (x : _) : valency F.graph x ≤ 2 := by
    exact (Cardinal.mk_subtype_le _).trans_eq (Cardinal.mk_congr e).symm |>.trans_eq base_size
  refine
    { points := _
      tags := _
      sys := F
      parent := e zero
      first := t tag
      exit := fun _ => none
      connected := Relabel.connected base e t base_connected
      acyclic := Relabel.acyclic base e t base_acyclic
      whole := ?_
      clears := ?_
      palette := ?_
      parentOnly := ?_
      parentBelow := (hCap _).trans_lt ((by simp : (2 : Cardinal.{u}) < ℵ₀).trans_le hb)
      parentLabel := rfl
      exitAbove := fun _ _ h => by cases h
      exitTerminal := fun _ _ h => by cases h
      insideBelow := ?_
      finiteCut := ?_
      legal := ?_ }
  · intro a
    obtain ⟨a,rfl⟩ := t.surjective a
    exact InternalSparse.SparseConnector.nonseparable_iso (Relabel.pieceIso base e t a) (base_whole a)
  · intro a
    obtain ⟨a,rfl⟩ := t.surjective a
    ext y
    obtain ⟨x,rfl⟩ := e.surjective y
    exact (Relabel.member_iff base e t a x).trans
      ((iff_of_eq (congrArg (x ∈ ·) (base_clear a))).trans
        (Relabel.support_iff (Relabel.pieceIso base e t a) x).symm)
  · intro a
    obtain ⟨a,rfl⟩ := t.surjective a
    apply (P.invariant (Relabel.supportIso (Relabel.pieceIso base e t a))).mp
    exact P.bridges (base_whole a) (by rw [← base_clear a]; exact
      (Cardinal.mk_subtype_le _).trans_eq base_size)
  · intro a
    obtain ⟨a,rfl⟩ := t.surjective a
    have h : a = tag := Subsingleton.elim _ _
    subst a
    exact ⟨fun _ => rfl,fun _ => (Relabel.member_iff base e t tag zero).mpr (Set.mem_univ _)⟩
  · intro x _ _
    exact ((CountablePackets.outgoing_le_degree F (Relabel.acyclic base e t base_acyclic) _ x).trans
      (hCap x)).trans_lt ((by simp : (2 : Cardinal.{u}) < ℵ₀).trans_le hb)
  · intro _ a
    obtain ⟨a,rfl⟩ := t.surjective a
    exact (hSize a).trans_le hm
  · intro a x _ _
    obtain ⟨a,rfl⟩ := t.surjective a
    exact ⟨(hSize a).trans_le (hm.trans (le_max_left _ _)),fun h =>
      False.elim (h.not_ge ((hCap x).trans hm))⟩


def Tail (κ k : Cardinal.{u}) := {d : DegreeCode κ // k ≤ d.value}

def fromMenuProduct {P : Palette.{u}} {κ m k : Cardinal.{u}}
    (h2 : 2 ≤ m) (hm : m < k) (hInf : ℵ₀ ≤ k) (hCap : k < κ)
    (a : ∀ d : Tail κ k, Menu (Packet P κ m d.val.value) d.val.value) :
    Bank P κ m where
  cutoff := k
  cap := hCap
  infinite := hInf
  lower := hm
  menu d := if h : k ≤ d.value then
    insert (defaultPacket P κ m d.value h2 (hInf.trans h)) (a ⟨d,h⟩).items else ∅
  menuBound d := by
    by_cases h : k ≤ d.value
    · rw [dite_eq_left h]
      exact Cardinal.mk_insert_le.trans ((add_le_add (a ⟨d,h⟩).bound le_rfl).trans_eq
        (Cardinal.add_one_eq (hInf.trans h)))
    · rw [dite_eq_right h]
      simp
  usable d h := by
    rw [dite_eq_left h]
    exact ⟨_,Set.mem_insert _ _⟩
  above d h := by
    by_contra! hF
    rw [dite_eq_right hF.not_ge] at h
    obtain ⟨x,hx⟩ := h
    exact hx.elim

theorem menu_in_bank {P : Palette.{u}} {κ m k : Cardinal.{u}}
    (h2 : 2 ≤ m) (hm : m < k) (hInf : ℵ₀ ≤ k) (hCap : k < κ)
    (a : ∀ d : Tail κ k, Menu (Packet P κ m d.val.value) d.val.value) (d : Tail κ k) :
    (a d).items ⊆ (fromMenuProduct h2 hm hInf hCap a).menu d.val := by
  intro x hx
  unfold fromMenuProduct
  dsimp only
  rw [dite_eq_left d.property]
  exact Set.mem_insert_of_mem _ hx

#print axioms fromMenuProduct

#print axioms defaultPacket

end
end IU.Root.BlockIncidence.BridgePacket
