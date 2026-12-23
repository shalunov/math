module
public import GuestComponentDemandExact
public import ActualOpenPacketCodeExact

@[expose] public section
open scoped Cardinal Classical
open SimpleGraph
universe u
namespace IU.Root.BlockIncidence.HostMenuReadout
open MenuNormalization MenuCut MenuTail PacketCut PacketJoin OrdinaryBlocks CountablePackets
open ConeCoding OpenMenu IU.ValencyUpper
noncomputable section
variable {W : Type u} (H : SimpleGraph W)
variable {P : Palette.{u}} {κ m : Cardinal.{u}} (hS : Shape H P m) (hD : ∀ x, valency H x < κ)

abbrev Comp (y : W) := H.connectedComponentMk y
abbrev root (y : W) : (Comp H y).supp := ⟨y,rfl⟩
abbrev sys (y : W) := OrdinaryBlocks.system (Comp H y).toSimpleGraph

theorem conn (y : W) : (sys H y).incidence.Preconnected :=
  WitnessDecoder.incidence_preconnected (sys H y)
    ((system_graph (Comp H y).toSimpleGraph).symm ▸ (Comp H y).connected_toSimpleGraph.preconnected)
    (fun t => by obtain ⟨x,z,hx,hz,he⟩ := tag_two_points (Comp H y).toSimpleGraph t; exact ⟨x,hx⟩)

abbrev acyclic (y : W) := incidence_cycleFree (Comp H y).toSimpleGraph

include hS hD in
theorem laws (y : W) : Laws (sys H y) P κ m where
  whole := piece_nonseparable _
  clears := fun _ => rfl
  legal := by
    intro t
    rw [system_graph]
    exact MenuGuestComponents.component_shape H hS (Comp H y) _ (piece_maximal _ t)
  valency_lt := by
    rw [system_graph]
    exact fun z => (MenuGuestComponents.component_degree H (Comp H y) z).trans_lt (hD z.val)

abbrev Branch (y : W) := {t : Tag (Comp H y).toSimpleGraph // root H y ∈ (sys H y).members t}

theorem outward (y : W) (t : Branch H y) :
    (FullOrientation (sys H y) (root H y) (conn H y)).R (.inl (root H y)) (.inr t.val) := by
  rcases full_root_edge_direction (sys H y).incidence (.inl (root H y)) (conn H y) (acyclic H y)
    ((sys H y).pointPiece t.property) with h|h
  · exact h
  · exact (VariableSourcePacket.root_no_predecessor (sys H y) (root H y) (conn H y)
      (acyclic H y) ⟨_,h⟩).elim

theorem root_degree (y : W) : valency (sys H y).graph (root H y) = valency H y := by
  rw [system_graph]
  exact MenuGuestComponents.component_degree H (Comp H y) (root H y)

theorem branches_bound (y : W) : Cardinal.mk (Branch H y) ≤ valency H y := by
  let f (t : Branch H y) : (sys H y).DegreePacket (root H y) :=
    let h : ∃ z, ((sys H y).piece t.val).Adj (root H y) z := t.property
    ⟨t.val,⟨h.choose,h.choose_spec⟩⟩
  exact (Cardinal.mk_le_of_injective (f:=f) (fun _ _ h => Subtype.ext (congrArg Sigma.fst h))).trans_eq
    ((Cardinal.mk_congr (degreePacketEquiv (sys H y) (acyclic H y) (root H y))).trans (root_degree H y))

abbrev Marker (u : W) (b : Cardinal.{u}) := {x : H.neighborSet u // valency H x.val = b}

def read {b : Cardinal.{u}} (hm : m < b) (hb : ℵ₀ ≤ b) {y : W} (hq : valency H y = b)
    (t : Branch H y) : Packet P κ m b := by
  let T := sys H y
  let r := root H y
  let L := laws H hS hD y
  have hDeg : valency T.graph r = b := (root_degree H y).trans hq
  have hK := (L.legal t.val).2.2 r (L.clears t.val ▸ t.property)
  have hSize : Cardinal.mk (T.members t.val) ≤ b := by
    rw [L.clears t.val]
    exact hK.1.trans_eq (by rw [hDeg,max_eq_right hm.le])
  have hSmall : valency (T.piece t.val) r < b :=
    (hK.2 (hDeg.symm ▸ hm)).trans_le hDeg.le
  exact actualPacket T r (conn H y) b t.val r (outward H y t) (acyclic H y) L hm hb hSize hSmall

abbrev RequestIndex (x : W) (b : Cardinal.{u}) :=
  Σ y : Marker H x b, Branch H y.val.val

theorem request_index_bound {χ b : Cardinal.{u}} (hχ : χ ≤ b) (hb : ℵ₀ ≤ b)
    (x : W) (hx : valency H x ≤ χ) : Cardinal.mk (RequestIndex H x b) ≤ b := by
  have hM : Cardinal.mk (Marker H x b) ≤ b :=
    (Cardinal.mk_subtype_le _).trans (hx.trans hχ)
  have hB (y : Marker H x b) : Cardinal.mk (Branch H y.val.val) ≤ b :=
    (branches_bound H y.val.val).trans_eq y.property
  rw [RequestIndex,Cardinal.mk_sigma]
  exact (Cardinal.sum_le_sum _ (fun _ => b) hB).trans (by
    rw [Cardinal.sum_const']
    exact (mul_le_mul' hM le_rfl).trans_eq (Cardinal.mul_eq_self hb))

def menu {χ b : Cardinal.{u}} (hχ : χ ≤ b) (hm : m < b) (hb : ℵ₀ ≤ b)
    (x : W) (hx : valency H x ≤ χ) : Menu (Packet P κ m b) b :=
  let f (p : RequestIndex H x b) : Packet P κ m b :=
    read H hS hD hm hb p.1.property p.2
  ⟨Set.range f,Cardinal.mk_range_le.trans (request_index_bound H hχ hb x hx)⟩

#print axioms read
#print axioms request_index_bound

end
end IU.Root.BlockIncidence.HostMenuReadout
