module
public import ExactBankReadoutContext

@[expose] public section
open scoped Cardinal Classical
open SimpleGraph
universe u
namespace IU.Root.BlockIncidence.OpenReceiver.Bank
open PacketGraft MenuNormalization IU.ValencyUpper CountablePackets
open PacketCut PacketJoin MenuCut ConeCoding OpenMenu
open WholeStar SystemComponent
noncomputable section
variable {P : Palette.{u}} {κ m b : Cardinal.{u}} (M : Bank P κ m)
variable (A : Packet P κ m b) (e : A.sys.Map M.frame.gluedSystem) (he : OntoMembers e)

def receivedRootBlock : RootBlock M :=
  ⟨e.point A.parent,e.tag A.first,e.mapMem ((A.parentOnly A.first).mpr rfl)⟩

include he in
theorem packet_le_receive (h₂ : 2 ≤ m) (hP : PaletteBounded P m) (hm : m < b) (hb : ℵ₀ ≤ b)
    (hd : ∀ x, x ≠ A.parent → valency M.frame.gluedSystem.graph (e.point x) = A.wanted x)
    (hs : ∀ x, x ≠ A.parent → A.wanted x ≤ m → FillsStar A.sys.graph M.frame.gluedSystem.graph e.point x) :
    A ≤ RootBlock.receive M (receivedRootBlock M A e) h₂ hP hm hb := by
  let I := receivedRootBlock M A e
  have hA : A.sys.graph.Preconnected :=
    fun x y => A.sys.graphReach_of_incidence A.whole A.clears (A.connected (.inl x) (.inl y))
  let e' := componentMap e he A.parent hA
  have ho : OntoMembers e' := componentMap_onto e he A.parent hA
  have hD : ∀ x, x ≠ A.parent → valency (RootBlock.receiver M I).graph (e'.point x) = A.wanted x :=
    fun x hx => (componentMap_same_degree e he A.parent hA (allWhole M) (allClear M) x).trans (hd x hx)
  have hF : ∀ x, x ≠ A.parent → A.wanted x ≤ m →
      FillsStar A.sys.graph (RootBlock.receiver M I).graph e'.point x :=
    fun x hx h => componentMap_full e he A.parent hA (allWhole M) (allClear M) x (hs x hx h)
  have hr : e'.point A.parent = RootBlock.readRoot M I := rfl
  have ht : e'.tag A.first = RootBlock.readTag M I := Subtype.ext rfl
  let K := A.readPacket e' ho (RootBlock.incidenceConn M I) (RootBlock.incidenceFree M I)
    (RootBlock.laws M I h₂) hm hb
  have hk : A.Emb K := A.recut_of_valency e' ho (RootBlock.incidenceConn M I)
    (RootBlock.incidenceFree M I) (RootBlock.laws M I h₂) hm hb hD hF
  have heq {r : Inside M.frame.gluedSystem I.r} {t : LocalTag M.frame.gluedSystem I.r}
      (hr₀ : r = RootBlock.readRoot M I) (ht₀ : t = RootBlock.readTag M I)
      (hOrient : (FullOrientation (RootBlock.receiver M I) r (RootBlock.incidenceConn M I)).R (.inl r) (.inr t))
      (hSz : Cardinal.mk ((RootBlock.receiver M I).members t) ≤ b)
      (hSmall : valency ((RootBlock.receiver M I).piece t) r < b) :
      actualPacket (RootBlock.receiver M I) r (RootBlock.incidenceConn M I) b t r hOrient
        (RootBlock.incidenceFree M I) (RootBlock.laws M I h₂) hm hb hSz hSmall =
        RootBlock.receive M I h₂ hP hm hb := by subst r; subst t; rfl
  have hK : K = RootBlock.receive M I h₂ hP hm hb :=
    heq hr ht (A.root_step e' (RootBlock.incidenceConn M I) (RootBlock.incidenceFree M I))
      (A.cone_first_bound e' ho) (A.cone_first_degree e' ho)
  exact ⟨hK ▸ hk⟩

include he in
theorem packet_le_receiveList (d : DegreeCode κ) (c : M.FirstContext d)
    (hp : M.contextPoint d c = e.point A.parent) (ht : M.contextTag d c = e.tag A.first)
    (h₂ : 2 ≤ m) (hP : PaletteBounded P m) (hm : m < b) (hb : ℵ₀ ≤ b)
    (hd : ∀ x, x ≠ A.parent → valency M.frame.gluedSystem.graph (e.point x) = A.wanted x)
    (hs : ∀ x, x ≠ A.parent → A.wanted x ≤ m → FillsStar A.sys.graph M.frame.gluedSystem.graph e.point x) :
    ∃ B ∈ M.receiveList d h₂ hP hm hb, A ≤ B := by
  let c' : GoodFirstContext M d := ⟨c,by
    rw [hp,ht]
    exact e.mapMem ((A.parentOnly A.first).mpr rfl)⟩
  have heq : M.fromContext d c' = M.receivedRootBlock A e := rootBlock_ext M hp ht
  refine ⟨_,⟨c',rfl⟩,?_⟩
  change A ≤ RootBlock.receive M (M.fromContext d c') h₂ hP hm hb
  rw [heq]
  exact packet_le_receive M A e he h₂ hP hm hb hd hs

#print axioms packet_le_receiveList
end
end IU.Root.BlockIncidence.OpenReceiver.Bank
