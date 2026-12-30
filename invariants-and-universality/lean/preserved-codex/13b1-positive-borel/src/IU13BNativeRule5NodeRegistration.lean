import IU13BNativeRule5AddressAllocate
import IU13BNativeRule5FrozenMark
import IU13BNativeRule5RegisterHistoryNode

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000
set_option maxRecDepth 8000

open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5.Scope
variable {V : ZFCModel.{0}}

open HistoryMark

/-- The complete marker data for a fixed tree and binary clock.
The address, leaf and node relation are those of one packet stock.
The equality-right decoder is retained in the stock signature. Only
absence of the equality-left row is needed to exclude equality. -/
def NodeRegistration (V : ZFCModel.{0})
    (T Clock Codes Marks Raw F EL _ER ML MR Mk Var Global Fl Bdy EncName : V.obj) : Prop :=
  ∃ Requests c z j zi,
    V.mem zi V.omega ∧ V.atPair EncName zi z ∧
    (∀ s t k, V.mem k V.omega → V.Map s k V.two → V.Map t k V.omega →
      V.mem (V.ordered s t) Requests) ∧
    V.Rel Requests Codes Marks (MarkAt V V.omega V.two V.one T Clock c z) ∧
    V.mem c Raw ∧
    (∀ i, V.atPair F c i → i = V.empty) ∧
    (∀ i, ¬ V.atPair Fl c i) ∧ (∀ i, ¬ V.atPair Bdy c i) ∧
    (∀ i, ¬ V.atPair EL c i) ∧ (∀ i, ¬ V.atPair Mk c i) ∧
    (∀ i, V.atPair ML c i ↔ i = z) ∧ (∀ i, V.atPair MR c i ↔ i = j) ∧
    (∀ i, ¬ V.atPair Var z i) ∧ (∀ i, V.atPair Var j i ↔ i = V.empty) ∧
    (∀ x, ¬ V.atPair Global z x) ∧ (∀ x, ¬ V.atPair Global j x)

/-- Compile the marker from the address reserved at name index zero
and the separate variable operand for the free slot zero. -/
theorem node_registration
    {EncName Var namedδ Global δ P Raw F EL ER ML MR Mk Fl Fr Bdy : V.obj}
    (book : AddressBook V EncName Var namedδ)
    (gl : ∀ j x, V.atPair Global j x ↔ j = namedδ ∧ x = δ)
    (sy : Frame.Syntax V P Raw) (free : RawFree V Raw Var F)
    (rd : RawDecoders V Raw EL ER ML MR Mk Fl Fr Bdy)
    (T Clock Codes : V.obj) :
    ∃ Marks, NodeRegistration V T Clock Codes Marks Raw F EL ER ML MR Mk Var Global Fl Bdy EncName := by
  have pos := V.laws.infinity.1.1
  let z := V.app EncName V.empty
  have addr : V.atPair EncName V.empty z := (book.enc.2 _ pos).2
  have reserved := book.privateVar _ _ addr
  obtain ⟨j,jw,slot,jg⟩ := book.variables _ pos
  obtain ⟨c,cr,fr,nl,nb,ne,nm,ml,mr⟩ :=
    frozen_node_code sy free rd (book.enc.2 _ pos).1 jw reserved slot
  obtain ⟨Requests,Marks,req,reg⟩ := original_node_marks V T Clock c z Codes
  exact ⟨Marks,Requests,c,z,j,V.empty,pos,addr,req,reg,cr,fr,nl,nb,ne,nm,ml,mr,
    reserved,slot,fun _ p => book.privateGlobal _ _ addr ((gl _ _).mp p).1,
    fun _ p => jg ((gl _ _).mp p).1⟩

end IU13B1.RankClock.Rule5.Scope
