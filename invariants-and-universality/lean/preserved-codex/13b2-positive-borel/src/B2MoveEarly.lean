import B2MoveReselect
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}

open IU16410.ZFCModel.Bank13B2
variable {J : V.obj → Prop} {i l r U L H F D : V.obj}

def earlyEnough (V : ZFCModel.{0}) (B α β T k : V.obj) :=
  V.Ordinal k ∧ ∀ i, V.Ordinal i → V.mem k i →
    V.mem α i ∧ V.mem β i ∧ ∀ X, relativeLast V (sharpMarkedDefBase V B) i X → V.sub T X

theorem markedPacket.early (p : markedPacket M α X Y β f B T u τ ρ ξ)
    (ob : V.Ordinal b) : ∃ k, earlyEnough V B α β T k ∧
      ∀ i, V.Ordinal i → V.mem k i → V.mem b i := by
  obtain ⟨a,A,oa,h,t⟩ := (sharp_marked_actual_packet_in p).2.2
  obtain ⟨r,or₁,d⟩ := move_bound p.addresses.square.1 p.addresses.ord
  obtain ⟨s,os,e⟩ := move_bound oa ob
  obtain ⟨k,ok,g⟩ := move_bound or₁ os
  refine ⟨k,⟨ok,?_⟩,fun i o m => (e _ o (g i o m).2).2⟩
  intro i o m
  obtain ⟨m',n'⟩ := g i o m
  exact ⟨(d _ o m').1,(d _ o m').2,fun Z z =>
    (sharp_marked_stage_transitive o z) T
      (sharp_marked_last_monotone oa o h z (.inr (e _ o n').1) T t)⟩

def imageCut (E : ZFCModel.{0}) (I P : E.obj → Prop) (i Z : E.obj) :=
  E.isTrans Z ∧ (∀ x, P x → E.mem x Z) ∧
    (∀ x, E.Ordinal x → (E.mem x Z ↔ E.mem x i)) ∧
    classElementary E.mem (fun x => E.mem x Z) I

theorem groundGood.cut (h : groundGood V B J)
    (p : markedPacket M α X Y β f B T u τ ρ ξ)
    (w : earlyEnough V B α β T k) (g : Generic O S)
    {z : (extension M g).obj} (m : checkedTail M g J k z) :
    let E := extension M g
    ∃ Z, imageCut E (sharpMarkedGenericImage M g B) (packetValue M g T) z Z := by
  intro E
  obtain ⟨i,j,l,rfl⟩ := m
  have o := h.ord i j
  obtain ⟨_,b,t⟩ := w.2 i o l
  obtain ⟨U,r,e⟩ := h.cuts i j (h.limits _ j) (fun x a => o.1 _ b _ (p.bounded _ a))
  have n := t _ r
  obtain ⟨Z,vals,tr,height,el⟩ := lift_actual_initial o (h.limits _ j) r e
    (n _ p.fields.1) (n _ p.fields.2.1) g
  refine ⟨Z,tr,?_,height,el⟩
  rintro x ⟨a,k,rfl⟩
  exact (vals _).mpr ⟨_,n _ k,rfl⟩

end IU13B2.Dyadic.InternalTree.Loom
