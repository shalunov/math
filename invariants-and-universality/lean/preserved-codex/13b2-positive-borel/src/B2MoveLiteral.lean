import B2MoveType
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

variable {I P : V.obj → Prop}

theorem forcingTail.literal (h : forcingTail V I J P γ) (pa : P a) (px : P x)
    (o : V.Ordinal γ) (m : V.sub x γ) (d : Formula)
    (read : ∀ z, insidePredicate V.mem I a d z ↔ sharpLiteralConstructible V x z) :
    forcingTail V (sharpLiteralConstructible V x) J (fun z => z = x) γ := by
  have eq := funext fun z => propext (read z)
  have good := h.good.inside pa d
  rw [eq] at good
  refine ⟨h.ord,h.blocks,?_,?_⟩
  · intro i j n s t l r u v e
    apply good i j n s t l r u v
    intro b
    rcases e b with ⟨k,f|p⟩|m
    · exact .inl ⟨k,.inl (f.symm ▸ px)⟩
    · exact .inl ⟨k,.inr p⟩
    exact .inr m
  intro i j
  obtain ⟨U,⟨tr,f,ht,el⟩,_⟩ := h.cuts i j
  obtain ⟨W,r,w⟩ := el.cut_within (f _ pa) d
  rw [eq] at r w
  refine ⟨W,⟨?_,?_,?_,w⟩,w.table⟩
  · intro b bW c cb
    have y := (r _).mp bW
    exact (r _).mpr ⟨tr _ y.1 _ cb,sharp_literal_constructible_transitive V x _ _ y.2 cb⟩
  · rintro _ rfl
    exact (r _).mpr ⟨f _ px,sharp_marked_own_parameter o m⟩
  exact fun z oz => (r z).trans
    ((and_iff_left (sharp_literal_constructible_all_ordinals V x oz)).trans (ht z oz))

theorem captures.good (h : hasMarkedTails V) {x y γ : (extension M g).obj}
    (c : captures M g x y B α β T) (o : (extension M g).Ordinal γ) :
    ∃ J k, groundGood V B J ∧ V.Ordinal k ∧
      forcingTail (extension M g) (sharpMarkedGenericImage M g B)
        (checkedTail M g J k) (packetValue M g T) γ := by
  obtain ⟨_,_,_,_,_,_,_,p⟩ := c.data
  obtain ⟨J,j⟩ := h B β p.addresses.ord p.bounded
  obtain ⟨k,a,u⟩ := j.lift p g o
  exact ⟨J,k,j,a,u⟩

end IU13B2.Dyadic.InternalTree.Loom
