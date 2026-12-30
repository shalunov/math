import B2MarkedInternal
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

variable {G : SharpEMDecoder V} {C E S D' F' T' n d j : V.obj}

theorem columnBody.advance (G : SharpEMDecoder V)
    (h : sharpEMTicketFrame V A U C E S) (g : sharpEMTicketFrame V A W D' F' T')
    (u : V.isTrans U) (w : V.isTrans W)
    (mark : ∀ x y, V.mem x U → V.mem y W → V.atPair B x y →
      V.atPair R x y ∨ x = A ∧ y = A)
    (nw : V.mem n V.omega) (l : sharpEMCrossAt V G.C U W S T' R B n) :
    sharpEMCrossAt V G.C U W S T' R B (V.succ n) := by
  intro a b am bm read d dc
  obtain ⟨r,rm,pa⟩ := sharp_actual_em_assignment_tail am
  obtain ⟨s,sm,pb⟩ := sharp_actual_em_assignment_tail bm
  have tr := sharp_actual_em_cross_tail nw am bm rm sm pa pb read
  have z := V.laws.infinity.1.1
  have x := (am.2 _ z).1
  have y := (bm.2 _ z).1
  have e : sharpEMInst V U S d r (V.app a V.empty) ↔
      sharpEMInst V W T' d s (V.app b V.empty) := by
    rcases (read _ z).elim Or.inl (fun p => mark _ _ x y p.2) with v|⟨v,t⟩
    · exact sharp_actual_em_cross_instance G h g l rm sm tr x y
        (sharp_actual_em_cross_slot x y v) dc
    rw [v,t]
    obtain ⟨p,c,sem⟩ := columnBody.bind G dc
    exact (sem h u (v ▸ x) rm).symm.trans
      ((l r s rm sm tr p c).trans (sem g w (t ▸ y) sm))
  constructor
  · intro hn
    obtain ⟨k,km,pk,hk⟩ := e.mp ⟨a,am,pa,hn⟩
    exact sharp_assignment_push_unique sm km bm pk pb ▸ hk
  intro hn
  obtain ⟨k,km,pk,hk⟩ := e.mpr ⟨b,bm,pb,hn⟩
  exact sharp_assignment_push_unique rm km am pk pa ▸ hk

theorem columnBody.extend (G : SharpEMDecoder V)
    (h : sharpEMTicketFrame V A U C E S) (g : sharpEMTicketFrame V A W D' F' T')
    (u : V.isTrans U) (w : V.isTrans W)
    (base : sharpEMCross V G.C U W S T' R) (seed : ∃ x y, V.mem x U ∧ V.mem y W ∧ V.atPair R x y)
    (mark : ∀ x y, V.mem x U → V.mem y W → V.atPair B x y →
      V.atPair R x y ∨ x = A ∧ y = A) :
    sharpEMCross V G.C U W S T' B :=
  sharp_actual_em_cross_complete G h g seed
    (sharp_actual_em_cross_length base (fun _ => columnBody.advance G h g u w mark))

end IU13B2.Dyadic.InternalTree.Loom
