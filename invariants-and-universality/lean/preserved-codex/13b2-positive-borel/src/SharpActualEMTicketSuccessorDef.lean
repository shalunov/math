import SharpActualEMSuccessor
import SharpActualEMTicketStepDef
import SharpActualEMTicketFrameDef
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 26000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

/-- Quantify over three internal objects in place of the external
frame witness and use the literal truth table to read every ticket. -/
theorem sharp_em_literal_ticket_bank_def (V : ZFCModel.{0}) (U A W R B Eval P : Nat) :
    V.D (fun s => SharpEMLiteralTicketBank V (s U) (s A) (s W) (s R) (s B) (s Eval) (s P)) := by
  have d : V.D (fun s =>
      (V.Map (s Eval) (s B) (s W) ∧ V.Onto (s Eval) (s B) (s W)) ∧
      (∃ C E T, sharpEMTicketFrame V (s A) (s U) C E T ∧ sharpEMTicketRead V (s U) C E T (s Eval)) ∧
      ∃ b l, SharpEMR3Order V (s B) (s R) b l (s P)) := by
    apply D.both (sharp_em_ticket_surjection_def V Eval B W)
    apply D.both
    · repeat apply D.some
      exact (sharp_em_ticket_frame_def V (A+3) (U+3) 2 1 0).both
        (sharp_em_ticket_read_def V (U+3) 2 1 0 (Eval+3))
    · repeat apply D.some
      exact sharp_em_ticket_order_def V (B+2) (R+2) 1 0 (P+2)
  apply d.congr
  intro s
  constructor
  · rintro ⟨⟨m,o⟩,⟨C,E,T,⟨J,p,syn,env,rfl,rfl,rfl⟩,read⟩,ord⟩
    exact ⟨m,o,⟨J,p,syn,env,(sharp_em_ticket_read_exact J).mp read⟩,ord⟩
  · intro h
    obtain ⟨J,p,syn,env,read⟩ := h.literal
    exact ⟨⟨h.map,h.onto⟩,⟨J.C,J.E,J.S,⟨J,p,syn,env,rfl,rfl,rfl⟩,
      (sharp_em_ticket_read_exact J).mpr read⟩,h.compare⟩

/-- The exact nominal successor including the bank, least-ticket map,
pullback, and prior-first order is definable in pure membership. -/
theorem sharp_em_successor_def (V : ZFCModel.{0}) (A U R W S : Nat) :
    V.D (fun s => sharpEMSuccessor V (s A) (s U) (s R) (s W) (s S)) := by
  unfold sharpEMSuccessor
  repeat apply D.some
  exact (sharp_em_literal_ticket_bank_def V (U+5) (A+5) (W+5) (R+5) 4 3 2).both
    (sharp_em_ticket_step_def V (U+5) (W+5) (R+5) 4 3 2 1 0 (S+5))

end IU13B2.Dyadic.InternalTree.Loom
