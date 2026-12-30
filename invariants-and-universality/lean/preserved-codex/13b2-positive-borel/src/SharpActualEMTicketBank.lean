import SharpActualEMOrdinalRow
import SharpActualEMTicketLiteralFrame
import SharpActualEMTicketValuePrelude
import SharpActualEMTicketOrderPrelude
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 19000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {U W A R : V.obj}

/-- The original level has exactly the values of finite tickets from
the very frame witnessing the given Def certificate. -/
theorem sharp_actual_em_ticket_literal_values (d : sharpLiteralMarkedDef V A U W) :
    ∃ T : SharpTruthFrame V U A, ∃ p,
      sharpLiteralSyntax V p T.C T.EL T.ER T.ML T.MR T.Mk T.Fl T.Fr T.Bdy ∧
      (∀ a, V.mem a T.E ↔ V.Map a V.omega U) ∧
      (∀ X, V.mem X W ↔ ∃ q, sharpDefTicketValue T q X) ∧
      ∀ q X Y, sharpDefTicketValue T q X → sharpDefTicketValue T q Y → X = Y := by
  obtain ⟨T,p,syn,full,rows⟩ := sharp_actual_em_ticket_literal_frame d
  refine ⟨T,p,syn,full,fun X => ?_,fun _ _ _ h k => sharp_def_ticket_unique_value T syn h k⟩
  constructor
  · intro hx
    obtain ⟨c,a,cc,ae,body⟩ := (rows X).mp hx
    exact sharp_def_ticket_covers_row T syn cc ae body
  · rintro ⟨q,b,C,i,R,t,e,k,a,eq,rep,body⟩
    obtain ⟨b',C',i',R',t',eq',_,_,hi,ae,_,_,codes,_,_,_⟩ := rep
    obtain ⟨_,_,ie,_,_⟩ := sharp_def_ticket_fields (eq.symm.trans eq')
    exact (rows X).mpr ⟨_,a,ie.symm ▸ codes i' hi,ae,body⟩

/-- The finite stock and evaluation graph from layer 6
SharpActualCanonicalSuccessorSkolemR3, lines 500–554. Keeping the frame
as an argument preserves its syntax and full assignment certificate. -/
theorem sharp_actual_em_ticket_bank_for_frame (T : SharpTruthFrame V U A)
    (whole : ∀ X, V.mem X W ↔ ∃ q, sharpDefTicketValue T q X)
    (unique : ∀ q X Y, sharpDefTicketValue T q X → sharpDefTicketValue T q Y → X = Y) :
    ∃ B Eval, V.Map Eval B W ∧ V.Onto Eval B W ∧
      (∀ q, V.mem q B ↔ ∃ X, sharpDefTicketValue T q X) ∧
      ∀ q X, V.atPair Eval q X ↔ sharpDefTicketValue T q X := by
  let tags := sharpTag V 8
  obtain ⟨TU,tu⟩ := V.cartesian tags V.omega
  obtain ⟨Rows,rows⟩ := V.cartesian TU V.omega
  obtain ⟨Asgn,asgn⟩ := V.cartesian V.omega U
  obtain ⟨Pair,pair⟩ := V.cartesian (V.power Rows) (V.power Asgn)
  obtain ⟨Roots,rt⟩ := V.cartesian V.omega Pair
  obtain ⟨Scopes,sc⟩ := V.cartesian (V.power V.omega) Roots
  obtain ⟨Tickets,tk⟩ := V.cartesian V.omega Scopes
  have inStock (q X : V.obj) (h : sharpDefTicketValue T q X) : V.mem q Tickets := by
    obtain ⟨b,C,i,R,r,e,k,a,rfl,rep,body⟩ := h
    obtain ⟨b',C',i',R',r',eq,bw,cb,ic,ae,rm,agree,codes,read,bt,typed⟩ := rep
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := sharp_def_ticket_fields eq
    have cw : V.sub C V.omega := fun x xc => V.omega_ord.1 _ bw _ (cb _ xc)
    have rw : V.sub R Rows := by
      intro p pr
      obtain ⟨t,u,v,tt,uc,vb,rfl⟩ := typed _ pr
      exact (rows _).mpr ⟨_,_,(tu _).mpr ⟨_,_,tt,cw _ uc,rfl⟩,V.omega_ord.1 _ bw _ vb,rfl⟩
    have ew : V.sub r Asgn := by
      intro p pr
      obtain ⟨n,nb,rfl⟩ := rm.1 _ pr
      exact (asgn _).mpr ⟨_,_,V.omega_ord.1 _ bw _ nb,(rm.2 _ nb).1,rfl⟩
    have iw := cw i ic
    refine (tk _).mpr ⟨_,_,bw,(sc _).mpr ⟨_,_,(V.laws.power_spec _ _).mpr cw,?_ ,rfl⟩,rfl⟩
    exact (rt _).mpr ⟨_,_,iw,(pair _).mpr ⟨_,_,(V.laws.power_spec _ _).mpr rw,
      (V.laws.power_spec _ _).mpr ew,rfl⟩,rfl⟩
  let env := push V.omega (push V.empty (push tags (push (sharpChildrenTags V)
    (push T.C (push T.E (push T.S (V.env U)))))))
  let v (s : Nat → V.obj) := sharpDefTicketValueAt V (s 2) (s 3) (s 4) (s 5) (s 6)
    (s 7) (s 8) (s 9) (s 1) (s 0)
  have vd : V.D v := sharp_def_ticket_value_at_def V 2 3 4 5 6 7 8 9 1 0
  obtain ⟨B,br⟩ := V.cut Tickets env
    (fun s => ∃ x, v (push x s)) (D.some vd)
  have br' (q : V.obj) : V.mem q B ↔ ∃ X, sharpDefTicketValue T q X := by
    rw [br]
    exact ⟨fun ⟨_,x,h⟩ => ⟨x,(sharp_def_ticket_value_at_exact T q x).mp h⟩,
      fun ⟨x,h⟩ => ⟨inStock q x h,x,(sharp_def_ticket_value_at_exact T q x).mpr h⟩⟩
  obtain ⟨F,r⟩ := V.relate B W env (fun s => v (push (s 1) (push (s 0) (fun i => s (i+2)))))
    (by
      change V.D (fun s => sharpDefTicketValueAt V (s 5) (s 6) (s 7) (s 8) (s 9)
        (s 10) (s 11) (s 12) (s 0) (s 1))
      exact sharp_def_ticket_value_at_def V 5 6 7 8 9 10 11 12 0 1)
  have r' : V.Rel B W F (sharpDefTicketValue T) := by
    refine ⟨r.1,fun q X qb xw => (r.2 _ _ qb xw).trans ?_⟩
    exact sharp_def_ticket_value_at_exact T q X
  obtain ⟨fm,fr⟩ := r'.map (fun q qb => by
    obtain ⟨x,h⟩ := (br' _).mp qb
    exact ⟨x,(whole _).mpr ⟨q,h⟩,h,fun y _ hy => unique _ _ _ hy h⟩)
  have reads (q X : V.obj) : V.atPair F q X ↔ sharpDefTicketValue T q X :=
    ⟨fun h => by
      have p := pair_domain fm h
      exact (r'.2 _ _ p.1 p.2).mp h,
      fun h => (r'.2 _ _ ((br' _).mpr ⟨X,h⟩) ((whole _).mpr ⟨q,h⟩)).mpr h⟩
  exact ⟨B,F,fm,fun X xw => by
    obtain ⟨q,h⟩ := (whole _).mp xw
    exact ⟨q,(br' _).mpr ⟨X,h⟩,map_at fm ((reads _ _).mpr h)⟩,br',reads⟩

/-- Bank existence itself needs only the marked Def read and the old
wellorder. Transitivity enters when extending that order. -/
theorem sharp_actual_em_literal_bank_of_def
    (old : SharpActualSetWellorder V U R) (d : sharpLiteralMarkedDef V A U W) :
    ∃ B Eval P, SharpEMLiteralTicketBank V U A W R B Eval P := by
  obtain ⟨T,p,syn,full,whole,unique⟩ := sharp_actual_em_ticket_literal_values d
  obtain ⟨B,F,fm,fo,domain,read⟩ := sharp_actual_em_ticket_bank_for_frame T whole unique
  obtain ⟨b,l,P,bm,po,bd,localRead,edge⟩ :=
    sharp_actual_def_ticket_order T old (fun q h => (domain q).mp h)
  exact ⟨B,F,P,fm,fo,⟨T,p,syn,full,read⟩,⟨b,l,bm,po,bd,localRead,edge⟩⟩

/-- A single successor with all the data required by a ticket history.
The empty predecessor is allowed for the literal Def operation. Its
separate singleton base rule is used by the marked history instead. -/
theorem sharp_actual_em_literal_bank_extension (trans : V.isTrans U)
    (old : SharpActualSetWellorder V U R) (d : sharpLiteralMarkedDef V A U W) :
    V.sub U W ∧ ∃ B Eval P K Q S J, SharpEMLiteralTicketBank V U A W R B Eval P ∧
      SharpEMTicketStep V U W R B Eval P K Q S ∧
      V.Rel W B J (fun x i => V.atPair Eval i x) ∧ SharpEMChoice V W B P J W K ∧
      sharpEMMinima V W S := by
  have sub : V.sub U W := by
    by_cases empty : U = V.empty
    · exact fun x xu => (V.laws.empty_spec x (empty ▸ xu)).elim
    · exact sharp_em_marked_def_base_contains_transitive (Par := A) (.inr ⟨empty,d⟩) trans
  obtain ⟨B,E,P,bank⟩ := sharp_actual_em_literal_bank_of_def old d
  obtain ⟨K,Q,S,J,step,rel,choice,minima,_⟩ := sharp_actual_em_literal_ticket_unique sub old bank
  exact ⟨sub,B,E,P,K,Q,S,J,bank,step,rel,choice,minima⟩

theorem sharp_actual_em_literal_bank_exists (trans : V.isTrans U)
    (old : SharpActualSetWellorder V U R) (d : sharpLiteralMarkedDef V A U W) :
    ∃ B Eval P, SharpEMLiteralTicketBank V U A W R B Eval P := by
  obtain ⟨_,B,E,P,_,_,_,_,bank,_⟩ := sharp_actual_em_literal_bank_extension trans old d
  exact ⟨B,E,P,bank⟩

end IU13B2.Dyadic.InternalTree.Loom
