import SharpActualEMTicketFrames
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {U A W : V.obj}

/-- Retain the actual witnesses of the given marked Def certificate.
There is no second choice of decoder or of truth table. -/
theorem sharp_actual_em_ticket_literal_frame (d : sharpLiteralMarkedDef V A U W) :
    ∃ T : SharpTruthFrame V U A, ∃ p,
      sharpLiteralSyntax V p T.C T.EL T.ER T.ML T.MR T.Mk T.Fl T.Fr T.Bdy ∧
      (∀ a, V.mem a T.E ↔ V.Map a V.omega U) ∧
      ∀ X, V.mem X W ↔ ∃ c a, V.mem c T.C ∧ V.mem a T.E ∧ sharpFrameDefines T c a X := by
  obtain ⟨p,C,el,er,ml,mr,mk,fl,fr,bd,syn,dec⟩ := d
  obtain ⟨E,D,K,Y,L,R,Q,H,J,S,_,env,nodes,rk,ch,atom,quant,left,right,body,input,
    truth,_,_,rows⟩ := dec
  let T : SharpTruthFrame V U A :=
    ⟨C,E,D,K,el,er,ml,mr,mk,fl,fr,bd,Y,L,R,Q,H,S,nodes,fun a => (env a).mp,
      fun a x ha hx => by
        obtain ⟨b,bm,ab⟩ := sharp_assignment_push_exists hx ((env _).mp ha)
        exact ⟨b,(env _).mpr bm,ab⟩,
      rk,ch,atom,quant,left,right,body,truth⟩
  have read (c a x : V.obj) (cc : V.mem c C) (ae : V.mem a E) (xu : V.mem x U) :
      (∃ z, V.atPair J (V.ordered (V.ordered c a) x) z ∧ V.mem z S) ↔
        ∃ t, V.mem t E ∧ sharpAssignmentPush V a t x ∧ V.mem (V.ordered c t) S := by
    have ca := (nodes _).mpr ⟨c,a,cc,ae,rfl⟩
    constructor
    · rintro ⟨z,jz,zs⟩
      have zd := ((truth z).mp zs).1
      obtain ⟨c',a',t,e,rfl,push⟩ := (input _ _ _ ca xu zd).mp jz
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
      obtain ⟨_,_,_,te,eq⟩ := (nodes _).mp zd
      exact ⟨t,(ordered_inj (M := V) eq).2.symm ▸ te,push,zs⟩
    · rintro ⟨t,te,push,ts⟩
      have ct := (nodes _).mpr ⟨c,t,cc,te,rfl⟩
      exact ⟨_,(input _ _ _ ca xu ct).mpr ⟨c,a,t,rfl,rfl,push⟩,ts⟩
  refine ⟨T,p,syn,env,fun X => ?_⟩
  rw [rows]
  constructor
  · rintro ⟨i,hi,defX⟩
    obtain ⟨c,a,cc,ae,rfl⟩ := (nodes _).mp hi
    exact ⟨c,a,cc,ae,fun x => (defX x).trans (and_congr_right fun xu => read c a x cc ae xu)⟩
  · rintro ⟨c,a,cc,ae,defX⟩
    exact ⟨_,(nodes _).mpr ⟨c,a,cc,ae,rfl⟩,fun x =>
      (defX x).trans (and_congr_right fun xu => (read c a x cc ae xu).symm)⟩

end IU13B2.Dyadic.InternalTree.Loom
