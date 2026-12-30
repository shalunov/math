import SharpActualEMGuardedCodeTruth
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
open GuardedCode
variable {V : ZFCModel.{0}} {d k : V.obj}

/-- Retain the rooted part of the old record and its actual ranks.
The three new roots are internal indices beyond the retained region.
The body edge of the new universal root leads to a membership guard. -/
theorem sharp_actual_em_guarded_code_nodes (G : SharpEMDecoder V)
    (dc : V.mem d G.C) (kw : V.mem k V.omega) :
    ∃ p q, V.mem p G.C ∧ V.mem q G.C ∧ V.atPair G.Bdy p q ∧ sharpEMGuarded G q ∧
      ∀ A W C E S a, sharpEMTicketFrame V A W C E S → V.Map a V.omega W →
        (V.atPair S p a ↔ ∀ y, V.mem y W → V.mem y (V.app a k) → sharpEMInst V W S d a y) := by
  obtain ⟨e,r,i,em,rm,iw,rfl,dec,gram⟩ := (G.literal.2.1 _).mp dc
  obtain ⟨L,n,il,nw,ln,reads⟩ := sharp_rooted_literal_reads G.literal.1 em rm gram dec iw
  have old : Program V G.P L n e r :=
    ⟨G.literal.1,em,rm,gram,dec,nw,ln,fun _ _ _ ul rd => (reads _ _ _ ul rd).2.2⟩
  obtain ⟨e',r',new,keep,atom,imp,body⟩ := old.guard il kw
  have sw := V.laws.infinity.1.2 _ nw
  have tw := V.laws.infinity.1.2 _ sw
  obtain ⟨_,_,_,_,ml,mr,_,fl,fr,bd⟩ := G.literal
  have pq := new.child bd body
  have lc := new.code nw
  have qc := new.code sw
  have pc := new.code tw
  have guard : sharpEMGuarded G (root V e' r' (V.succ n)) := by
    refine ⟨_,_,k,lc,new.code iw,kw,
      new.child fl ((imp _ _).mpr (.inl ⟨rfl,rfl⟩)),
      new.child fr ((imp _ _).mpr (.inr ⟨rfl,rfl⟩)),?_,?_⟩
    · exact (ml.2 _ _ lc V.laws.infinity.1.1).mpr
        ((emCompiler_sharp_literal_root_read V e' r' n _ _).mpr
          ((atom _ _).mpr (.inl ⟨rfl,rfl⟩)))
    · exact (mr.2 _ _ lc (V.laws.infinity.1.2 _ kw)).mpr
        ((emCompiler_sharp_literal_root_read V e' r' n _ _).mpr
          ((atom _ _).mpr (.inr ⟨rfl,rfl⟩)))
  refine ⟨_,_,pc,qc,pq,guard,?_⟩
  intro A W C E S a f am
  have copy (b : V.obj) (bm : V.Map b V.omega W) :
      V.atPair S (root V e r i) b ↔ V.atPair S (root V e' r' i) b := by
    have eq := sharp_actual_em_internal_frame_codes G f
    obtain ⟨J,P,syn,full,rfl,_,rfl⟩ := f
    have both (u : V.obj) (ul : V.mem u L) :
        V.mem (root V e r u) J.C ∧ V.mem (root V e' r' u) J.C := by
      have uw := V.omega_ord.1 _ nw _ (ln _ ul)
      rw [eq]
      exact ⟨old.code uw,new.code uw⟩
    obtain ⟨R,matchR,roots⟩ := sharp_same_frame_root_match J syn both nw keep
      (fun _ _ _ ul rd => (reads _ _ _ ul rd).2)
    have be := (full _).mpr bm
    exact sharp_paired_frame_truth J J matchR (both _ il).1 (both _ il).2 be be
      (roots _ il) (fun _ _ _ => Iff.rfl)
  rw [sharp_actual_em_quantifier_clause G f pc qc pq am]
  refine forall_congr' fun y => imp_congr_right fun yw => ?_
  obtain ⟨b,bm,pb⟩ := sharp_assignment_push_exists yw am
  have instanceAt (c : V.obj) : sharpEMInst V W S c a y ↔ V.atPair S c b := by
    constructor
    · rintro ⟨t,tm,pt,sat⟩
      exact sharp_assignment_push_unique am tm bm pt pb ▸ sat
    · exact fun sat => ⟨b,bm,pb,sat⟩
  rw [instanceAt,instanceAt,new.imp sw nw iw imp f bm]
  exact imp_congr (new.atom nw kw atom f am bm pb) (copy _ bm).symm

/-- A single decoded program implements bounded universal quantification
over the selected assignment value, uniformly in the frame and the mark.
Both the body and the variable index may be nonstandard. -/
theorem sharp_actual_em_guarded_code (G : SharpEMDecoder V)
    (dc : V.mem d G.C) (kw : V.mem k V.omega) :
    ∃ p, V.mem p G.C ∧ ∀ A W C E S a,
      sharpEMTicketFrame V A W C E S → V.Map a V.omega W →
      (V.atPair S p a ↔ ∀ y, V.mem y W → V.mem y (V.app a k) → sharpEMInst V W S d a y) := by
  obtain ⟨p,_,pc,_,_,_,read⟩ := sharp_actual_em_guarded_code_nodes G dc kw
  exact ⟨p,pc,read⟩

end IU13B2.Dyadic.InternalTree.Loom
