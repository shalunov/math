import SharpActualEMFormulaProgram
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
open GuardedCode
variable {V : ZFCModel.{0}} {d : V.obj}

/-- Guard an arbitrary internal body by an ordinary formula. The addresses
t refer to the pushed assignment, where slot zero holds the trial y.
One literal code works in every frame, independently of the mark. -/
theorem sharp_actual_em_formula_guard (G : SharpEMDecoder V)
    (dc : V.mem d G.C) (φ : Formula) (t : Nat → V.obj)
    (tw : ∀ j, V.mem (t j) V.omega) :
    ∃ p, V.mem p G.C ∧ ∀ A W C E S a,
      sharpEMTicketFrame V A W C E S → V.Map a V.omega W →
      (V.atPair S p a ↔ ∀ y, V.mem y W → ∀ b, V.Map b V.omega W →
        sharpAssignmentPush V a b y →
        sharpClassSat V.mem (fun z => V.mem z W) (fun j => V.app b (t j)) φ →
        sharpEMInst V W S d a y) := by
  obtain ⟨e,r,i,em,rm,iw,rfl,dec,gram⟩ := (G.literal.2.1 _).mp dc
  obtain ⟨L,n,il,nw,ln,reads⟩ := sharp_rooted_literal_reads G.literal.1 em rm gram dec iw
  have old : Program V G.P L n e r :=
    ⟨G.literal.1,em,rm,gram,dec,nw,ln,fun _ _ _ ul rd => (reads _ _ _ ul rd).2.2⟩
  obtain ⟨H,m,f,g,j,compiled,ext,jh,guard⟩ := old.compile φ t tw
  obtain ⟨f₁,g₁,cond,keep₁,row⟩ := compiled.addImp jh (ext.sub _ il)
  obtain ⟨f₂,g₂,final,keep₂,body⟩ := cond.addAll (selfSucc V m)
  have keep := keep₁.trans keep₂
  refine ⟨_,final.code cond.bound,?_⟩
  intro A W C E S a frame am
  have copy (b : V.obj) (bm : V.Map b V.omega W) :
      V.atPair S (root V e r i) b ↔ V.atPair S (root V f₂ g₂ i) b := by
    have eq := sharp_actual_em_internal_frame_codes G frame
    obtain ⟨J,P,syn,full,rfl,_,rfl⟩ := frame
    have both (u : V.obj) (ul : V.mem u L) :
        V.mem (root V e r u) J.C ∧ V.mem (root V f₂ g₂ u) J.C := by
      rw [eq]
      exact ⟨old.code (old.index ul),final.code (old.index ul)⟩
    obtain ⟨R,matchR,roots⟩ := sharp_same_frame_root_match J syn both nw
      (ext.trans keep).reads (fun _ _ _ ul rd => (reads _ _ _ ul rd).2)
    have be := (full _).mpr bm
    exact sharp_paired_frame_truth J J matchR (both _ il).1 (both _ il).2 be be
      (roots _ il) (fun _ _ _ => Iff.rfl)
  rw [final.forallAt body frame am]
  refine forall_congr' fun y => imp_congr_right fun _ => forall_congr' fun b =>
    imp_congr_right fun bm => imp_congr_right fun pb => ?_
  have trial : sharpEMInst V W S (root V e r i) a y ↔ V.atPair S (root V e r i) b := by
    constructor
    · rintro ⟨u,um,pu,sat⟩
      exact sharp_assignment_push_unique am um bm pu pb ▸ sat
    · exact fun sat => ⟨b,bm,pb,sat⟩
  exact (final.imp compiled.bound (compiled.index jh) iw (keep₂.row (selfSucc _ _) row)
    frame bm).trans (imp_congr (guard final keep frame bm) (trial.trans (copy b bm)).symm)

end IU13B2.Dyadic.InternalTree.Loom
