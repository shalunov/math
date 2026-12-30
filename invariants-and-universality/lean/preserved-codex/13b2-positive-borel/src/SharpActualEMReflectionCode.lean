import SharpActualEMFormulaGuard
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
open GuardedCode
variable {V : ZFCModel.{0}} {d : V.obj}

/-- A single literal code expresses that truth on every guarded trial
implies truth on every trial. Both universal instructions use the same
copy of the arbitrary internal body. The guard reads its variables in
the pushed assignment, including any nonstandard addresses supplied by t. -/
theorem sharp_actual_em_reflection_code (G : SharpEMDecoder V)
    (dc : V.mem d G.C) (φ : Formula) (t : Nat → V.obj)
    (tw : ∀ j, V.mem (t j) V.omega) :
    ∃ p, V.mem p G.C ∧ ∀ A W C E S a,
      sharpEMTicketFrame V A W C E S → V.Map a V.omega W →
      (V.atPair S p a ↔
        ((∀ y, V.mem y W → ∀ b, V.Map b V.omega W → sharpAssignmentPush V a b y →
          sharpClassSat V.mem (fun z => V.mem z W) (fun j => V.app b (t j)) φ →
          sharpEMInst V W S d a y) →
          ∀ y, V.mem y W → sharpEMInst V W S d a y)) := by
  obtain ⟨e,r,i,em,rm,iw,rfl,dec,gram⟩ := (G.literal.2.1 _).mp dc
  obtain ⟨L,n,il,nw,ln,reads⟩ := sharp_rooted_literal_reads G.literal.1 em rm gram dec iw
  have old : Program V G.P L n e r :=
    ⟨G.literal.1,em,rm,gram,dec,nw,ln,fun _ _ _ ul rd => (reads _ _ _ ul rd).2.2⟩
  obtain ⟨H,m,f,g,j,compiled,ext,jh,guard⟩ := old.compile φ t tw
  obtain ⟨f₁,g₁,cond,keep₁,row⟩ := compiled.addImp jh (ext.sub _ il)
  obtain ⟨f₂,g₂,guarded,keep₂,edge₁⟩ := cond.addAll (selfSucc V m)
  obtain ⟨f₃,g₃,univ,keep₃,edge₂⟩ := guarded.addAll (keep₂.sub _ (keep₁.sub _ (ext.sub _ il)))
  obtain ⟨f₄,g₄,final,keep₄,top⟩ :=
    univ.addImp (keep₃.sub _ (selfSucc _ _)) (selfSucc _ _)
  have keep₃₄ := keep₃.trans keep₄
  have keep₂₄ := keep₂.trans keep₃₄
  have keep := keep₁.trans keep₂₄
  refine ⟨_,final.code univ.bound,?_⟩
  intro A W C E S a frame am
  have copy (b : V.obj) (bm : V.Map b V.omega W) :
      V.atPair S (root V e r i) b ↔ V.atPair S (root V f₄ g₄ i) b := by
    have eq := sharp_actual_em_internal_frame_codes G frame
    obtain ⟨J,P,syn,full,rfl,_,rfl⟩ := frame
    have both (u : V.obj) (ul : V.mem u L) :
        V.mem (root V e r u) J.C ∧ V.mem (root V f₄ g₄ u) J.C := by
      rw [eq]
      exact ⟨old.code (old.index ul),final.code (old.index ul)⟩
    obtain ⟨R,matchR,roots⟩ := sharp_same_frame_root_match J syn both nw
      (ext.trans keep).reads (fun _ _ _ ul rd => (reads _ _ _ ul rd).2)
    have be := (full _).mpr bm
    exact sharp_paired_frame_truth J J matchR (both _ il).1 (both _ il).2 be be
      (roots _ il) (fun _ _ _ => Iff.rfl)
  have trial {y b : V.obj} (bm : V.Map b V.omega W) (pb : sharpAssignmentPush V a b y) :
      sharpEMInst V W S (root V e r i) a y ↔ V.atPair S (root V f₄ g₄ i) b := by
    refine Iff.trans ?_ (copy b bm)
    constructor
    · rintro ⟨u,um,pu,sat⟩
      exact sharp_assignment_push_unique am um bm pu pb ▸ sat
    · exact fun sat => ⟨b,bm,pb,sat⟩
  have left := (keep₃₄.reads _ _ _ (selfSucc _ _)).mp edge₁
  have right := (keep₄.reads _ _ _ (selfSucc _ _)).mp edge₂
  rw [final.imp univ.bound cond.bound guarded.bound top frame am,
    final.forallAt left frame am,final.forallAt right frame am]
  apply imp_congr
  · refine forall_congr' fun y => imp_congr_right fun _ => forall_congr' fun b =>
      imp_congr_right fun bm => imp_congr_right fun pb => ?_
    exact (final.imp compiled.bound (compiled.index jh) iw (keep₂₄.row (selfSucc _ _) row)
      frame bm).trans (imp_congr (guard final keep frame bm) (trial bm pb).symm)
  · constructor
    · intro all y yw
      obtain ⟨b,bm,pb⟩ := sharp_assignment_push_exists yw am
      exact (trial bm pb).mpr (all _ yw b bm pb)
    · exact fun all y yw b bm pb => (trial bm pb).mp (all y yw)

end IU13B2.Dyadic.InternalTree.Loom
