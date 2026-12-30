import IU13BNativeGStarCodedIIMove
import IU13BNativeGStarLiteralRawEdge

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 23000000

open IU16410 IU16410.ZFCModel
open IU13B2.Dyadic.InternalTree.Loom

namespace IU13B1.NativeGstar
variable {M : ZFCModel.{0}}

def CodedHistoryII (M : ZFCModel.{0})
    (ω zero X Types Arity Domain Elastic Roots Exceeds Payload Marks Ranked
      Length Prev Lens Words Subtypes Inputs rankX h y : M.obj) : Prop :=
  ∃ pkt n l k t u w x s pair prev lens words subtypes xs,
    M.atPair Ranked h pkt ∧ RoundFields M pkt n l k t u w x s ∧
    M.atPair Length h n ∧ M.atPair Prev h prev ∧ M.atPair Lens h lens ∧
    M.atPair Words h words ∧ M.atPair Subtypes h subtypes ∧ M.atPair Inputs h xs ∧
    pair = M.ordered t u ∧ y = M.ordered l pair ∧
    CodedGStarII M ω zero X Types Arity Domain Elastic Roots Exceeds Payload Marks
      n l k t u s rankX prev lens words subtypes xs

/-- Construct the literal II-move edge graph by separation on actual
coded histories and original candidate triples. Exact prior rows
are read off their six model-coded tables. -/
theorem actual_original_phase_A
    (Atoms : GStarAtoms M)
    {H Moves Payload Marks Types Ranked Length Prev Lens Words Subtypes Inputs
      PrevT LensT WordsT SubtypesT InputsT rankX : M.obj}
    (pm : M.Map Payload Atoms.types Types)
    (auth : ∀ u s t, Atoms.node u s t ↔ ActualPayloadNode M Payload Marks u s t)
    (lt : M.Map Length H M.omega) (pv : M.Map Prev H PrevT)
    (lt' : M.Map Lens H LensT) (wt : M.Map Words H WordsT)
    (st : M.Map Subtypes H SubtypesT) (it : M.Map Inputs H InputsT) :
    ∃ A,
      M.Rel H Moves A (CodedHistoryII M M.omega M.empty Atoms.X Atoms.types Atoms.arity
        Atoms.domain Atoms.elastic Atoms.root Atoms.exceeds Payload Marks Ranked
        Length Prev Lens Words Subtypes Inputs rankX) ∧
      ∀ h, M.mem h H →
        OriginalIIRowRead M Atoms h Moves A Ranked Length rankX (M.app Prev h)
          (M.app Lens h) (M.app Words h) (M.app Subtypes h) (M.app Inputs h) := by
  obtain ⟨A,a⟩ := M.relate H Moves
    (push M.omega (push M.empty (push Atoms.X (push Atoms.types (push Atoms.arity (push Atoms.domain (push Atoms.elastic (push Atoms.root (push Atoms.exceeds (push Payload (push Marks (push Ranked (push Length (push Prev (push Lens (push Words (push Subtypes (push Inputs (M.env rankX)))))))))))))))))))
    (fun q => CodedHistoryII M (q 2) (q 3) (q 4) (q 5) (q 6) (q 7) (q 8) (q 9) (q 10) (q 11) (q 12) (q 13) (q 14) (q 15) (q 16) (q 17) (q 18) (q 19) (q 20) (q 0) (q 1))
    (by
      unfold CodedHistoryII CodedGStarII CodedGStarNonroot CodedGStarPred RoundFields
      conv in (M.atPair _ _ (M.succ (M.succ _))) =>
        rw [show ∀ A u k, M.atPair A u (M.succ (M.succ k)) ↔
          (∃ p q, p = M.succ k ∧ q = M.succ p ∧ M.atPair A u q) from
            fun A u k => ⟨fun h => ⟨_, _, rfl, rfl, h⟩, by rintro ⟨_, _, rfl, rfl, h⟩; exact h⟩]
      sets16410)
  change M.Rel H Moves A (CodedHistoryII M M.omega M.empty Atoms.X Atoms.types Atoms.arity
    Atoms.domain Atoms.elastic Atoms.root Atoms.exceeds Payload Marks Ranked
    Length Prev Lens Words Subtypes Inputs rankX) at a
  refine ⟨A,a,?_⟩
  intro h hh y yy
  refine (a.2 _ _ hh yy).trans ⟨?_,?_⟩
  · rintro ⟨pkt,n,l,k,t,u,w,x,s,_,prev,lens,words,subtypes,xs,hr,
      ⟨_,_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,ln,pread,lread,wread,sread,xread,rfl,ye,hcode⟩
    let r : GStarRound M := ⟨n,l,k,t,u,w,x,s⟩
    have ex := (actual_coded_II_exact r pm auth).mp hcode
    rw [← map_at pv pread,← map_at lt' lread,← map_at wt wread,← map_at st sread,← map_at it xread] at ex
    exact ⟨r,hr,(map_at lt ln).symm,ye,ex⟩
  · rintro ⟨r,hr,hrLen,rfl,ex⟩
    have hc := (actual_coded_II_exact r pm auth).mpr ex
    have read : M.atPair Length h r.n := hrLen.symm ▸ (lt.2 _ hh).2
    exact ⟨packet r,r.n,r.l,r.k,r.t,r.u,r.w,r.x,r.s,_,_,_,_,_,_,hr,
      ⟨_,_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,read,(pv.2 _ hh).2,(lt'.2 _ hh).2,
      (wt.2 _ hh).2,(st.2 _ hh).2,(it.2 _ hh).2,rfl,rfl,hc⟩

end IU13B1.NativeGstar
