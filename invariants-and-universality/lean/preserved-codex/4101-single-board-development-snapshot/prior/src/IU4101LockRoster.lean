import IU4101FusionWitness
import IU4101LimitCoordinateMatch
open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101OrdinalAlphabet IU4101PhysicalEdgeRows IU4101LimitActualPath
open IU4101ConeSupport IU4101LimitLocation IU4101FrozenAncestors IU4101PhysicalFreeze IU4101TypedGuardTests
open IU4101TwoSortStage IU4101NumericBorel IU4101OrderedNumericWords IU4101DepthSort
open IU4101DemandCoordinates IU4101SortedDemandClosure IU4101ContinuationDenseLean
open IU4101SignedDemandRoster IU4101CoreRequestSequence IU4101SingleMatching
open IU4101SingleTreeDock IU4101TemporaryTreeCompletion IU4101MatchingCertificate
open IU4101FreezeRoster IU4101ClosedPathFreeze IU4101FiniteTreeExtension IU4101FiniteBasis
open IU4101ClosedShapeCode IU4101SignedBasis IU4101Fusion IU4102.Native Classical
noncomputable section
namespace IU4101Lock
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 50000000
set_option maxRecDepth 17500

variable {P : RawPlan M} {L W U x y : M.obj} {w p q : N M}


def inverseDigit (P : RawPlan M) (U : M.obj) (q : N M) :=
  pick 0 (fun k : N M => IU4102.rel U (rank P.I (lo q)) k.v (hi q).v)

theorem inverse_code (P : RawPlan M) (U : M.obj) {q : Γ → N M} (dq : Num A q) :
    Num A (fun t => inverseDigit P U (q t)) := by
  apply Num.pick
  exact rel_code' (V.const U) (rank_code (V.const _) dq.up.lo)
    (Num.norm (V.last A)).v dq.up.hi.v

def fromTarget (P : RawPlan M) (U : M.obj) (q : N M) :=
  cp (lo q) (inverseDigit P U q)

theorem inverse_hit (act : TreeAction M.omega P.a L W U) (valid : active P (lo q)) :
    IU4102.rel U (rank P.I (lo q)) (inverseDigit P U q).v (hi q).v := by
  obtain ⟨k,h⟩ := act.ontoAt (active_mem valid) (hi q).ok
  let n : N M := ⟨k,(act.types h).2.1⟩
  have eq : inverseDigit P U q = n :=
    pick_spec (y:=n) (p:=fun j : N M => IU4102.rel U (rank P.I (lo q)) j.v (hi q).v)
      h (fun _ a => N.ext (act.distinct a h))
  rw [eq]
  exact h

def moveList (P : RawPlan M) (U : M.obj) (r : N M) :=
  tab (lo r) (fun j => cp (fromTarget P U (look r j)) (look r j))

theorem moves (P : RawPlan M) (U : M.obj) (r : N M) {p q : N M} :
    Meets (moveList P U r) p q ↔ Member r q ∧ fromTarget P U q = p := by
  let f := fun j => cp (fromTarget P U (look r j)) (look r j)
  have code : Inside f := by
    let a := (Num.const r).look (Num.norm (V.root M))
    exact graph_exists ((a.lo.cp (inverse_code P U a)).cp a)
  simp only [Meets,moveList,lo_tab]
  constructor
  · rintro ⟨j,jr,h⟩
    have e : cp (fromTarget P U (look r j)) (look r j) = cp p q :=
      (look_tab code jr).symm.trans h
    have qe : look r j = q := by simpa only [hi_cp] using congrArg hi e
    rw [qe] at e
    exact ⟨⟨j,jr,qe⟩,by simpa only [lo_cp] using congrArg lo e⟩
  · rintro ⟨⟨j,jr,rfl⟩,rfl⟩
    exact ⟨j,jr,look_tab code jr⟩

theorem roster_extension (trees : AddressTrees M.omega P.a L W)
    (act : TreeAction M.omega P.a L W U)
    (old : ClosedShape P L W w) (com : Completes P.a P.I U w)
    {r : N M} (typed : ∀ j : N M, j < lo r → active P (lo (look r j)))
    (has : ∃ a, Member r a) :
    ∃ t, Pre w t ∧ lo w < lo t ∧ ClosedShape P L W t ∧ Completes P.a P.I U t ∧
      ∀ q, Member r q → TargetUsed t q := by
  let s := closedWord P L W r
  let v := moveList P U s
  let t := append w v
  obtain ⟨incl,valid,parents⟩ := actual_sorted_closure trees typed
  have extend (a : N M) (ha : Member s a) : TargetUsed t a :=
    ⟨fromTarget P U a,append_meets_iff.mpr (.inr ((moves P U s).mpr ⟨ha,rfl⟩))⟩
  have resp : Respects P U t := by
    intro i j h
    rcases append_meets_iff.mp h with m|m
    · have a := old.2.2 i j m
      exact ⟨old.1.2.1 i j m,com _ _ m _ (active_mem a) a⟩
    obtain ⟨⟨k,ks,rfl⟩,rfl⟩ := (moves P U s).mp m
    simp only [SameRank,fromTarget,lo_cp,hi_cp,true_and]
    exact inverse_hit act (valid k ks)
  have strict : lo w < lo t := by
    obtain ⟨a,h⟩ := has
    obtain ⟨k,ks,_⟩ := incl a h
    have h0 : 0 < lo v := by
      unfold v moveList
      rw [lo_tab]
      rcases zle k with e|l
      · exact e.symm ▸ ks
      · exact IU823FO.trans l ks
    unfold t
    rw [append_length]
    have lt := strictR (lo w) h0
    rwa [plus_zero_right] at lt
  obtain ⟨cons,par⟩ := respects_coherence act resp
  refine ⟨t,⟨(append_left w v).1,fun i h => ((append_left w v).2 i h).symm⟩,strict,
    ⟨⟨cons,fun i j ij => (resp i j ij).1,par⟩,?_,?_⟩,?_,fun q h => extend q (incl q h)⟩
  · intro i j ij a aa ia u ua n h b ha nu down
    rcases append_meets_iff.mp ij with m|m
    · obtain ⟨k,e⟩ := old.2.1 _ _ m a aa ia u ua n h b ha nu down
      exact ⟨k,append_meets_iff.mpr (.inl e)⟩
    obtain ⟨⟨k,ks,rfl⟩,rfl⟩ := (moves P U s).mp m
    simp only [fromTarget,lo_cp] at ia
    rw [← (active_read (P:=P) ia).1] at down
    apply extend
    rcases parents k ks u ua n h b ha nu down with e|⟨l,lk,e⟩
    · exact ⟨k,ks,e⟩
    · exact ⟨l,IU823FO.trans lk ks,e⟩
  · intro i j ij
    rcases append_meets_iff.mp ij with m|m
    · exact old.2.2 i j m
    obtain ⟨⟨k,ks,rfl⟩,rfl⟩ := (moves P U s).mp m
    simpa only [fromTarget,lo_cp] using valid k ks
  · intro i j ij a _ av
    exact (active_read av).1 ▸ (resp i j ij).2

end IU4101Lock
