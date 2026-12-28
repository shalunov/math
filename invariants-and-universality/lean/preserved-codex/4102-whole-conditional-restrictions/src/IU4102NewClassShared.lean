import IU4102NewClassFresh

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101RawPayload IU4101ActualRankQueries IU4101OrdinalAlphabet
open IU4101Fusion IU4101Chart IU4101Lock IU4102.Native
open IU4101PhysicalEdgeRows IU4101LimitLocation IU4101PhysicalRecordRestriction
open IU4101PhysicalPacketRoster IU4101PhysicalLookupJoin IU4101RenderedRestrictionWords
noncomputable section
namespace IU4102PreparedSplit
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 86000000
set_option maxRecDepth 22000

variable (s : Setting M) (h : Batch M)
variable {D₀ H d t x k i j c c' p p' q q' : M.obj} {m n l r U V' : N M}

open IU4101NumericBorel IU4101RecordKeyFilter IU4101RestrictionSemanticCongruence
open IU4101PhysicalKeyBorel IU4101SuccessorRecords IU4101RenderVectors Classical
open IU4101UpperRenderedWord IU4101ActualSuccessorNOR IU4101PhysicalLabelWord
open IU4101SuccessorAlphabet IU4101MarkerSpine IU4101DepthSort
variable {a b u z : N M}

open IU4101PhysicalCandidate IU4101OrdinalWords IU4101LimitActualPath IU4101TwoSortStage

open IU4101RankLabelledDemands IU4101PhysicalInteger IU4101PhysicalWordSemantics
open IU4101RecordPayloadIdentity IU4101CanonicalDemandTransfer IU4101UpperSemanticPlacement
open IU4101CanonicalRawPoint IU4101OrderedNumericWords IU4101PhysicalMainWindow
open IU4101MixedPhysicalPlacement IU4101ActualMixedChild IU4101LookupBank IU4101MarkerOwnership
variable {K : M.obj} {low up downBits upBits part bound W : N M}

/-- Copy an arbitrary main word from the matchable subalphabet. Empty
triple data suffices for realizing both sides of a new shared class. -/
theorem common_record (act : Actual s h D₀) (e : Earlier s h d t k)
    (ia : M.mem i s.P.a) (ki : IU4102.succ k i)
    (ok : Over s (extraAlphabet s h d t k i) d i W)
    (eq : realize s.P s.B s.C s.E d (full s d i n) =
      recordAt s.P s.B s.C s.E d (rankIndex s.P k) (rankIndex s.P i)
        (cp a (cp W (cp 0 0)))) :
    ∃ r, Restricted s (shared (bookOf s h) d t k) d t k i n r := by
  let H := shared (bookOf s h) d t k
  let u := rankIndex s.P k
  let z := rankIndex s.P i
  let w := pairedWord s H d t u z W
  have leg : LogicalRecord s.P s.B s.C s.E t u z
      (recordAt s.P s.B s.C s.E t u z (cp a (cp w (cp 0 0)))) :=
    encoded_record.mpr ⟨_,by rw [hi_cp,hi_cp]; exact empty_rows s t u,rfl⟩
  obtain ⟨r,par,er⟩ := put_across s h act e ia ki n leg
  obtain ⟨sn,wn,ln,_⟩ := realize_code_fields s (full_ranks s ia ki d n) eq
  obtain ⟨sr,wr,lr,_⟩ := realize_code_fields s (full_ranks s ia ki t r) er
  have kn := kept_empty s H d u (a:=full s d i n) (ln.trans (lo_cp _ _))
  have kr := kept_empty s H t u (a:=full s t i r) (lr.trans (lo_cp _ _))
  have view := match_self s (adj_self s e.left ia ki) (shared_left (bookOf s h) d t k) wn
  exact ⟨r,restricted_of_fields s ia ki
    ⟨sn.trans sr.symm,par.1,par.2,view.chain (extra_word s h ok wr),kn.trans kr.symm,
      fun j hj => (lt0 j (kn ▸ hj)).elim⟩⟩

/-- Joint production. Lower requests are indexed once by their common
vertices. Each prescribed answer is also read on the other diagram. -/
theorem common_class (act : Actual s h D₀) (e : Earlier s h d t k)
    (ia : M.mem i s.P.a) (ki : IU4102.succ k i) (ij : IU4102.succ i j)
    (target : ClassTargets s h (shared (bookOf s h) d t k)
      (extraAlphabet s h d t k i) d k i j low up)
    (m downBits upBits part bound : N M) :
    ∃ n r : N M, Siblings M.omega s.P.a s.L s.W i m.v n.v ∧
      lo (integer (full s d i n)) = part ∧
      integer (full s d i n) = integer (full s t i r) ∧
      FreshClass s (shared (bookOf s h) d t k) d k i bound n ∧
      FreshClass s (shared (bookOf s h) t d k) t k i bound r ∧
      Restricted s (shared (bookOf s h) d t k) d t k i n r ∧
      ClassBitsAt s h d k i j low up downBits upBits n ∧
      ∀ x, x < lo low → ∃ l, SameView (bookOf s h) d t k (look low x) l ∧
        answer s h t k i r l = IU823FO.bool (look downBits x) := by
  let g := classGuard s d i bound
  let g' := classGuard s t i bound
  obtain ⟨n,y,T,sib,hp,big,eq,ok,read,bits⟩ := class_from s h act e.left ia ki ij target
    (fun _ yes => extra_marker s h ia ki yes)
    m (cp 0 0) _ downBits upBits part (plus g g') (empty_rows s d _)
  have good : Over s (extraAlphabet s h d t k i) d i (append (cp 0 0) T) :=
    within_append s (empty_over s _ _ _) ok
  obtain ⟨r,hit⟩ := common_record s h act e ia ki good read
  have same := restricted_integer s hit
  have large : plus g g' < integer (full s d i n) := eq.symm ▸ big
  refine ⟨n,r,sib,(congrArg lo eq).trans hp,same,
    fresh_class s _ _ (llt (leP g g') large),
    fresh_class s _ _ (llt (leQ g g') (same ▸ large)),hit,bits,?_⟩
  intro x hx
  obtain ⟨l,view⟩ := ((side s h act e).exactWord _).mpr (target.lowOn x hx)
  exact ⟨l,view,(restricted_answer s h hit (target.lowOn x hx) view).symm.trans (bits.1 x hx)⟩

#print axioms common_record
#print axioms common_class

end IU4102PreparedSplit
