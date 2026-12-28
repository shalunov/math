import IU4102RestrictedPair
import IU4102RestrictedWitness
import IU4101CanonicalDemandTransfer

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

theorem parent_parts (d : M.obj) (sib : Siblings M.omega s.P.a s.L s.W i m.v n.v) :
    parentPart (full s d i m) = parentPart (full s d i n) := by
  by_cases ex : ∃ (w : M.obj) (r : N M), PhysicalParent M.omega s.P.a s.L s.W i m.v w r.v
  · obtain ⟨w,r,pp⟩ := ex
    rw [packet_parent s d pp,packet_parent s d (k:=n) (n:=r) ((sib w r.v).mp pp)]
  rw [parent_absent s ex,parent_absent s (m:=n) (by
    rintro ⟨w,r,pn⟩; exact ex ⟨w,r,(sib w _).mpr pn⟩)]

/-- Place a legal physical packet under the requested parent. The numbering
may change aliases, preserving every actual incident lookup. -/
theorem place_physical (_act : Actual s h D₀) (_hd : M.mem d s.P.X)
    (ia : M.mem i s.P.a) (pr : IU4102.succ k i) (m : N M)
    (ranks : sRank a = rankIndex s.P k ∧ rRank a = rankIndex s.P i)
    (par : parentPart a = parentPart (full s d i m))
    (dist : Distinct s.P s.B s.C s.E d (rankIndex s.P k) (triples a)) :
    ∃ n : N M, Siblings M.omega s.P.a s.L s.W i m.v n.v ∧
      realize s.P s.B s.C s.E d (full s d i n) = realize s.P s.B s.C s.E d a ∧
      (∀ l, answer s h d k i n l = bit h.table (edgeWord (rankIndex s.P i)
        (lo (term (bookOf s h) d k l)) (restriction s.P s.T s.B s.C s.E d
          (withTests a (hi (term (bookOf s h) d k l)))))) ∧
      ∀ j, M.mem j s.P.a → IU4102.succ i j → ∀ l,
        answer s h d i j l n = bit h.table (edgeWord (rankIndex s.P j)
          (physicalLabel a) (trial s d j l (physicalWord s.P a))) := by
  have leg := realized_legal (q:=a) (show Distinct s.P s.B s.C s.E d (sRank a)
    (triples a) by rw [ranks.1]; exact dist)
  rw [ranks.1,ranks.2,← IU4101MixedWarmChild.before_eq_index s.trees.height ia pr] at leg
  obtain ⟨n,sib,eq⟩ := put_record s m leg
  have ka := s.trees.height.1 _ ia _ (IU4103.succMem pr)
  obtain ⟨ek,ak⟩ := rank_index_actual (P:=s.P) ka
  obtain ⟨ei,ai⟩ := rank_index_actual (P:=s.P) ia
  let q := full s d i n
  obtain ⟨sr,rr⟩ := full_ranks s ia pr d n
  have ls := sr.trans ranks.1.symm
  have lr := rr.trans ranks.2.symm
  have pa := (parent_parts s d sib).symm.trans par.symm
  have sem := record_readback ls lr pa eq
  have sa : active s.P (sRank q) := sr.symm ▸ ak
  have ra : active s.P (rRank q) := rr.symm ▸ ai
  have adj : IU4102.succ (rank s.P.I (sRank q)) (rank s.P.I (rRank q)) := by
    unfold q
    rwa [sr,rr,ek,ei]
  refine ⟨n,sib,eq,?_,?_⟩
  · intro l
    let u := hi (term (bookOf s h) d k l)
    have e := restriction_congr (T:=s.T)
      (by simpa only [s_test] using ls)
      (by simpa only [r_test] using lr)
      (by simpa only [s_test] using sa)
      (by simpa only [r_test] using ra)
      (by simpa only [s_test,r_test] using adj)
      (semantic_new_tests (U:=u) (V:=u) sem)
      (by simp only [read_test]; exact ⟨rfl,fun _ _ => rfl⟩)
    exact congrArg (fun t => bit h.table (edgeWord (rankIndex s.P i)
      (lo (term (bookOf s h) d k l)) t)) e
  intro j ja ij l
  have labs := label_readback pa sem
  have word := word_of_record_semantic ls lr sa ra (.inl adj) sem
  obtain ⟨ss,rz⟩ := full_ranks s ja ij d l
  obtain ⟨ej,az⟩ := rank_index_actual (P:=s.P) ja
  let b := full s d j l
  have word' : SemanticWord s.P s.B s.C s.E d (sRank b) (physicalWord s.P q)
      (physicalWord s.P a) := (rr.trans ss.symm) ▸ word
  have g := restriction_congr (T:=s.T)
    (q:=withTests b (physicalWord s.P q)) (p:=withTests b (physicalWord s.P a))
    (by simp only [s_test]) (by simp only [r_test]) (by simpa only [s_test,b,ss] using ai)
    (by simpa only [r_test,b,rz] using az)
    (by simpa only [s_test,r_test,b,ss,rz,ei,ej] using ij)
    (semantic_new_tests (semantic_refl s.P s.B s.C s.E d b))
    (by simpa only [s_test,read_test] using word')
  have v : term (bookOf s h) d i n = cp (physicalLabel q) (physicalWord s.P q) := by
    have nz : ¬ IU4102.void i := fun h => h _ (IU4103.succMem pr)
    have nl : ¬ IU4102.lim i := fun h => h.2 ⟨k,pr⟩
    change lowerView s.P _ s.L s.W s.B s.C s.E d i n = _
    rw [lowerView,ite_eq_right nz,ite_eq_right nl]
  change bit h.table (edgeWord (rankIndex s.P j) (lo (term (bookOf s h) d i n))
    (restriction s.P s.T s.B s.C s.E d (withTests b (hi (term (bookOf s h) d i n))))) = _
  rw [v,lo_cp,hi_cp,labs,g]
  rfl

#print axioms parent_parts
#print axioms place_physical

end IU4102PreparedSplit
