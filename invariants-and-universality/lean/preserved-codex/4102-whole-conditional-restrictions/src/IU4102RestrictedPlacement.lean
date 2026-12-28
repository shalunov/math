import IU4102RestrictedIntrinsic
import IU4102PreparedExtraPlace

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
set_option maxHeartbeats 32000000
set_option maxRecDepth 15000

variable (s : Setting M) (h : Batch M)
variable {D₀ H d t x k i c c' p p' q q' : M.obj} {m n l r U V' : N M}

open IU4101NumericBorel IU4101RecordKeyFilter IU4101RestrictionSemanticCongruence
open IU4101PhysicalKeyBorel IU4101SuccessorRecords IU4101RenderVectors Classical
open IU4101UpperRenderedWord IU4101ActualSuccessorNOR IU4101PhysicalLabelWord
open IU4101SuccessorAlphabet IU4101MarkerSpine IU4101DepthSort
variable {a b u z j : N M}

open IU4101PhysicalCandidate IU4101OrdinalWords IU4101LimitActualPath IU4101TwoSortStage

theorem realize_code_fields (left : sRank a = u ∧ rRank a = z) {scalar word rows : N M}
    (eq : realize s.P s.B s.C s.E d a = recordAt s.P s.B s.C s.E d u z (cp scalar (cp word rows))) :
    integer a = scalar ∧ Cross s.P s.B s.C s.E d d z (main a) word ∧
      lo (triples a) = lo rows ∧ ∀ j, j < lo (triples a) →
      symbolAt s.P s.B s.C s.E d u (lo (oldTriple a j)) =
        symbolAt s.P s.B s.C s.E d u (lo (look rows j)) ∧
      lo (hi (oldTriple a j)) = lo (hi (look rows j)) ∧
      Cross s.P s.B s.C s.E d d z (hi (hi (oldTriple a j))) (hi (hi (look rows j))) := by
  unfold IU4101PhysicalCandidate.realize at eq
  rw [left.1,left.2] at eq
  simp only [recordAt,lo_cp,hi_cp] at eq
  obtain ⟨num,parts⟩ := op_inj eq
  obtain ⟨mainE,trip⟩ := op_inj parts
  obtain ⟨count,graph⟩ := op_inj trip
  have len : lo (triples a) = lo rows := N.ext count
  refine ⟨N.ext num,cross_entry mainE,len,?_⟩
  intro j hj
  have e := congrArg (fun f => read M f j.v) graph
  change read M (triplesAt s.P s.B s.C s.E d u z (triples a)) j.v =
    read M (triplesAt s.P s.B s.C s.E d u z rows) j.v at e
  rw [(triples_read _ _ _ _ _ _ _ _).2 j.v hj,
    (triples_read _ _ _ _ _ _ _ _).2 j.v (len ▸ hj),asN_v] at e
  obtain ⟨l,m⟩ := op_inj e
  exact ⟨l,N.ext (op_inj m).1,cross_entry (op_inj m).2⟩

theorem full_distinct (ia : M.mem i s.P.a) (pr : IU4102.succ k i) (d : M.obj) (m : N M) :
    Distinct s.P s.B s.C s.E d (rankIndex s.P k) (triples (full s d i m)) := by
  obtain ⟨_,_,_,leg⟩ := (packet_roster_actual (P:=s.P) (B:=s.B) (C:=s.C) (E:=s.E) (D:=d)
    s.trees).2 i ia m
  let a := full s d i m
  obtain ⟨v,n,w,p,f,_,tr,eq⟩ := leg
  obtain ⟨len,ev⟩ := op_inj (op_inj (op_inj eq).2).2
  have len' : lo (triples a) = p := N.ext len
  have ee : triplesAt s.P s.B s.C s.E d (sRank a) (rRank a) (triples a) = f := ev
  rw [← len',← ee] at tr
  rw [← (full_ranks s ia pr d m).1]
  intro l j hl hj ne
  have rd := (triples_read s.P s.B s.C s.E d (sRank a) (rRank a) (triples a)).2
  have e := tr.2.2 l.v j.v hl hj (fun same => ne (N.ext same))
  rw [rd _ hl,rd _ hj,asN_v,asN_v,tripleAt,tripleAt,key_of_ordered,key_of_ordered] at e
  exact e

theorem put_code (ia : M.mem i s.P.a) (pr : IU4102.succ k i) (m scalar word rows : N M)
    (dist : Distinct s.P s.B s.C s.E d (rankIndex s.P k) rows) :
    ∃ n : N M, Siblings M.omega s.P.a s.L s.W i m.v n.v ∧
      realize s.P s.B s.C s.E d (full s d i n) =
        recordAt s.P s.B s.C s.E d (rankIndex s.P k) (rankIndex s.P i) (cp scalar (cp word rows)) := by
  apply put_record
  rw [IU4101MixedWarmChild.before_eq_index s.trees.height ia pr]
  exact encoded_record.mpr ⟨_,by rw [hi_cp,hi_cp]; exact dist,rfl⟩

theorem adj_self (hd : M.mem d s.P.X) (ia : M.mem i s.P.a) (pr : IU4102.succ k i) :
    Adj s d d (rankIndex s.P k) (rankIndex s.P i) := by
  have ka := s.trees.height.1 i ia _ (IU4103.succMem pr)
  exact ⟨(rank_index_actual ka).2,(rank_index_actual ia).2,by
    rw [(rank_index_actual ka).1,(rank_index_actual ia).1]; exact pr,hd,hd,rfl⟩

theorem match_self (adj : Adj s d d u z) (sub : M.sub H (Alphabet s.P s.B s.C s.E d u))
    (eq : Cross s.P s.B s.C s.E d d z a b) : WordMatch s H d d u z a b := by
  refine ⟨eq.1,fun j hj => ?_⟩
  have p := (atom_profile adj _ _).mp (eq.2 j hj)
  exact ⟨p.1,fun x hx => p.2 x (sub x hx)⟩

theorem kept_all (H d : M.obj) (u a : N M)
    (all : ∀ j, j < lo (triples a) → KeptBy s H d u a j) :
    lo (keptAt s H d u a) = lo (triples a) ∧
    ∀ j, j < lo (triples a) → look (keptAt s H d u a) j = j :=
  all_positions (kept_by_code s H d u a) _ all

theorem kept_old (H d : M.obj) (u a : N M) {j : N M} (hj : j < lo (keptAt s H d u a)) :
    look (keptAt s H d u a) j < lo (triples a) ∧ KeptBy s H d u a (look (keptAt s H d u a) j) :=
  (member_positions (kept_by_code s H d u a) (lo (triples a)) _).mp ⟨j,hj,rfl⟩

#print axioms realize_code_fields
#print axioms full_distinct
#print axioms put_code
#print axioms match_self
end IU4102PreparedSplit
