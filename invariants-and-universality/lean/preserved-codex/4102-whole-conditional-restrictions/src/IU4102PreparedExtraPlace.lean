import IU4102PreparedExtraParent

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101RawPayload IU4101ActualRankQueries IU4101OrdinalAlphabet IU4101MarkerSpine
open IU4101Fusion IU4101Chart IU4101Lock IU4102.Native
open IU4101PhysicalEdgeRows IU4101LimitLocation IU4101PhysicalRecordRestriction
open IU4101PhysicalPacketRoster IU4101PhysicalLookupJoin IU4101RenderedRestrictionWords
open IU4101UpperRenderedWord IU4101ActualSuccessorNOR IU4101PhysicalLabelWord
open IU4101SuccessorAlphabet IU4101MarkerOwnership IU4101ParentWordLift
open IU4101NumericBorel IU4101OrdinalWords IU4101SuccessorRecords IU4101PhysicalCandidate
open IU4101TwoSortStage IU4101LimitActualPath Classical
noncomputable section
namespace IU4102PreparedSplit
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 32000000
set_option maxRecDepth 15000

variable (s : Setting M) (h : Batch M)
variable {D₀ H d t x k i j w p q : M.obj} {m n l r u z a b y y' : N M}

theorem parent_absent (np : ¬ ∃ (w : M.obj) (r : N M), PhysicalParent M.omega s.P.a s.L s.W i m.v w r.v)
    (d : M.obj) : parentPart (full s d i m) = noParent M := by
  by_cases g : ∃ b, Owns s.P.a s.L i b
  · obtain ⟨b,ba,l,li⟩ := g
    have zero : l = 0 := by
      apply Classical.byContradiction
      intro ne
      obtain ⟨_,w,r,_,_,_,pp⟩ := IU4101ActualAddressDepth.exact_parent_exists (P:=s.P) s.trees ba l li m ne
      exact np ⟨w,r,pp⟩
    unfold full
    rw [all_packet_addressed s.trees ba li]
    exact (along_exact s.P s.L s.B s.C s.E d _ _ l).2.2.2.2.1 zero
  rw [full,allPacket,ite_eq_right g]
  exact (packet_at_fields _ _ _ _ _ _ _ _).2.2.1

def ParentMatch (s : Setting M) (H d t k i : M.obj) (m n : N M) :=
  let a := full s d i m
  let b := full s t i n
  (lo (parentPart a) = 0 ↔ lo (parentPart b) = 0) ∧
  (lo (parentPart a) ≠ 0 → parentLabel a = parentLabel b ∧
    WordMatch s H d t (rankIndex s.P k) (rankIndex s.P i) (liftedParent s.P a) (liftedParent s.P b))

theorem parent_same (ia : M.mem i s.P.a) (pr : IU4102.succ k i)
    (p : Siblings M.omega s.P.a s.L s.W i m.v n.v) (H d : M.obj) :
    ParentMatch s H d d k i m n := by
  have ep : parentPart (full s d i m) = parentPart (full s d i n) := by
    by_cases ex : ∃ (w : M.obj) (r : N M), PhysicalParent M.omega s.P.a s.L s.W i m.v w r.v
    · obtain ⟨w,r,pp⟩ := ex
      rw [packet_parent s d pp,packet_parent s d (k:=n) (n:=r) ((p w r.v).mp pp)]
    rw [parent_absent s ex,parent_absent s (m:=n) (by
      rintro ⟨w,r,pn⟩; exact ex ⟨w,r,(p w _).mpr pn⟩)]
  have r := (full_ranks s ia pr d m).2.trans (full_ranks s ia pr d n).2.symm
  have eq : liftedParent s.P (full s d i m) = liftedParent s.P (full s d i n) := by
    simp only [liftedParent,parentWord,parentRank,ep,r]
  unfold ParentMatch
  dsimp only
  rw [ep,parentLabel,parentLabel,ep,eq]
  exact ⟨Iff.rfl,fun _ => ⟨rfl,rfl,fun _ _ => ⟨rfl,fun _ _ => rfl⟩⟩⟩

theorem put_across (act : Actual s h D₀) (e : Earlier s h d t k)
    (ia : M.mem i s.P.a) (pr : IU4102.succ k i) (m : N M)
    (leg : LogicalRecord s.P s.B s.C s.E t (rankIndex s.P k) (rankIndex s.P i) x) :
    ∃ n : N M, ParentMatch s (shared (bookOf s h) d t k) d t k i m n ∧
      realize s.P s.B s.C s.E t (full s t i n) = x := by
  rw [← IU4101MixedWarmChild.before_eq_index s.trees.height ia pr] at leg
  by_cases ex : ∃ (w : M.obj) (r : N M), PhysicalParent M.omega s.P.a s.L s.W i m.v w r.v
  · obtain ⟨w,r,pp⟩ := ex
    have wk := s.trees.gap s.P.H s.zero s.allocation pr ia pp
    obtain ⟨l,sv⟩ := earlier_pair s h act e wk r
    obtain ⟨_,_,_,_,stem⟩ := s.trees.parentType pp
    obtain ⟨b,bw,bp,_⟩ := s.trees.child s.P.H stem l.ok (0 : N M).ok
    obtain ⟨n,par,rn⟩ := put_record s (v:=i) ⟨b,bw⟩ leg
    have np := (par w l.v).mp bp
    refine ⟨n,⟨?_,fun _ => (shared_parent_agreement s h e ia pr pp (n:=n) (l:=l) np).mpr sv⟩,rn⟩
    rw [packet_parent s d pp,packet_parent s t (k:=n) (n:=l) np,parentFrom,parentFrom,lo_cp,lo_cp]
  obtain ⟨n,par,rn⟩ := put_record s (v:=i) m leg
  have np : ¬ ∃ (w : M.obj) (l : N M), PhysicalParent M.omega s.P.a s.L s.W i n.v w l.v := by
    rintro ⟨w,l,z⟩
    exact ex ⟨w,l,(par _ _).mpr z⟩
  refine ⟨n,⟨?_,?_⟩,rn⟩
  · rw [parent_absent s ex,parent_absent s np]
  intro ne
  exact (ne (by rw [parent_absent s ex,noParent,lo_cp])).elim

#print axioms parent_same
#print axioms put_across
end IU4102PreparedSplit
