import IU4102NewClassDemand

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

/-- Put arbitrary lower and upper requests into the same lookup. The
second sector can be any other number if there are no upper slots. -/
theorem class_lookup (act : Actual s h D₀) (hd : M.mem d s.P.X) (ia : M.mem i s.P.a)
    (ki : IU4102.succ k i) (ij : IU4102.succ i j)
    (present : ∀ x, x < lo up → M.mem j s.P.a)
    (m downBits upBits part bound : N M)
    (sr : sRank a = rankIndex s.P k) (rr : rRank a = rankIndex s.P i)
    (par : parentPart a = parentPart (full s d i m))
    (dist : Distinct s.P s.B s.C s.E d (rankIndex s.P k) (triples a))
    (sep : Separated (physicalDemands s.P s.T s.B s.C s.E d a
      (requests (classLow s h d k low) (classHigh s d j up) downBits upBits))) :
    ∃ n y : N M, Siblings M.omega s.P.a s.L s.W i m.v n.v ∧ lo y = part ∧ bound < y ∧
      realize s.P s.B s.C s.E d (full s d i n) = realize s.P s.B s.C s.E d (vary a y) ∧
      ClassBitsAt s h d k i j low up downBits upBits n := by
  let z := rankIndex s.P i
  let v := if M.mem j s.P.a then rankIndex s.P j else S z
  have ne : z ≠ v := by
    by_cases ja : M.mem j s.P.a
    · unfold v
      rw [ite_eq_left ja]
      intro eq
      have ox := congrArg (rank s.P.I) eq
      unfold z at ox
      rw [(rank_index_actual ia).1,(rank_index_actual ja).1] at ox
      exact IU4101.irref s.P.H _ (ox ▸ IU4103.succMem ij)
    unfold v
    rw [ite_eq_right ja]
    exact ne_of_lt (next _)
  let dl := classLow s h d k low
  let ul := classHigh s d j up
  obtain ⟨y,part',large,lookup⟩ :=
    fixed_physical_lookup act.lookup s.T s.B s.C s.E d a _ part bound z v ne sep
  obtain ⟨n,sib,eq,dn,high⟩ := place_physical s h act hd ia ki m (a:=vary a y)
    ⟨(sRank_vary a y).trans sr,(rRank_vary a y).trans rr⟩ ((parent_vary a y).trans par)
    (by rw [triples_vary]; exact dist)
  refine ⟨n,y,sib,part',large,eq,?_,?_⟩
  · intro x hx
    have hx' : x < lo dl := by simpa only [dl,classLow,lowerViews,lo_tab] using hx
    have g := lookup x ((request_len dl ul downBits upBits).symm ▸ tll hx' (leP _ _))
    rw [reads_left dl ul downBits upBits hx'] at g
    rw [dn]
    simpa only [actualPhysicalEdge,dl,ul,IU4101RankLabelledDemands.side,observed,expected,lowerRow,lo_cp,hi_cp,ite_true,
      class_low_read s h _ _ _ hx,z] using g
  intro x hx
  have ja := present x hx
  have hx' : x < lo ul := by simpa only [ul,classHigh,upperPackets,lo_tab] using hx
  have wi : plus (lo dl) x < lo (requests dl ul downBits upBits) :=
    (request_len dl ul downBits upBits).symm ▸ plus_strict_right _ hx'
  have g := lookup _ wi
  rw [reads_right dl ul downBits upBits hx'] at g
  rw [high _ ja ij]
  have no : (1 : N M) ≠ 0 := nz
  simpa only [actualPhysicalEdge,dl,ul,IU4101RankLabelledDemands.side,observed,expected,upperRow,lo_cp,hi_cp,no,ite_false,
    class_high_read s _ _ _ hx,v,ite_eq_left ja,trial] using g

/-- Keep the parent of the given slot and all designated triple data.
The additional main-word block and an arbitrarily large scalar suffice. -/
theorem class_from (act : Actual s h D₀) (hd : M.mem d s.P.X) (ia : M.mem i s.P.a)
    (ki : IU4102.succ k i) (ij : IU4102.succ i j)
    (target : ClassTargets s h H K d k i j low up)
    (markers : ∀ t, M.mem (symbolAt s.P s.B s.C s.E d (rankIndex s.P k) t) H →
      M.mem (markAt s.P s.B s.C s.E d (rankIndex s.P k) (rankIndex s.P i) t) K)
    (m start rows downBits upBits part bound : N M)
    (dist : Distinct s.P s.B s.C s.E d (rankIndex s.P k) rows) :
    ∃ n y T : N M, Siblings M.omega s.P.a s.L s.W i m.v n.v ∧ lo y = part ∧ bound < y ∧
      integer (full s d i n) = y ∧ Over s K d i T ∧
      realize s.P s.B s.C s.E d (full s d i n) =
        recordAt s.P s.B s.C s.E d (rankIndex s.P k) (rankIndex s.P i)
          (cp y (cp (append start T) rows)) ∧
      ClassBitsAt s h d k i j low up downBits upBits n := by
  obtain ⟨T,good,tests⟩ := class_tests s h act hd ia ki ij target markers
  let u := rankIndex s.P k
  let z := rankIndex s.P i
  let a := IU4101PhysicalPacketRoster.packet u z (parentPart (full s d i m))
    (cp 0 (cp (append start T) rows))
  have fields : sRank a = u ∧ rRank a = z ∧ parentPart a = parentPart (full s d i m) ∧
      main a = append start T ∧ triples a = rows := by
    simp only [a,IU4101PhysicalPacketRoster.packet,sRank,rRank,parentPart,main,triples,
      recordPart,IU4101RenderedRestrictionWords.datum,hi_cp,lo_cp,and_self]
  obtain ⟨sr,rr,par,main',tr⟩ := fields
  have sep := tests a sr rr (by rw [main']; exact fun _ hit => occurs_append s hit)
  obtain ⟨n,y,sib,hp,large,eq,bits⟩ := class_lookup s h act hd ia ki ij target.present
    m downBits upBits part bound sr rr par (by rw [tr]; exact dist) (sep _ _)
  have er : realize s.P s.B s.C s.E d (full s d i n) =
      recordAt s.P s.B s.C s.E d u z (cp y (cp (append start T) rows)) := by
    rw [eq,IU4101PhysicalCandidate.realize,sRank_vary,rRank_vary,record_vary,sr,rr]
    simp only [a,IU4101PhysicalPacketRoster.packet,recordPart,
      IU4101RenderedRestrictionWords.datum,hi_cp]
  exact ⟨n,y,T,sib,hp,large,(realize_code_fields s (full_ranks s ia ki d n) er).1,good,er,bits⟩

#print axioms class_lookup
#print axioms class_from

end IU4102PreparedSplit
