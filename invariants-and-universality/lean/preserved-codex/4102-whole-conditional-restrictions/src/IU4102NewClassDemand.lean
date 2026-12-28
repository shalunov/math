import IU4102NewClassPlace
import IU4102HiddenKeyWitness
import IU4101ActualMixedChild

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

/-- Actual lower slots have words over H. Only the upper restrictions on
K must differ. An empty upper list also covers a missing next rank. -/
structure ClassTargets (s : Setting M) (h : Batch M) (H K d k i j : M.obj)
    (low up : N M) : Prop where
  lowOn : ∀ x, x < lo low → Over s H d k (hi (term (bookOf s h) d k (look low x)))
  lowDistinct : ∀ x y, x < lo low → y < lo low → x ≠ y → look low x ≠ look low y
  present : ∀ x, x < lo up → M.mem j s.P.a
  highDistinct : ∀ x y, x < lo up → y < lo up → x ≠ y →
    ¬ Restricted s K d d i j (look up x) (look up y)

def ClassBitsAt (s : Setting M) (h : Batch M) (d k i j : M.obj)
    (low up downBits upBits m : N M) : Prop :=
  (∀ x, x < lo low → answer s h d k i m (look low x) = IU823FO.bool (look downBits x)) ∧
  ∀ x, x < lo up → answer s h d i j (look up x) m = IU823FO.bool (look upBits x)

abbrev classLow (d k : M.obj) (low : N M) :=
  lowerViews s.P (bookOf s h).Pool s.L s.W s.B s.C s.E d k low

abbrev classHigh (d j : M.obj) (up : N M) :=
  upperPackets s.P s.L s.W s.B s.C s.E d j up

theorem class_low_read (d k : M.obj) (low : N M) (lt : l < lo low) :
    look (classLow s h d k low) l = term (bookOf s h) d k (look low l) :=
  lower_views_read s.P _ s.L s.W s.B s.C s.E d k low lt

theorem class_high_read (d j : M.obj) (up : N M) (lt : l < lo up) :
    look (classHigh s d j up) l = full s d j (look up l) :=
  upper_packets_read s.P s.L s.W s.B s.C s.E d j up lt

theorem class_tests (act : Actual s h D₀) (hd : M.mem d s.P.X) (ia : M.mem i s.P.a)
    (ki : IU4102.succ k i) (ij : IU4102.succ i j)
    (target : ClassTargets s h H K d k i j low up)
    (markers : ∀ t, M.mem (symbolAt s.P s.B s.C s.E d (rankIndex s.P k) t) H →
      M.mem (markAt s.P s.B s.C s.E d (rankIndex s.P k) (rankIndex s.P i) t) K) :
    ∃ W, Over s K d i W ∧ ∀ a,
      sRank a = rankIndex s.P k → rRank a = rankIndex s.P i →
      (∀ x, Occurs s d (rankIndex s.P i) W x → Occurs s d (rankIndex s.P i) (main a) x) →
      ∀ downBits upBits, Separated (physicalDemands s.P s.T s.B s.C s.E d a
        (requests (classLow s h d k low) (classHigh s d j up) downBits upBits)) := by
  let z := rankIndex s.P i
  obtain ⟨L,on,tests⟩ := lower_markers s h H d k i low
  have good : Over s K d i L := by
    intro l hl
    obtain ⟨t,yes,e⟩ := on _ ⟨l,hl,rfl⟩
    rw [e]
    exact markers t yes
  have upper : ∃ T, Over s K d i T ∧ ∀ V, (∀ x, Occurs s d z T x → Occurs s d z V x) →
      ∀ x y, x < lo up → y < lo up → x ≠ y →
        trial s d j (look up x) V ≠ trial s d j (look up y) V := by
    by_cases ja : M.mem j s.P.a
    · exact upper_witness s hd ja ij K up target.highDistinct
    exact ⟨_,empty_over s K d i,fun _ _ _ _ hx => (ja (target.present _ hx)).elim⟩
  obtain ⟨T,gT,dist⟩ := upper
  refine ⟨append L T,within_append s good gT,?_⟩
  intro a sr rr contains dn ub
  apply mixed_rows_separated
  · intro x y hx hy ne eq
    rw [classLow,lowerViews,lo_tab] at hx hy
    have lab := congrArg lo eq
    have test := congrArg hi eq
    simp only [IU4101LowerFamilyPlacement.lowerView,IU4101LowerFamilyPlacement.lab,
      IU4101LowerFamilyPlacement.word,class_low_read s h _ _ _ hx,
      class_low_read s h _ _ _ hy,lo_cp,hi_cp,fields_trial s sr rr] at lab test
    exact target.lowDistinct x y hx hy ne (tests_separate s h act hd ia ki
      (W:=main a) (fun l hl => contains _ (occurs_left s (tests x hx (target.lowOn _ hx) l hl)))
      (pair_split (pair_split test).2).1 lab)
  intro x y hx hy ne eq
  rw [classHigh,upperPackets,lo_tab] at hx hy
  rw [class_high_read s _ _ _ hx,class_high_read s _ _ _ hy] at eq
  apply dist (physicalWord s.P a) _ x y hx hy ne eq
  intro v hv
  obtain ⟨l,hl,le⟩ := contains v (occurs_append s hv)
  obtain ⟨shift,rd⟩ := main_as_actual_block s.P a
  exact ⟨_,(rd l hl).1,by rw [(rd l hl).2]; exact le⟩

#print axioms class_tests

end IU4102PreparedSplit
