import IU4101ChartWordTest
open IU4101EarlySemanticChain IU4101SemanticSuccessor IU4101ParentedSuccessorReadout
open IU4101LimitLocation IU4101LimitSemanticSplice IU4101BottomOrdinalWire IU4101ZeroPrefix
open IU4101MarkerOwnership IU4101SuccessorDigits IU4101CanonicalObservations IU4101CanonicalRawPoint
open IU4101ParentedValueBank IU4101ActualSuccessorNOR IU4101CanonicalPaths IU4101CanonicalLimitRoster
open IU4101ParentWordLift
open IU4101SuccessorAlphabet IU4101RenderedRestrictionWords IU4101PhysicalRecordRestriction IU4101PhysicalLookupJoin IU4101UpperRenderedWord IU4101Lock
open IU4101RenderVectors IU4101PhysicalLabelWord IU4101RecordKeyFilter IU4101RestrictionSemanticCongruence

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101OrdinalAlphabet IU4101PhysicalEdgeRows IU4101LimitActualPath
open IU4101TypedGuardTests IU4101TwoSortStage IU4101NumericBorel IU4101OrderedNumericWords
open IU4101PhysicalFreeze IU4101CoreRequestSequence IU4101SingleMatching IU4101SingleTreeDock
open IU4101TemporaryTreeCompletion IU4101MatchingCertificate IU4101FiniteBasis
open IU4101ClosedShapeCode IU4101SignedBasis IU4101Fusion IU4102.Native Classical
open IU4101FiniteRenderBorel IU4101CircuitExtension IU4101UniformRawLeaf
open IU4101LimitRungClasses IU4101UniformRankEquations IU4101MarkerSpine IU4101LookupPoolAlignment
noncomputable section
namespace IU4101Chart
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 65000000
set_option maxRecDepth 18000

variable (s : Setting M) (h : Batch M) {D₀ d t x y : M.obj} {a b r k l n m j : N M}


variable {P : RawPlan M} {B C E : M.obj} {u v c f : N M}
theorem split_join (left : lo a = lo b) (right : lo c = lo f)
    (h : Cross P B C E d t r (append a c) (append b f)) :
    Cross P B C E d t r a b ∧ Cross P B C E d t r c f := by
  refine ⟨⟨left,?_⟩,right,?_⟩
  · intro k lt
    have e := h.2 k (tll lt (append_left a c).1)
    rw [(append_left a c).2 _ lt,(append_left b f).2 _ (left ▸ lt)] at e
    exact e
  intro k lt
  have p : plus (lo a) k < lo (append a c) :=
    (append_length a c).symm ▸ plus_strict_right (lo a) lt
  have e := h.2 _ p
  rw [append_read_right a c lt,left,append_read_right b f (right ▸ lt)] at e
  exact e

theorem split_end (len : lo a = lo b) (h : Cross P B C E d t r (snoc a c) (snoc b f)) :
    Cross P B C E d t r a b ∧ symbolAt P B C E d r c = symbolAt P B C E t r f := by
  refine ⟨⟨len,?_⟩,?_⟩
  · intro k lt
    have e := h.2 k (by rw [snoc_len]; exact ltS.mpr (.inr lt))
    rw [snoc_read_old _ _ lt,snoc_read_old _ _ (len ▸ lt)] at e
    exact e
  have e := h.2 (lo a) (by rw [snoc_len]; exact next _)
  rw [snoc_read_last,len,snoc_read_last] at e
  exact e

theorem initial_parts (eq : Display P B C E d t r a b) (lt : j ≤ lo (triples a)) :
    Cross P B C E d t r (wordPrefix P a j) (wordPrefix P b j) := by
  let F := fun i => Cross P B C E d t r (wordPrefix P a i) (wordPrefix P b i)
  have dc : TestCode F := fun i => cross_code P B C E d t (Num.const r)
    (word_prefix_code P (Num.const a) i) (word_prefix_code P (Num.const b) i)
  have g := frame eq.1
  refine descend dc ?_ ?_ lt
  · intro i h z
    unfold F at z
    rw [word_prefix_succ,word_prefix_succ] at z
    have len := frame_len P g (.inr h)
    exact (split_end len (split_join (by rw [snoc_len,snoc_len,len]) (g.lengths i h).2 z).1).1
  unfold F
  rw [show wordPrefix P b (lo (triples a)) = physicalWord P b by rw [g.count]; rfl]
  exact eq.2

structure Related (s : Setting M) (d t : M.obj) (a b : N M) : Prop where
  sr : sRank a = sRank b
  rr : rRank a = rRank b
  adj : Adj s d t (sRank a) (rRank a)
  shape : Frame a b
  parent : lo (parentPart a) ≠ 0 → Cross s.P s.B s.C s.E d t (rRank a) (liftedParent s.P a) (liftedParent s.P b)
  mainEq : Cross s.P s.B s.C s.E d t (rRank a) (main a) (main b)
  fields : ∀ j : N M, j < lo (triples a) →
    symbolAt s.P s.B s.C s.E d (sRank a) (lo (oldTriple a j)) = symbolAt s.P s.B s.C s.E t (sRank a) (lo (oldTriple b j)) ∧
    Cross s.P s.B s.C s.E d t (rRank a) (hi (hi (oldTriple a j))) (hi (hi (oldTriple b j)))

theorem parse {s : Setting M} (sr : sRank a = sRank b) (rr : rRank a = rRank b)
    (e : Adj s d t (sRank a) (rRank a)) (eq : Display s.P s.B s.C s.E d t (rRank a) a b) :
    Related s d t a b := by
  have g := frame eq.1
  have base := initial_parts eq (zle _)
  rw [word_prefix_zero,word_prefix_zero] at base
  have par (hz : lo (parentPart a) ≠ 0) := by
    have z := base
    rw [initialWord,initialWord,ite_eq_right hz,ite_eq_right (mt g.parent.mpr hz)] at z
    exact split_join (by rw [liftedParent,liftedParent,lo_tab,lo_tab,(g.optional hz).2]) g.mainLen z
  refine ⟨sr,rr,e,g,fun z => (par z).1,?_,?_⟩
  · by_cases hz : lo (parentPart a) = 0
    · rwa [initialWord,initialWord,ite_eq_left hz,ite_eq_left (g.parent.mp hz)] at base
    exact (par hz).2
  intro j lt
  have z := initial_parts eq (Sle.mpr lt)
  rw [word_prefix_succ,word_prefix_succ] at z
  have len := frame_len s.P g (.inr lt)
  obtain ⟨x,y⟩ := split_join (by rw [snoc_len,snoc_len,len]) (g.lengths j lt).2 z
  have key := (split_end len x).2
  unfold entryMarker at key
  rw [← sr,← rr] at key
  exact ⟨(marked_eq s e.au e.av (.inl e.pr) d t _ _).mp key,y⟩

end IU4101Chart
