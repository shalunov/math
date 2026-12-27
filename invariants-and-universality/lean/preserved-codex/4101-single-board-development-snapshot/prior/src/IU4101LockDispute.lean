import IU4101LockResidual
open IU4101LookupBank IU4101UniformRawLeaf IU4101RenderedObservation IU4101MovedCoordinate
open IU4101SafeRungCutoff IU4101WholeRosterCutoff IU4101ExtractOldPaths IU4101LimitMarkerDigits
open IU4101BottomBoard
open IU4101DistinctRows IU4101ProjectedRoster IU4101ContinuationRoster IU4101LateSlotsFresh
open IU4101RungSpacing IU4101DistinctOldMatches IU4101CanonicalRawPoint IU4101LookupPoolAlignment
open IU4101RawCoordinates IU4101SelectedTail IU4101FreeSlotAction IU4101PhysicalChildFiber
open IU4101FreeFreshMatch IU4101PhysicalConeAction
open IU4101LimitFreshSlot IU4101CanonicalLimitPacket IU4101PathPrefixTransport IU4101CanonicalPaths
open IU4101CanonicalLimitRoster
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

variable {B C E d t g : M.obj} {r u a b c e i j n : N M}
variable (s : Setting M) (h : Batch M) {f z : M.obj}

/-- Both records actually exist and a discrepancy has a definite
direction. A split has a unique physical mate and no equal value.
A merge has an equal value, but loses a specific symbol absent from
the second diagram, with an exact offending position. -/
def Dispute (b : Book M) (d t i : M.obj) :=
  Below b d t i ∧ ∃ k l,
    (alphabet b d i = alphabet b t i ∧ SameView b d t i k l ∧
      (∀ j, SameView b d t i k j → j = l) ∧ ∀ j, item b d i k ≠ item b t i j) ∨
    (item b d i k = item b t i l ∧ ∃ j, j < width b d i k ∧
      ¬ M.mem (IU4101Fusion.letter b d i k j) (alphabet b t i) ∧
      (width b t i l ≤ j ∨ j < width b t i l ∧
        IU4101Fusion.letter b d i k j ≠ IU4101Fusion.letter b t i l j))

theorem dispute_of_loss {D₀ : M.obj} (act : Actual s h D₀) (hd : M.mem d s.P.X) (ht : M.mem t s.P.X)
    (va : M.mem z s.P.a) (nz : ¬ IU4102.void z)
    (loss : LostSlot (bookOf s h) d t z ∨ LostLetter (bookOf s h) d t z) :
    Dispute (bookOf s h) d t z := by
  rcases loss with ⟨prev,eq,k,_,none,_⟩|⟨prev,v,mem,absent,lost⟩
  · obtain ⟨l,c,one⟩ := (linked s h act hd ht va nz prev eq).1 k
    exact ⟨prev,k,l,.inl ⟨eq,c,one,none⟩⟩
  · obtain ⟨k,j,hj,ej⟩ := (occurs_iff s h hd va nz).mp mem
    obtain ⟨_,run⟩ := lost.resolve_left (fun f' => f' ⟨k,j,hj,ej⟩)
    obtain ⟨l,e,g'⟩ := run k j hj ej
    refine ⟨prev,k,l,.inr ⟨e,j,hj,ej.symm ▸ absent,?_⟩⟩
    exact g'.imp id (fun f' => ⟨f'.1,fun bad => f'.2 (bad.symm.trans ej)⟩)

def Disagreement (s : Setting M) (h : Batch M) :=
  ∃ d t i, M.mem d s.P.X ∧ M.mem t s.P.X ∧ M.mem i s.P.a ∧ ¬ IU4102.void i ∧ Dispute (bookOf s h) d t i

theorem mismatch (v : Dispute (bookOf s h) d t z) :
    ∃ k l, ¬ (SameView (bookOf s h) d t z k l ↔
      item (bookOf s h) d z k = item (bookOf s h) t z l) := by
  obtain ⟨_,k,l,hk⟩ := v
  refine ⟨k,l,?_⟩
  intro H
  rcases hk with ⟨_,eq,_,none⟩|⟨eq,j,jh,no,_⟩
  · exact none l (H.mp eq)
  · exact no (((H.mpr eq).2.2 j jh).symm ▸ present _ _ _ _ _)

theorem no_loss {D₀ cut : M.obj} (act : Actual s h D₀)
    (safe : ¬ Disagreement s h) (hd : M.mem d s.P.X) (ht : M.mem t s.P.X) (ca : IU4102.le cut s.P.a) :
    ¬ (Within (LostSlot (bookOf s h)) d t cut ∨ Within (LostLetter (bookOf s h)) d t cut) := by
  rintro (⟨i,ic,pos,e|e⟩|⟨i,ic,pos,e|e⟩)
  · have ia := IU4103.subOfLe s.trees.height ca _ ic
    exact safe ⟨d,t,i,hd,ht,ia,pos,dispute_of_loss s h act hd ht ia pos (.inl e)⟩
  · have ia := IU4103.subOfLe s.trees.height ca _ ic
    exact safe ⟨t,d,i,ht,hd,ia,pos,dispute_of_loss s h act ht hd ia pos (.inl e)⟩
  · have ia := IU4103.subOfLe s.trees.height ca _ ic
    exact safe ⟨d,t,i,hd,ht,ia,pos,dispute_of_loss s h act hd ht ia pos (.inr e)⟩
  · have ia := IU4103.subOfLe s.trees.height ca _ ic
    exact safe ⟨t,d,i,ht,hd,ia,pos,dispute_of_loss s h act ht hd ia pos (.inr e)⟩

end IU4101Lock
