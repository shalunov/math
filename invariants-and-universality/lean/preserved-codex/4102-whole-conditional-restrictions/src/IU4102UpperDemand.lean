import IU4102PhysicalReal

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101FiniteBasis IU4101SignedBasis IU4101SingleMatching
open IU4101OrdinalAlphabet IU4101PhysicalEdgeRows IU4101MatchingCertificate
open IU4101SingleTreeDock IU4101TemporaryTreeCompletion IU4101FiniteTreeExtension IU4101ClosedShapeCode
open IU4101NumericBorel IU4101CoreRequestSequence IU4101SignedDemandRoster IU4101SortedDemandClosure IU4101Fusion IU4101Lock IU4102.Native Classical
noncomputable section
namespace IU4102Physical
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 18000000
set_option maxRecDepth 14000
variable {I z o e N₀ X Y Z U V₀ V₁ D₀ D₁ x y z₀ k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ : M.obj}
variable {w v t d r n l m : N M}
open IU4101LimitActualPath IU4101FrozenAncestors IU4101ClosedPathFreeze IU4101ContinuationDenseLean
open IU4101PhysicalFreeze IU4101TwoSortStage IU4101LimitLocation
open IU4102PreparedSplit IU4101CanonicalRawPoint IU4101Chart IU4101LookupPoolAlignment
open IU4101RecordKeyFilter IU4101PhysicalLookupJoin IU4101RankLabelledDemands IU4101LookupBank
open IU4101PhysicalPacketRoster IU4101RenderedRestrictionWords IU4101PhysicalRecordRestriction
open IU4101NumericBorel IU4101FirstSuccessorRestriction IU4101MixedPhysicalPlacement
variable {s : Setting M} {R T A₀ A₁ U₀ U₁ Y₀ Y₁ d₀ d₁ H : M.obj}
variable {n₀ n₁ w₀ w₁ a b l₀ l₁ : N M}

def Compatible (s : Setting M) (H d₀ d₁ k i : M.obj) (w v : N M) (Y Z : M.obj) (l₀ l₁ : N M) :=
  ∀ a b c d : N M, Meets w a b → Meets v c d →
    rank s.P.I (lo a) = i → rank s.P.I (lo c) = i →
    Restricted s H d₀ d₁ k i (hi a) (hi c) →
    (RawTest Y i (hi b).v l₀.v (0 : N M).v ↔ RawTest Z i (hi d).v l₁.v (0 : N M).v)

structure UpperDemand (s : Setting M) (d₀ d₁ k i H : M.obj) (w v : N M) (Y Z : M.obj)
    (l₀ l₁ : N M) : Prop where
  left : Compatible s H d₀ d₀ k i w w Y Y l₀ l₀
  right : Compatible s H d₁ d₁ k i v v Z Z l₁ l₁
  cross : Compatible s H d₀ d₁ k i w v Y Z l₀ l₁

def UpperOutput (s : Setting M) (h : Batch M) (d i : M.obj)
    (w : N M) (Y : M.obj) (l U label m : N M) :=
  ∀ a b : N M, Meets w a b → rank s.P.I (lo a) = i →
    (bit h.table (edgeWord (rankIndex s.P i) (cp m label) (trial s d i (hi a) U)) = 1 ↔
      RawTest Y i (hi b).v l.v (0 : N M).v)

def MixedTable (s : Setting M) (h : Batch M) (d₀ d₁ k i H : M.obj)
    (w v : N M) (Y Z : M.obj) (l₀ l₁ : N M) :=
  ∃ W, Over s H d₀ k W ∧ ∀ U V : N M,
    Cross s.P s.B s.C s.E d₀ d₁ (rankIndex s.P k) U V →
    (∀ x, Occurs s d₀ (rankIndex s.P k) W x → Occurs s d₀ (rankIndex s.P k) U x) →
    ∀ label part bound r low, (r ≠ rankIndex s.P i ∨ ¬ M.mem i s.P.a) → Separated low →
      (∀ j : N M, j < lo low → side (look low j) = 0) →
      ∃ m : N M, lo m = part ∧ bound < m ∧
        (∀ j : N M, j < lo low →
          bit h.table (actualEdge m r (rankIndex s.P i) (look low j)) = expected (look low j)) ∧
        UpperOutput s h d₀ i w Y l₀ U label m ∧ UpperOutput s h d₁ i v Z l₁ V label m

end IU4102Physical
