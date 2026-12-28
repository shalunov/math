import IU4102PhysicalGuard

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
variable {s : Setting M} {R T a b A₀ A₁ U₀ U₁ Y₀ Y₁ d₀ d₁ : M.obj}
variable {θ F₀ t' u' v' h' S' J D p f B : M.obj}
variable {n₀ n₁ : N M}

/-- One sided request in the simultaneous word construction. -/
structure Demand (g : Start s) (Y Z : M.obj) (n₀ n₁ w v r l : N M) : Prop where
  yx : M.mem Y s.P.X
  zx : M.mem Z s.P.X
  typed : g.layout.Typed Y Z
  stage : g.Ready Y Z n₀ n₁ w v
  ar : active s.P r
  fresh : ¬ TargetUsed w (cp r l)
  parents : IU4101AddressedFreshMatch.Covered s.P s.L s.W w r l
  rungs : Rungs s.P s.L s.W Y n₀ w r l

def Placed (g : Start s) (Y Z : M.obj) (n₀ n₁ w v r l : N M) : Prop :=
  ∃ u t, Pre w u ∧ Pre v t ∧ g.Ready Y Z n₀ n₁ u t ∧ TargetUsed u (cp r l)

variable (h : Batch M) (g : Start s)

theorem originalMoves (real' : g.Physical h d₀ d₁) (_pair : g.Paired R T)
    (base : g.layout.Based h d₀ d₁ R T Y Z) :
    Move s R g.D₀ Y ∧ Move s T g.D₁ Z := by
  rw [real'.1,real'.2.1]
  exact ⟨base.split.left,base.split.right⟩
end IU4102Physical
