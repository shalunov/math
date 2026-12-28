import IU4102PairSchedule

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
variable {s : Setting M} {n₀ n₁ b : N M}
variable (g : Start s)

def Start.CanBegin (I z o N₀ : M.obj) : Prop :=
  ∀ R T Y₀ Y₁ (w v : N M), Move s R g.D₀ Y₀ → Move s T g.D₁ Y₁ →
    g.Paired R T → Shape s w → Shape s v → Holds s R w → Holds s T v →
    ∃ l : N M, ∀ Y Z, M.mem Y s.P.X → M.mem Z s.P.X → g.layout.Typed Y Z →
      Near M.omega I z o N₀ l.v Y₀ Y → Near M.omega I z o N₀ l.v Y₁ Z →
      Pins s l Y₀ Y → Pins s l Y₁ Z →
      ∀ n₀ n₁, ∃ u t, Pre w u ∧ Pre v t ∧ g.Ready Y Z n₀ n₁ u t

def Start.Extensions : Prop :=
  ∀ Y Z, M.mem Y s.P.X → M.mem Z s.P.X → g.layout.Typed Y Z →
    ∀ n₀ n₁, g.CanInsert Y Z n₀ n₁

theorem Start.matching (beg : g.CanBegin I z o N₀)
    (left : g.Extensions) (right : g.turn.Extensions) : g.Matching I z o N₀ := by
  intro R T Y₀ Y₁ w v a b p sw sv hw hv
  obtain ⟨l,step⟩ := beg _ _ _ _ _ _ a b p sw sv hw hv
  refine ⟨l,?_⟩
  intro Y Z yx zx ty ny nz py pz c d _ _
  obtain ⟨u,t,su,st,ready⟩ := step _ _ yx zx ty ny nz py pz (window s.P c) (window s.P d)
  obtain ⟨u',t',l₀,l₁,h,cov⟩ := g.schedule yx (left _ _ yx zx ty _ _) ready c
  obtain ⟨t'',u'',r₁,r₀,h',cov'⟩ :=
    g.turn.schedule zx (right _ _ zx yx (g.layout.turnTyped ty) _ _) (g.turnReady h) d
  have ok := g.turn.turnReady h'
  exact ⟨u'',t'',ok.done,structural_prefix_trans su (structural_prefix_trans l₀ r₀),
    structural_prefix_trans st (structural_prefix_trans l₁ r₁),ok.left,ok.right,
    fun _ i => use_mono r₀ (cov _ i),cov'⟩

#print axioms Start.matching
end IU4102Physical
