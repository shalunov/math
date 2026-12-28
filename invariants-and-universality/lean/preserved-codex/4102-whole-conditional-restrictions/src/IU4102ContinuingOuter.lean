import IU4102ContinuingBalance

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
open IU4101OrderedTemporaryCompletion IU4101ActualAddressDepth IU4101ConeSupport
variable {s : Setting M} {g : Start s} {R T : M.obj}
variable {u₀ u₁ w₀ w₁ p q b m' : N M}

/-- The old words need not mark the same lower slots. Transfer their union
through the given pair of actions, then carry out both internal depth passes. -/
theorem Start.continueOuter (g : Start s) (ad : IU4102.AD M.omega)
    (pair : g.Paired R T) (old : Holds s R w) (old' : Holds s T v)
    (sh : Shape s w) (sv : Shape s v) (su : Shape s u₀) (st : Shape s t)
    (wu : Pre w u₀) (vt : Pre v t)
    (new : g.layout.Outer w u₀) (new' : g.layout.Outer v t)
    (sync : Synchronized s g.layout.k R T u₀ t) : g.Done u₀ t := by
  obtain ⟨b,sb,wb,bu,hb,lower⟩ := sync.balanceLeft g.layout.ka pair.1 pair.2.1 sh sv su st
    old old' (.ofPre wu) (.ofPre vt)
  obtain ⟨c,sc,vc,ct,hc,upper⟩ := sync.turn.balanceLeft g.layout.ka pair.2.1 pair.1 sv sh st su
    old' old (.ofPre vt) (.ofPre wu)
  have same : SameLower s g.layout.k b c :=
    fun q lt => (lower q lt).trans (or_comm.trans (upper q lt).symm)
  have start : Continuation g u₀ t b c := ⟨sb,sc,same,⟨R,T,pair,hb,hc⟩,bu,ct⟩
  have first := sync.original pair
  obtain ⟨_,_,half,_,inc,left⟩ := start.finishLeft ad su st first (new.mono wb)
  obtain ⟨_,_,both,_,inc',right⟩ := half.turn.finishLeft ad st su first.turn (new'.mono (vc.trans inc))
  obtain ⟨R',T',pair',a,b'⟩ := both.turn.done
  exact ⟨R',T',pair',fun _ _ h => a _ _ (inc' _ _ (left _ _ h)),
    fun _ _ h => b' _ _ (right _ _ h)⟩

#print axioms Start.continueOuter
end IU4102Physical
