import IU4102SplitService
import IU4102InsertLower
import IU4102InsertSplit
import IU4102InsertMiddle
import IU4102InsertExtra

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
variable {n₀ n₁ w₀ w₁ : N M}

theorem allInsertions (h : Batch M) (g : Start s) (ad : IU4102.AD M.omega)
    (act : Actual s h D₀) (key : HiddenLookup h.table)
    (real' : g.Physical h d₀ d₁)
    (split : Private (bookOf s h) d₀ d₁ g.layout.k ∨ Private (bookOf s h) d₁ d₀ g.layout.k) :
    g.EqualExtensions := by
  intro Y Z hy hz ty n w v r l st ar fresh par rs
  have req : Demand g Y Z n n w v r l := ⟨hy,hz,ty,st,ar,fresh,par,rs⟩
  have or' := IU4103.ordMember s.trees.height (active_mem ar)
  rcases IU4103.compareOrd s.P.H or' (IU4103.ordMember s.trees.height g.layout.ka) with
    (rk|rk)|kr
  · exact insertLower h g ad act real' req rk
  · exact insertSplit h g ad act key real' req rk
  rcases IU4103.succLt s.P.H or' g.layout.ki kr with ir|ir
  · rcases IU4103.succLt s.P.H or' g.layout.ij ir with jr|jr
    · exact insertHigh h g act real' req jr
    exact insertExtra h g ad act key real' req jr.symm
  exact insertMiddle h g ad act key real' split req ir.symm

#print axioms allInsertions
end IU4102Physical
