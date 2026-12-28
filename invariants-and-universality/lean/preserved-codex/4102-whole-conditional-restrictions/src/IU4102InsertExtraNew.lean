import IU4102InsertExtraPlace
import IU4102InsertExtraFresh
import IU4102InsertMiddleBits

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

open IU4101RecordKeyFilter IU4101DualSuccessorPlacement
variable {H : M.obj} {low up downBits upBits : N M}

variable {g : Start s} {σ : M.obj}

theorem markedSource (sh : Shape s w) (old : Holds s R w)
    (ia : M.mem i s.P.a) (mk : Mark s w i t) :
    ∃ m : N M, m ≤ w ∧ IU4102.rel R i m.v t.v := by
  obtain ⟨p,hit⟩ := mk
  have same : rank s.P.I (lo p) = i := by
    rw [show lo p = _ from sh.1.2.1 _ _ hit,lo_cp,(rank_index_actual ia).1]
  have move := splitHold sh old hit same
  rw [hi_cp] at move
  exact ⟨hi p,old_source_le hit,move⟩

theorem freshExtra (h : Batch M) (act : Actual s h D₀) (key : HiddenLookup h.table)
    (real' : g.Physical h d₀ d₁) (req : Demand g Y Z n₀ n₁ w v r l)
    (atJ : rank s.P.I r = g.layout.j)
    (free : FreeExtra s w g.layout.j g.layout.e₀ l) :
    Placed g Y Z n₀ n₁ w v r l := by
  let F := g.layout
  have ja : M.mem F.j s.P.a := atJ ▸ active_mem req.ar
  obtain ⟨R,T,pair,old,old'⟩ := req.stage.done
  obtain ⟨A,B,data⟩ := g.realized h real' pair
  have sh := req.stage.left.1
  obtain ⟨y,yl⟩ := pair.1.ontoAt ja l.ok
  let a : N M := ⟨y,(pair.1.types yl).2.1⟩
  obtain ⟨m,sib,fresh,fit⟩ := newRestrictedFit s h act key data.split.prior.left sh req.ar atJ
    F.ij (extra_sub s h d₀ d₁ F.k F.i) Y n₀ a l
  rw [← real'.1] at fit
  obtain ⟨x,mx⟩ := pair.1.defined ja m.ok
  let n : N M := ⟨x,(pair.1.types mx).2.2⟩
  have mn : IU4102.rel R F.j m.v n.v := mx
  have al : IU4102.rel R F.j a.v l.v := yl
  apply placeExtra req atJ pair old old' fit mn ((pair.1.siblingsIff s.P.H s.trees mn al).mp sib.symm)
  refine Or.inr ⟨?_,free⟩
  intro t mk eq
  by_cases priv : Private (bookOf s h) d₀ d₁ F.k
  · obtain ⟨u,nu,tu⟩ := eq
    have same : n = t := N.ext (data.left.extra.unique (fun q => q.1 priv) _ _ _ nu tu)
    exact fit.fresh ((marksByAction pair.1 sh old req.ar atJ mn).mpr (same.symm ▸ mk))
  obtain ⟨z,small,zt⟩ := markedSource sh old ja mk
  exact fresh z small ((data.extraLeft priv m z n.v t.v mn zt).mp eq)

#print axioms markedSource
#print axioms freshExtra
end IU4102Physical
