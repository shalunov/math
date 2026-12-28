import IU4102InsertMiddleFresh
import IU4102InsertMiddlePlace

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
set_option maxHeartbeats 35000000
set_option maxRecDepth 14000
variable {I z o e N₀ X Y Z U V₀ V₁ D₀ D₁ x y z₀ k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ : M.obj}
variable {w v t d r n l m : N M}
open IU4101LimitActualPath IU4101FrozenAncestors IU4101ClosedPathFreeze IU4101ContinuationDenseLean
open IU4101PhysicalFreeze IU4101TwoSortStage IU4101LimitLocation
open IU4102PreparedSplit IU4101CanonicalRawPoint IU4101Chart IU4101LookupPoolAlignment
variable {s : Setting M} {R T a b A₀ A₁ U₀ U₁ Y₀ Y₁ d₀ d₁ : M.obj}
variable {θ F₀ t' u' v' h' S' J D p f B : M.obj}
variable {n₀ n₁ : N M}

variable {g : Start s} {h : Batch M}

theorem CommonBits.choose (act : Actual s h D₀) (key : HiddenLookup h.table)
    (req : Demand g Y Z n₀ n₁ w v r l)
    (atI : rank s.P.I r = g.layout.i) (real' : g.Physical h d₀ d₁)
    (old : Holds s R w) (base : g.layout.Based h d₀ d₁ R T Y₀ Y₁)
    (na : IU4102.val g.layout.p₀ n.v a) (fresh : ¬ Touched s w g.layout.i g.layout.p₀ a)
    (bits : CommonBits g.layout w Y₀ Y n l)
    (up : ¬ Private (bookOf s h) d₀ d₁ g.layout.k → UpperBits g.layout w Y₀ Y n l) :
    ∃ m n : N M, MiddleFit g Y n₀ w r l R a m n := by
  by_cases priv : Private (bookOf s h) d₀ d₁ g.layout.k
  · exact bits.multiple act key req atI real' old base priv na
  exact bits.singleton req atI real' old base priv na (up priv) fresh

/-- One previously marked member determines all common lower signs for
the class. Its unused members can realize private lower and upper signs. -/
theorem insertMiddleTouched (act : Actual s h D₀) (key : HiddenLookup h.table)
    (real' : g.Physical h d₀ d₁) (req : Demand g Y Z n₀ n₁ w v r l)
    (atI : rank s.P.I r = g.layout.i) (lb : IU4102.val g.layout.p₀ l.v b)
    (touched : Touched s w g.layout.i g.layout.p₀ b) :
    Placed g Y Z n₀ n₁ w v r l := by
  obtain ⟨R,T,pair,old,old'⟩ := req.stage.done
  obtain ⟨Y₀,Y₁,base⟩ := g.realized h real' pair
  have ia : M.mem g.layout.i s.P.a := atI ▸ active_mem req.ar
  obtain ⟨x,mk,xb⟩ := touched
  have priv : Private (bookOf s h) d₀ d₁ g.layout.k := by
    apply Classical.byContradiction
    intro one
    have eq : x = l := N.ext (base.left.classes.unique one _ _ _ xb lb)
    unfold Mark at mk
    rw [eq,← atI,rank_index_read req.ar] at mk
    exact req.fresh mk
  have bits : CommonBits g.layout w Y₀ Y x l := by
    rintro y my ⟨u,uy⟩
    exact (markedLink req.stage.left (originalMoves h g real' pair base).1 old ia
      g.layout.ki mk my).trans (req.typed.2.2.1 _ _ _ ⟨b,xb,lb⟩ ⟨u,uy,uy⟩)
  obtain ⟨m,n,chosen⟩ := bits.multiple act key req atI real' old base priv xb
  exact chosen.place req atI pair old old' lb Siblings.refl (.inl ⟨rfl,x,mk,xb⟩)

/-- An unused unshared class needs a new class on its own side only. -/
theorem insertMiddleLocal (act : Actual s h D₀) (key : HiddenLookup h.table)
    (real' : g.Physical h d₀ d₁) (req : Demand g Y Z n₀ n₁ w v r l)
    (atI : rank s.P.I r = g.layout.i) (lb : IU4102.val g.layout.p₀ l.v b)
    (free : ¬ Touched s w g.layout.i g.layout.p₀ b) (off : ¬ Incident g.layout.q₀ b) :
    Placed g Y Z n₀ n₁ w v r l := by
  obtain ⟨R,T,pair,old,old'⟩ := req.stage.done
  obtain ⟨Y₀,Y₁,base⟩ := g.realized h real' pair
  obtain ⟨a,n,na,sib,fresh,bits,up,same,_⟩ := newClass act req atI base lb
  obtain ⟨m,n',chosen⟩ := bits.choose act key req atI real' old base na fresh up
  exact chosen.place req atI pair old old' lb sib (.inr ⟨fresh,free,mt same.mp off,off⟩)

#print axioms CommonBits.choose
#print axioms insertMiddleTouched
#print axioms insertMiddleLocal

end IU4102Physical
