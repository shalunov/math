import IU4102InsertMiddleOne
import IU4102InsertMiddleOther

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

variable {g : Start s} {h : Batch M} {l' : N M} {b' : M.obj}

theorem Layout.turnMiddle {F : Layout s} (base : F.Based h d₀ d₁ R T Y₀ Y₁) :
    F.turn.Based h d₁ d₀ T R Y₁ Y₀ :=
  ⟨base.split.reversed s h,base.classes.reversed s h,base.right,base.left,
    F.turnTyped base.typed,base.extraRight,base.extraLeft⟩

/-- Both classes are new. Prescribe all forced signs on the first side
and the common signs on the second. The remaining signs on the second
side are free because its alphabet has a private letter. -/
theorem insertMiddleShared (act : Actual s h D₀) (key : HiddenLookup h.table)
    (real' : g.Physical h d₀ d₁) (right : Private (bookOf s h) d₁ d₀ g.layout.k)
    (req : Demand g Y Z n₀ n₁ w v r l) (other : Demand g.turn Z Y n₁ n₀ v w r l')
    (atI : rank s.P.I r = g.layout.i)
    (lb : IU4102.val g.layout.p₀ l.v b) (lb' : IU4102.val g.layout.p₁ l'.v b')
    (bb : SharedIndex g.layout.q₀ g.layout.q₁ b b')
    (free : ¬ Touched s w g.layout.i g.layout.p₀ b) :
    Placed g Y Z n₀ n₁ w v r l ∧ Placed g.turn Z Y n₁ n₀ v w r l' := by
  obtain ⟨R,T,pair,old,old'⟩ := req.stage.done
  obtain ⟨Y₀,Y₁,base⟩ := g.realized h real' pair
  obtain ⟨a,n,na,sib,fresh,bits,up,_,partner⟩ := newClass act req atI base lb
  obtain ⟨a',n',na',aa,_⟩ := partner ⟨_,bb.choose_spec.1⟩
  have bits' := bits.partner (n':=n') (l':=l') req.stage.booked base.typed req.typed
    ⟨_,_,na,na',aa⟩ ⟨_,_,lb,lb',bb⟩
  obtain ⟨m,x,chosen⟩ := bits.choose act key req atI real' old base na fresh up
  obtain ⟨m',x',second⟩ := bits'.multiple (g:=g.turn) act key other atI
    (g.physicalTurn h real') old' (Layout.turnMiddle base) right na'
  exact chosen.placeBoth req other atI pair old old' second lb lb' aa bb sib fresh free

#print axioms Layout.turnMiddle
#print axioms insertMiddleShared

end IU4102Physical
