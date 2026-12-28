import IU4102JointSchedule
import IU4102RestrictedPair
import IU4102GuardedHidden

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
open IU4102PreparedSplit IU4101CanonicalRawPoint
variable {s : Setting M} {R T a b A₀ A₁ U₀ U₁ Y₀ Y₁ d₀ d₁ : M.obj}
variable (F : Layout s) (g : Start s) (h : Batch M)

abbrev Layout.Based (d₀ d₁ R T Y Z : M.obj) :=
  RestrictedPair s h d₀ d₁ F.k F.i F.j R T Y Z F.c₀ F.c₁ F.p₀ F.p₁ F.q₀ F.q₁ F.e₀ F.e₁

def Start.Physical (d₀ d₁ : M.obj) :=
  g.D₀ = prepared (bookOf s h) d₀ ∧ g.D₁ = prepared (bookOf s h) d₁ ∧
    g.layout.Based h d₀ d₁ g.A₀ g.A₁ g.Y₀ g.Y₁

theorem Start.physicalTurn (real' : g.Physical h d₀ d₁) : g.turn.Physical h d₁ d₀ := by
  obtain ⟨e,f,p⟩ := real'
  exact ⟨f,e,p.split.reversed s h,p.classes.reversed s h,p.right,p.left,
    g.layout.turnTyped p.typed,p.extraRight,p.extraLeft⟩

theorem carryRelation {C D : M.obj → M.obj → Prop} {P : N M → N M → Prop}
    (x : ActionComposite A₀ U₀ R) (y : ActionComposite A₁ U₁ T)
    (move : CrossRespects i U₀ U₁ C D)
    (old : ∀ (m n : N M) a b, IU4102.rel A₀ i m.v a → IU4102.rel A₁ i n.v b →
      (C a b ↔ P m n)) :
    ∀ (m n : N M) a b, IU4102.rel R i m.v a → IU4102.rel T i n.v b → (D a b ↔ P m n) := by
  intro m n a b ma nb
  obtain ⟨r,mr,ra⟩ := (x _ _ _).mp ma
  obtain ⟨l,nl,lb⟩ := (y _ _ _).mp nb
  exact (move _ _ _ _ ra lb).symm.trans (old _ _ _ _ mr nl)

variable {c₂ c₃ p₂ p₃ q₂ q₃ e₂ e₃ : M.obj}

theorem Layout.baseChange
    (old : RestrictedPair s h d₀ d₁ F.k F.i F.j A₀ A₁ Y₀ Y₁ c₂ c₃ p₂ p₃ q₂ q₃ e₂ e₃)
    (left : PairSide M.omega s.P.a s.L s.W F.k F.i F.j F.c₀ F.p₀ F.q₀ F.e₀
      (Private (bookOf s h) d₀ d₁ F.k) (LocalOnly s h d₀ d₁ F.k F.i))
    (right : PairSide M.omega s.P.a s.L s.W F.k F.i F.j F.c₁ F.p₁ F.q₁ F.e₁
      (Private (bookOf s h) d₁ d₀ F.k) (LocalOnly s h d₁ d₀ F.k F.i))
    (banks : CrossBanks M.omega s.P.a s.L s.W F.k F.i F.j c₂ c₃ p₂ p₃ q₂ q₃ e₂ e₃
      F.c₀ F.c₁ F.p₀ F.p₁ F.q₀ F.q₁ F.e₀ F.e₁ U₀ U₁)
    (r : Action s R) (t : Action s T)
    (x : ActionComposite A₀ U₀ R) (y : ActionComposite A₁ U₁ T)
    (a : Move s U₀ Y₀ Y) (b : Move s U₁ Y₁ Z) :
    F.Based h d₀ d₁ R T Y Z := by
  have ty := banks.transport s.P.H s.trees F.ka F.ki F.ij left right a b old.typed
  exact ⟨⟨old.split.prior,x.moves s.P.H s.trees r old.split.left a,
      y.moves s.P.H s.trees t old.split.right b,ty.1,left.common,right.common,ty.2.1,
      carryRelation x y banks.common old.split.exactView⟩,
    ⟨left.classes,right.classes,left.sharedClasses,right.sharedClasses,
      carryRelation x x banks.group₀ old.classes.exactLeft,
      carryRelation y y banks.group₁ old.classes.exactRight,
      carryRelation x y banks.members old.classes.exactCross⟩,
    left,right,ty,fun no => carryRelation x x banks.extra₀ (old.extraLeft no),
    fun no => carryRelation y y banks.extra₁ (old.extraRight no)⟩

theorem Start.realized (p : g.Physical h d₀ d₁) (done : g.Paired R T) :
    ∃ Y Z, g.layout.Based h d₀ d₁ R T Y Z := by
  obtain ⟨r,t,u,v,m,x,y⟩ := done
  obtain ⟨Y,hy,fy⟩ := m.left.diagram s.P.H s.trees g.left.target
  obtain ⟨Z,hz,fz⟩ := m.right.diagram s.P.H s.trees g.right.target
  have old := p.2.2
  exact ⟨Y,Z,g.layout.baseChange h old old.left old.right m.sameLabels r t x y
    ⟨m.left,g.left.target,hy,(fy _).mpr rfl⟩ ⟨m.right,g.right.target,hz,(fz _).mpr rfl⟩⟩

#print axioms Start.realized
end IU4102Physical
