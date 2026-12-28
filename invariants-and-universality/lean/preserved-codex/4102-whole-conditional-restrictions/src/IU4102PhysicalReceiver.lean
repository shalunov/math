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
open IU4101

/-- The very same Borel map on raw diagrams, map to classes, injection on
classes and cut vector serve every observer. All ranks use the fixed
relation R, and the graph m acts on the actual quotient. -/
def ClassRecoding {V : Type u} [Membership V V] (w a X O R B E : V) :=
  ∀ θ F₀, IU4102.ord θ → MapList X R a θ F₀ →
    ∃ r d m J, RecodedClasses w a X O R r d ∧ InducedInjection X R a d m ∧
      IU4102.graph J (IU4102.el θ) (fun k => IU4102.le k a) ∧
      (∀ k, IU4102.le k a → ∀ x y u v, IU4102.val r x u → IU4102.val r y v →
        (IU4102.meet R k x y ↔ IU4102.meet R k u v)) ∧
      (∀ i f, IU4102.val F₀ i f → UniformTypes a X R B E d f) ∧
      ∀ i f k x y A C U V', IU4102.val F₀ i f → IU4102.val J i k →
        x ∈ X → y ∈ X → rawClass X R a x A → rawClass X R a y C →
        IU4102.val m A U → IU4102.val m C V' →
        (kernel f U V' ↔ IU4102.meet R k x y)

theorem ClassRecoding.pair {V : Type u} [Membership V V] {w a X O R B E : V}
    (real' : ClassRecoding w a X O R B E) : PairRecoding w a X O R B E := by
  intro θ F₀ ht ls
  obtain ⟨r,d,_,_,rc,_,_,_,uniform,_⟩ := real' _ _ ht ls
  exact ⟨r,d,rc,uniform⟩

theorem Service.classes (s : Setting M) (ad : IU4102.AD M.omega) (works : Service s) :
    ClassRecoding M.omega s.P.a s.P.X s.P.O s.J s.B s.E := by
  intro θ F₀ ht ls
  obtain ⟨_,_,_,_,_,_,_,diag⟩ := s.diagram
  obtain ⟨h,t,I,z,o,e,N,h',u,v,T,S,J,U,D,D₀,d,m,act,key,g,guards⟩ := guardedHidden s ad ht ls
  have phy := g.physical
  have ranks := phy.disagreement.ranks
  have exact' (i f B x y : M.obj) (fi : IU4102.val F₀ i f) (ib : IU4102.val J i B)
      (hx : M.mem x s.P.X) (hy : M.mem y s.P.X) :
      Observed d f x y ↔ IU4102.meet s.J B x y := by
    obtain ⟨w,xw⟩ := IU4103.total g.recoded.raw hx
    obtain ⟨w',yw⟩ := IU4103.total g.recoded.raw hy
    obtain ⟨A,xA⟩ := IU4103.total g.recoded.classes hx
    obtain ⟨C,yC⟩ := IU4103.total g.recoded.classes hy
    have wa := (g.recoded.read x w A xw).mp xA
    have wc := (g.recoded.read y w' C yw).mp yC
    have wx := (IU4103.typed g.recoded.raw xw).2
    have w'x := (IU4103.typed g.recoded.raw yw).2
    have ba := (IU4103.typed ranks ib).2
    refine (g.recoded.observe xw yw wa wc).trans
      ((observedClasses s.P.H phy.classes phy.read wx w'x wa wc).trans ⟨?_,?_⟩)
    · intro hit
      obtain ⟨_,rfl⟩ := ((route_exact s h act).2 _ _).mp xw
      obtain ⟨_,rfl⟩ := ((route_exact s h act).2 _ _).mp yw
      have fx := (act.reads x _).mpr ⟨hx,rfl⟩
      have fy := (act.reads y _).mpr ⟨hy,rfl⟩
      have gf := ls.2 i f fi
      have first := observedTop s.P.H diag phy.classes phy.read gf (IU4103.typed act.graph fx).2
        wx (landing s h act hx fx).2.2
      have last := observedTop s.P.H diag phy.classes phy.read gf (IU4103.typed act.graph fy).2
        w'x (landing s h act hy fy).2.2
      have whole := (first.join phy.classes gf hit).join phy.classes gf last.reverse
      apply Classical.byContradiction
      intro diff
      obtain ⟨k,_,_,_,_,_,_,kb,_,_,pair,left|right⟩ := least_aligned s h act hx hy ba diff
      · exact works.separate s h ad act key phy guards (pair.reversed s h) left fi ib kb whole.reverse
      exact works.separate s h ad act key phy guards pair right fi ib kb whole
    intro meet
    exact phy.agreement w w' wx w'x ((g.domain w).mp (IU4103.typed g.range xw).2).2
      ((g.domain w').mp (IU4103.typed g.range yw).2).2 i f B fi ib
      ((g.exact B ba x y w w' xw yw).mp meet)
  refine ⟨_,_,_,_,g.recoded,g.injection,ranks,g.exact,?_,?_⟩
  · intro i f fi
    obtain ⟨k,ik⟩ := IU4103.total ranks (IU4103.typed ls.1 fi).1
    exact diag.uniformTypesOfExact s.P.H s.trees.height (IU4103.typed ranks ik).2
      (fun x y => exact' i f k x y fi ik)
  intro i f k x y A C b c fi ik hx hy xa yc ab cc
  obtain ⟨p,xp⟩ := IU4103.total g.recoded.raw hx
  obtain ⟨q,yq⟩ := IU4103.total g.recoded.raw hy
  have pb := (g.recoded.read _ _ _ xp).mp ((g.injection.2.2 _ _ _ hx xa).mp ab)
  have qc := (g.recoded.read _ _ _ yq).mp ((g.injection.2.2 _ _ _ hy yc).mp cc)
  exact (g.recoded.observe xp yq pb qc).symm.trans (exact' i f k x y fi ik hx hy)

theorem Service.pairs (s : Setting M) (ad : IU4102.AD M.omega) (works : Service s) :
    PairRecoding M.omega s.P.a s.P.X s.P.O s.J s.B s.E :=
  (works.classes s ad).pair

theorem printedFromService {V : Type u} [Membership V V]
    (supply : ∀ {M : Model.{u}} (s : Setting M), IU4102.AD M.omega → Service s) :
    IU4102.statement V :=
  printedFromPairRecoding fun s ad => (supply s ad).pairs s ad

#print axioms Service.classes
#print axioms Service.pairs
#print axioms printedFromService
end IU4102Physical
