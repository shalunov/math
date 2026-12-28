import IU4102PhysicalReceiver
import IU4102FitReceiver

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
variable (s : Setting M) (h : Batch M)

open IU4101

theorem stageShrink {n₀ n₁ : N M} (st : Stage s.P s.L s.W X Y n₀ w) (le : n₁ ≤ n₀) :
    Stage s.P s.L s.W X Y n₁ w :=
  ⟨st.1,st.2.edges,fun _ _ _ a b _ dn => st.2.base _ _ _ a b _ (tll dn le),
    fun _ _ _ a b _ dn => st.2.path _ _ _ a b _ (tll dn le)⟩

section
variable {s : Setting M} (g : Start s)
def Start.EqualBegin (I z o N₀ : M.obj) : Prop :=
  ∀ R T Y₀ Y₁ (w v : N M), Move s R g.D₀ Y₀ → Move s T g.D₁ Y₁ →
    g.Paired R T → Shape s w → Shape s v → Holds s R w → Holds s T v →
    ∃ l : N M, ∀ Y Z, M.mem Y s.P.X → M.mem Z s.P.X → g.layout.Typed Y Z →
      Near M.omega I z o N₀ l.v Y₀ Y → Near M.omega I z o N₀ l.v Y₁ Z →
      Pins s l Y₀ Y → Pins s l Y₁ Z →
      ∀ n, ∃ u t, Pre w u ∧ Pre v t ∧ g.Ready Y Z n n u t

def Start.EqualExtensions : Prop :=
  ∀ Y Z, M.mem Y s.P.X → M.mem Z s.P.X → g.layout.Typed Y Z →
    ∀ n, g.CanInsert Y Z n n

theorem Start.equalMatching (beg : g.EqualBegin I z o N₀)
    (left : g.EqualExtensions) (right : g.turn.EqualExtensions) : g.Matching I z o N₀ := by
  intro R T Y₀ Y₁ w v a b p sw sv hw hv
  obtain ⟨l,step⟩ := beg _ _ _ _ _ _ a b p sw sv hw hv
  refine ⟨l,?_⟩
  intro Y Z yx zx ty ny nz py pz c d _ _
  obtain ⟨u,t,su,st,ready⟩ := step _ _ yx zx ty ny nz py pz (plus (window s.P c) (window s.P d))
  obtain ⟨u',t',l₀,l₁,h,cov⟩ := g.schedule yx (left _ _ yx zx ty _) ready c
  obtain ⟨t'',u'',r₁,r₀,h',cov'⟩ :=
    g.turn.schedule zx (right _ _ zx yx (g.layout.turnTyped ty) _) (g.turnReady h) d
  have ok := g.turn.turnReady h'
  exact ⟨u'',t'',ok.done,structural_prefix_trans su (structural_prefix_trans l₀ r₀),
    structural_prefix_trans st (structural_prefix_trans l₁ r₁),stageShrink s ok.left (leP _ _),
    stageShrink s ok.right (leQ _ _),
    fun _ i => use_mono r₀ (cov _ i),cov'⟩

end
def SplitService (s : Setting M) :=
  ∀ (h : Batch M) (D₀ : M.obj), Actual s h D₀ → HiddenLookup h.table →
    ∀ (g : Start s) d₀ d₁, g.Physical h d₀ d₁ →
      (Private (bookOf s h) d₀ d₁ g.layout.k ∨ Private (bookOf s h) d₁ d₀ g.layout.k) →
      ∀ I z o e N₀ p, PairNumbering M.omega I z o →
        ColumnBank M.omega s.P.a I z o e N₀ → PhysicalChart M.omega s.P.a I z o N₀ s.P.X p →
        g.EqualBegin I z o N₀ ∧ g.EqualExtensions

theorem SplitService.separate (ad : IU4102.AD M.omega) (act : Actual s h D₀) (key : HiddenLookup h.table)
    (phy : PhysicalFamily M.omega s.P.a s.L s.W s.P.X s.P.O s.J s.B s.E θ F₀
      t' I z o e N₀ h' u' v' T S' J U D)
    (guards : GuardedTypes s I z o N₀ F₀ t' J (IU4101LookupPoolAlignment.Aligned h.p))
    (works : SplitService s)
    (a : AlignedSplit s h d₀ d₁ k A₀ A₁ Y₀ Y₁ x y) (priv : Private (bookOf s h) d₁ d₀ k)
    (fi : IU4102.val F₀ i f) (ib : IU4102.val J i B) (kb : M.mem k B) :
    ¬ Observed t' f (prepared (bookOf s h) d₀) (prepared (bookOf s h) d₁) := by
  obtain ⟨_,_,_,_,_,_,_,diag⟩ := s.diagram
  obtain ⟨i',_,_,_,_,_,_,_,_,_,_,_,_,ki',_⟩ := guards False False False k a.prior.here
  obtain ⟨u,j,c₀,c₁,p₀,p₁,q₀,q₁,e₀,e₁,V₀,V₁,D',ki,ij,left,right,full,neg,pins⟩ :=
    guards (Private (bookOf s h) d₀ d₁ k) (LocalOnly s h d₀ d₁ k i') (LocalOnly s h d₁ d₀ k i') k a.prior.here
  cases IU4103.succEq s.P.H ki' ki
  have right' : PairSide M.omega s.P.a s.L s.W k i' j c₁ p₁ q₁ e₁
      (Private (bookOf s h) d₁ d₀ k) (LocalOnly s h d₁ d₀ k i') := by
    rw [eq_true priv]
    exact right
  obtain ⟨R,T',Y,Z,r⟩ := alignedAt s h ad act phy.numbering phy.bank a ki ij left right'
  let F : Layout s := ⟨k,i',j,c₀,c₁,p₀,p₁,q₀,q₁,e₀,e₁,_,_,_,_,a.prior.here,ki,ij,left,right'⟩
  let g : Start s := ⟨F,_,_,R,T',Y,Z,r.split.left,r.split.right,r.typed⟩
  have src : g.Physical h d₀ d₁ := ⟨rfl,rfl,r⟩
  obtain ⟨beg,first⟩ := works h _ act key g d₀ d₁ src (.inr priv) _ _ _ _ _ _ phy.numbering phy.bank phy.chart
  have last := (works h _ act key g.turn d₁ d₀ (g.physicalTurn h src) (.inl priv)
    _ _ _ _ _ _ phy.numbering phy.bank phy.chart).2
  have orbit := Start.Matching.orbit g h phy.numbering phy.bank phy.chart (g.equalMatching beg first last)
  have cl := alignedClean s h act r.split
  have hit := FiniteOrbit.fuse s.P.H s.trees phy.numbering phy.bank phy.chart phy.product ad
    a.prior.here ki ij s.zero s.za left right' r.split.left.target r.split.right.target
    r.typed full cl pins neg.1 orbit
  have tr := diag.observedReindexed (f := f) s.P.H s.P.hw s.trees.height s.trees.ladders
    s.tower phy.classes phy.read ⟨R,r.split.left⟩ ⟨T',r.split.right⟩
  exact fun obs => neg.notObserved s.P.H s.trees diag s.tower phy.classes phy.read hit
    _ _ _ fi ib kb (tr.mp obs)

theorem SplitService.classes (s : Setting M) (ad : IU4102.AD M.omega) (works : SplitService s) :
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

theorem SplitService.pairs (s : Setting M) (ad : IU4102.AD M.omega) (works : SplitService s) :
    PairRecoding M.omega s.P.a s.P.X s.P.O s.J s.B s.E :=
  (works.classes s ad).pair

theorem printedFromSplitService {V : Type u} [Membership V V]
    (supply : ∀ {M : Model.{u}} (s : Setting M), IU4102.AD M.omega → SplitService s) :
    IU4102.statement V :=
  printedFromPairRecoding fun s ad => (supply s ad).pairs s ad

#print axioms SplitService.classes
#print axioms SplitService.pairs
#print axioms printedFromSplitService
end IU4102Physical
