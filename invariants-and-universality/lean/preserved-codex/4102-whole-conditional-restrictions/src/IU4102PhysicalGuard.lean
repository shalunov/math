import IU4102PhysicalReal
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

theorem alignedAt (ad : IU4102.AD M.omega) (act : Actual s h D₀)
    (num : PairNumbering M.omega I z o) (bank : ColumnBank M.omega s.P.a I z o e N₀)
    (a : AlignedSplit s h d₀ d₁ k A₀ A₁ Y₀ Y₁ x y)
    (ki : IU4102.succ k i) (ij : IU4102.succ i j)
    (left : PairSide M.omega s.P.a s.L s.W k i j c₀ p₀ q₀ e₀
      (Private (bookOf s h) d₀ d₁ k) (LocalOnly s h d₀ d₁ k i))
    (right : PairSide M.omega s.P.a s.L s.W k i j c₁ p₁ q₁ e₁
      (Private (bookOf s h) d₁ d₀ k) (LocalOnly s h d₁ d₀ k i)) :
    ∃ R T Y Z, RestrictedPair s h d₀ d₁ k i j R T Y Z c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ := by
  obtain ⟨_,_,_,_,_,_,orig⟩ := a.restrictedPair s h act ad ki ij
  obtain ⟨U,V,mv,_,_⟩ := movingBanks s.P.H s.trees ad s.zero s.allocation num bank
    a.prior.here ki ij orig.left orig.right left right (0 : N M).ok (0 : N M).ok
  obtain ⟨Y,hy,fy⟩ := mv.left.diagram s.P.H s.trees a.left.target
  obtain ⟨Z,hz,fz⟩ := mv.right.diagram s.P.H s.trees a.right.target
  obtain ⟨R,r,cr⟩ := a.left.per.thenAction s.P.H mv.left
  obtain ⟨T,t,ct⟩ := a.right.per.thenAction s.P.H mv.right
  let F : Layout s := ⟨k,i,j,c₀,c₁,p₀,p₁,q₀,q₁,e₀,e₁,_,_,_,_,a.prior.here,ki,ij,left,right⟩
  exact ⟨R,T,Y,Z,F.baseChange h orig left right mv r t cr ct
    ⟨mv.left,a.left.target,hy,(fy _).mpr rfl⟩ ⟨mv.right,a.right.target,hz,(fz _).mpr rfl⟩⟩

def Service (s : Setting M) :=
  ∀ (h : Batch M) (D₀ : M.obj), Actual s h D₀ → HiddenLookup h.table →
    ∀ (g : Start s) d₀ d₁, g.Physical h d₀ d₁ →
      ∀ I z o e N₀ p, PairNumbering M.omega I z o →
        ColumnBank M.omega s.P.a I z o e N₀ → PhysicalChart M.omega s.P.a I z o N₀ s.P.X p →
        g.CanBegin I z o N₀ ∧ g.Extensions

theorem Service.separate (ad : IU4102.AD M.omega) (act : Actual s h D₀) (key : HiddenLookup h.table)
    (phy : PhysicalFamily M.omega s.P.a s.L s.W s.P.X s.P.O s.J s.B s.E θ F₀
      t' I z o e N₀ h' u' v' T S' J U D)
    (guards : GuardedTypes s I z o N₀ F₀ t' J (IU4101LookupPoolAlignment.Aligned h.p))
    (works : Service s)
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
  obtain ⟨beg,first⟩ := works h _ act key g d₀ d₁ src _ _ _ _ _ _ phy.numbering phy.bank phy.chart
  have last := (works h _ act key g.turn d₁ d₀ (g.physicalTurn h src)
    _ _ _ _ _ _ phy.numbering phy.bank phy.chart).2
  have orbit := Start.Matching.orbit g h phy.numbering phy.bank phy.chart (g.matching beg first last)
  have cl := alignedClean s h act r.split
  have hit := FiniteOrbit.fuse s.P.H s.trees phy.numbering phy.bank phy.chart phy.product ad
    a.prior.here ki ij s.zero s.za left right' r.split.left.target r.split.right.target
    r.typed full cl pins neg.1 orbit
  have tr := diag.observedReindexed (f := f) s.P.H s.P.hw s.trees.height s.trees.ladders
    s.tower phy.classes phy.read ⟨R,r.split.left⟩ ⟨T',r.split.right⟩
  exact fun obs => neg.notObserved s.P.H s.trees diag s.tower phy.classes phy.read hit
    _ _ _ fi ib kb (tr.mp obs)

#print axioms alignedAt
#print axioms Service.separate
end IU4102Physical
