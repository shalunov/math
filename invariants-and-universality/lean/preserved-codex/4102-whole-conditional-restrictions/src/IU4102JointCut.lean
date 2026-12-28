import IU4102JointCutPaths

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

open IU4101WholeRosterCutoff IU4101SafeRungCutoff IU4101ExtractOldPaths
open IU4101FreezeRoster IU4101ContinuationSeparation IU4101LimitMarkerDigits IU4101PathCutoff
open IU4101LimitSlotBorel IU4101FreeSlotAction
variable {c : N M} {g : Start s} {h : Batch M}

theorem pairedBase (real' : g.Physical h d₀ d₁)
    (left : Move s R g.D₀ Y₀) (right : Move s T g.D₁ Y₁) (pair : g.Paired R T) :
    g.layout.Based h d₀ d₁ R T Y₀ Y₁ := by
  obtain ⟨Y,Z,base⟩ := g.realized h real' pair
  obtain ⟨a,b⟩ := originalMoves h g real' pair base
  obtain ⟨_,_,eq₀⟩ := left.per.diagram s.P.H s.trees left.source
  obtain ⟨_,_,eq₁⟩ := right.per.diagram s.P.H s.trees right.source
  rw [((eq₀ _).mp left.acts).trans ((eq₀ _).mp a.acts).symm,
      ((eq₁ _).mp right.acts).trans ((eq₁ _).mp b.acts).symm]
  exact base

theorem equalSplitPaths (act : Actual s h D₀) {F : Layout s}
    (base : F.Based h d₀ d₁ R T Y₀ Y₁)
    (li : IU4102.lim F.k) (eq : rawPath F.k Y₀ m = rawPath F.k Y₁ n) :
    SharedIndex F.c₀ F.c₁ m.v n.v := by
  have free : unaddressed s.P.a s.L F.k := by
    rintro ⟨_,_,_,ni⟩
    exact li.2 (tripleRankIsSucc s.P.H s.P.hw s.zero (s.allocation _ _ _ ni))
  have first := legal_read_old base.split.left.target.family F.ka
  have second := legal_read_old base.split.right.target.family F.ka
  apply (base.split.raw_iff s h act _ _).mpr
  refine ⟨free_siblings s free _ _,rawPath F.k Y₀ m,
    ⟨_,first,legal_read_old (base.split.left.target.roster first) m.ok⟩,?_⟩
  rw [eq]
  exact ⟨_,second,legal_read_old (base.split.right.target.roster second) n.ok⟩

/-- Simultaneous cutoff for the two old words. Above it the two live
paths at the limit split can meet only at shared slots. -/
theorem jointCut (h : Batch M) (g : Start s) (act : Actual s h D₀) (real' : g.Physical h d₀ d₁)
    (left : Move s R g.D₀ Y₀) (right : Move s T g.D₁ Y₁) (pair : g.Paired R T)
    (sh : Shape s w) (sv : Shape s v) (hw : Holds s R w) (hv : Holds s T v) :
    ∃ c : N M, CutSide g.layout g.D₀ Y₀ w c ∧ CutSide g.layout g.D₁ Y₁ v c ∧
      ∀ m n d : N M, IU4102.lim g.layout.k → Mark s w g.layout.k m → Mark s v g.layout.k n →
        c ≤ d → slot s.P s.L s.W (rankIndex s.P g.layout.k) (rawPath g.layout.k Y₀ m) d =
          slot s.P s.L s.W (rankIndex s.P g.layout.k) (rawPath g.layout.k Y₁ n) d →
        SharedIndex g.layout.c₀ g.layout.c₁ m.v n.v := by
  obtain ⟨a,ca⟩ := g.layout.cutSide left sh hw
  obtain ⟨b,cb⟩ := g.layout.cutSide right sv hv
  obtain ⟨c,both⟩ := g.layout.pathCut ((s.P.raw _).mpr left.target) ((s.P.raw _).mpr right.target) w v
  refine ⟨plus (plus a b) c,ca.raise (ll (leP _ _) (leP _ _)),
    cb.raise (ll (leQ _ _) (leP _ _)),?_⟩
  intro m n d li mw nv late collision
  exact equalSplitPaths act (pairedBase real' left right pair) li
    (both m n d li mw nv (ll (leQ _ _) late) collision)

#print axioms pairedBase
#print axioms equalSplitPaths
#print axioms jointCut

end IU4102Physical
