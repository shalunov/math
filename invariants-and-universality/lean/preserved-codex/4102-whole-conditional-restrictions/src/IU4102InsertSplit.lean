import IU4102SplitPrivate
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
variable {l' m' b₀ b₁ : N M}

variable (h : Batch M) (g : Start s)

theorem insertCommon (act : Actual s h D₀) (real' : g.Physical h d₀ d₁)
    (req : Demand g Y Z n n w v r l) (atK : rank s.P.I r = g.layout.k)
    (cl : SharedIndex g.layout.c₀ g.layout.c₁ l.v l'.v) : Placed g Y Z n n w v r l := by
  obtain ⟨j,_,shape⟩ := ordinarySlot h g act real' req
  obtain ⟨R,T,pair,hw,hv⟩ := req.stage.done
  obtain ⟨Y₀,Y₁,base⟩ := g.realized h real' pair
  let F := g.layout
  have sw := req.stage.left.1
  have sv := req.stage.right.1
  have ki : IU4102.succ (rank s.P.I r) F.i := by rw [atK]; exact F.ki
  have e : Earlier s h d₀ d₁ (rank s.P.I r) := by rw [atK]; exact base.split.prior
  have demand := F.sharedUpper h base req.typed sw sv hw hv cl
  rw [← atK] at demand
  obtain ⟨m,m',sib,same,_,fit,up⟩ := splitWithDemand s h act e ki req.yx sw sv req.ar demand
    (empty_over s _ _ _) req.rungs j
  obtain ⟨a,ma,ua,al⟩ := splitSiblingImage sw pair.1 hw req.ar req.fresh shape sib fit.fresh
  obtain ⟨x,mx⟩ := pair.2.1.defined (active_mem req.ar) m'.ok
  let b : N M := ⟨x,(pair.2.1.types mx).2.2⟩
  have ca : SharedIndex F.c₀ F.c₁ a.v b.v := by
    rw [atK] at ma mx same
    exact (base.split.exactView m m' _ _ ma mx).mpr same
  have idx : rankIndex s.P F.k = r := by rw [← atK,rank_index_read req.ar]
  have unmarked : ¬ Mark s w F.k a := by unfold Mark; rw [idx]; exact ua
  have unused : ¬ Mark s w F.k l := by unfold Mark; rw [idx]; exact req.fresh
  have ub := mt (req.stage.booked.shared a b ca).mpr unmarked
  have ul' := mt (req.stage.booked.shared l l' cl).mpr unused
  unfold Mark at ub ul'
  rw [idx] at ub ul'
  have prefix' : ∀ q : N M, M.mem (rank s.P.I (lo q)) (rank s.P.I r) →
      (TargetUsed w q ↔ TargetUsed v q) := by rw [atK]; exact req.stage.booked.below
  have target : ∀ x, IU4102.rel Y (rank s.P.I r) l.v x ↔ IU4102.rel Z (rank s.P.I r) l'.v x := by
    rw [atK]; exact req.typed.2.1 _ _ cl
  have source : ∀ x, IU4102.rel Y₀ (rank s.P.I r) a.v x ↔ IU4102.rel Y₁ (rank s.P.I r) b.v x := by
    rw [atK]; exact base.split.data _ _ ca
  have fresh := (splitImageFresh sv pair.2.1 hv req.ar (b₀:=b) mx).mpr ub
  have fit' := transferRight req.yx req.zx sw sv hw hv req.ar base.split.left base.split.right
    ma mx source target prefix' fresh fit up
  have turn : Demand g.turn Z Y n n v w r l' := by
    refine ⟨req.zx,req.yx,F.turnTyped req.typed,g.turnReady req.stage,req.ar,ul',req.counterParents ?_,
      pairedRungs req.yx req.zx req.ar target prefix' req.rungs⟩
    unfold Layout.Counterpart
    rw [lo_cp,lo_cp,hi_cp,hi_cp]
    exact ⟨rfl,.inr (.inl ⟨atK,sharedTurn cl⟩)⟩
  rw [atK] at al
  obtain ⟨B,C,repair,fix,fix',ab,ab'⟩ := F.commonRepair sw sv req.stage.booked al unmarked unused ca cl
  have done := Start.Paired.amendBoth g pair sw sv hw hv repair fix fix'
    (a:=a) (a':=b) (b:=l) (b':=l') ma (by rw [atK]; exact ab) mx (by rw [atK]; exact ab')
  obtain ⟨R',T',pair',hw',hv'⟩ := done
  have fit₁ : FitsAt s.P s.L s.W g.D₁ Z n v r m' l' := by rw [real'.2.1]; exact fit'
  exact ⟨_,_,append_pre _ _ _,append_pre _ _ _,
    ⟨req.stageAppend (real'.1.symm ▸ fit) pair'.1 hw',turn.stageAppend fit₁ pair'.2.1 hv',
      F.bookCommon req.stage.booked req.ar atK cl,_,_,pair',hw',hv'⟩,_,
    (meets_append _ _ _ _ _).mpr (.inr ⟨rfl,rfl⟩)⟩

/-- Inserting a split-rank target with both finite horizons equal.
Shared targets use one joint lookup, private ones a private letter. -/
theorem insertSplit (_ad : IU4102.AD M.omega) (act : Actual s h D₀) (_key : HiddenLookup h.table)
    (real' : g.Physical h d₀ d₁) (req : Demand g Y Z n n w v r l)
    (atK : rank s.P.I r = g.layout.k) : Placed g Y Z n n w v r l := by
  by_cases hit : Incident g.layout.c₀ l.v
  · obtain ⟨a,al⟩ := hit
    obtain ⟨b,ab⟩ := IU4103.total g.layout.right.common.labels
      (IU4103.typed g.layout.left.common.labels al).1
    let t : N M := ⟨b,(IU4103.typed g.layout.right.common.labels ab).2⟩
    exact insertCommon h g act real' req atK (l':=t) ⟨a,al,ab⟩
  exact insertPrivate h g act real' req atK hit

#print axioms insertCommon
#print axioms insertSplit
end IU4102Physical
