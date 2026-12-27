import IU4101LockCover

open IU4101LookupBank IU4101UniformRawLeaf IU4101RenderedObservation IU4101MovedCoordinate
open IU4101SafeRungCutoff IU4101WholeRosterCutoff IU4101ExtractOldPaths IU4101LimitMarkerDigits
open IU4101BottomBoard
open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101OrdinalAlphabet IU4101PhysicalEdgeRows IU4101LimitActualPath
open IU4101ConeSupport IU4101LimitLocation IU4101FrozenAncestors IU4101PhysicalFreeze IU4101TypedGuardTests
open IU4101TwoSortStage IU4101NumericBorel IU4101OrderedNumericWords IU4101DepthSort
open IU4101DemandCoordinates IU4101SortedDemandClosure IU4101ContinuationDenseLean
open IU4101SignedDemandRoster IU4101CoreRequestSequence IU4101SingleMatching
open IU4101SingleTreeDock IU4101TemporaryTreeCompletion IU4101MatchingCertificate
open IU4101FreezeRoster IU4101ClosedPathFreeze IU4101FiniteTreeExtension IU4101FiniteBasis
open IU4101ClosedShapeCode IU4101SignedBasis IU4101Fusion IU4102.Native Classical
noncomputable section
namespace IU4101Lock
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 50000000
set_option maxRecDepth 17500

variable {P : RawPlan M} {L W U x y : M.obj} {w p q : N M}


/-- Lock all incidences in the resident match, including vertices
introduced when the old paths were frozen through the cutoff. -/
def Incidence (P : RawPlan M) (x y : M.obj) (w : N M) :=
  ∀ i j k l : N M, Meets w i j → Meets w k l →
    IU4102.succ (rank P.I (lo i)) (rank P.I (lo k)) →
    (RawTest x (rank P.I (lo k)) (hi k).v (hi i).v (0 : N M).v ↔
     RawTest y (rank P.I (lo k)) (hi l).v (hi j).v (0 : N M).v)

def scan (P : RawPlan M) (w j k : N M) :=
  coordOf P (rank P.I (lo (lo (look w k)))) (hi (hi (look w k))) (hi (hi (look w j))) 0

theorem scan_code (P : RawPlan M) (w : N M) {j k : Γ → N M} (dj : Num A j) (dk : Num A k) :
    Num A (fun t => scan P w (j t) (k t)) :=
  let upper := (Num.const w).look dk
  coordinate_of_code P (rank_code (V.const P.I) upper.lo.lo) upper.hi.hi
    ((Num.const w).look dj).hi.hi (Num.const 0)

def bound (P : RawPlan M) (w : N M) :=
  S (stack (fun j => hi (tab (lo w) (scan P w j))) (lo w))

def bits (P : RawPlan M) (w : N M) := tab (bound P w) id

theorem below_bound (P : RawPlan M) (w : N M) {j k : N M} (jw : j < lo w) (kw : k < lo w) :
    scan P w j k < bound P w := by
  have row := stack_traces_bound (f:=scan P w j)
    (graph_exists (scan_code P w (Num.const j) (Num.norm (V.root M)))) kw
  have big := stack_traces_bound (f:=fun t => hi (tab (lo w) (scan P w t)))
    (graph_exists ((Num.const (lo w)).tab (r:=fun x => scan P w (asN M x)) (scan_code P w (Num.norm (V.root M)).up
      (Num.norm (V.last (base M))))).hi) jw
  apply ltS.mpr
  apply ll _ big
  rw [tab,hi_cp]
  exact row

theorem incidence_read {i j k l : N M} (a : Meets w i j) (b : Meets w k l) :
    Member (bits P w) (coordOf P (rank P.I (lo k)) (hi l) (hi j) 0) := by
  obtain ⟨m,mw,mv⟩ := a
  obtain ⟨n,nw,nv⟩ := b
  have h := below_bound P w mw nw
  refine ⟨scan P w m n,?_,?_⟩
  · rwa [bits,lo_tab]
  · have e : look (bits P w) (scan P w m n) = scan P w m n :=
      look_tab (a:=id) (graph_exists (Num.norm (V.root M))) h
    rw [e,scan,mv,nv,lo_cp,hi_cp,hi_cp]

theorem locked {v : M.obj} (act : TreeAction M.omega P.a L W U)
    (sh : ClosedShape P L W w) (com : Completes P.a P.I U w)
    (hx : M.mem x P.X) (hv : M.mem v P.X) (hy : M.mem y P.X)
    (mv : MovedDiagram M.omega P.a L W U x v)
    (agree : ∀ j : N M, j < lo (bits P w) →
      (IU4102.row P.O (look (bits P w) j).v y ↔ IU4102.row P.O (look (bits P w) j).v v)) :
    Incidence P x y w := by
  intro i j k l ij kl pred
  have ai := sh.2.2 i j ij
  have ak := sh.2.2 k l kl
  obtain ⟨n,nh,nv⟩ := incidence_read (P:=P) ij kl
  have a := agree n nh
  have r := coord_of_read P (active_mem ak) (hi l) (hi j) 0
  rw [nv,oldRow_test P r y,oldRow_test P r v,and_iff_right hv,and_iff_right hy] at a
  exact (successor_test_iff act hx hv mv (com k l kl _ (active_mem ak) ak)
    pred (com i j ij _ (active_mem ai) ai)).symm.trans a.symm

theorem incidence_atom (locks : Incidence P x y w) {i j k l : N M}
    (ij : Meets w i j) (kl : Meets w k l)
    (pred : IU4102.succ (rank P.I (lo i)) (rank P.I (lo k))) (m : M.obj) :
    RawTest x (rank P.I (lo k)) (hi k).v (hi i).v m ↔
    RawTest y (rank P.I (lo k)) (hi l).v (hi j).v m := by
  have e : ¬ (IU4102.void (rank P.I (lo k)) ∨ IU4102.lim (rank P.I (lo k))) :=
    fun z => z.elim (fun v => v _ (IU4103.succMem pred)) (fun lim => lim.2 ⟨_,pred⟩)
  exact (erase_unused e).trans ((locks i j k l ij kl pred).trans (erase_unused e).symm)

end IU4101Lock
