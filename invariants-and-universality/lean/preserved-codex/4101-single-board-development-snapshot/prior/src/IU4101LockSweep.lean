import IU4101LockTrial
import IU4101AddressedFreshMatch
open IU4101LookupBank IU4101UniformRawLeaf IU4101RenderedObservation IU4101MovedCoordinate
open IU4101SafeRungCutoff IU4101WholeRosterCutoff IU4101ExtractOldPaths IU4101LimitMarkerDigits
open IU4101BottomBoard
open IU4101DistinctRows IU4101ProjectedRoster IU4101ContinuationRoster IU4101LateSlotsFresh
open IU4101RungSpacing IU4101DistinctOldMatches IU4101CanonicalRawPoint IU4101LookupPoolAlignment
open IU4101RawCoordinates IU4101SelectedTail IU4101FreeSlotAction IU4101PhysicalChildFiber
open IU4101FreeFreshMatch IU4101PhysicalConeAction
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


theorem incidence_code (P : RawPlan M) (x y : M.obj) {w : Γ → N M} (dw : Num A w) :
    D A (fun t => Incidence P x y (w t)) := by
  apply D.allN
  apply D.allN
  apply D.allN
  apply D.allN
  let i := (Num.norm (V.last A)).up.up.up
  let j := (Num.norm (V.last A.up)).up.up
  let k := (Num.norm (V.last A.up.up)).up
  let l := Num.norm (V.last A.up.up.up)
  let u := dw.up.up.up.up
  let a := rank_code (V.const P.I) i.lo
  let b := rank_code (V.const P.I) k.lo
  let z := V.const (A:=A.up.up.up.up) (0 : N M).v
  exact (meets_code u i j).imp ((meets_code u k l).imp
    ((IU4101ActualRankQueries.succ_code a b).imp
      ((raw_test_code (V.const x) b k.hi.v i.hi.v z).iff
      (raw_test_code (V.const y) b l.hi.v j.hi.v z))))

theorem locks_code (P : RawPlan M) (L W x y : M.obj) (n : N M)
    {w : Γ → N M} (dw : Num A w) : D A (fun t => Locks P L W x y (w t) n) := by
  refine D.congr ((incidence_code P x y dw).and (D.and
    (p:=fun t => ∀ r k l : N M, Meets (w t) (cp r k) (cp r l) → IU4102.void (rank P.I r) →
      ∀ d : N M, d < n → ∀ m, RawTest x (rank P.I r) k.v d.v m ↔ RawTest y (rank P.I r) l.v d.v m)
    (q:=fun t => ∀ r k l : N M, Meets (w t) (cp r k) (cp r l) → IU4102.lim (rank P.I r) →
      ∀ d : N M, d < n → Meets (w t) (slot P L W r (rawPath (rank P.I r) x k) d)
        (slot P L W r (rawPath (rank P.I r) y l) d)) ?_ ?_))
    (fun _ => ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.edges,h.base,h.path⟩⟩)
  · apply D.allN
    apply D.allN
    apply D.allN
    let r := (Num.norm (V.last A)).up.up
    let k := (Num.norm (V.last A.up)).up
    let l := Num.norm (V.last A.up.up)
    let a := rank_code (V.const P.I) r
    apply D.imp (meets_code dw.up.up.up (r.cp k) (r.cp l))
    apply D.imp (zero_code a)
    apply D.allN
    let d := Num.norm (V.last A.up.up.up)
    apply D.imp (d.lt (Num.const n))
    apply D.all
    let m := V.last A.up.up.up.up
    exact (raw_test_code (V.const x) a.up.up k.up.up.v d.up.v m).iff
      (raw_test_code (V.const y) a.up.up l.up.up.v d.up.v m)
  · apply D.allN
    apply D.allN
    apply D.allN
    let r := (Num.norm (V.last A)).up.up
    let k := (Num.norm (V.last A.up)).up
    let l := Num.norm (V.last A.up.up)
    let a := rank_code (V.const P.I) r
    apply D.imp (meets_code dw.up.up.up (r.cp k) (r.cp l))
    apply D.imp (limit_code a)
    apply D.allN
    let d := Num.norm (V.last A.up.up.up)
    exact (d.lt (Num.const n)).imp (meets_code dw.up.up.up.up
      (slot_code P L W r.up (((V.const x).rd a.up).rd k.up.v) d)
      (slot_code P L W r.up (((V.const y).rd a.up).rd l.up.v) d))

def Stage (P : RawPlan M) (L W x y : M.obj) (n w : N M) :=
  ClosedShape P L W w ∧ Locks P L W x y w n

theorem stage_code (P : RawPlan M) (L W x y : M.obj) (n : N M)
    {w : Γ → N M} (dw : Num A w) :
    D A (fun t => Stage P L W x y n (w t)) :=
  (closed_shape_code P L W dw).and (locks_code P L W x y n dw)

def Visited (F : Fn M) (w i : N M) :=
  ∀ j : N M, j < i → TargetUsed w (F j)

theorem visited_code {F : Fn M} (df : MapCode F) {w i : Γ → N M} (dw : Num A w) (di : Num A i) :
    D A (fun t => Visited F (w t) (i t)) := by
  apply D.allN
  let j := Num.norm (V.last A)
  exact (j.lt di.up).imp (target_used_code dw.up (df j))

theorem use_mono {v : N M} (p : Pre w v) {j : N M} (t : TargetUsed w j) : TargetUsed v j := by
  obtain ⟨k,h⟩ := t
  exact ⟨k,meets_mono p h⟩

/-- The induction ranges over the model's internally finite schedule,
including lengths beyond all externally standard natural numbers. It
requires only existence at an individual step and carries old locks. -/
theorem sweep {n b : N M} (init : Stage P L W x y n w)
    {F : Fn M} (df : MapCode F)
    (advance : ∀ i u : N M, i < b → Pre w u → Stage P L W x y n u → Visited F u i →
      ¬ TargetUsed u (F i) → ∃ v, Pre u v ∧ Stage P L W x y n v ∧ TargetUsed v (F i)) :
    ∃ t, Pre w t ∧ Stage P L W x y n t ∧ Visited F t b := by
  let r := fun i : N M => i ≤ b → ∃ t, Pre w t ∧ Stage P L W x y n t ∧ Visited F t i
  have proof : D (base M) (fun a => r (asN M a)) := by
    let i := Num.norm (V.root M)
    apply D.imp (i.le (Num.const b))
    apply D.exN
    let u := Num.norm (V.last (base M))
    exact (D.pre (Num.const w) u).and ((stage_code P L W x y n u).and (visited_code df u i.up))
  have start : r 0 := fun _ => ⟨w,⟨IU823FO.refl _,fun _ _ => rfl⟩,init,fun j h => (lt0 j h).elim⟩
  have nextStep (i : N M) (prev : r i) : r (S i) := by
    intro h
    have ib := tll (next i) h
    obtain ⟨u,p,ok,a⟩ := prev (le_of_lt ib)
    have ex : ∃ v, Pre u v ∧ Stage P L W x y n v ∧ TargetUsed v (F i) := by
      by_cases seen : TargetUsed u (F i)
      · exact ⟨u,⟨IU823FO.refl _,fun _ _ => rfl⟩,ok,seen⟩
      · exact advance i u ib p ok a seen
    obtain ⟨v,l,s,hv⟩ := ex
    refine ⟨v,structural_prefix_trans p l,s,?_⟩
    intro j jh
    rcases ltS.mp jh with rfl|lt
    · exact hv
    · exact use_mono l (a j lt)
  exact D.ind (r:=r) proof start nextStep b (IU823FO.refl _)

end IU4101Lock
