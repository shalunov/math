import IU4101ClosedPathFreeze
import IU4101MovedCoordinate

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101LimitLocation IU4101SingleMatching IU4101SingleTreeDock
open IU4101FreezeRoster IU4101TemporaryTreeCompletion IU4101MovedCoordinate
open IU4101NumericBorel IU4101RecordKeyFilter IU4102.Native Classical
noncomputable section
namespace IU4101ExtractOldPaths
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 90000000
set_option maxRecDepth 18000

def limitMatch (P : RawPlan M) (w k : N M) :=
  IU4102.lim (rank P.I (lo (lo (look w k))))

theorem limit_match_code (P : RawPlan M) {w k : Γ → N M} (dw : Num A w) (dk : Num A k) :
    IU823FO.D A (fun t => limitMatch P (w t) (k t)) :=
  IU4101RawCoordinates.limit_code (rank_code (V.const P.I) (dw.look dk).lo.lo)

def chosen (P : RawPlan M) (w : N M) :=
  positions (limitMatch P w) (lo w)

theorem chosen_code (P : RawPlan M) {w : Γ → N M} (dw : Num A w) :
    Num A (fun t => chosen P (w t)) :=
  pos_code dw.lo (limit_match_code P dw.up (Num.norm (V.last A)))

def pairAt (P : RawPlan M) (w j : N M) := look w (look (chosen P w) j)

theorem pair_at_code (P : RawPlan M) {w j : Γ → N M} (dw : Num A w) (dj : Num A j) :
    Num A (fun t => pairAt P (w t) (j t)) :=
  dw.look ((chosen_code P dw).look dj)

def ranks (P : RawPlan M) (w : N M) :=
  graphSet (lo (chosen P w)).v (fun x => (lo (lo (pairAt P w (asN M x)))).v)

def traces (P : RawPlan M) (x : M.obj) (w : N M) (target : Bool) :=
  graphSet (lo (chosen P w)).v (fun j =>
    let v := pairAt P w (asN M j)
    rawPath (rank P.I (lo (lo v))) x (hi (if target then hi v else lo v)))

theorem rank_reads (P : RawPlan M) (w : N M) {j : N M} (hj : j < lo (chosen P w)) :
    ranked (ranks P w) j = lo (lo (pairAt P w j)) := by
  let a := (pair_at_code P (Num.const w) (Num.norm (V.root M))).lo.lo
  obtain ⟨h,e⟩ := built_graph (lo (chosen P w)).v (P:=IU4102.el M.omega) a.v
    (fun _ _ => (lo (lo (pairAt P w _))).ok)
  unfold ranked
  have v := read_old h ((e j.v _).mpr ⟨hj,rfl⟩)
  change read M (ranks P w) j.v = _ at v
  rw [v,asN_v j,asN_v]

theorem trace_reads (P : RawPlan M) (x : M.obj) (w : N M) (target : Bool) {j : N M}
    (hj : j < lo (chosen P w)) :
    read M (traces P x w target) j.v =
      rawPath (rank P.I (lo (lo (pairAt P w j)))) x (hi (if target then hi (pairAt P w j) else lo (pairAt P w j))) := by
  let a := pair_at_code P (Num.const w) (Num.norm (V.root M))
  have dc : Num (base M) (fun t => if target then hi (pairAt P w (asN M t)) else lo (pairAt P w (asN M t))) := by
    cases target
    · exact a.lo
    · exact a.hi
  obtain ⟨g,rd⟩ := built_graph (lo (chosen P w)).v (P:=fun _ => True)
    (((V.const x).rd (rank_code (V.const P.I) a.lo.lo)).rd dc.hi.v) (fun _ _ => trivial)
  have val := read_old g ((rd j.v _).mpr ⟨hj,rfl⟩)
  change read M (traces P x w target) j.v = _ at val
  rw [val,asN_v j]
  rfl

theorem limit_match_reads (P : RawPlan M) (w : N M) {j : N M} (hj : j < lo (chosen P w)) :
    Meets w (lo (pairAt P w j)) (hi (pairAt P w j)) ∧
      IU4102.lim (rank P.I (lo (lo (pairAt P w j)))) := by
  have h := (member_positions (limit_match_code P (Num.const w)) (lo w) (look (chosen P w) j)).mp ⟨j,hj,rfl⟩
  exact ⟨⟨_,h.1,(IU4101DenseMixed.pair_split _).symm⟩,h.2⟩

/-- The entire original old-path roster is extracted from a literal
finite physical matching and its true temporary completion. Every
limit slot comes from the old code and every moved path comes from
the actual old raw diagram, not a supplied compatibility roster. -/
theorem actual_old_paths {P : RawPlan M} {L W U x y : M.obj}
    (per : TreeAction M.omega P.a L W U) {w : N M} (old : ClosedShape P L W w)
    (com : Completes P.a P.I U w) (hx : M.mem x P.X) (hy : M.mem y P.X)
    (move : MovedDiagram M.omega P.a L W U x y) :
    Rows P L W U (ranks P w) (traces P x w false) (traces P y w true) (lo (chosen P w)) := by
  have local_path (j : N M) (hj : j < lo (chosen P w)) :
      let v := pairAt P w j
      let i := rank P.I (lo (lo v))
      IU4103.maps (rawPath i x (hi (lo v))) M.omega M.omega ∧
        MovedPath M.omega L W U i (rawPath i x (hi (lo v))) (rawPath i y (hi (hi v))) := by
    let v := pairAt P w j
    let i := rank P.I (lo (lo v))
    obtain ⟨mt,li⟩ := limit_match_reads P w hj
    have ar := old.2.2 _ _ mt
    have rp := com _ _ mt i (active_mem ar) ar
    obtain ⟨f,g,p,q,df,dg,fp,gq,cell⟩ := moved_entry_actual per hx hy move rp
    have gx := (P.raw _).mp hx
    have gy := (P.raw _).mp hy
    have a : rawPath i x (hi (lo v)) = p := by
      unfold rawPath
      rw [read_old gx.family df,read_old (gx.roster df) fp]
    have b : rawPath i y (hi (hi v)) = q := by
      unfold rawPath
      rw [read_old gy.family dg,read_old (gy.roster dg) gq]
    have h : MovedPath M.omega L W U i p q := by
      rcases cell with zz|⟨k,ki,_⟩|r'
      · exact (li.1 zz.1).elim
      · exact (li.2 ⟨k,ki⟩).elim
      · exact r'.2
    refine ⟨?_,?_⟩
    · rw [a]
      exact (IU4103.typed (gx.limit _ _ df li) fp).2
    · rw [a,b]
      exact h
  refine ⟨?_,?_,?_,?_⟩
  · intro j hj
    rw [rank_reads P w hj]
    exact old.2.2 _ _ (limit_match_reads P w hj).1
  · intro j hj
    rw [rank_reads P w hj]
    exact (limit_match_reads P w hj).2
  · intro j hj
    rw [trace_reads P x w false hj]
    exact (local_path j hj).1
  · intro j hj
    rw [rank_reads P w hj,trace_reads P x w false hj,trace_reads P y w true hj]
    exact (local_path j hj).2

end IU4101ExtractOldPaths
