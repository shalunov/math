import IU4101DistinctOldMatches
import IU4101FrozenCoreTrial
import IU4101CanonicalPaths

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101LimitMarkerDigits IU4101SafeRungCutoff
open IU4101PhysicalFreeze IU4101FreezeRoster IU4101FrozenAncestors IU4101ContinuationSeparation
open IU4101SingleMatching IU4101SingleTreeDock IU4101TemporaryTreeCompletion
open IU4101ClosedPathFreeze IU4101WholeRosterCutoff IU4101ExtractOldPaths IU4101DistinctOldMatches
open IU4101LimitLocation IU4101CanonicalPaths IU4101CanonicalRawPoint IU4102.Native Classical
noncomputable section
namespace IU4101DistinctRows
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 120000000
set_option maxRecDepth 24000

def len (P : RawPlan M) (w : N M) := lo (distinctPositions P w)

def rankRows (P : RawPlan M) (w : N M) :=
  graphSet (len P w).v (fun z => (lo (lo (distinctPair P w (asN M z)))).v)

def pathRows (P : RawPlan M) (x : M.obj) (w : N M) (target : Bool) :=
  graphSet (len P w).v (fun z =>
    let v := distinctPair P w (asN M z)
    rawPath (rank P.I (lo (lo v))) x (hi (if target then hi v else lo v)))

theorem rank_read (P : RawPlan M) (w : N M) {j : N M} (hj : j < len P w) :
    ranked (rankRows P w) j = lo (lo (distinctPair P w j)) := by
  let a := (distinct_pair_code P (Num.const w) (Num.norm (V.root M))).lo.lo
  obtain ⟨h,e⟩ := built_graph (len P w).v (P:=IU4102.el M.omega) a.v
    (fun _ _ => (lo (lo (distinctPair P w _))).ok)
  unfold ranked
  have v := read_old h ((e j.v _).mpr ⟨hj,rfl⟩)
  change read M (rankRows P w) j.v = _ at v
  rw [v,asN_v j,asN_v]

theorem path_read (P : RawPlan M) (x : M.obj) (w : N M) (target : Bool) {j : N M}
    (hj : j < len P w) :
    read M (pathRows P x w target) j.v =
      rawPath (rank P.I (lo (lo (distinctPair P w j)))) x (hi (if target then hi (distinctPair P w j) else lo (distinctPair P w j))) := by
  let a := distinct_pair_code P (Num.const w) (Num.norm (V.root M))
  have dc : Num (base M) (fun t => if target then hi (distinctPair P w (asN M t)) else lo (distinctPair P w (asN M t))) := by
    cases target
    · exact a.lo
    · exact a.hi
  obtain ⟨g,rd⟩ := built_graph (len P w).v (P:=fun _ => True)
    (((V.const x).rd (rank_code (V.const P.I) a.lo.lo)).rd dc.hi.v) (fun _ _ => trivial)
  have val := read_old g ((rd j.v _).mpr ⟨hj,rfl⟩)
  change read M (pathRows P x w target) j.v = _ at val
  rw [val,asN_v j]
  rfl

/-- Each deduplicated row is literally one old physical pair with the
same rank and identical original source and target path readouts. -/
theorem projection (P : RawPlan M) (w : N M) {j : N M} (hj : j < len P w) :
    ∃ k : N M, k < lo (chosen P w) ∧ pairAt P w k = distinctPair P w j ∧
      ranked (ranks P w) k = ranked (rankRows P w) j ∧
      ∀ x : M.obj, ∀ target : Bool,
        read M (traces P x w target) k.v = read M (pathRows P x w target) j.v := by
  obtain ⟨k,kh,e⟩ := (old_match_cover P w (distinctPair P w j)).mp ⟨j,hj,rfl⟩
  refine ⟨k,kh,e,?_,?_⟩
  · rw [rank_reads P w kh,rank_read P w hj,e]
  · intro x target
    rw [trace_reads P x w target kh,path_read P x w target hj,e]

theorem actual_rows {P : RawPlan M} {L W U x y : M.obj} {w : N M}
    (old : Rows P L W U (ranks P w) (traces P x w false) (traces P y w true) (lo (chosen P w))) :
    Rows P L W U (rankRows P w) (pathRows P x w false) (pathRows P y w true) (len P w) := by
  constructor
  · intro j hj
    obtain ⟨k,kh,_,r,_⟩ := projection P w hj
    rw [← r]
    exact old.activeRanks k kh
  · intro j hj
    obtain ⟨k,kh,_,r,_⟩ := projection P w hj
    rw [← r]
    exact old.limitRanks k kh
  · intro j hj
    obtain ⟨k,kh,_,_,p⟩ := projection P w hj
    rw [← p x false]
    exact old.source k kh
  · intro j hj
    obtain ⟨k,kh,_,r,p⟩ := projection P w hj
    rw [← r,← p x false,← p y true]
    exact old.moved k kh

theorem canonical_rows_separate {P : RawPlan M} {Pool K L W T B C E D z : M.obj}
    (raw : IU311Internal.Raw M Pool K) (table : Real M)
    (trees : AddressTrees M.omega P.a L W) (zz : IU4102.void z)
    (allocated : ∀ i n j : M.obj, IU4102.rel L i n j → TripleRank M.omega P.a z j)
    {w : N M} (old : ClosedShape P L W w) :
    let x := output P Pool L W T B C E D table
    ∀ j k : N M, j < k → k < len P w → ranked (rankRows P w) j = ranked (rankRows P w) k →
      read M (pathRows P x w false) j.v ≠ read M (pathRows P x w false) k.v := by
  intro x j k jk kw rr eq
  have jw := IU823FO.trans jk kw
  obtain ⟨i,ih,ie,_,_⟩ := projection P w jw
  obtain ⟨l,lh,le,_,_⟩ := projection P w kw
  have a := limit_match_reads P w ih
  have b := limit_match_reads P w lh
  rw [ie] at a
  rw [le] at b
  simp only [rank_read P w jw,rank_read P w kw] at rr
  simp only [path_read P x w false jw,path_read P x w false kw] at eq
  rw [← rr] at eq
  have ar := old.2.2 _ _ a.1
  have h : hi (lo (distinctPair P w j)) = hi (lo (distinctPair P w k)) :=
    (canonical_limit_paths raw table trees zz allocated (active_mem ar) a.2).2 _ _ eq
  have e : lo (distinctPair P w j) = lo (distinctPair P w k) := by
    calc
      _ = cp (lo (lo (distinctPair P w j))) (hi (lo (distinctPair P w j))) := (IU4101DenseMixed.pair_split _).symm
      _ = cp (lo (lo (distinctPair P w k))) (hi (lo (distinctPair P w k))) := by rw [rr,h]
      _ = _ := IU4101DenseMixed.pair_split _
  have f := (old.1.1 _ _ _ _ a.1 b.1).mp e
  apply distinct_pairs_neq P w jk kw
  exact (IU4101DenseMixed.pair_split _).symm.trans ((show cp (lo (distinctPair P w j)) (hi (distinctPair P w j)) =
    cp (lo (distinctPair P w k)) (hi (distinctPair P w k)) by rw [e,f]).trans (IU4101DenseMixed.pair_split _))

end IU4101DistinctRows
