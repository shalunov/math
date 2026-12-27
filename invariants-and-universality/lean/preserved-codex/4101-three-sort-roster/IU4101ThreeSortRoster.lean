import IU4101ThreeSortLimit
import IU4101TwoSortSemantics

open IU16410 IU823FO IU4101ADRecoding IU4101PhysicalTopology IU4101RawPayload
open IU4101TwoSortStage IU4101TwoSortCoverage IU4101ThreeSortStage IU4101ThreeSortRun IU4101ThreeSortLimit
open IU4101BottomRecords IU4101FirstSuccessorRestriction IU4101FirstSuccessorRecords
open IU4101LookupPoolAlignment IU4101ThirdRecords IU4101ThreeSortJoint IU4101TwoSortSemantics
open IU4101ThreeSortOpenStep Classical
noncomputable section
namespace IU4101ThreeSortRoster
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 12000000
set_option maxRecDepth 9900
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def finalLower (e : Params M) (x : M.obj) (v j : N M) := look (frontL (run e x v (S (S j)))) j
def finalMiddle (e : Params M) (x : M.obj) (v j : N M) := look (frontU (run e x v (S (S j)))) j
def finalTop (e : Params M) (x : M.obj) (v j : N M) := look (frontT (run e x v (S (S j)))) j

theorem lower_code (e : Params M) {x : Γ → M.obj} (dx : V A x) {v j : Γ → N M}
    (dv : Num A v) (dj : Num A j) : Num A (fun t => finalLower e (x t) (v t) (j t)) :=
  (run_code e dx dv dj.s.s).lo.look dj

theorem middle_code (e : Params M) {x : Γ → M.obj} (dx : V A x) {v j : Γ → N M}
    (dv : Num A v) (dj : Num A j) : Num A (fun t => finalMiddle e (x t) (v t) (j t)) :=
  (run_code e dx dv dj.s.s).hi.lo.look dj

theorem top_code (e : Params M) {x : Γ → M.obj} (dx : V A x) {v j : Γ → N M}
    (dv : Num A v) (dj : Num A j) : Num A (fun t => finalTop e (x t) (v t) (j t)) :=
  (run_code e dx dv dj.s.s).hi.hi.lo.look dj

theorem lower_inside (e : Params M) (x : M.obj) (v : N M) : Inside (finalLower e x v) :=
  graph_exists (lower_code e (V.const x) (Num.const v) (Num.norm (V.root M)))

theorem middle_inside (e : Params M) (x : M.obj) (v : N M) : Inside (finalMiddle e x v) :=
  graph_exists (middle_code e (V.const x) (Num.const v) (Num.norm (V.root M)))

theorem top_inside (e : Params M) (x : M.obj) (v : N M) : Inside (finalTop e x v) :=
  graph_exists (top_code e (V.const x) (Num.const v) (Num.norm (V.root M)))

theorem final_lower_read (e : Params M) {x : M.obj} {v : N M} (steps : Steps e x v)
    {i j : N M} (h : j < lo (frontL (run e x v i))) :
    finalLower e x v j = look (frontL (run e x v i)) j := by
  let k := S (S j)
  have a := (initial_chain e steps (cpL i k)).1.2 j h
  have b := (initial_chain e steps (cpR i k)).1.2 j (tll (next j) (lengths (steps (S j))).1)
  exact b.symm.trans a

theorem final_middle_read (e : Params M) {x : M.obj} {v : N M} (steps : Steps e x v)
    {i j : N M} (h : j < lo (frontU (run e x v i))) :
    finalMiddle e x v j = look (frontU (run e x v i)) j := by
  let k := S (S j)
  have a := (initial_chain e steps (cpL i k)).2.1.2 j h
  have b := (initial_chain e steps (cpR i k)).2.1.2 j (tll (next j) (lengths (steps (S j))).2.1)
  exact b.symm.trans a

theorem final_top_read (e : Params M) {x : M.obj} {v : N M} (steps : Steps e x v)
    {i j : N M} (h : j < lo (frontT (run e x v i))) :
    finalTop e x v j = look (frontT (run e x v i)) j := by
  let k := S (S j)
  have a := (initial_chain e steps (cpL i k)).2.2.2 j h
  have b := (initial_chain e steps (cpR i k)).2.2.2 j (tll (next j) (lengths (steps (S j))).2.2)
  exact b.symm.trans a

def TopComplete (z i j x : M.obj) (t : Fn M) :=
  ∀ o, (∃ k : N M, o = packed2 z i j x (t k)) ↔ Record2 z i j x o

theorem final_lower_complete (e : Params M) {x : M.obj} {v : N M} (steps : Steps e x v) :
    LowerComplete (Aligned e.p) e.z x (finalLower e x v) := by
  intro o
  rw [← output_range]
  constructor
  · rintro ⟨j,e'⟩
    exact ⟨_,e'.trans ((output_stream_spec _ _ _).2 _).symm⟩
  · rintro ⟨j,e'⟩
    obtain ⟨k,ki,eq⟩ := (covered (steps j)).1
    refine ⟨k,?_⟩
    rw [final_lower_read e steps ki,eq]
    exact e'.trans ((output_stream_spec _ _ _).2 _)

theorem final_middle_complete (e : Params M) {x : M.obj} {v : N M}
    (st : ∀ n, Legal e x (run e x v n)) (steps : Steps e x v) :
    UpperComplete e.z e.i x (finalMiddle e x v) := by
  intro o
  constructor
  · rintro ⟨j,rfl⟩
    exact packed_valid_exact _ _ _ _ ((st (S (S j))).1.base.upper_valid j
      (tll (next j) (lengths (steps (S j))).2.1))
  · intro oR
    obtain ⟨j,hj⟩ := mid_target_complete oR
    obtain ⟨k,kt,ke⟩ := (covered (steps j)).2.1
    refine ⟨k,?_⟩
    rw [final_middle_read e steps kt,ke]
    exact hj

theorem final_top_complete (e : Params M) {x : M.obj} {v : N M}
    (st : ∀ n, Legal e x (run e x v n)) (steps : Steps e x v) :
    TopComplete e.z e.i e.j x (finalTop e x v) := by
  intro o
  constructor
  · rintro ⟨j,rfl⟩
    exact packed2_valid _ _ _ _ _ ((st (S (S j))).1.top_valid j
      (tll (next j) (lengths (steps (S j))).2.2))
  · intro oR
    obtain ⟨j,hj⟩ := top_target_complete oR
    obtain ⟨k,kt,ke⟩ := (covered (steps j)).2.2
    refine ⟨k,?_⟩
    rw [final_top_read e steps kt,ke]
    exact hj

/-- Original raw positions stay attached to the very same record,
    and all three completed physical alphabets have no repetition. -/
theorem final_distinct (e : Params M) {x : M.obj} {v : N M}
    (st : ∀ n, Legal e x (run e x v n)) (steps : Steps e x v) :
    Function.Injective (fun d => outputAt (Aligned e.p) e.z x (finalLower e x v d)) ∧
    Function.Injective (fun d => packedRecord e.z e.i x (finalMiddle e x v d)) ∧
    Function.Injective (fun d => packed2 e.z e.i e.j x (finalTop e x v d)) := by
  refine ⟨?_,?_,?_⟩ <;> intro a b he <;> apply Classical.byContradiction <;> intro ne
  · let k := cp (S a) (S b)
    have ha := tll (next a) (ll (cpL _ _) (lengths (steps k)).1)
    have hb := tll (next b) (ll (cpR _ _) (lengths (steps k)).1)
    change outputAt _ _ _ (finalLower e x v a) = outputAt _ _ _ (finalLower e x v b) at he
    rw [final_lower_read e steps ha,final_lower_read e steps hb] at he
    exact (st (S k)).1.base.lower_diff a b ha hb ne he
  · let k := cp (S a) (S b)
    have ha := tll (next a) (ll (cpL _ _) (lengths (steps k)).2.1)
    have hb := tll (next b) (ll (cpR _ _) (lengths (steps k)).2.1)
    change packedRecord _ _ _ (finalMiddle e x v a) = packedRecord _ _ _ (finalMiddle e x v b) at he
    rw [final_middle_read e steps ha,final_middle_read e steps hb] at he
    exact (st (S k)).1.base.upper_diff a b ha hb ne he
  · let k := cp (S a) (S b)
    have ha := tll (next a) (ll (cpL _ _) (lengths (steps k)).2.2)
    have hb := tll (next b) (ll (cpR _ _) (lengths (steps k)).2.2)
    change packed2 _ _ _ _ (finalTop e x v a) = packed2 _ _ _ _ (finalTop e x v b) at he
    rw [final_top_read e steps ha,final_top_read e steps hb] at he
    exact (st (S k)).1.top_diff a b ha hb ne he

end IU4101ThreeSortRoster
