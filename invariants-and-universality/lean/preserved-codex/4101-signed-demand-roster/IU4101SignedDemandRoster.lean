import IU4101DemandCoordinates
import IU4101SortedDemandClosure
import IU4101ContinuationDenseLean

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101OrdinalAlphabet IU4101PhysicalEdgeRows IU4101LimitActualPath
open IU4101LimitLocation IU4101FrozenAncestors IU4101PhysicalFreeze IU4101TypedGuardTests
open IU4101TwoSortStage IU4101NumericBorel IU4101OrderedNumericWords IU4101DepthSort
open IU4101DemandCoordinates IU4101SortedDemandClosure IU4101ContinuationDenseLean IU4102.Native Classical
noncomputable section
namespace IU4101SignedDemandRoster
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 160000000
set_option maxRecDepth 29000

def MayRead (P : RawPlan M) (j : N M) := ∃ q : N M, PackedRow P j q

theorem may_read_code (P : RawPlan M) {j : Γ → N M} (dj : Num A j) :
    IU823FO.D A (fun t => MayRead P (j t)) :=
  IU823FO.D.exN (packed_row_code P dj.up (Num.norm (V.last A)))

def primary (q : N M) := cp (lo q) (lo (hi q))

def secondary (P : RawPlan M) (L W y : M.obj) (q : N M) :=
  let r := lo q
  let k := lo (hi q)
  let n := lo (hi (hi q))
  if ∃ i, IU4102.succ i (rank P.I r) then cp (beforeRank P r) n
  else if IU4102.lim (rank P.I r) then slot P L W r (rawPath (rank P.I r) y k) n
  else primary q

theorem secondary_code (P : RawPlan M) (L W : M.obj) {y : Γ → M.obj} {q : Γ → N M}
    (dy : V A y) (dq : Num A q) :
    Num A (fun t => secondary P L W (y t) (q t)) := by
  let r := dq.lo
  let k := dq.hi.lo
  let n := dq.hi.hi.lo
  let ri := rank_code (V.const P.I) r
  exact Num.cond (IU823FO.D.ex (r:=fun t i => IU4102.succ i (rank P.I (lo (q t)))) (succ_code (V.last A) ri.up)) ((before_rank_code P r).cp n)
    (Num.cond (IU4101RawCoordinates.limit_code ri)
      (slot_code P L W r ((dy.rd ri).rd k.v) n) (r.cp k))

theorem secondary_active {P : RawPlan M} {L W y : M.obj}
    (trees : AddressTrees M.omega P.a L W) (a : IU4102.ord P.a) {q : N M}
    (ar : active P (lo q)) : active P (lo (secondary P L W y q)) := by
  unfold secondary
  by_cases s : ∃ i, IU4102.succ i (rank P.I (lo q))
  · obtain ⟨c,h⟩ := s
    rw [ite_eq_left ⟨c,h⟩,lo_cp]
    exact (before_rank_actual ar a h).2
  · rw [ite_eq_right s]
    by_cases l : IU4102.lim (rank P.I (lo q))
    · rw [ite_eq_left l]
      exact active_slot trees ar l _ _
    · rwa [ite_eq_right l,primary,lo_cp]

def readAtom (w j : N M) := lo (pred (look w j))

def demandRow (P : RawPlan M) (L W y : M.obj) (w j : N M) :=
  if look w j = 0 ∨ ¬ MayRead P (readAtom w j) then tab 0 (fun _ => 0)
  else
    let q := numeric P (readAtom w j)
    snoc (snoc (tab 0 (fun _ => 0)) (primary q)) (secondary P L W y q)

theorem demand_row_code (P : RawPlan M) (L W : M.obj) {y : Γ → M.obj} {w j : Γ → N M}
    (dy : V A y) (dw : Num A w) (dj : Num A j) :
    Num A (fun t => demandRow P L W (y t) (w t) (j t)) := by
  let r := dw.look dj
  let q := numeric_code P r.pred.lo
  exact Num.cond ((r.eq (Num.const 0)).or (may_read_code P r.pred.lo).neg)
    (Num.const _) (snoc_code (snoc_code (Num.const _) (q.lo.cp q.hi.lo)) (secondary_code P L W dy q))

/-- A genuine guard row contributes the two physical requested
endpoints (main slot and previous-rank neighbor or path rung).
Unusable rows do not add invented vertices. -/
theorem demand_row_members (P : RawPlan M) (L W y : M.obj) (w j a : N M) :
    Member (demandRow P L W y w j) a ↔
      look w j ≠ 0 ∧ MayRead P (readAtom w j) ∧
        (a = primary (numeric P (readAtom w j)) ∨ a = secondary P L W y (numeric P (readAtom w j))) := by
  unfold demandRow
  by_cases t : look w j = 0 ∨ ¬ MayRead P (readAtom w j)
  · rw [ite_eq_left t]
    refine ⟨?_,?_⟩
    · rintro ⟨i,iz,_⟩
      rw [lo_tab] at iz
      exact (lt0 _ iz).elim
    · rintro ⟨nz,has,_⟩
      exact (t.elim nz (fun hh => hh has)).elim
  · rw [ite_eq_right t,snoc_member,snoc_member]
    have e : ¬ Member (tab (0 : N M) (fun _ => 0)) a := by
      rintro ⟨i,iz,_⟩
      rw [lo_tab] at iz
      exact lt0 _ iz
    simp only [e,false_or]
    constructor
    · intro h
      exact ⟨fun z => t (.inl z),Classical.byContradiction (fun h => t (.inr h)),
        h.elim (fun h => .inl h.symm) (fun h => .inr h.symm)⟩
    · rintro ⟨_,_,u⟩
      exact u.elim (fun l => .inl l.symm) (fun l => .inr l.symm)

theorem demand_row_active {P : RawPlan M} {L W y : M.obj}
    (trees : AddressTrees M.omega P.a L W) (ha : IU4102.ord P.a) {w j t : N M} :
    Member (demandRow P L W y w j) t → active P (lo t) := by
  rintro hh
  obtain ⟨_,⟨k,i,p,n,m,row,val,eq⟩,which⟩ := (demand_row_members P L W y w j t).mp hh
  have c := numeric_exact row val
  have ar : active P (lo (numeric P (readAtom w j))) := by
    rw [c,packed,lo_cp]
    exact (rank_index_actual val.1).2
  rcases which with rfl|rfl
  · rwa [primary,lo_cp]
  · exact secondary_active trees ha ar

end IU4101SignedDemandRoster
