import IU4101SignedDemandRoster

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101OrdinalAlphabet IU4101PhysicalEdgeRows IU4101LimitActualPath
open IU4101ConeSupport IU4101LimitLocation IU4101FrozenAncestors IU4101PhysicalFreeze IU4101TypedGuardTests
open IU4101TwoSortStage IU4101NumericBorel IU4101OrderedNumericWords IU4101DepthSort
open IU4101DemandCoordinates IU4101SortedDemandClosure IU4101ContinuationDenseLean
open IU4101SignedDemandRoster IU4102.Native Classical
noncomputable section
namespace IU4101CoreRequestSequence
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 150000000
set_option maxRecDepth 28000

def requests (P : RawPlan M) (L W y : M.obj) (w n : N M) :=
  iter (tab 0 (fun _ => 0)) (fun j u => append u (demandRow P L W y w j)) n

theorem step_code (P : RawPlan M) (L W : M.obj) {y : Γ → M.obj} {w j u : Γ → N M}
    (dy : V A y) (dw : Num A w) (dj : Num A j) (du : Num A u) :
    Num A (fun t => append (u t) (demandRow P L W (y t) (w t) (j t))) :=
  append_code du (demand_row_code P L W dy dw dj)

theorem requests_code (P : RawPlan M) (L W : M.obj) {y : Γ → M.obj} {w n : Γ → N M}
    (dy : V A y) (dw : Num A w) (dn : Num A n) :
    Num A (fun t => requests P L W (y t) (w t) (n t)) :=
  Num.iter (s:=fun t j u => append u (demandRow P L W (y t) (w t) j)) (Num.const _)
    dn (step_code P L W dy.up.up dw.up.up (Num.norm (V.last A)).up (Num.norm (V.last A.up)))

theorem request_zero (P : RawPlan M) (L W y : M.obj) (w : N M) :
    requests P L W y w 0 = tab 0 (fun _ => 0) :=
  iter_zero _ (fun j u => step_code P L W (V.const y) (Num.const w) j u)

theorem request_succ (P : RawPlan M) (L W y : M.obj) (w n : N M) :
    requests P L W y w (S n) = append (requests P L W y w n) (demandRow P L W y w n) :=
  iter_succ _ (fun j u => step_code P L W (V.const y) (Num.const w) j u) _

theorem request_members (P : RawPlan M) (L W y : M.obj) (w n a : N M) :
    Member (requests P L W y w n) a ↔
      ∃ j : N M, j < n ∧ Member (demandRow P L W y w j) a := by
  let F := fun m : N M => Member (requests P L W y w m) a ↔
    ∃ j : N M, j < m ∧ Member (demandRow P L W y w j) a
  let m := Num.norm (V.root M)
  let j := Num.norm (V.last (base M))
  let l := member_code (requests_code P L W (V.const y) (Num.const w) m) (Num.const a)
  let rr := IU823FO.D.exN (r:=fun t j => j < asN M t ∧ Member (demandRow P L W y w j) a)
    ((j.lt m.up).and (member_code (demand_row_code P L W (V.const y) (Num.const w) j) (Num.const a)))
  have ff : IU823FO.D (base M) (fun t => F (asN M t)) :=
    ((l.imp rr).and (rr.imp l)).congr (fun _ => iff_def.symm)
  have z : F 0 := by
    unfold F
    rw [request_zero]
    refine ⟨fun ⟨i,hh,_⟩ => ?_,fun ⟨i,hh,_⟩ => (lt0 _ hh).elim⟩
    rw [lo_tab] at hh
    exact (lt0 _ hh).elim
  have step (m : N M) (h : F m) : F (S m) := by
    unfold F at *
    rw [request_succ,append_members,h]
    constructor
    · rintro (⟨i,im,a⟩|a)
      · exact ⟨i,IU823FO.trans im (next m),a⟩
      · exact ⟨m,next m,a⟩
    · rintro ⟨i,ii,a⟩
      rcases ltS.mp ii with rfl|lt
      · exact .inr a
      · exact .inl ⟨i,lt,a⟩
  exact ff.ind z step n

def scheduled (P : RawPlan M) (L W y : M.obj) (w : N M) :=
  closedWord P L W (requests P L W y w (lo w))

/-- Exact complete finite ancestor-ordered schedule of all the
physical endpoints of every genuine signed open-row test. Earlier
ancestors are actual indexed slots, not supplied by a shape premise.
This is the original demand sequence, not yet its data-realizing
matching on the source. -/
theorem actual_guard_schedule {P : RawPlan M} {L W y : M.obj}
    (trees : AddressTrees M.omega P.a L W) (ha : IU4102.ord P.a) (w : N M) :
    let s := scheduled P L W y w
    (∀ j a : N M, j < lo w → Member (demandRow P L W y w j) a → Member s a) ∧
    (∀ i : N M, i < lo s → active P (lo (look s i))) ∧
    ∀ i : N M, i < lo s →
      ∀ u : M.obj, M.mem u P.a → ∀ (n h b : N M), active P h →
        IU4102.rel L u n.v (rank P.I h) →
        DescendsThrough L W u (rank P.I h) n b (rank P.I (lo (look s i))) (hi (look s i)) →
        look s i = cp h b ∨ ∃ j : N M, j < i ∧ look s j = cp h b := by
  let request := requests P L W y w (lo w)
  have typed (j : N M) (hj : j < lo request) : active P (lo (look request j)) := by
    obtain ⟨k,kw,r⟩ := (request_members P L W y w (lo w) (look request j)).mp ⟨j,hj,rfl⟩
    exact demand_row_active trees ha r
  obtain ⟨sub,sTy,ord⟩ := actual_sorted_closure trees typed
  exact ⟨fun j a hj r => sub a ((request_members P L W y w (lo w) a).mpr ⟨j,hj,r⟩),sTy,ord⟩

end IU4101CoreRequestSequence
