import IU4101TypedGuardTests
import IU4101SelectedTail
import IU4101PhysicalEdgeRows

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101SelectedTail IU4101TypedGuardTests IU4101OrdinalAlphabet IU4101PhysicalEdgeRows
open IU4101ActualRankQueries IU4102.Native Classical
noncomputable section
namespace IU4101DemandCoordinates
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 125000000
set_option maxRecDepth 23000

theorem usable_code (P : RawPlan M) {i k n m : Γ → M.obj}
    (di : V A i) (dk : V A k) (dn : V A n) (dm : V A m) :
    IU823FO.D A (fun t => usable P (i t) (k t) (n t) (m t)) :=
  (di.mem (V.const P.a)).and ((dk.mem (V.const M.omega)).and ((dn.mem (V.const M.omega)).and
    (((IU4101RawCoordinates.zero_code di).or (IU4101RawCoordinates.limit_code di)).imp (dm.mem (V.const M.omega)))))

def packed (P : RawPlan M) (i k n m : M.obj) :=
  cp (rankIndex P i) (cp (asN M k) (cp (asN M n) (asN M m)))

theorem packed_code (P : RawPlan M) {i k n m : Γ → M.obj}
    (di : V A i) (dk : V A k) (dn : V A n) (dm : V A m) :
    Num A (fun t => packed P (i t) (k t) (n t) (m t)) :=
  (rank_index_code P di).cp ((Num.norm dk).cp ((Num.norm dn).cp (Num.norm dm)))

def PackedRow (P : RawPlan M) (j q : N M) :=
  ∃ i k n m, readCoord P j.v i k n m ∧ usable P i k n m ∧ q = packed P i k n m

theorem packed_row_code (P : RawPlan M) {j q : Γ → N M} (dj : Num A j) (dq : Num A q) :
    IU823FO.D A (fun t => PackedRow P (j t) (q t)) := by
  apply IU823FO.D.ex
  apply IU823FO.D.ex
  apply IU823FO.D.ex
  apply IU823FO.D.ex
  let i := (V.last A).up.up.up
  let k := (V.last A.up).up.up
  let n := (V.last A.up.up).up
  let m := V.last A.up.up.up
  exact (arbitrary_coord_code P dj.up.up.up.up i k n m).and
    ((usable_code P i k n m).and (dq.up.up.up.up.eq (packed_code P i k n m)))

def numeric (P : RawPlan M) (j : N M) :=
  pick 0 (PackedRow P j)

theorem numeric_code (P : RawPlan M) {j : Γ → N M} (dj : Num A j) :
    Num A (fun t => numeric P (j t)) :=
  Num.pick (packed_row_code P dj.up (Num.norm (V.last A)))

theorem numeric_exact {P : RawPlan M} {j : N M} {i k n m : M.obj}
    (row : readCoord P j.v i k n m) (valid : usable P i k n m) :
    numeric P j = packed P i k n m := by
  apply pick_spec (p:=PackedRow P j) ⟨i,k,n,m,row,valid,rfl⟩
  rintro q ⟨a,b,c,d,r,h,rfl⟩
  obtain ⟨rfl,rfl,rfl,rfl⟩ := P.places.unique _ _ _ _ _ _ _ _ _ row r
  rfl

/-- For a literal valid coordinate row, the extracted finite
physical vertex is exactly its rank and its original slot. The
row's n/m code is retained separately, including numerical tests
at zero and limit. -/
theorem numeric_matches_literal {P : RawPlan M} {j : N M} {i : M.obj} {k n m : N M}
    (row : readCoord P j.v i k.v n.v m.v) (ia : M.mem i P.a) :
    let q := numeric P j
    rank P.I (lo q) = i ∧ active P (lo q) ∧ lo (hi q) = k ∧
      lo (hi (hi q)) = n ∧ hi (hi (hi q)) = m := by
  have v : usable P i k.v n.v m.v := ⟨ia,k.ok,n.ok,fun _ => m.ok⟩
  rw [numeric_exact row v,packed]
  simp only [lo_cp,hi_cp,asN_v,(rank_index_actual ia).1,(rank_index_actual ia).2,and_true]

end IU4101DemandCoordinates
