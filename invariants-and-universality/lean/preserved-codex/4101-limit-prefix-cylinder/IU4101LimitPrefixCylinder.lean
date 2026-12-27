import IU4101ActualRankQueries
import IU4101LimitLocation

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101ActualRankQueries IU4101RawPayload IU4101LimitLocation IU4101UniformRawLeaf
open IU4101FiniteBasis IU4101SignedBasis IU4102.Native Classical
noncomputable section
namespace IU4101LimitPrefixCylinder
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 55000000
set_option maxRecDepth 16000

theorem limit_digit_readback {P : RawPlan M} {D : M.obj} (dx : M.mem D P.X) {r : N M}
    (ar : active P r) (lr : IU4102.lim (rank P.I r)) (k j m : N M) :
    RawTest D (rank P.I r) k.v j.v m.v ↔
      read M (rawPath (rank P.I r) D k) j.v = m.v := by
  have raw := (P.raw D).mp dx
  obtain ⟨f,rf⟩ := IU4103.total raw.family (active_mem ar)
  have gf := raw.limit (rank P.I r) f rf lr
  obtain ⟨d,kd⟩ := IU4103.total gf k.ok
  have gd := (IU4103.typed gf kd).2
  unfold rawPath
  rw [read_old raw.family rf,read_old gf kd]
  have v := legal_read_old gd j.ok
  exact (rawTestDigit raw rf gf kd (.inr lr)).trans ⟨read_old gd,fun e => e ▸ v⟩

def prefixLeaf (P : RawPlan M) (r k j m : N M) :=
  S (positiveCode (readLeaf P (cp r (cp k (cp j m)))))

theorem prefix_leaf_code (P : RawPlan M) {r k j m : Γ → N M}
    (dr : Num A r) (dk : Num A k) (dj : Num A j) (dm : Num A m) :
    Num A (fun x => prefixLeaf P (r x) (k x) (j x) (m x)) :=
  ((leaf_code P (dr.cp (dk.cp (dj.cp dm)))).cp (Num.const 0)).s

def limitPrefix (P : RawPlan M) (r k w : N M) :=
  tab (lo w) (fun j => prefixLeaf P r k j (look w j))

theorem limit_prefix_code (P : RawPlan M) {r k w : Γ → N M}
    (dr : Num A r) (dk : Num A k) (dw : Num A w) :
    Num A (fun x => limitPrefix P (r x) (k x) (w x)) :=
  let j := Num.norm (V.last A)
  dw.lo.tab (prefix_leaf_code P dr.up dk.up j (dw.up.look j))

theorem prefix_read (P : RawPlan M) (r k w : N M) {j : N M} (h : j < lo w) :
    look (limitPrefix P r k w) j = prefixLeaf P r k j (look w j) :=
  let d := Num.norm (V.root M)
  look_tab (a:=fun j => prefixLeaf P r k j (look w j))
    (graph_exists (prefix_leaf_code P (Num.const r) (Num.const k) d ((Num.const w).look d))) h

/-- Actual finite path conditions are exactly one signed basic
cylinder on the same original raw carrier. The predecessor/class
test is not being used as a substitute for the limit path. -/
theorem limit_prefix_cylinder {P : RawPlan M} {C R : M.obj} (basis : Refined P C R)
    {r : N M} (ar : active P r) (lr : IU4102.lim (rank P.I r)) (k w : N M) (D : M.obj) :
    IU4102.row R (limitPrefix P r k w).v D ↔ M.mem D P.X ∧
      ∀ j : N M, j < lo w → read M (rawPath (rank P.I r) D k) j.v = (look w j).v := by
  have len : lo (limitPrefix P r k w) = lo w := lo_tab _ _
  rw [basis.rows]
  refine and_congr_right fun dx => ?_
  unfold AllTests
  rw [len]
  apply forall_congr'
  intro j
  apply imp_congr_right
  intro hj
  rw [prefix_read P r k w hj,prefixLeaf]
  have nonzero : S (positiveCode (readLeaf P (cp r (cp k (cp j (look w j)))))) ≠ 0 := sn _
  unfold Test
  rw [imp_iff_right nonzero,pred_s]
  let q := cp r (cp k (cp j (look w j)))
  have ir : IU4102.val P.I (rank P.I r) (lo q).v := by simpa only [q,lo_cp,active] using ar
  have h := physical_leaf P basis (q:=q) ir dx
  have h' := (basis.single (readLeaf P q) D).1
  have hs := basis.signed_rows (positiveCode (readLeaf P q)) D
  rw [pos_spec,and_iff_right dx] at hs
  change IU4102.row C (positiveCode (readLeaf P q)).v D ↔ _
  exact hs.trans (h'.symm.trans (h.trans (by
    simpa only [q,hi_cp,lo_cp] using limit_digit_readback dx ar lr k j (look w j))))

theorem prefix_cylinder_forces {P : RawPlan M} {C R : M.obj} (basis : Refined P C R)
    {r : N M} (ar : active P r) (lr : IU4102.lim (rank P.I r)) (k w : N M) {D : M.obj}
    (dx : M.mem D P.X) (hw : ∀ j : N M, j < lo w →
      read M (rawPath (rank P.I r) D k) j.v = (look w j).v) :
    IU4102.row R (limitPrefix P r k w).v D ∧
    ∀ E : M.obj, IU4102.row R (limitPrefix P r k w).v E →
      ∀ j : N M, j < lo w →
        read M (rawPath (rank P.I r) E k) j.v = read M (rawPath (rank P.I r) D k) j.v :=
  ⟨(limit_prefix_cylinder basis ar lr k w D).mpr ⟨dx,hw⟩,fun E he j hj =>
    ((limit_prefix_cylinder basis ar lr k w E).mp he).2 j hj |>.trans (hw j hj).symm⟩

end IU4101LimitPrefixCylinder
