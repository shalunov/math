import IU4101TemporaryTreeCompletion
import IU4101PathGuardCore

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101LimitLocation IU4101LimitPrefixCylinder IU4101PathGuardCore
open IU4101SignedBasis IU4101FiniteBasis IU4101RenderedObservation IU4101TemporaryTreeCompletion IU4102.Native Classical
noncomputable section
namespace IU4101TemporaryCoreGuard
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 90000000
set_option maxRecDepth 19000

def sign (P : RawPlan M) (v : M.obj) (j : N M) :=
  S (if IU4102.row P.O j.v v then positiveCode j else negativeCode j)

def signedWord (P : RawPlan M) (v : M.obj) (w : N M) :=
  tab (lo w) (fun k => sign P v (look w k))

theorem signed_word_code (P : RawPlan M) {v : Γ → M.obj} {w : Γ → N M}
    (dv : V A v) (dw : Num A w) :
    Num A (fun x => signedWord P (v x) (w x)) := by
  let i := Num.norm (V.last A)
  let j := dw.up.look i
  exact dw.lo.tab ((Num.cond (original_row_code (V.const P.O) j.v dv.up)
    (j.cp (Num.const 0)) (j.cp (Num.const 1))).s)

theorem signed_word_read (P : RawPlan M) (v : M.obj) (w : N M) {i : N M} (hi : i < lo w) :
    look (signedWord P v w) i = sign P v (look w i) := by
  let j := (Num.const w).look (Num.norm (V.root M))
  exact look_tab (a:=fun k => sign P v (look w k))
    (graph_exists ((Num.cond (original_row_code (V.const P.O) j.v (V.const v))
      (j.cp (Num.const 0)) (j.cp (Num.const 1))).s)) hi

theorem signed_word_exact {P : RawPlan M} {C R : M.obj} (basis : Refined P C R)
    (v y : M.obj) (w : N M) :
    IU4102.row R (signedWord P v w).v y ↔ M.mem y P.X ∧
    ∀ i : N M, i < lo w →
      (IU4102.row P.O (look w i).v y ↔ IU4102.row P.O (look w i).v v) := by
  have len : lo (signedWord P v w) = lo w := lo_tab _ _
  rw [basis.rows]
  apply and_congr_right
  intro yp
  unfold AllTests
  rw [len]
  apply forall_congr'
  intro j
  apply imp_congr_right
  intro hj
  rw [signed_word_read P v w hj,sign]
  split
  · rename_i h
    unfold Test
    rw [imp_iff_right (sn _),pred_s,basis.signed_rows,pos_spec,and_iff_right yp,iff_true_intro h]
    simp
  · rename_i h
    unfold Test
    rw [imp_iff_right (sn _),pred_s,basis.signed_rows,neg_spec,and_iff_right yp,iff_false_intro h]
    simp

def pathDigits (P : RawPlan M) (v : M.obj) (r k n : N M) :=
  tab n (fun j => asN M (read M (rawPath (rank P.I r) v k) j.v))

theorem path_digits_code (P : RawPlan M) {v : Γ → M.obj} {r k n : Γ → N M}
    (dv : V A v) (dr : Num A r) (dk : Num A k) (dn : Num A n) :
    Num A (fun x => pathDigits P (v x) (r x) (k x) (n x)) := by
  let j := Num.norm (V.last A)
  exact dn.tab (Num.norm ((((dv.up.rd (rank_code (V.const P.I) dr.up)).rd dk.up.v)).rd j.v))

theorem path_digits_read {P : RawPlan M} {v : M.obj} (dx : M.mem v P.X) {r : N M}
    (ar : active P r) (lr : IU4102.lim (rank P.I r)) (k n : N M) {j : N M} (hj : j < n) :
    (look (pathDigits P v r k n) j).v = read M (rawPath (rank P.I r) v k) j.v := by
  let d := Num.norm (V.root M)
  have eq := look_tab (a:=fun i => asN M (read M (rawPath (rank P.I r) v k) i.v))
    (graph_exists (Num.norm ((raw_path_code (rank P.I r) (V.const v) (Num.const k)).rd d.v))) hj
  change look (pathDigits P v r k n) j = _ at eq
  rw [eq]
  let raw := (P.raw _).mp dx
  obtain ⟨f,rf⟩ := IU4103.total raw.family (active_mem ar)
  obtain ⟨p,kp⟩ := IU4103.total (raw.limit _ _ rf lr) k.ok
  have reads : rawPath (rank P.I r) v k = p := by
    rw [rawPath,read_old raw.family rf,read_old (raw.limit _ _ rf lr) kp]
  rw [reads]
  have map := (IU4103.typed (raw.limit _ _ rf lr) kp).2
  let h : N M := ⟨read M p j.v,(IU4103.typed map (legal_read_old map j.ok)).2⟩
  exact congrArg N.v (asN_v h)

def takenRow (P : RawPlan M) (v : M.obj) (q : N M) :=
  cp (lo q) (cp (lo (hi q)) (pathDigits P v (lo q) (lo (hi q)) (hi (hi q))))

def pathRows (P : RawPlan M) (v : M.obj) (w : N M) :=
  tab (lo w) (fun j => takenRow P v (look w j))

theorem path_rows_read (P : RawPlan M) (v : M.obj) (w : N M) {j : N M} (hj : j < lo w) :
    look (pathRows P v w) j = takenRow P v (look w j) := by
  let q := (Num.const w).look (Num.norm (V.root M))
  exact look_tab (a:=fun j => takenRow P v (look w j))
    (graph_exists (q.lo.cp (q.hi.lo.cp
      (path_digits_code P (V.const v) q.lo q.hi.lo q.hi.hi)))) hj

/-- The temporary raw point itself witnesses a nonempty signed
cylinder preserving all specified old test values and all original
old physical path prefixes. The next genuine dense Core row has
a nonempty signed refinement preserving both profiles. This is not
yet a finite matching certifying that refinement for all completions. -/
theorem actual_core_guard {P : RawPlan M} {C R U : M.obj} (basis : Refined P C R)
    (bank : OpensDense P R U) {v : M.obj} (vp : M.mem v P.X)
    (bits paths i : N M)
    (ar : ∀ j : N M, j < lo paths → active P (lo (look paths j)) ∧ IU4102.lim (rank P.I (lo (look paths j)))) :
    ∃ b : N M, ∃ y, IU4102.row R b.v y ∧
      ∀ x, IU4102.row R b.v x → IU4102.row U i.v x ∧
        (∀ j : N M, j < lo bits →
          (IU4102.row P.O (look bits j).v x ↔ IU4102.row P.O (look bits j).v v)) ∧
        ∀ j k : N M, j < lo paths → k < hi (hi (look paths j)) →
          read M (rawPath (rank P.I (lo (look paths j))) x (lo (hi (look paths j)))) k.v =
            read M (rawPath (rank P.I (lo (look paths j))) v (lo (hi (look paths j)))) k.v := by
  let old := signedWord P v bits
  let w := pathRows P v paths
  have wlen : lo w = lo paths := lo_tab _ _
  have ranks (j : N M) (h : j < lo w) :
      active P (lo (look w j)) ∧ IU4102.lim (rank P.I (lo (look w j))) := by
    rw [path_rows_read P v paths (wlen ▸ h),takenRow,lo_cp]
    exact ar j (wlen ▸ h)
  have witness : IU4102.row R (guard P old w (lo w)).v v := by
    apply (guard_solves basis old w (lo w) v).mpr
    refine ⟨(signed_word_exact basis v v bits).mpr ⟨vp,fun _ _ => Iff.rfl⟩,?_⟩
    intro j jh
    have h : j < lo paths := wlen ▸ jh
    obtain ⟨ac,li⟩ := ar j h
    rw [prefixRow,path_rows_read P v paths h,takenRow,lo_cp,hi_cp,lo_cp,hi_cp]
    apply (limit_prefix_cylinder basis ac li _ _ v).mpr
    refine ⟨vp,fun k hk => (path_digits_read vp ac li _ _ ?_).symm⟩
    rwa [show lo (pathDigits P v (lo (look paths j)) (lo (hi (look paths j))) (hi (hi (look paths j)))) =
      hi (hi (look paths j)) from lo_tab _ _] at hk
  obtain ⟨b,y,yb,force⟩ := refine_core_preserving_paths basis bank old w i ranks ⟨v,witness⟩
  refine ⟨b,y,yb,fun x hx => ?_⟩
  obtain ⟨ux,ob,paths'⟩ := force x hx
  refine ⟨ux,((signed_word_exact basis v x bits).mp ob).2,?_⟩
  intro j k jh kh
  have jh' : j < lo w := wlen.symm ▸ jh
  have p := paths' j k jh'
  rw [path_rows_read P v paths jh,takenRow,lo_cp,hi_cp,lo_cp,hi_cp] at p
  have len : lo (pathDigits P v (lo (look paths j)) (lo (hi (look paths j))) (hi (hi (look paths j)))) =
      hi (hi (look paths j)) := lo_tab _ _
  obtain ⟨r,l⟩ := ar j jh
  exact (p (len.symm ▸ kh)).trans (path_digits_read vp r l _ _ kh)


/-- Actual arbitrary-Core trial from the printed temporary completion:
find the reindexed same-class raw point witnessing consistency of
old data, then refine its exact finite signed profile and path
prefixes into the selected actual dense open row. Completing the new
matching so that every completion hits this row is separate. -/
theorem actual_temporary_core_trial
    {P : RawPlan M} {L C E Q W T A G K Z B F' SS Y p R U C' D : M.obj}
    (trees : AddressTrees M.omega P.a L W)
    (tw : IU4102.tower M.omega P.a L C E Q)
    (data : FixedDiagram M.omega P.a L C E Q W T A G K Z P.X B F' SS Y p P.O)
    (basis : Refined P C' R) (bank : OpensDense P R U) (dx : M.mem D P.X)
    {w : N M} (closed : ClosedShape P L W w) (bits paths i : N M)
    (ar : ∀ j : N M, j < lo paths → active P (lo (look paths j)) ∧ IU4102.lim (rank P.I (lo (look paths j)))) :
    ∃ V v, TreeAction M.omega P.a L W V ∧ IU4101SingleTreeDock.Completes P.a P.I V w ∧
      M.mem v P.X ∧ MovedDiagram M.omega P.a L W V D v ∧ IU4102.meet SS P.a D v ∧
      ∃ b : N M, ∃ y, IU4102.row R b.v y ∧
        ∀ x, IU4102.row R b.v x → IU4102.row U i.v x ∧
          (∀ j : N M, j < lo bits →
            (IU4102.row P.O (look bits j).v x ↔ IU4102.row P.O (look bits j).v v)) ∧
          ∀ j k : N M, j < lo paths → k < hi (hi (look paths j)) →
            read M (rawPath (rank P.I (lo (look paths j))) x (lo (hi (look paths j)))) k.v =
              read M (rawPath (rank P.I (lo (look paths j))) v (lo (hi (look paths j)))) k.v := by
  obtain ⟨V,vA,vC⟩ := actual_temporary_completion trees closed
  obtain ⟨f,gf,_,_,eq,cluster⟩ := data.reindex P.H P.hw trees.height trees.ladders tw vA
  obtain ⟨v,dv⟩ := IU4103.total gf dx
  have vp := (IU4103.typed gf dv).2
  exact ⟨V,v,vA,vC,vp,((eq D v).mp dv).2,cluster D v dv,actual_core_guard basis bank vp bits paths i ar⟩

end IU4101TemporaryCoreGuard
