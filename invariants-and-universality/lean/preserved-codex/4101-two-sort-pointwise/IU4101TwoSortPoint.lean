import IU4101TwoSortLimit
import IU4101TwoSortSeparation

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101TwoSortStage IU4101TwoSortRun IU4101TwoSortLimit IU4101RectangleGuard IU4101RectangleRows
open IU4101BottomBoard IU4101BottomRecords IU4101FirstSuccessorRestriction IU4101TwoSortPhysical
open IU4101LookupPoolAlignment IU4101DualSuccessorPlacement IU4101TwoSortSemantics IU4101InternalEnumeration
open IU4102.Native Classical
noncomputable section
namespace IU4101TwoSortPoint
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 18000000
set_option maxRecDepth 9900
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

private theorem fixed_coordinate (e : Params M) {K : M.obj}
    (raw : IU311Internal.Raw M e.p K)
    (za : M.mem e.z e.P.a) (sa : M.mem e.s e.P.a)
    (zv : IU4102.void e.z) (one : IU4102.succ e.z e.s)
    {tar : Fn M} (ht : Inside tar) (v : N M)
    (st : ∀ n, Legal e (run e tar v n))
    (steps : ∀ n : N M, Transition e tar n (run e tar v n) (run e tar v (S n)))
    (hL : HasPaths e.P → Unbounded e.P.L)
    {i k n m : M.obj} {j r : N M} (read : readCoord e.P j.v i k n m)
    (le : bound e.P (HasPaths e.P) j ≤ r) :
    RawTest (image e (run e tar v (S r))) i k n m ↔ RawTest (limit e tar v) i k n m := by
  have qx := image_raw e raw za sa zv one (run e tar v (S r))
  have yx := limit_in_X e tar v
  have h := bound_spec e.P (HasPaths e.P) (fun h => h) hL j _ _ qx yx
    (agree_mono e.P _ le (limit_agrees e ht v st steps hL r))
  rw [oldRow_test e.P read,oldRow_test e.P read,and_iff_right qx,and_iff_right yx] at h
  exact h

theorem limit_zero (e : Params M) {K : M.obj}
    (raw : IU311Internal.Raw M e.p K)
    (za : M.mem e.z e.P.a) (sa : M.mem e.s e.P.a)
    (zv : IU4102.void e.z) (one : IU4102.succ e.z e.s)
    {tar : Fn M} (ht : Inside tar) (v : N M)
    (st : ∀ n, Legal e (run e tar v n))
    (steps : ∀ n : N M, Transition e tar n (run e tar v n) (run e tar v (S n)))
    (hL : HasPaths e.P → Unbounded e.P.L) (k : N M) :
    read M (lowerOf e.z (limit e tar v)) k.v =
      outputAt (Aligned e.p) e.z e.x (finalLower e tar v k) := by
  let p := view M (outputAt (Aligned e.p) e.z e.x (finalLower e tar v k))
  let y := view M (read M (lowerOf e.z (limit e tar v)) k.v)
  have pC : M.mem (outputAt (Aligned e.p) e.z e.x (finalLower e tar v k)) (IU311Internal.Cantor M) :=
    IU4101BottomWords.payload_real (aligned_raw raw).1 _ _ _
  have pv : p.v = outputAt (Aligned e.p) e.z e.x (finalLower e tar v k) :=
    congrArg Real.v (view_eq ⟨_,(M.power_spec _ _).mp pC⟩)
  have yv : y.v = read M (lowerOf e.z (limit e tar v)) k.v :=
    congrArg Real.v (view_eq ⟨_,(M.power_spec _ _).mp (lower_of_real e.z (limit e tar v) k)⟩)
  suffices h : y = p by rw [← yv,← pv,h]
  apply Real.by_bit
  intro n
  let j := coordOf e.P e.z k n (bit p n)
  let r := cp (S k) (bound e.P (HasPaths e.P) j)
  let X := image e (run e tar v (S r))
  have h : k < lo (stageL (run e tar v (S r))) :=
    tll (tll (next k) (cpL _ _)) ((steps r).2.2.2.1)
  have e' := (st (S r)).1.lower_read k h
  rw [← final_lower_read e ht v steps h] at e'
  have yx := image_raw e raw za sa zv one (run e tar v (S r))
  have defines := fixed_coordinate e raw za sa zv one ht v st steps hL
    (coord_of_read e.P za k n (bit p n)) (r:=r) (cpR _ _)
  have a : RawTest X e.z k.v n.v (bit p n).v :=
    (rankzero_test e.P za zv yx k n _).mpr (by rw [e'])
  have h := (rankzero_test e.P za zv (limit_in_X e tar v) k n _).mp (defines.mp a)
  exact (N.ext h).symm

private theorem request_eq (A : M.obj) (j k : N M) (t : Real M) (i : N M)
    (h : requestBit A j k = 1 ↔ bit t i = 1) : requestBit A j k = bit t i := by
  unfold requestBit bit at *
  by_cases a : M.mem k.v (read M A j.v) <;> by_cases b : M.mem i.v t.v
  · simp [a,b]
  · simp [a,b,(nz (M:=M)).symm] at h
  · simp [a,b,(nz (M:=M)).symm] at h
  · simp [a,b]

theorem limit_one (e : Params M) {K : M.obj}
    (raw : IU311Internal.Raw M e.p K)
    (za : M.mem e.z e.P.a) (sa : M.mem e.s e.P.a)
    (zv : IU4102.void e.z) (one : IU4102.succ e.z e.s)
    {tar : Fn M} (ht : Inside tar) (v : N M)
    (st : ∀ n, Legal e (run e tar v n))
    (steps : ∀ n : N M, Transition e tar n (run e tar v n) (run e tar v (S n)))
    (hL : HasPaths e.P → Unbounded e.P.L) (j k : N M) :
    requestBit (read M (limit e tar v) e.s) j k =
      bit e.table (edgeIndex e.z e.s e.x e.rank (finalLower e tar v k) (finalUpper e tar v j)) := by
  let a := coordOf e.P e.s j k 0
  let r := cp (cp (S j) (S k)) (bound e.P (HasPaths e.P) a)
  have pu : j < lo (stageU (run e tar v (S r))) :=
    tll (next j) (ll (ll (cpL (S j) (S k)) (cpL _ _)) (steps r).2.2.2.2.1)
  have pl : k < lo (stageL (run e tar v (S r))) :=
    tll (next k) (ll (ll (cpR (S j) (S k)) (cpL _ _)) (steps r).2.2.2.1)
  have b := (st (S r)).1.edge j k pu pl
  rw [← final_lower_read e ht v steps pl,← final_upper_read e ht v steps pu] at b
  have eq := fixed_coordinate e raw za sa zv one ht v st steps hL
    (coord_of_read e.P sa j k 0) (r:=r) (cpR _ _)
  apply request_eq
  exact (rankone_test e.P sa one (limit_in_X e tar v) j k _).symm.trans
    (eq.symm.trans ((rankone_test e.P sa one (image_raw e raw za sa zv one _) j k _).trans
      (by rw [← b])))

theorem rendered_limit_core (e : Params M) {C K G c D Q : M.obj}
    (basis : Refined e.P C e.B) (bank : RowBank e.P e.B e.z G c D e.U Q)
    (raw : IU311Internal.Raw M e.p K) (za : M.mem e.z e.P.a) (sa : M.mem e.s e.P.a)
    (zv : IU4102.void e.z) (one : IU4102.succ e.z e.s)
    {tar : Fn M} (ht : Inside tar) (v : N M)
    (st : ∀ n, Legal e (run e tar v n))
    (steps : ∀ n : N M, Transition e tar n (run e tar v n) (run e tar v (S n)))
    (hL : HasPaths e.P → Unbounded e.P.L) :
    let Y := render e.P.a e.z e.s (Aligned e.p) e.x (limit e tar v)
      e.rank e.table (finalLower e tar v) (finalUpper e tar v)
    M.mem Y e.P.X ∧ M.mem Y D ∧ ∀ i : N M, IU4102.row e.B (stageRow (run e tar v i)).v Y := by
  let Y := render e.P.a e.z e.s (Aligned e.p) e.x (limit e tar v)
    e.rank e.table (finalLower e tar v) (finalUpper e tar v)
  obtain ⟨yX,lr,ur,rest⟩ := render_actual (x:=e.x) e.rank e.table
    (final_lower_inside e ht v) (final_upper_inside e ht v) (aligned_raw raw).1 za sa zv one (limit_in_X e tar v)
  have yX : M.mem Y e.P.X := yX
  have row' (w : N M) : IU4102.row e.B w.v Y ↔ IU4102.row e.B w.v (limit e tar v) := by
    refine row_of_rectangles e.P basis za sa zv one (limit_in_X e tar v) yX w
      (fun j _ n _ => ?_) (fun j k _ _ => ?_) rest
    · rw [limit_zero e raw za sa zv one ht v st steps hL j,lower_of_read,lr j]
    · rw [limit_one e raw za sa zv one ht v st steps hL j k]
      apply request_eq _ _ _ e.table _
      exact (rankone_test e.P sa one yX j k (0 : N M).v).symm.trans (ur j k)
  have rows (i : N M) := (row' _).mpr (limit_in_row e basis raw za sa zv one ht v st steps hL i)
  refine ⟨yX,(bank.exact_core Y yX).mpr ?_,rows⟩
  intro i
  exact ((steps i).2.2.2.2.2.2.2.2 Y (rows (S i))).2

/-- For every source input the genuine two-sort placement has a complete
    physically rendered output in the original Core and requested first row.
    The pools and the table are chosen once, independently of the input.
    This is a pointwise theorem, not yet a cross-input Borel `RangeInto`. -/
theorem actual_two_sort_point (P : RawPlan M) {C B z s G c D : M.obj}
    (basis : Refined P C B) (za : M.mem z P.a) (sa : M.mem s P.a)
    (zv : IU4102.void z) (one : IU4102.succ z s)
    (chart : Chart P.X B G c) (dense : DenseChart G)
    (core : IU4101.Core M.omega P.X B D) (hL : HasPaths P → Unbounded P.L)
    (q : M.obj) (qx : M.mem q P.X) (w rank : N M) (qw : IU4102.row B w.v q) :
    ∃ p K, ∃ table : Real M, IU311Internal.Raw M p K ∧ LowerArm table ∧
      ∀ x, ∃ (base : M.obj) (lower upper : Fn M), M.mem base P.X ∧
        Inside lower ∧ Inside upper ∧ LowerComplete p z x lower ∧ UpperComplete z s x upper ∧
        let Y := render P.a z s p x base rank table lower upper
        M.mem Y P.X ∧ M.mem Y D ∧ IU4102.row B w.v Y := by
  obtain ⟨U,Q,bank⟩ := actual_row_bank P basis za zv chart dense core
  obtain ⟨ι,_,hi⟩ := IU311Internal.map_exists M.omega (V.root M)
  have i (a : M.obj) (h : M.mem a M.omega) : read M ι a = a := hi a h
  obtain ⟨p,K,_,pool,sections⟩ := IU311Internal.actual_raw_good_sections
    (fun j k jh kh eq => (i j jh).symm.trans (eq.trans (i k kh)))
    (fun j h => (i j h).symm ▸ h) bank.tests
  obtain ⟨table,up,dn⟩ := actual_shared_two_sort_placement M
  refine ⟨Aligned p,K,table,(aligned_raw pool.raw).1,dn,fun x => ?_⟩
  let e : Params M := ⟨P,B,z,s,p,x,U,rank,table⟩
  have sec := IU4101AlignedCore.aligned_good_sections sections
  obtain ⟨v,_,init,_,st,steps⟩ :=
    actual_canonical_run e basis za sa zv one chart dense bank sec pool.raw hL up dn q qx w qw
  have h := rendered_limit_core e basis bank pool.raw za sa zv one (canonical_inside e) v st steps hL
  exact ⟨limit e (canonicalTarget e) v,finalLower e (canonicalTarget e) v,finalUpper e (canonicalTarget e) v,
    limit_in_X e _ _,final_lower_inside e (canonical_inside e) v,final_upper_inside e (canonical_inside e) v,
    final_lower_complete e (canonical_inside e) v steps,
    final_upper_complete e (canonical_inside e) v st steps (canonical_complete e),
    h.1,h.2.1,init _ (by
      have step : Step (leastStage e (canonicalTarget e)) :=
        fun n m => least_stage_code e (FnV.fixed (canonical_inside e)) n m
      simpa only [run,iter_zero _ step] using h.2.2 0)⟩

/-- Pointwise Core placement on the exact original designated second
    prefix preserves and reflects its meet under a single fixed pool/table.
    No Borel choice or printed all-prefix theorem is claimed. -/
theorem actual_pointwise_second_meet (P : RawPlan M)
    {L C E Q W T A G K' M' B F' S Y q₀ z s t C' R G' c D : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A G K' M' P.X B F' S Y q₀ P.O)
    (scheduled : ∀ l n r, IU4102.rel L l n r → TripleRank M.omega P.a z r)
    (tw : IU4102.tower M.omega P.a L C E Q) (lad : IU4102.ladder M.omega P.a L) (ha : IU4102.ord P.a)
    (basis : Refined P C' R) (za : M.mem z P.a) (sa : M.mem s P.a)
    (zv : IU4102.void z) (one : IU4102.succ z s) (two : IU4102.succ s t)
    (chart : Chart P.X R G' c) (dense : DenseChart G')
    (core : IU4101.Core M.omega P.X R D) (hL : HasPaths P → Unbounded P.L)
    (q : M.obj) (qx : M.mem q P.X) (w rank : N M) (qw : IU4102.row R w.v q) :
    ∃ p K, ∃ table : Real M,
      let Good := fun (x base : M.obj) (lower upper : Fn M) =>
        M.mem base P.X ∧ Inside lower ∧ Inside upper ∧ LowerComplete p z x lower ∧ UpperComplete z s x upper
      IU311Internal.Raw M p K ∧
        (∀ x, M.mem x P.X → ∃ (base : M.obj) (lower upper : Fn M), Good x base lower upper ∧
          let I := render P.a z s p x base rank table lower upper
          M.mem I D ∧ IU4102.row R w.v I) ∧
        ∀ (x y baseX baseY : M.obj) (lx ux ly uy : Fn M), M.mem x P.X → M.mem y P.X →
          Good x baseX lx ux → Good y baseY ly uy →
          (IU4102.meet S t x y ↔ IU4102.meet S t
            (render P.a z s p x baseX rank table lx ux) (render P.a z s p y baseY rank table ly uy)) := by
  obtain ⟨p,K,table,raw,dn,pt⟩ :=
    actual_two_sort_point P basis za sa zv one chart dense core hL q qx w rank qw
  refine ⟨p,K,table,raw,?_,?_⟩
  · intro x _
    obtain ⟨b,l,u,bX,li,ui,lc,uc,_,id,iw⟩ := pt x
    exact ⟨b,l,u,⟨bX,li,ui,lc,uc⟩,id,iw⟩
  · rintro x y bx bY lx ux ly uy xX yX ⟨bxX,lxi,uxi,lxc,uxc⟩ ⟨byX,lyi,uyi,lyc,uyc⟩
    exact IU4101TwoSortSeparation.rendered_second_prefix_iff diagram scheduled tw lad ha
      rank dn lxi uxi lyi uyi raw za sa zv one two xX yX bxX byX lxc lyc uxc uyc

end IU4101TwoSortPoint
