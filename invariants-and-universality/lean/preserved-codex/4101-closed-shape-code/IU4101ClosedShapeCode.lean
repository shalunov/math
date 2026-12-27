import IU4101ContinuationStep

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101LimitLocation IU4101SubtreeWordSwap IU4101PhysicalConeAction
open IU4101ConeSupport IU4101SingleMatching IU4101SingleTreeDock IU4101FiniteTreeExtension
open IU4101TemporaryTreeCompletion IU4102.Native Classical
noncomputable section
namespace IU4101ClosedShapeCode
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 90000000
set_option maxRecDepth 19000

theorem val_code' {G i f : Γ → M.obj} (dg : V A G) (di : V A i) (df : V A f) :
    IU823FO.D A (fun t => IU4102.val (G t) (i t) (f t)) :=
  ((di.ord df).mem dg).congr (fun _ => (val_iff _ _ _).symm)

theorem rel_code' {G i k f : Γ → M.obj} (dg : V A G) (di : V A i) (dk : V A k) (df : V A f) :
    IU823FO.D A (fun t => IU4102.rel (G t) (i t) (k t) (f t)) := by
  apply IU823FO.D.ex
  exact (val_code' dg.up di.up (V.last A)).and (val_code' (V.last A) dk.up df.up)

theorem descends_code (L W : M.obj) {u h i : Γ → M.obj} (du : V A u) (dh : V A h) (di : V A i)
    {n v k : Γ → N M} (dn : Num A n) (dv : Num A v) (dk : Num A k) :
    IU823FO.D A (fun t => DescendsThrough L W (u t) (h t) (n t) (v t) (i t) (k t)) := by
  apply IU823FO.D.exN
  let d := Num.norm (V.last A)
  exact (rel_code' (V.const L) du.up d.v di.up).and ((dn.up.le d).and
    (val_code' (word_bank_code W dh.up)
      (initial_code (slot_word_code W di.up dk.up) dn.up.s) dv.up.v))

theorem target_used_code {w q : Γ → N M} (dw : Num A w) (dq : Num A q) :
    IU823FO.D A (fun t => TargetUsed (w t) (q t)) := by
  apply IU823FO.D.exN
  exact meets_code dw.up (Num.norm (V.last A)) dq.up

theorem target_closed_code (P : RawPlan M) (L W : M.obj)
    {w : Γ → N M} (dw : Num A w) :
    IU823FO.D A (fun t => TargetClosed P L W (w t)) := by
  apply IU823FO.D.allN
  let p := Num.norm (V.last A)
  apply IU823FO.D.allN
  let q := Num.norm (V.last A.up)
  apply IU823FO.D.imp (meets_code dw.up.up p.up q)
  apply IU823FO.D.all
  let i := V.last A.up.up
  apply IU823FO.D.imp (i.mem (V.const P.a))
  apply IU823FO.D.imp (val_code' (V.const P.I) i p.up.up.lo.v)
  apply IU823FO.D.all
  let u := V.last A.up.up.up
  apply IU823FO.D.imp (u.mem (V.const P.a))
  apply IU823FO.D.allN
  let n := Num.norm (V.last A.up.up.up.up)
  apply IU823FO.D.allN
  let h := Num.norm (V.last A.up.up.up.up.up)
  apply IU823FO.D.allN
  let b := Num.norm (V.last A.up.up.up.up.up.up)
  let hr := rank_code (V.const P.I) h.up
  apply IU823FO.D.imp (active_code P h.up)
  apply IU823FO.D.imp (rel_code' (V.const L) u.up.up.up n.up.up.v hr)
  apply IU823FO.D.imp (descends_code L W u.up.up.up hr i.up.up.up.up n.up.up b q.up.up.up.up.up.hi)
  exact target_used_code dw.up.up.up.up.up.up.up (h.up.cp b)

theorem consistent_code {w : Γ → N M} (dw : Num A w) :
    IU823FO.D A (fun t => Consistent (w t)) := by
  apply IU823FO.D.allN
  let i := Num.norm (V.last A)
  apply IU823FO.D.allN
  let j := Num.norm (V.last A.up)
  apply IU823FO.D.allN
  let k := Num.norm (V.last A.up.up)
  apply IU823FO.D.allN
  let l := Num.norm (V.last A.up.up.up)
  let e := meets_code dw.up.up.up.up i.up.up.up j.up.up
  exact e.imp ((meets_code dw.up.up.up.up k.up l).imp ((i.up.up.up.eq k.up).iff (j.up.up.eq l)))

theorem shape_code (P : RawPlan M) (L W : M.obj) {w : Γ → N M} (dw : Num A w) :
    IU823FO.D A (fun t => Shape P.a L W P.I (w t)) := by
  apply IU823FO.D.and (consistent_code dw)
  apply IU823FO.D.and
  · apply IU823FO.D.allN
    let i := Num.norm (V.last A)
    apply IU823FO.D.allN
    let j := Num.norm (V.last A.up)
    exact (meets_code dw.up.up i.up j).imp (i.up.lo.eq j.lo)
  · apply IU823FO.D.allN
    let i := Num.norm (V.last A)
    apply IU823FO.D.allN
    let j := Num.norm (V.last A.up)
    apply IU823FO.D.allN
    let k := Num.norm (V.last A.up.up)
    apply IU823FO.D.allN
    let l := Num.norm (V.last A.up.up.up)
    let left := parent_code (V.const P.a) (V.const L) (V.const W) (V.const P.I) i.up.up.up k.up
    let right := parent_code (V.const P.a) (V.const L) (V.const W) (V.const P.I) j.up.up l
    let first := meets_code dw.up.up.up.up i.up.up.up j.up.up
    let second := meets_code dw.up.up.up.up k.up l
    exact first.imp (second.imp (left.iff right))

theorem closed_shape_code (P : RawPlan M) (L W : M.obj) {w : Γ → N M} (dw : Num A w) :
    IU823FO.D A (fun t => ClosedShape P L W (w t)) := by
  apply IU823FO.D.and (IU4101ClosedShapeCode.shape_code P L W dw)
  apply IU823FO.D.and (target_closed_code P L W dw)
  apply IU823FO.D.allN
  let i := Num.norm (V.last A)
  apply IU823FO.D.allN
  let j := Num.norm (V.last A.up)
  exact (meets_code dw.up.up i.up j).imp (active_code P i.up.lo)

end IU4101ClosedShapeCode
