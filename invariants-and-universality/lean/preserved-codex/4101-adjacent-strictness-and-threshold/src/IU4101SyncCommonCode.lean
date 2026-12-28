import IU4101SyncCommonTrace
import IU4101SyncDemand
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101Sync
open IU16410 IU823FO IU4101ChartLift IU4101ADRecoding IU4101CodedForce IU4101CodedForce.Ground IU4102 IU4103
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
local instance (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

variable {i x y p q : Γ → M.obj}

private theorem drel {f : Γ → M.obj} (df : V A f) (di : V A i) (dx : V A x) (dy : V A y) :
    D A (fun t => rel (f t) (i t) (x t) (y t)) := by
  apply D.ex
  exact (code_val df.up di.up (V.last A)).and (code_val (V.last A) dx.up dy.up)

private theorem dcone (P G : M.obj) (dp : V A p) (dq : V A q) :
    D A (fun t => Cone P G (p t) (q t)) :=
  (dq.mem (V.const P)).and (code_val (V.const G) dq dp)

private theorem dcommon (X Y : M.obj) (di : V A i) (dx : V A x) (dy : V A y)
    (dp : V A p) (dq : V A q) :
    D A (fun t => Common X Y (i t) (x t) (y t) (p t) (q t)) := by
  apply D.ex
  apply D.ex
  apply D.ex
  let z := (V.last A).up.up
  let w := (V.last A.up).up
  let d := V.last A.up.up
  exact (code_val (V.const X) di.up.up.up z).and
    ((code_val (V.const Y) di.up.up.up w).and ((drel z dx.up.up.up d dp.up.up.up).and
      (drel w dy.up.up.up d dq.up.up.up)))

private theorem dno (P G T : M.obj) (dx : V A x) (dy : V A y) (dp : V A p) :
    D A (fun t => No P G T (x t) (y t) (p t)) := by
  refine (dp.mem (V.const P)).and ?_
  apply D.all
  exact (dcone P G dp.up (V.last A)).imp (drel (V.const T) dx.up dy.up (V.last A)).neg

private theorem dfinds (K X Y : M.obj) (di : V A i) (dx : V A x) (dy : V A y)
    (dp : V A p) (dq : V A q) :
    D A (fun t => Finds K X Y (i t) (x t) (y t) (p t) (q t)) := by
  apply D.ex
  apply D.ex
  let v := V.last A.up
  exact (drel (V.const K) dy.up.up (V.last A).up v).and
    (dcommon X Y di.up.up dx.up.up v dp.up.up dq.up.up)

private theorem dblocked (P G Q J K X Y : M.obj) (di : V A i) (dx : V A x) (dy : V A y)
    (dp : V A p) (dq : V A q) :
    D A (fun t => Blocked P G Q J K X Y (i t) (x t) (y t) (p t) (q t)) := by
  apply D.all
  apply D.all
  let r := (V.last A).up
  let s := V.last A.up
  exact (dcone P G dp.up.up r).imp ((dcone Q J dq.up.up s).imp
    (dfinds K X Y di.up.up dx.up.up dy.up.up r s).neg)

private theorem doff (P G Q J X Y : M.obj) (di : V A i) (dx : V A x) (dy : V A y)
    (dp : V A p) (dq : V A q) :
    D A (fun t => Off P G Q J X Y (i t) (x t) (y t) (p t) (q t)) := by
  apply D.all
  apply D.all
  let r := (V.last A).up
  let s := V.last A.up
  exact (dcone P G dp.up.up r).imp ((dcone Q J dq.up.up s).imp
    (dcommon X Y di.up.up dx.up.up dy.up.up r s).neg)

private theorem dprobe (P G Q J K T X Y : M.obj) (di : V A i) (dx : V A x) (dy : V A y)
    (dp : V A p) (dq : V A q) :
    D A (fun t => Probe P G Q J K T X Y (i t) (x t) (y t) (p t) (q t)) :=
  ((drel (V.const T) dx dy dp).or (dno P G T dx dy dp)).and
    ((dfinds K X Y di dx dy dp dq).or (dblocked P G Q J K X Y di dx dy dp dq))

private theorem dunmatched (P G Q J K X Y : M.obj) (di : V A i) (dx : V A x) (dy : V A y)
    (dp : V A p) (dq : V A q) :
    D A (fun t => Unmatched P G Q J K X Y (i t) (x t) (y t) (p t) (q t)) := by
  apply D.ex
  apply D.ex
  let u := V.last A.up
  exact (drel (V.const K) dx.up.up (V.last A).up u).and
    (dblocked P G Q J K X Y di.up.up u dy.up.up dp.up.up dq.up.up)

private theorem dvoid (di : V A i) : D A (fun t => void (i t)) := by
  apply D.all
  exact ((V.last A).mem di.up).neg

private theorem dsucc (dx : V A x) (dy : V A y) : D A (fun t => succ (x t) (y t)) := by
  apply D.all
  let z := V.last A
  exact (z.mem dy.up).iff ((z.mem dx.up).or (z.eq dx.up))

private theorem dlim (di : V A i) : D A (fun t => lim (i t)) := by
  refine (dvoid di).neg.and (D.neg ?_)
  apply D.ex
  exact dsucc (V.last A) di.up

private theorem dinspect (w L P G Q J K T U X Y : M.obj)
    (di : V A i) (dx : V A x) (dy : V A y) (dp : V A p) (dq : V A q) :
    D A (fun t => Inspect w L P G Q J K T U X Y (i t) (x t) (y t) (p t) (q t)) := by
  refine (dcommon X Y di dx dy dp dq).or (D.or ((dvoid di).and ?_)
    (D.or ?_ ((dlim di).and ?_)))
  · apply D.ex
    let b := V.last A
    exact (b.mem (V.const w)).and
      (((drel (V.const T) dx.up b dp.up).and (dno Q J U dy.up b dq.up)).or
        ((dno P G T dx.up b dp.up).and (drel (V.const U) dy.up b dq.up)))
  · apply D.ex
    let j := V.last A
    exact (dsucc j di.up).and ((dunmatched P G Q J K X Y j dx.up dy.up dp.up dq.up).or
      (dunmatched Q J P G K Y X j dy.up dx.up dq.up dp.up))
  · apply D.ex
    apply D.ex
    apply D.ex
    apply D.ex
    let n := (V.last A).up.up.up
    let j := (V.last A.up).up.up
    let u := (V.last A.up.up).up
    let v := V.last A.up.up.up
    exact (drel (V.const L) di.up.up.up.up n j).and
      ((drel (V.const K) dx.up.up.up.up n u).and
        ((drel (V.const K) dy.up.up.up.up n v).and
          (doff P G Q J X Y j u v dp.up.up.up.up dq.up.up.up.up)))

theorem survey_code (w L P G Q J K T U X Y : M.obj)
    (di : V A i) (dx : V A x) (dy : V A y) (dp : V A p) (dq : V A q) :
    D A (fun t => Survey w L P G Q J K T U X Y (i t) (x t) (y t) (p t) (q t)) :=
  (dprobe P G Q J K T X Y di dx dy dp dq).and ((dprobe Q J P G K U Y X di dy dx dq dp).and
    (dinspect w L P G Q J K T U X Y di dx dy dp dq))

end IU4101Sync
