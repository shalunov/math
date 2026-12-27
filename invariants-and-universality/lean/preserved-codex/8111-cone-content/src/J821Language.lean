import J821Statement
open IU16410 IU823FO
noncomputable section
namespace IU821FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}
variable {f g : Γ → M.obj} {i j k : Γ → N M} {x y : Γ → Real M}

theorem allR {r : Γ → Real M → Prop}
    (d : D A.up (fun a => r a.1 (view M a.2))) : D A (fun a => ∀ b, r a b) :=
  (D.all (r:=fun a z => r a (view M z)) d).congr fun a =>
    ⟨fun e r => by simpa only [view_eq] using e r.v,fun e _ => e _⟩

theorem bitD (a : RV A x) (b : Num A i) :
    Num A (fun t => bit (x t) (i t)) := a.bit.call b
theorem agreeD (a : RV A x) (b : RV A y) (c : Num A i) :
    D A (fun t => Agree (x t) (y t) (i t)) := by
  apply D.allN
  let u := Num.norm (V.last A)
  exact (u.lt c.up).imp ((bitD a.up u).eq (bitD b.up u))
theorem cylD (a : RV A x) (b : Num A i) :
    Num A (fun t => Cyl (x t) (i t)) := b.tab a.bit
theorem inCylD (a : RV A x) (b : Num A i) :
    D A (fun t => InCyl (x t) (i t)) := by
  apply D.allN
  let u := Num.norm (V.last A)
  exact (u.lt b.up.lo).imp ((bitD a.up u).eq (b.up.look u).bool)
theorem markD (a : RV A x) (b : Num A i) (c : Num A j) :
    D A (fun t => Mark (x t) (i t) (j t)) := (b.cp c).v.mem a.v
theorem openD (a : RV A x) (b : Num A i) (c : RV A y) :
    D A (fun t => OpenAt (x t) (i t) (y t)) := by
  apply D.exN
  let u := Num.norm (V.last A)
  exact (markD a.up b.up u).and (inCylD c.up u)
theorem allOpenD (a : RV A x) (b : RV A y) :
    D A (fun t => AllOpen (x t) (y t)) :=
  D.allN (r:=fun t i => OpenAt (x t) i (y t))
    (openD a.up (Num.norm (V.last _)) b.up)
theorem levelD (a : Num A i) (b : Num A j) :
    D A (fun t => Level (i t) (j t)) := by
  apply D.exR
  exact b.up.eq (cylD (RV.view (V.last _)) a.up)
theorem relD (a : V A f) (b : RV A x) (c : RV A y) :
    D A (fun t => Rel (f t) (x t) (y t)) := (b.v.ord c.v).mem a

syntax "jl1" : tactic
macro_rules
  | `(tactic| jl1) => `(tactic| first
    | with_reducible apply allR | with_reducible apply agreeD
    | with_reducible apply cylD | with_reducible apply inCylD
    | with_reducible apply markD | with_reducible apply openD
    | with_reducible apply allOpenD | with_reducible apply levelD
    | with_reducible apply relD | with_reducible apply bitD | fo7)
macro "jl" : tactic => `(tactic| repeat' jl1)

theorem hitD (a : RV A x) (b : Num A i) (c : Num A j) (d : Num A k) :
    D A (fun t => Hit (x t) (i t) (j t) (k t)) := by
  apply D.exR
  let r := RV.view (V.last A)
  apply D.and (d.up.eq (cylD r c.up))
  apply D.exN
  let u := Num.norm (V.last A.up)
  exact (u.lo.le c.up.up).and ((markD a.up.up b.up.up u).and (inCylD r.up u))
theorem slotD (a : RV A x) (b : Num A i) (c : Num A j) (d : Num A k) :
    D A (fun t => Slot (x t) (i t) (j t) (k t)) := by
  apply D.exN; apply D.exN
  let u := Num.norm (V.last A)
  let v := Num.norm (V.last A.up)
  exact (d.up.up.eq (u.up.cp v)).and
    ((hitD a.up.up b.up.up c.up.up u.up).and (levelD b.up.up v))
theorem smallD (a : RV A x) : D A (fun t => Small (x t)) := by
  apply D.allN; apply D.allN; apply D.ex
  let j := (Num.norm (V.last A)).up.up
  let n := (Num.norm (V.last A.up)).up
  let e := V.last A.up.up
  let u := Num.norm (V.last A.up.up.up)
  let v := Num.norm (V.last A.up.up.up.up)
  have hu := slotD a.up.up.up.up j.up n.up u
  have eu := Num.val e.up u
  apply D.and
  · apply D.allN
    exact hu.imp (levelD n.up eu)
  · apply D.allN; apply D.allN
    exact hu.up.imp ((slotD a.up.up.up.up.up j.up.up n.up.up v).imp
      ((eu.up.eq (Num.val e.up.up v)).imp (u.up.eq v)))

theorem denseD (a : RV A x) : D A (fun t => Dense (x t)) := by
  apply D.allN; apply D.allN; apply D.exR
  let r := RV.view (V.last A.up.up)
  exact (inCylD r (Num.norm (V.last A.up)).up).and
    (openD a.up.up.up (Num.norm (V.last A)).up.up r)
theorem readsD {b : Γ → Real M} (d : RV A x) (e : RV A y) (c : RV A b) :
    D A (fun t => Reads (x t) (y t) (b t)) := by
  apply D.allN
  let i := Num.norm (V.last A)
  let j := Num.norm (V.last A.up)
  let k := Num.norm (V.last A.up.up)
  apply D.iff ((bitD c.up i).eq (Num.const _))
  apply D.exN; apply D.allN
  exact openD d.up.up.up (i.up.up.cp (j.up.cp k)) e.up.up.up

end IU821FO

