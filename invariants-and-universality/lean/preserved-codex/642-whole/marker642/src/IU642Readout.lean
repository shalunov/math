import IU642Invariant

open IU16410
noncomputable section
namespace IU823FO.CM642
universe u v
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}


variable {a b c : Γ → Fn M} {x y r : Γ → Real M} {f g h t : Γ → M.obj}

theorem dvSum (u : FnV A a) (v : FnV A b) : FnV A (fun z => a z ⊹ b z) :=
  dplus u v

theorem dvScale (p : Num A i) (u : FnV A a) : FnV A (fun z => i z ⊙ a z) :=
  dprod p.up u

theorem dvNum (u : RV A x) (v : RV A y) : FnV A (fun z => num (x z) (y z)) :=
  dnum u.up v.up (Num.norm (V.last _))

theorem dBdd (u : FnV A a) (v : FnV A b) : D A (fun z => a z ≼ₕ b z) := by
  unfold Bdd
  apply D.exN
  apply D.allN
  exact (Num.le (u.up) (dplus v.up (dprod (Num.norm (V.last _).up)
    (dfac (Num.norm (V.last _))))))

theorem dSettles (u : FnV A a) (v : FnV A b) : D A (fun z => Settles (a z) (b z)) := by
  unfold Settles
  apply D.allN; apply D.exN; apply D.exN
  have p := Num.norm (V.last A.up)
  have q := denDef (Num.norm (V.last A))
  have s := v.up.up.up
  have w := dvSum (dvScale (Num.norm (V.last _)) s) (dvScale (dplus q q).up.up u.up.up.up)
  exact (dBdd (dvScale p.up s) w).and (dBdd w (dvScale (dplus p.up (Num.const _)) s))

theorem dSignal (d : RV A r) (u : FnV A a) (v : FnV A b) (w : FnV A c) :
    D A (fun z => Signal (r z) (a z) (b z) (c z)) := by
  have s := dvSum (dvSum u v) w
  have n : FnV A (fun _ => Null M) := Num.const _
  apply D.and (dBdd s n).neg
  apply D.and (dSettles v s)
  apply D.and (dSettles w s)
  apply D.allN
  have j := Num.norm (V.last A)
  have p := codeDef d.up j
  have q := denDef j
  have e := dvScale p s.up
  exact (dBdd e (dvScale q u.up)).and ((dBdd e (dvScale q v.up)).and
    ((dBdd e (dvScale q w.up)).and
      (dBdd (dvScale q u.up) (dvScale (dplus p (Num.const _)) s.up))))

theorem dThree (e : V A f) (u : V A g) (v : V A h) (w : V A t) :
    D A (fun z => Three M (f z) (g z) (h z) (t z)) := by
  unfold Three
  apply D.and (u.eq v).notEq
  apply D.and (u.eq w).notEq
  apply D.and (v.eq w).notEq
  apply D.all
  have p := V.last A
  exact (p.mem e.up).iff ((p.eq u.up).or ((p.eq v.up).or (p.eq w.up)))

theorem dReads (e : V A f) (d : RV A r) : D A (fun z => Reads (f z) (r z)) := by
  unfold Reads
  apply D.exR; apply D.exR; apply D.exR
  have l := (RV.view (V.last A)).up.up
  have p := (RV.view (V.last A.up)).up
  have q := RV.view (V.last A.up.up)
  exact (dThree e.up.up.up (dcls l) (dcls p) (dcls q)).and
    (dSignal d.up.up.up (dvNum p q) (dvNum l q) (dvNum l p))

theorem dReadout (u : V A f) : V A (fun z => readout M (f z)) := by
  apply V.pick (r:=fun z => Output M (f z)) (V.const _)
  unfold Output; apply D.exR
  have q := RV.view (V.last A.up)
  exact ((V.last A).up.eq (dcls q)).and (dReads u.up.up q)
end IU823FO.CM642
