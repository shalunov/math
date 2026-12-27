import YuMachineBound

open IU16410 IU823FO IU821FO IU8111 IU8111DC
noncomputable section
namespace IU8114.Transport
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 5200
variable {Γ : Type u} {A : Ctx M Γ} {C : Chart M} {B : Basis C}
variable {P Q : M.obj → Prop} {x y : M.obj → Real M}
variable {i j : Γ → N M} {a : Γ → M.obj}

open Oracle Finite
variable {k l : Γ → N M} {r s : Γ → Real M}

theorem cfgD (p : Num A i) (a : Num A j) (b : Num A k) (c : Num A l) :
    Num A (fun z => cfg (i z) (j z) (k z) (l z)) := p.cp (a.cp (b.cp c))

theorem stepD (u : RV A r) (e : Num A i) (v : Num A j) :
    Num A (fun z => tick (r z) (i z) (j z)) := by
  let a := v.hi.lo
  let b := v.hi.hi.lo
  let c := v.hi.hi.hi
  let p := (e.look v.lo).hi.lo
  let m := (e.look v.lo).hi.hi
  exact Num.cond (v.lo.lt e.lo)
    (Num.cond (m.lo.eq (Num.const 0)) (cfgD p (bitD u a) b c)
      (Num.cond (m.hi.lo.eq (Num.const 0)) (cfgD p a.s b c)
        (Num.cond (m.hi.hi.lo.eq (Num.const 0)) (cfgD p b c a)
          (Num.cond (a.eq (Num.const 0)) (cfgD m.hi.hi.hi a b c) (cfgD p a.pred b c))))) v

theorem runD (u : RV A r) (e : Num A i) (p : Num A j) (t : Num A k) :
    Num A (fun z => Oracle.run (r z) (i z) (j z) (k z)) :=
  Num.iter (s:=fun z _ => tick (r z) (i z)) (cfgD (Num.const 0) p (Num.const 0) (Num.const 0))
    t (stepD u.up.up e.up.up (Num.norm (V.last _)))

theorem outD (u : RV A r) (e : Num A i) (p : Num A j) (t : Num A k) :
    Num A (fun z => output (r z) (i z) (j z) (k z)) := by
  let v := runD u e.hi p t
  let w := (Num.const 1).cp t.hi.hi
  have h := (validD u t.lo).and (rowD t.lo e.hi (p.cp t.hi.lo) w)
  exact Num.cond (e.lo.eq (Num.const 0)) (@Num.cond _ _ _ _ _ _ h w (Num.const 0) (fun _ => Classical.propDecidable _))
    (Num.cond (v.lo.lt e.hi.lo) (Num.cond ((e.hi.look v.lo).lo.eq (Num.const 0))
      ((Num.const 1).cp v.hi.lo) (Num.const 0)) (Num.const 0))

theorem finiteD (u : RV A r) (e : Num A i) (p : Num A j) (n : Num A k) (v : RV A s) :
    D A (fun z => Seen (r z) (i z) (j z) (k z) (s z)) := by
  apply D.exN
  let t := Num.norm (V.last A)
  let w := outD u.up e.up p.up t
  exact (t.lt n.up).and ((w.lo.eq (Num.const _)).and
    ((w.hi.lo.le n.up).and (inCylD v.up w.hi)))

def Paid (r : Real M) (e j n : N M) :=
  stretch (size (Seen r e j n) n) (S j) ≤ pow n

theorem paidD (u : RV A r) (e : Num A i) (p : Num A j) (n : Num A k) :
    D A (fun z => Paid (r z) (i z) (j z) (k z)) := by
  have g : Num A (fun z => size (Seen (r z) (i z) (j z) (k z)) (k z)) := by
    apply countD (P:=fun z : Γ => slice (Seen (r z) (i z) (j z) (k z)) (k z))
    apply D.exR
    let w := (Num.norm (V.last A)).up
    let a := RV.view (V.last A.up)
    exact (w.eq (cylD a n.up.up)).and (finiteD u.up.up e.up.up p.up.up n.up.up a)
  exact (stretchD g p.s).le (stretchD (Num.const _) n)

theorem admissibleD (u : RV A r) (e : Num A i) :
    D A (fun z => Test (r z) (i z)) := by
  apply D.allN; apply D.allN
  exact paidD u.up.up e.up.up (Num.norm (V.last A)).up (Num.norm (V.last _))

theorem levelD (u : RV A r) (e : Num A i) (p : Num A j) (v : RV A s) :
    D A (fun z => LevelOpen (r z) (i z) (j z) (s z)) := by
  apply D.exN
  let w := outD u.up e.up p.up (Num.norm (V.last A))
  exact (w.lo.eq (Num.const _)).and (inCylD v.up w.hi)

theorem seen_eq (e j n : N M) {r s : Real M} (h : Agree r s (plus (S j) n)) :
    Seen r e j n = Seen s e j n := by
  funext v
  apply propext
  constructor
  · rintro ⟨t,l,w⟩
    exact ⟨t,l,by rwa [← output_agrees _ _ _ _ _ _ h l]⟩
  rintro ⟨t,l,w⟩
  exact ⟨t,l,by rwa [output_agrees _ _ _ _ _ _ h l]⟩

end IU8114.Transport
