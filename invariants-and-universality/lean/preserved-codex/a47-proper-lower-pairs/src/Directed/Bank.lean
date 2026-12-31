import Directed.Thin
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000

theorem branchD {p : Γ → Prop} (u : D A p) (a : RV A x) (b : RV A y) :
    RV A (fun i => if p i then x i else y i) := by
  let h := fun i j => if p i then bit (x i) j else bit (y i) j
  have v : FnV A h :=
    Num.cond u.up (bitD a.up (Num.norm (V.last A))) (bitD b.up (Num.norm (V.last A)))
  have e : (fun i => if p i then x i else y i) = fun i => tape (h i) := by
    funext i
    apply Real.by_bit
    intro j
    rw [(v.internal i).bit_tape]
    unfold h
    split <;> simp
  rw [e]
  exact v.tape

namespace Design
variable (d : Design M) (I : M.obj) (R Z : Real M)

def batch (i : N M) := d.seed (entry M I i) R Z

def rows (a k : N M) :=
  let s := d.batch I R Z (lo a)
  if hi a = 0 then leftAt s k else d.rightAt s k

theorem rowsD : ThinRows.Named (d.rows I R Z) := by
  intro Γ A i k a b
  let x := entryD (V.const I) a.lo
  let r := Program.readoutD (A:=A) (RV.const R) (Num.const d.bits)
  let c := Program.readoutD (A:=A) (RV.const Z) (Num.const d.bits)
  let y := Program.readoutD (x.join (r.join c)) (Num.const d.main)
  exact branchD (a.hi.eq (Num.const _)) (x.join (permD r c b)) (x.join (permD r y b))

def slot (i side k : N M) := ThinRows.response (d.rows I R Z) (cp (cp i side) k)
def saved (i side k : N M) := ThinRows.picked (d.rows I R Z) (cp i side) k

theorem saved_left (i k) :
    d.saved I R Z i 0 k = leftAt (d.batch I R Z i) (d.slot I R Z i 0 k) := by
  simp only [saved,ThinRows.picked,rows,lo_cp,hi_cp,ite_true,slot]

theorem saved_right (i k) :
    d.saved I R Z i 1 k = d.rightAt (d.batch I R Z i) (d.slot I R Z i 1 k) := by
  simp only [saved,ThinRows.picked,rows,lo_cp,hi_cp,ite_eq_right nz,slot]

/-- Enumerate all saved entries. Each of the two lists is represented
fully, at cp 0 k and cp 1 k respectively. -/
def retained (i t : N M) :=
  if lo t = 0 then d.saved I R Z i 0 (hi t) else d.saved I R Z i 1 (hi t)

theorem savedD (i : Num A p) (s : N M) (k : Num A q) :
    RV A (fun w => d.saved I R Z (p w) s (q w)) :=
  let z := i.cp (Num.const s)
  d.rowsD I R Z z ((FnV.fixed (ThinRows.responseD (d.rowsD I R Z))).call (z.cp k))

theorem retainedD : ThinRows.Named (d.retained I R Z) :=
  fun i k => branchD (k.lo.eq (Num.const _)) (d.savedD I R Z i _ k.hi) (d.savedD I R Z i _ k.hi)

theorem retained_left (i k) : d.retained I R Z i (cp 0 k) = d.saved I R Z i 0 k := by
  simp only [retained,lo_cp,hi_cp,ite_true]

theorem retained_right (i k) : d.retained I R Z i (cp 1 k) = d.saved I R Z i 1 k := by
  simp only [retained,lo_cp,hi_cp,ite_eq_right nz]

end Design
end Directed
