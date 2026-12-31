import Directed.BandTransport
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

namespace PrefixGap
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid
open FirstJump.Transfer.Internal (plus_eq)
open Energy
variable {F G H₀ L U₀ V₀ : Real M → N M} {C₀ : Coins m} {φ ψ : Real M → Real M}
set_option maxHeartbeats 2400000
set_option maxRecDepth 4400
variable {c : Coins m}
open Weight
open Wave
variable {A₁ A₂ B₁ B₂ : Weight c} {U₁ V₁ W₁ : Wave c}
open Product.Letter
variable {T₁ T₂ : Mirror M} {r r₁ r₂ : N M}

def residue (x : N M) := Product.Letter.offset 3 x

theorem three_pos (M : Model.{u}) : 0 < (3 : N M) := ltS.mpr (zle _)

theorem residuePC (a : Computes o f) : Computes o (fun i => residue (f i)) :=
  (splitPC (kon _) a).right

theorem separates (u : 0 < d) (v : d < 3) (k : N M) :
    residue (d+k) ≠ residue k := by
  intro e
  let a := Product.Letter.block 3 (d+k)
  let b := Product.Letter.block 3 k
  have x : a*3 + residue (d+k) = d+k := (split_spec (three_pos _) (d+k)).2
  have y : b*3 + residue k = k := (split_spec (three_pos _) k).2
  rcases total a b with l|l
  · have h := add_bound (mul_rle l 3) (refl (residue k))
    rw [e] at x
    rw [x,y] at h
    have p := strictR k u
    rw [p0,comm k d,plus_eq] at p
    exact nlt h p
  have h := mul_rle (Sle.mpr l) 3
  change times (S b) 3 ≤ a*3 at h
  rw [timesS,mul_eq,plus_eq] at h
  have z := add_bound h (refl (residue k))
  rw [e] at x
  rw [x,show b*3 + 3 + residue k = k+3 by grind only] at z
  exact nlt z (by rw [←plus_eq d k,comm];exact strictR _ v)

def trig (d r j : N M) := d ≤ j ∧ residue j = r
def control (d r : N M) (x : Real M) (j : N M) :=
  if trig d r j then bit x (IU823FO.cut j d) else 0
def shear (d r : N M) (x : Real M) := Inverse.toggle x (tape (control d r x))

theorem controlPC (d r : N M) (x : Real M) : Computes (bit x) (control d r x) :=
  ((Check.le (kon d) ident).both (Check.eq (residuePC ident) (kon r))).choose
    (Computes.ap (a:=bit x) (TLe.refl x) (ident.cut (kon d))) (kon 0)

theorem control_bit (d r : N M) (x : Real M) (j : N M) :
    bit (tape (control d r x)) j = control d r x j := by
  rw [(controlPC d r x).1.bit_tape,control]
  split
  · exact bit_bool _ _
  simp [IU823FO.bool]

theorem shear_le (d r : N M) (x : Real M) : TLe (shear d r x) x :=
  toggle_le (TLe.refl x) ((controlPC d r x).cong fun j => (control_bit d r x j).symm)

theorem shearD (d r : N M) : Transform (shear d r) := by
  intro Γ A X x
  let j := Num.norm (V.last A)
  apply toggleD x
  exact FnV.tape (t:=fun z => control d r (X z))
    (Num.cond (A:=A.up) (p:=fun z => trig d r (asN M z.2))
      (((Num.const d).le j).and (((FnV.fixed (residuePC (o:=Null M) ident).1).call j).eq
        (Num.const r))) (bitD x.up (j.cut (Num.const d))) (Num.const 0))

theorem shear_bit (d r : N M) (x : Real M) (j : N M) :
    bit (shear d r x) j = IU823FO.bx (bit x j) (control d r x j) := by
  rw [shear,toggle_bit,control_bit]

end PrefixGap

end Directed
