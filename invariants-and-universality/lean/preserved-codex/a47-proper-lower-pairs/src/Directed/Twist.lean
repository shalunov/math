import Directed.ProfileLimits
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

namespace Binary
open Predictor Tensor RR.Internal.Reading
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid
open FirstJump.Transfer.Internal (plus_eq)
variable {a₁ a₂ b₁ b₂ x₁ x₂ α β γ δ ε ρ ξ θ ζ η ω χ ν μ κ : N M}
set_option maxHeartbeats 2500000
set_option maxRecDepth 4800
variable {r s₁ s₂ h₁ h₂ l₁ l₂ z₁ z₂ W₁ c₁ c₂ : N M}
variable {P₁ P₂ : Track M} {D₀ : Real M → Prop} {Φ : Real M → Real M}
variable {τ : N M → Real M → N M} {S₀ : N M → Real M → Real M}
open PrefixGap
variable {g : Fn M}

def gate (r : N M) (X : Real M) (j : N M) :=
  trig 1 r j ∧ bit X (IU823FO.cut j 1) = 1
def keyBit (r : N M) (X : Real M) (j : N M) :=
  if gate r X j then bit X (S j) else 0
def twist (r : N M) (X : Real M) := Inverse.toggle X (tape (keyBit r X))

theorem keyPC (r : N M) (X : Real M) : Computes (bit X) (keyBit r X) :=
  (((Check.le (kon 1) ident).both (Check.eq (residuePC ident) (kon r))).both
    (Check.eq (Computes.ap (a:=bit X) (TLe.refl X) (ident.cut (kon 1))) (kon 1))).choose
    (Computes.ap (a:=bit X) (TLe.refl X) ident.succ) (kon 0)

theorem key_bit (r : N M) (X : Real M) (j : N M) :
    bit (tape (keyBit r X)) j = keyBit r X j := by
  rw [(keyPC r X).1.bit_tape,keyBit]
  split
  · exact bit_bool _ _
  simp [IU823FO.bool]

theorem twist_le (r : N M) (X : Real M) : TLe (twist r X) X :=
  toggle_le (TLe.refl X) ((keyPC r X).cong fun j => (key_bit r X j).symm)

theorem twistD (r : N M) : MapD (twist r) := by
  intro Γ A X x
  let j := Num.norm (V.last A)
  apply toggleD x
  exact FnV.tape (t:=fun z => keyBit r (X z))
    (Num.cond (A:=A.up) (p:=fun z => gate r (X z.1) (asN M z.2))
      ((((Num.const 1).le j).and (((FnV.fixed (residuePC (o:=Null M) ident).1).call j).eq
        (Num.const r))).and ((bitD x.up (j.cut (Num.const 1))).eq (Num.const _)))
      (bitD x.up j.s) (Num.const 0))

theorem twist_bit (r : N M) (X : Real M) (j : N M) :
    bit (twist r X) j = IU823FO.bx (bit X j) (keyBit r X j) := by
  rw [twist,toggle_bit,key_bit]

theorem unchanged (a : ¬gate r X j) : bit (twist r X) j = bit X j := by
  rw [twist_bit,keyBit,ite_eq_right a]
  rcases bit_cases X j with p|p <;> simp [p,IU823FO.bx,Energy.unit_ne]

theorem consecutive (j : N M) : PrefixGap.residue (S j) ≠ PrefixGap.residue j := by
  rw [succ_add];exact separates one_pos (ltS.mpr (le_of_lt (next _))) _

theorem twist_twice (r : N M) (X : Real M) : twist r (twist r X) = X := by
  apply Real.by_bit
  intro j
  have q : keyBit r (twist r X) j = keyBit r X j := by
    by_cases l : trig 1 r j
    · have u : bit (twist r X) (IU823FO.cut j 1) = bit X (IU823FO.cut j 1) :=
        unchanged fun t => cut_free one_pos (ltS.mpr (le_of_lt (next _))) l t.1
      have w : bit (twist r X) (S j) = bit X (S j) :=
        unchanged fun t => consecutive j (t.1.2.trans l.2.symm)
      rw [keyBit,keyBit,gate,gate,u,w]
    simp [keyBit,gate,l]
  rw [twist_bit,q,twist_bit,bxlaw,bit_bool]

end Binary

end Directed
