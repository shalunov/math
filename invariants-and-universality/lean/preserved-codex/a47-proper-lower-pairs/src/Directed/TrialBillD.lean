import Directed.UniformTail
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

namespace Tensor
open Predictor Product.PrimeRow
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid
open FirstJump.Transfer.Internal (plus_eq)
variable {a₁ a₂ b₁ b₂ x₁ x₂ α β γ δ ε ρ ξ θ ζ η ω χ ν μ κ : N M}
set_option maxHeartbeats 770000
set_option maxRecDepth 4800
variable {r s₁ s₂ h₁ h₂ l₁ l₂ z₁ z₂ W₁ : N M}
open FirstJump.Internal.Estimates (Matrix singleton_sum)
open PrefixGap
variable {P₁ P₂ : Track M}

open Energy
variable {C₀ : Coins m}
open RR.Internal.Reading
variable {D₀ : Real M → Prop} {Φ : Real M → Real M} {τ : N M → Real M → N M}

variable {a₀ b₀ c₀ : Γ → N M}

def debit (h : Inside f) (i t j n : N M) (X Y : Real M) :=
  totalBill (trial h i X) (trial h t Y) j j n

theorem debitD (h : Inside f) (i : Num A p) (t : Num A q)
    (j : Num A a₀) (n : Num A b₀) (v : RV A x) (u : RV A y) :
    Num A (fun z => debit h (p z) (q z) (a₀ z) (b₀ z) (x z) (y z)) := by
  apply sigmaD (F:=fun z => Predictor.bill (trial h (p z) (x z))
    (trial h (q z) (y z)) (a₀ z) (a₀ z) (pow (b₀ z))) n
  let l := Num.norm (V.last A)
  exact chargeAtD (wtD h i.up v.up j.up l.s) (wtD h i.up v.up j.up l)
    (wtD h t.up u.up j.up l.s) (wtD h t.up u.up j.up l) (stretchD (Num.const _) n.up)

def due (h : Inside f) (i t r n L : N M) (X Y : Real M) :=
  ∀ j, L ≤ j → debit h i t j n X Y ≤ r*pow n

theorem dueD (h : Inside f) (i : Num A p) (t : Num A q)
    (r : Num A a₀) (n : Num A b₀) (l : Num A c₀) (v : RV A x) (u : RV A y) :
    IU823FO.D A (fun z => due h (p z) (q z) (a₀ z) (b₀ z) (c₀ z) (x z) (y z)) := by
  apply IU823FO.D.allN
  let j := Num.norm (V.last A)
  exact (l.up.le j).imp ((debitD h i.up t.up j n.up v.up u.up).le
    (timesD r.up (stretchD (Num.const _) n.up)))

def promise (h : Inside f) (i t r : N M) (X Y : Real M) :=
  ∀ n, ∃ L, due h i t r n L X Y

theorem promiseD (h : Inside f) (i : Num A p) (t : Num A q)
    (r : Num A a₀) (v : RV A x) (u : RV A y) :
    IU823FO.D A (fun z => promise h (p z) (q z) (a₀ z) (x z) (y z)) := by
  apply IU823FO.D.allN
  apply IU823FO.D.exN
  exact dueD h i.up.up t.up.up r.up.up (Num.norm (V.last A)).up
    (Num.norm (V.last A.up)) v.up.up u.up.up

theorem promise_mono (h : Inside f) (l : r ≤ s) (a : promise h i t r X Y) :
    promise h i t s X Y := by
  intro n
  obtain ⟨b,v⟩ := a n
  exact ⟨b,fun j u => ll (v j u) (mul_rle l _)⟩

end Tensor

end Directed
