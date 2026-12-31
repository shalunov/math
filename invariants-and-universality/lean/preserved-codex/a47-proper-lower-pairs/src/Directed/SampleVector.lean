import Directed.SampleTrack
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

theorem trial_bill (h : Inside f) (v : viewAt f j i X = Cyl Y j) (u : viewAt f j k Z = Cyl W j)
    (l : n ≤ j) :
    totalBill (trial h i X) (trial h k Z) j j n =
      totalBill (actualTrack h i Y X) (actualTrack h k W Z) j j n := by
  apply sigma_eq (bill_in _ _ _ _ _) (bill_in _ _ _ _ _)
  intro t a
  have q := le_of_lt (tll a l)
  have b := Sle.mpr (tll a l)
  simp only [Predictor.bill,trial,actualTrack,wt_actual v q,wt_actual v b,wt_actual u q,wt_actual u b]

def tableVec (h : Inside f) (d j n : N M) (X : Real M) (i : N M) :=
  embed d (key f d j) (trial h i X) j n

theorem tableD (h : Inside f) (d j n : N M) (v : RV A x) (a : Num A p) :
    Num A (fun z => tableVec h d j n (x z) (p z)) :=
  let l := Num.norm (V.last A)
  vecD d (key f d j) (U:=fun z => (trial h (p z) (x z)).num j)
    (V₀:=fun z => (trial h (p z) (x z)).den j)
    (wtD h a.up v.up (Num.const _) l.s) (wtD h a.up v.up (Num.const _) l) (Num.const _)

theorem table_in (h : Inside f) (d j n : N M) (X : Real M) :
    Inside (tableVec h d j n X) :=
  graph_exists (tableD h d j n (RV.const _) (Num.norm (V.root M)))

theorem table_agree (h : Inside f) (t : Agree X Y (span f j)) (d n : N M) :
    tableVec h d j n X = tableVec h d j n Y := by
  funext i
  have a : (trial h i X).num j = (trial h i Y).num j :=
    funext fun _ => wt_agree t _ _
  have b : (trial h i X).den j = (trial h i Y).den j :=
    funext fun _ => wt_agree t _ _
  rw [tableVec,tableVec,embed,embed,a,b]

def roll (h : Inside f) (k d j n : N M) (X : Real M) :=
  basket k (pow n) (tableVec h d j n X)

theorem roll_read (h : Inside f) (k d j n : N M) : Measured (roll h k d j n) :=
  fun {_ A x} v => basketD (F:=fun z => tableVec h d j n (x z)) k (pow n)
    (tableD h _ _ _ v.up (Num.norm (V.last A)))

theorem roll_win (h : Inside f) (k d j n : N M) : Window (span f j) (roll h k d j n) :=
  fun _ _ a => congrArg (basket k (pow n)) (table_agree h a d n)

def rows (h : Inside f) (k d n : N M) (v : C₀.width = span f j) : Weight C₀ :=
  ⟨roll h k d j n,roll_read _ _ _ _ _,v.symm ▸ roll_win _ _ _ _ _⟩

end Tensor

end Directed
