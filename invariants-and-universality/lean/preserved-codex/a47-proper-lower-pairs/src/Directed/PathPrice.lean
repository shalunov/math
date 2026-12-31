import Directed.ScoreTable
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

def stepCost (f : Fn M) (j i v : N M) (P : Track M) (W : N M) (X : Real M) (n : N M) :=
  chargeAt (overlap f j i v X (S n)) (overlap f j i v X n) (P.num j n) (P.den j n) W + 2

def spent (f : Fn M) (j i v : N M) (P : Track M) (W : N M) (X : Real M) (m : N M) :=
  sigma m (stepCost f j i v P W X)

theorem step_in (h : Inside f) (j i v : N M) (P : Track M) (W : N M) (X : Real M) :
    Inside (stepCost f j i v P W X) :=
  let n := Num.norm (V.root M)
  let u := Num.const (A:=base M) j
  let a := Num.const (A:=base M) i
  let b := Num.const (A:=base M) v
  graph_exists ((chargeAtD (overlapD h u a b (RV.const _) n.s)
    (overlapD h u a b (RV.const _) n) (P.numD u n) (P.denD u n) (Num.const _)).add (Num.const 2))

theorem spentD (h : Inside f) (j i : N M) (v : Num A p) (P : Track M)
    (W : N M) (u : RV A x) (m : Num A q) :
    Num A (fun y => spent f j i (p y) P W (x y) (q y)) := by
  let n := Num.norm (V.last A)
  let t := Num.const (A:=A.up) j
  let s := Num.const (A:=A.up) i
  apply sigmaD (F:=fun y => stepCost f j i (p y) P W (x y)) m
  exact (chargeAtD (overlapD h t s v.up u.up n.s)
    (overlapD h t s v.up u.up n) (P.numD t n) (P.denD t n) (Num.const _)).add (Num.const 2)

theorem spent_move (h : Inside f) (j i v : N M) (P : Track M) (W : N M)
    (a : Agree X Y m) : spent f j i v P W X m = spent f j i v P W Y m := by
  apply sigma_eq (step_in h _ _ _ _ _ _) (step_in h _ _ _ _ _ _)
  intro n l
  unfold stepCost
  rw [overlap_move _ _ _ _ (a.mono (Sle.mpr l)),overlap_move _ _ _ _ (a.mono (le_of_lt l))]

theorem spent_push (h : Inside f) (j i v : N M) (P : Track M) (W : N M)
    (a : Agree X Y m) : spent f j i v P W Y (S m) =
    spent f j i v P W X m +
      (chargeAt (overlap f j i v Y (S m)) (overlap f j i v X m) (P.num j m) (P.den j m) W + 2) := by
  rw [spent_move h _ _ _ _ _ a,overlap_move _ _ _ _ a]
  exact sigmaS (step_in h _ _ _ _ _ _) _

theorem running (a : Inside f) (l : m ≤ n) : sigma m f ≤ sigma n f := by
  obtain ⟨k,e⟩ := apart l
  rw [e]
  apply IU823FO.D.ind (r:=fun k => sigma m f ≤ sigma (plus m k) f) _ _ _ k
  · exact (Num.const _).le (sigmaD ((Num.const _).add (Num.norm (V.root M))) (FnV.fixed a))
  · rw [p0];exact refl _
  intro j g
  rw [ps,sigmaS a]
  exact ll g (leP _ _)

end Binary

end Directed
