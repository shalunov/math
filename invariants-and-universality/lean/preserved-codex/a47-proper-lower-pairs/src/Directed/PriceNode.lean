import Directed.PathPrice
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

def protectedCell (f : Fn M) (j i n B W : N M) (P : Track M) (v : N M) (X : Real M) :=
  cell f j i v X ∧ spent f j i v P W X n ≤ B

theorem protectedD (h : Inside f) (j i n B W : N M) (P : Track M) :
    ChoiceDef M (protectedCell f j i n B W P) :=
  fun v x => (cellD h (Num.const _) (Num.const _) v x).and
    ((spentD h j i v P W x (Num.const _)).le (Num.const _))

theorem protectedL (h : Inside f) (a : n ≤ span f j) (i B W : N M) (P : Track M) (v : N M) :
    Local (span f j) (protectedCell f j i n B W P v) := by
  intro X Y u e
  exact ⟨cellL _ _ _ _ _ _ u e.1,ll (.inl (spent_move h _ _ _ _ _ (u.mono a)).symm) e.2⟩

def costNode (z a L C U R : N M) := z*L + 16*a*C ≤ z*U + 16*a*R

theorem cost_fork (a : 0 < x₁+x₂) (v : 0 < γ) (b ω : N M)
    (z : z₁+z₂ ≤ x₁+x₂)
    (u : costNode z₁ x₁ μ (α + (chargeAt x₁ (x₁+x₂) b γ ω + 2)) (β + score b γ ω) ε)
    (w : costNode z₂ x₂ μ (α + (chargeAt x₂ (x₁+x₂) b γ ω + 2)) (β + score b γ ω) ε) :
    costNode (z₁+z₂) (x₁+x₂) μ α β ε := by
  unfold costNode at *
  have c := ll (mul_rle z (score b γ ω)) (fork_estimate a v b ω)
  apply pad _ _ _ (add_bound c (add_bound u w))
  grind only

def boundAt (D : Real M → Prop) (f : Fn M) (j i v n W B : N M) (P : Track M)
    (X : Real M) (m : N M) :=
  spent f j i v P W X m ≤ B+W+2 →
    costNode (amt D X m (span f j)) (overlap f j i v X m)
      (budget P j W n) (spent f j i v P W X m) (budget P j W m) (B+W+2)

theorem boundD (h : Inside f) (d : Region M D₀) (j i v n W B : N M) (P : Track M)
    (a : RV A x) (m : Num A p) :
    IU823FO.D A (fun t => boundAt D₀ f j i v n W B P (x t) (p t)) := by
  let c := spentD h j i (Num.const v) P W a m
  let z := amtD d a m (Num.const (span f j))
  let u := timesD (Num.const 16) (overlapD h (Num.const j) (Num.const i) (Num.const v) a m)
  let r := Num.const (A:=A) (B+W+2)
  exact (c.le r).imp (((timesD z (Num.const (budget P j W n))).add (timesD u c)).le
    ((timesD z (budgetD P (Num.const j) (Num.const W) m)).add (timesD u r)))

end Binary

end Directed
