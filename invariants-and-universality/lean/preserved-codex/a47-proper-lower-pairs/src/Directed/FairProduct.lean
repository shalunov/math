import Directed.BranchExcess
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

def fair (M : Model.{u}) : Track M where
  num := fun _ _ => 1
  den := fun _ _ => 2
  numD := fun _ _ => Num.const _
  denD := fun _ _ => Num.const _

theorem fair_proper (M : Model.{u}) : Proper (fair M) :=
  fun _ _ => ⟨PrefixGap.two_pos _,le_of_lt (next _)⟩

theorem savedD {u v : Γ → N M} (a : Num A p) (b : Num A q) (W : Num A u) (z : Num A v) :
    IU823FO.D A (fun w => saved (p w) (q w) (u w) (v w)) := by
  apply IU823FO.D.exN
  apply IU823FO.D.exN
  let q := (Num.norm (V.last A)).up
  let r := Num.norm (V.last A.up)
  let w := W.up.up
  exact (r.le w).and ((z.up.up.eq ((timesD q w).add r)).and
    ((timesD a.up.up w).le (timesD (timesD b.up.up (stretchD (Num.const 1) q)) (w.add r))))

theorem cost_product (h : Inside f) (i j : N M) (X : Real M) (a : 0 < ω)
    (t : m ≤ span f j) :
    saved (expense true f j i (viewAt f j i X) X m) (expense false f j i (viewAt f j i X) X m) ω
      (8*(sigma m (bill (trial h i X) (fair M) j j ω)+m)) := by
  let v := viewAt f j i X
  let G := bill (trial h i X) (fair M) j j ω
  have u : Inside G := bill_in _ _ _ _ _
  revert t
  apply IU823FO.D.ind (r:=fun m => m ≤ span f j → saved (expense true f j i v X m)
    (expense false f j i v X m) ω (8*(sigma m G+m))) _ _ _ m
  · let n := Num.norm (V.root M)
    let E (b) := expenseD h b (Num.const j) (Num.const i) (Num.const v) (RV.const X) n
    exact (n.le (Num.const _)).imp (savedD (E true) (E false) (Num.const _)
      (timesD (Num.const _) ((sigmaD n (FnV.fixed u)).add n)))
  · intro _
    rw [expense_zero h,expense_zero h,sigma0 u,show (8:N M)*(0+0)=0 by grind only]
    exact saved_zero ω
  intro n g l
  have p := saved_push a (g (le_of_lt (Sle.mp l))) (branch_price h l i ω X)
  rw [expense_s h,expense_s h,sigmaS u,plus_eq,PrefixGap.succ_add]
  rw [show 8*(sigma n G+G n+(1+n)) = 8*(sigma n G+n)+2*(4*(G n+1)) by grind only]
  exact p

theorem finite_energy (h : Inside f) (z : LimitedBill (trial h i X) (fair M)) :
    ∃ e, finiteEnergy f i e X := by
  obtain ⟨b,r⟩ := z
  refine ⟨S (8*(b+1)),fun m => ?_⟩
  obtain ⟨l,u⟩ := r m
  refine ⟨plus l m,fun j t => ?_⟩
  apply saved_end (pow_pos m) (cost_product h i j X (pow_pos m) (ll (ll (leQ _ _) t) (leP _ _)))
  have q := u j (ll (leP _ _) t)
  unfold totalBill at q
  apply pad _ _ _ (mul_lle 8 (add_bound q (pow_index m)))
  grind only

end Binary

end Directed
