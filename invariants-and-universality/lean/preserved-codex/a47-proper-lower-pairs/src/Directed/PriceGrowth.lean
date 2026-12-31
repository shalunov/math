import Directed.RoundedCost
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

theorem advance (a : Proper P₁) (b : Proper P₂) (j n : N M) :
    2*totalBill P₁ P₂ j j n + bill P₁ P₂ j j (pow (S n)) n ≤ totalBill P₁ P₂ j j (S n) := by
  have u := bill_in P₁ P₂ j j (pow n)
  have v := bill_in P₁ P₂ j j (pow (S n))
  unfold totalBill
  rw [sigmaS v,←MartinLR.Grid.mul_eq,←Energy.sigma_times 2 u]
  apply add_bound _ (refl _)
  have s : Inside (fun i => times 2 (bill P₁ P₂ j j (pow n) i)) :=
    graph_exists (timesD (Num.const _) ((FnV.fixed u).call (Num.norm (V.root M))))
  apply sigma_mono s v
  intro i _
  rw [double_power]
  exact charge_double (a j i).1 (b j i).1 _

def high (P Q : Track M) (j n b r : N M) :=
  b*pow n + r ≤ r*(totalBill P Q j j n+2*pow n)

theorem highD {d : Γ → N M} (P Q : Track M) (j : Num A p) (n : Num A q)
    (b : Num A d) (r : N M) : IU823FO.D A (fun z => high P Q (p z) (q z) (d z) r) := by
  let W := stretchD (Num.const 1) n
  apply Num.le ((timesD b W).add (Num.const _))
  apply timesD (Num.const r)
  apply Num.add _ (timesD (Num.const _) W)
  apply sigmaD (F:=fun z => bill P Q (p z) (p z) (pow (q z))) n
  let i := Num.norm (V.last A)
  exact chargeAtD (P.numD j.up i) (P.denD j.up i) (Q.numD j.up i) (Q.denD j.up i) W.up

theorem high_more (a : Proper P₁) (b : Proper P₂) (l : m ≤ n) (w : high P₁ P₂ j m α r) :
    high P₁ P₂ j n α r := by
  obtain ⟨k,e⟩ := apart l
  rw [e]
  apply IU823FO.D.ind (r:=fun k => high P₁ P₂ j (plus m k) α r) _ _ _ k
  · exact highD _ _ (Num.const _) ((Num.const _).add (Num.norm (V.root M))) (Num.const _) _
  · rw [p0];exact w
  intro i g
  rw [ps]
  unfold high at g ⊢
  have t := total_increases (P₁:=P₁) (P₂:=P₂) (m:=plus m i) (j₁:=j) (j₂:=j)
    (fun n _ => (a j n).1) (fun n _ => (b j n).1)
  rw [double_power]
  apply pad _ _ _ (add_bound (mul_lle 2 g) (add_bound (mul_lle r t) (zle r)))
  grind only

theorem high_jump (a : Proper P₁) (b : Proper P₂) (w : high P₁ P₂ j n α r)
    (t : pow (S n) ≤ r*(bill P₁ P₂ j j (pow (S n)) n + 1)) :
    high P₁ P₂ j (S n) (S α) r := by
  unfold high at w ⊢
  have y := advance a b j n
  rw [PrefixGap.succ_add,double_power]
  rw [double_power] at t y
  apply pad _ _ _ (add_bound (mul_lle 2 w) (add_bound t (mul_lle r y)))
  grind only

end Binary

end Directed
