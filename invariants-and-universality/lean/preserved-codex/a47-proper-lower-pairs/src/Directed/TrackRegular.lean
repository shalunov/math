import Directed.TrackLimit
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


namespace Predictor
open RR.Internal.Consumer RR.Internal.Reading Labels MaskRead
variable {D : Real M → Prop} {F : Real M → Real M}
variable {b₀ : N M}
set_option maxHeartbeats 1400000
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid
open FirstJump.Transfer.Internal (plus_eq)
variable {a₁ a₂ b₁ b₂ x₁ x₂ α β γ δ ε ρ ξ θ ζ η ω χ ν μ κ : N M}
set_option maxHeartbeats 2500000
set_option maxRecDepth 4800
variable {P₁ P₂ P₃ P₄ : Track M} {j₁ j₂ j₃ j₄ : N M}

theorem regularize (a : ActiveTail P₁) (b : ActiveTail P₂)
    (p : Together P₁ P₁) (q : Together P₂ P₂)
    (t : RecurrentBill P₁ P₂) : LimitedBill P₁ P₂ := by
  obtain ⟨c,h⟩ := t
  refine ⟨2*(2*(1+c+2)+1+2),fun m => ?_⟩
  obtain ⟨x,u⟩ := a m
  obtain ⟨y,v⟩ := b m
  obtain ⟨i,s⟩ := p.bound m
  obtain ⟨j,r⟩ := q.bound m
  let n := plus (plus x y) (plus i j)
  obtain ⟨k,g,z⟩ := h m n
  have A l (w : n ≤ l) := u _ (ll (leP _ _) (ll (leP _ _) w))
  have B l (w : n ≤ l) := v _ (ll (leQ _ _) (ll (leP _ _) w))
  have I l (w : n ≤ l) : i ≤ l := ll (leP _ _) (ll (leQ _ _) w)
  have J l (w : n ≤ l) : j ≤ l := ll (leQ _ _) (ll (leQ _ _) w)
  refine ⟨n,fun l w => ?_⟩
  have d := combine_bill (A l w) (A k g) (B k g)
    (s l k (I l w) (I k g) (A l w) (A k g)) z
  exact combine_bill (A l w) (B k g) (B l w) d
    (r k l (J k g) (J l w) (B k g) (B l w))

theorem total_increases (p : Live P₁ j₁ m) (q : Live P₂ j₂ m) :
    2*totalBill P₁ P₂ j₁ j₂ m ≤ totalBill P₁ P₂ j₁ j₂ (S m) := by
  have u := bill_in P₁ P₂ j₁ j₂ (pow m)
  have v := bill_in P₁ P₂ j₁ j₂ (pow (S m))
  unfold totalBill
  rw [sigmaS v,←MartinLR.Grid.mul_eq,←Energy.sigma_times 2 u]
  apply ll _ (leP _ _)
  have s : Inside (fun i => times 2 (bill P₁ P₂ j₁ j₂ (pow m) i)) :=
    graph_exists (timesD (Num.const _) ((FnV.fixed u).call (Num.norm (V.root M))))
  apply sigma_mono s v
  intro i l
  rw [double_power]
  exact charge_double (p _ l) (q _ l) _


end Predictor

end Directed
