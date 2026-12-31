import Directed.PriceConflict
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
variable {D₀ E R₀ S₀ : Real M → Prop} {L r : N M}

theorem conflict_null (d : Region M D)
    (u : Supported E D α β) (w : Supported E (fun x => ¬D x) γ β)
    (k : β < α+γ) : AE (fun x => ¬E x) := by
  intro j
  let c := α + 2*γ + 3*β
  let b := plus c (S j)
  obtain ⟨P,m,p,x,y,a,s⟩ := u (S b)
  obtain ⟨Q,n,q,z,h,v,t⟩ := w (S b)
  have e := priced_conflict p q d (x.upward (leP m n)) (z.upward (leQ m n))
    (y.upward (leP m n)) (priced_weaker (priced_later p d x y (leP _ _) s))
    (priced_weaker (priced_later q (fun i => (d i).neg) z h (leQ _ _) t))
    (a.symm.next v) k
  have f : stretch (size P (plus m n)) (S j) ≤ pow (plus m n) := by
    apply dropL (pow_pos c)
    have g : c ≤ pow c := le_of_lt (Cubical.depth_large c)
    apply ll _ (ll e (mul_rle g _))
    apply Or.inl
    have l : pow b = pow (S j) * pow c := by
      rw [←MartinLR.Grid.mul_eq,power_left]
      exact stretch_assoc _ _ _
    rw [l,←power_left,MartinLR.Grid.mul_eq]
    grind
  have o := clopen_thin p (x.upward (leP m n)) f
  apply (o.either (cheaper a (ll (leQ _ _) (le_of_lt (next _))))).sub
  intro X r
  exact or_iff_not_imp_left.mpr (fun g e => g (e.mp (not_not.mp r)))

end Predictor

end Directed
