import Directed.OftenPrice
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

theorem conflict_count {p q a b u v w : N M}
    (h : w*(α*p) ≤ w*(β*a) + (α+β)*v) (g : w*(γ*q) ≤ w*(β*b) + (γ+β)*v)
    (l : w*p ≤ w*q+v) (r : w*b ≤ w*u+v) (e : p = a+u) (k : β < α+γ) :
    w*p ≤ (α + 2*γ + 3*β)*v := by
  have y : β+1 ≤ α+γ := by
    change plus β 1 ≤ _
    rw [plus_one];exact Sle.mpr k
  have t := mul_lle (w*p) y
  have z := sum_mono t (sum_mono h (sum_mono g (sum_mono (mul_lle γ l) (mul_lle β r))))
  simp only [plus_eq] at z
  apply pad _ _ _ z
  grind

theorem priced_weaker (s : Priced D E α β L (S b₀)) : Priced D E α β L b₀ := by
  unfold Priced at *
  rw [double_power] at s
  apply dropL (show 0 < (2:N M) from ltS.mpr (zle _))
  apply ll _ (ll s _)
  · exact Or.inl (by grind)
  exact slack ((α+β)*pow L) (by grind)

theorem priced_conflict (d : Region M D) (u : Region M E) (r : Region M R₀)
    (x : Local L D) (y : Local L E) (z : Local L R₀)
    (h : Priced D R₀ α β L b₀) (g : Priced E (fun x => ¬R₀ x) γ β L b₀)
    (a : approx D E b₀) (k : β < α+γ) :
    pow b₀ * size D L ≤ (α + 2*γ + 3*β)*pow L := by
  have s : size D L = size (meet D R₀) L + size (meet D (fun x => ¬R₀ x)) L := by
    apply size_add (meetR d r) (meetR d (fun x => (r x).neg)) (meetL x z)
    · exact fun _ t v => v.2 t.2
    intro x
    exact ⟨fun w => (em (R₀ x)).imp (fun z => ⟨w,z⟩) (fun z => ⟨w,z⟩),
      fun w => w.elim And.left And.left⟩
  have t := count_error (meetR u (fun x => (r x).neg)) (meetR d (fun x => (r x).neg))
    (meetL y z.neg) (meetL x z.neg) (meet_error a.symm _)
  exact conflict_count h g (count_error d u x y a) t s k

end Predictor

end Directed
