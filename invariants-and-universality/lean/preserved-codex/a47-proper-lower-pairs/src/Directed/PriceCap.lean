import Directed.PriceRoot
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

theorem price_cap (p : 0 < ω) (e b : N M)
    (z : a₁*γ ≤ 16*a₂*(b*ω+ω+2))
    (l : 16*(b+3)*pow e*ω ≤ γ) : stretch a₁ e ≤ a₂ := by
  have s := ll (mul_lle a₁ l) z
  have u : 1 ≤ ω := Sle.mpr p
  have q := mul_lle (32*a₂) u
  have c : 0 < 16*(b+3)*ω :=
    mul_pos (mul_pos (ltS.mpr (zle _)) (tll (show 0 < (3:N M) from ltS.mpr (zle _)) (leQ _ _))) p
  apply dropR c
  rw [←power_right,MartinLR.Grid.mul_eq]
  apply pad _ _ _ (add_bound s q)
  grind only

theorem cell_price (h : Inside f) (p : Proper P₁)
    (l : n ≤ span f j) (z : 0 < ω) (i b e : N M)
    (t : 16*(b+3)*pow e*ω ≤ budget P₁ j ω n) :
    Thin (fun X => ∃ v, protectedCell f j i n (b*ω) ω P₁ v X) e := by
  let Q := protectedCell f j i n (b*ω) ω P₁
  have d : ChoiceDef M Q := protectedD h _ _ _ _ _ _
  have g : ChoiceDef M (cell f j i) := fun v x => cellD h (Num.const _) (Num.const _) v x
  have a (v) : Local (span f j) (Q v) := protectedL h l _ _ _ _ v
  have y : Disjoint (cell f j i) := fun _ _ _ b c => Eq.trans (Eq.symm b) c
  have w : nested (gather Q) := by
    rintro i j t x ⟨r,c,b⟩
    exact ⟨r,tll c t,b⟩
  have o (n) : Overt (gather Q n) := fun x b =>
    ⟨span f j,fun _ t => gather_local a _ _ _ t b⟩
  have r (m) : Thin (gather Q m) e := by
    have u := gather_bound (b₀:=e) (l:=0) d g a (cellL f j i)
      (fun _ _ _ b c => y _ _ _ b.1 c.1) y
      (fun v => by rw [stretch_zero];exact price_cap z e b (stopped_sum h p l i v _ _) t) m
    rw [stretch_zero] at u
    exact clopen_thin (fun x => gatherD d (Num.const _) x) (gather_local a m)
      (ll u (size_le (fun x => gatherD g (Num.const _) x) _))
  apply (union_price (gatherD d) w o r).sub
  rintro x ⟨v,b⟩
  exact ⟨S v,v,next _,b⟩

end Binary

end Directed
