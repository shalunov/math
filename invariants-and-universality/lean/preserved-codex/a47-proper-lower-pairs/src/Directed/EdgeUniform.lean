import Directed.PriceEvent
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
variable {T₁ T₂ : Mirror M} {S₀ : N M → Real M → Real M}

def dilation (r b : N M) := 2*pow b*(r+1)

theorem dil_positive (r b : N M) : 0 < dilation r b :=
  mul_pos (mul_pos (two_pos _) (pow_pos _)) (by rw [←plus_eq,plus_one];exact ltS.mpr (zle _))

theorem gentle (u : 0 < d) (v : dilation r e ≤ d)
    (a : d*d*α ≤ k*k*(4*β*(r+1))) : pow e*α ≤ k*k*(2*β) := by
  have z := ll v (ll (Product.grow u d) (Or.inl (times_comm _ _)))
  rw [mul_eq] at z
  apply dropL (mul_pos u u)
  apply pad _ _ _ (add_bound (mul_lle (pow e) a) (mul_rle z (k*k*(2*β))))
  unfold dilation
  grind only

theorem eventual_steep (ad : AD M) (p : 0 < k) (h : Inside f) (T : Mirror M)
    (a : AE (fun x => ∃ r, arranged h k r x (T.run x))) (e : N M) :
    ∃ b, ∀ d, b ≤ d → ∀ n, ∃ L, ∀ j, L ≤ j →
      Thin (fun x => steep h k d e n j x (T.run x)) e := by
  let V := fun r x => arranged h k r x (T.run x)
  have w : ChoiceDef M V := fun i x => arrangedD h k i x (T.read x)
  have m : Shift.nested V := fun l _ => arranged_more h l
  obtain ⟨r,y⟩ := uniform_almost (k:=S e) ad w m (a _)
  refine ⟨dilation r e,fun d l n => ?_⟩
  let L := fun t x => ∀ j, t ≤ j → ¬steep h k d e n j x (T.run x)
  have u : ChoiceDef M L := by
    intro Γ A I X i x
    apply IU823FO.D.allN
    let j := Num.norm (IU823FO.V.last A)
    exact (i.up.le j).imp ((steepD h k d e n T j x.up).neg)
  have t : Shift.nested L := fun a _ b j l => b j (ll a l)
  have z : Thin (fun x => ¬discarded L x) (S e) := by
    apply y.sub
    intro x g a
    obtain ⟨j,b⟩ := arranged_bound h p a n
    have d₀ := tll (dil_positive r e) l
    exact g ⟨j,fun i a => nlt (gentle d₀ l (b _ a _ d₀))⟩
  obtain ⟨j,y⟩ := uniform_almost ad u t z
  exact ⟨j,fun i l => y.sub fun _ v w => w _ l v⟩

end Tensor

end Directed
