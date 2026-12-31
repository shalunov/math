import Directed.DisagreementPrice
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

theorem max_cover {G : N M → N M → Prop} (v : SeqDef M G)
    (u : ∀ i j, i ≤ j → ∀ a, G i a → G j a) (a : ∀ t, t < k → ∃ j, G j t) :
    ∃ j, ∀ t, t < k → G j t := by
  obtain ⟨j,h⟩ := cover_bound (P:=fun i => i < k)
    (fun i => i.lt (Num.const k)) ⟨k,fun _ t => t⟩ v a
  refine ⟨j,fun i l => ?_⟩
  obtain ⟨n,s,y⟩ := h i l
  exact u n j (le_of_lt s) i y

theorem uniform_almost {P : N M → Real M → Prop} (ad : AD M) (d : ChoiceDef M P)
    (l : Shift.nested P) (u : Thin (fun x => ¬discarded P x) (S k)) :
    ∃ j, Thin (fun x => ¬P j x) k := by
  let Q := fun j x => ¬discarded P x ∨ P j x
  have r : ChoiceDef M Q := fun j x => (discardedR d x).neg.or (d j x)
  have s : Shift.nested Q := fun e x t => t.imp id (l e x)
  have f (x) : ∃ i, Q i x := by
    by_cases h : discarded P x
    · obtain ⟨i,h⟩ := h
      exact ⟨i,.inr h⟩
    exact ⟨0,.inl h⟩
  obtain ⟨j,t⟩ := eventual_all ad r s f (S k)
  exact ⟨j,(u.either t).sub fun x g =>
    or_iff_not_imp_left.mpr fun h y => y.elim h g⟩

end Tensor

end Directed
