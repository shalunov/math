import Directed.DualRead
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

namespace Observation
variable {F : Obs M} {μ : Real M → Real M → Real M} {w₀ : Fn M}
variable {E E₁ E₂ : Real M → Prop} {L : N M → Real M → Prop}
open FirstJump.Internal.Estimates
set_option maxHeartbeats 1600000
set_option maxRecDepth 4200

open Reading Predictor
variable {σ : Real M → Real M} {D₀ : FullClass M}
variable {K G₀ I I₀ : M.obj} {v v₀ : Γ → M.obj}

namespace Game
variable {a₀ b₀ : Γ → Fn M} {r : Γ → N M}
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid RR.Internal.Cubical
open FirstJump.Transfer.Internal (plus_eq)
variable {a₁ b₁ c₁ d₁ u v w₁ : N M} {f₁ g₁ : Fn M} {U₀ : N M → Prop}
set_option maxHeartbeats 2300000
set_option maxRecDepth 4900
variable {H₁ : N M → Real M → Real M}

theorem ordered_compact (d : FamilyD M H₁) (a : ∀ j, ordered (H₁ j) j) :
    ∃ σ : Real M → Real M, MapD σ ∧ ∀ k l b, ∃ j, b ≤ j ∧
      Thin (fun x => ¬Agree (σ x) (H₁ j x) k) l := by
  obtain ⟨R,h⟩ := cluster (Y:=names H₁) (fun i => (labelD d i).tape)
  refine ⟨readLimit R,readLimitD R,?_⟩
  intro k l b
  obtain ⟨w,r⟩ := (level_count (plus k l)).bounded
  obtain ⟨j,v,t⟩ := h (S (cp w (cp k 1))) (plus b k)
  have e : MapD (H₁ j) := fun x => d (Num.const _) x
  obtain ⟨E,y,c⟩ := crossing_thin e (ordered_down (a j) (ll (leQ b k) v)) l
  refine ⟨j,ll (leP _ _) v,E,y,?_⟩
  intro X p
  apply c X
  exact byContradiction fun q => p (name_agree d h t (r _ ⟨X,rfl⟩) q)

end Game

end Observation

end Directed
