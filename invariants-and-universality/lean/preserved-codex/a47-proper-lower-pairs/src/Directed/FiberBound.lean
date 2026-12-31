import Directed.FiberChoice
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

theorem split_size (d : Region M E) (u : Region M E₁) (q : Local k E) (l : Local k E₁) :
    size E k = size (meet E E₁) k + size (meet E (fun x => ¬E₁ x)) k := by
  apply size_add (meetR d u) (meetR (E:=fun x => ¬E₁ x) d (fun x => (u x).neg)) (meetL q l)
    (fun _ a b => b.2 a.2)
  intro x
  exact ⟨fun v => (em (E₁ x)).imp (fun a => ⟨v,a⟩) (fun a => ⟨v,a⟩),
    fun v => v.elim And.left And.left⟩

theorem pay_complement (d : Region M E) (u : Region M E₁) (q : Local k E) (l : Local k E₁)
    (w : a₁+1=b₁) (r : b₁ * size (meet E E₁) k ≤ size E k) :
    Paid E (fun x => ¬E₁ x) a₁ b₁ k := by
  unfold Paid
  apply pad _ _ _ r
  rw [split_size d u q l,←w]
  grind only

theorem settle_cost (w : a₁+1=b₁) (z : d₁ = u+v) (r : d₁ ≤ m)
    (p : 2*b₁*(a₁*d₁) ≤ 2*b₁*(b₁*v) + (a₁+b₁)*m) :
    2*b₁*(b₁*u) ≤ 2*b₁*(2*m) := by
  apply pad _ _ _ (add_bound p (add_bound (mul_lle (2*b₁) r) (zle m)))
  rw [z,←w]
  grind only

theorem supported_thin (d : Region M E) (u : Region M E₁)
    (q : Local k E) (l : Local k E₁) (w : a₁+1 = pow (S (S n)))
    (s : Predictor.Priced E (fun x => ¬E₁ x) a₁ (pow (S (S n))) k (S (S (S n)))) :
    Thin (meet E E₁) (S n) := by
  unfold Predictor.Priced at s
  rw [dbl_pow] at s
  have p := dropL (mul_pos (show (0:N M)<2 from ltS.mpr (zle _)) (pow_pos _))
    (settle_cost w (split_size d u q l) (size_le d k) s)
  rw [dbl_pow] at p
  apply clopen_thin (meetR d u) (meetL q l)
  rw [stretch_eq]
  apply dropL (show (0:N M)<2 from ltS.mpr (zle _))
  exact ll (.inl (by grind only)) p

end Game

end Observation

end Directed
