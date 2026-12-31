import Directed.FiberRows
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

theorem ratio_price (l : ratioOK s i m w) (z : w*u ≤ v) (a : pow (S n)*v ≤ pow m) :
    pow n*u ≤ s := by
  have e := ll (ll (mul_lle _ z) a) (ratio_half l)
  rw [dbl_pow] at e
  apply dropL (mul_pos (show (0:N M)<2 from ltS.mpr (zle _)) (ratio_pos l))
  apply ll _ (ll e _)
  · exact .inl (by grind only)
  exact .inl (by grind only)

theorem approx_price (d : Region M E) (l : Local k E) (u : ratioOK (size E k) i m w)
    (a : lo t ≤ k) (e : Thin (interrupt t k m (portions E k w)) (S n)) :
    pow n * size (meet E (fun x => ¬Shift.panel t x)) k ≤ size E k := by
  have y := clopen_price (interruptR _ _ _ (scaled_in (slots_in d k) w)) (interruptL _ _ _ _) e
  rw [stretch_eq] at y
  exact ratio_price u (cost_under d l u a) y

theorem shadows_price (a : ChoiceDef M L) (l : ∀ j, Local (f j) (L j)) (u : ∀ j, j ≤ f j)
    (p : ∀ j, 0 < size (L j) (f j)) (h : shadows f L W)
    (r : Thin (fun x => ¬Shift.panel t (decodeLaw W x)) (S (S n))) (b : N M) :
    ∃ j, b ≤ j ∧ pow n * size (meet (L j) (fun x => ¬Shift.panel t x)) (f j) ≤ size (L j) (f j) := by
  obtain ⟨j,v,w⟩ := h (lo t) (S (S n)) (plus b (lo t))
  refine ⟨j,ll (leP _ _) v,?_⟩
  apply approx_price (fun x => a (Num.const j) x) (l j) (good_recipe (p j) j)
    (ll (leQ _ _) (ll v (u j)))
  apply (r.either w).sub
  intro x e
  exact or_iff_not_imp_left.mpr fun b q => e (panelL t _ _ q (not_not.mp b))

theorem shadows_full (a : ChoiceDef M L) (l : ∀ j, Local (f j) (L j))
    (p : ∀ j, 0 < size (L j) (f j)) (h : shadows f L W)
    (b : Local k E) (v : ∀ j, k ≤ j → ∀ x, L j x → E x) :
    law (decodeLaw W) E := by
  intro n
  obtain ⟨j,r,w⟩ := h k (S n) (plus n k)
  have c := spill_thin (fun x => a (Num.const j) x) (l j) (good_recipe (p j) j)
  apply ((cheaper c (Sle.mpr (llt (ll (leP _ _) r) (next _)))).either w).sub
  intro x m
  apply or_iff_not_imp_left.mpr
  intro z e
  exact m (b _ _ (fun i t => (e i t).symm) (v j (ll (leQ _ _) r) _ (not_not.mp z)))

end Game

end Observation

end Directed
