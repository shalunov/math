import Directed.FiberScale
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

def spillDraw (E : Real M → Prop) (k m w : N M) (X : Real M) :=
  ¬E (allocation k m (portions E k w) X)

theorem spill_count (d : Region M E) (l : Local k E) (u : ratioOK (size E k) i m w) :
    w * size E k + size (spillDraw E k m w) m ≤ pow m := by
  obtain ⟨t,h⟩ := encode (fun x => (d x).neg) l.neg
  let f := portions E k w
  have b := scaled_in (slots_in d k) w
  have a : fee (slots E k) k t = slots E k := by
    funext j
    unfold fee
    split
    · rename_i e
      exact (ite_eq_right ((h _).mp e)).symm
    rfl
  have e := interrupt_count b (m:=m)
    (by rw [← portions,portions_sum d l];exact u.1) t
  rw [fee_scaled (slots_in d k),a,slots_sum d l] at e
  have z : size (fun _ : Real M => True) m =
      plus (size (interrupt t k m f) m) (size (spillDraw E k m w) m) := by
    apply size_add (interruptR _ _ _ b) (fun x =>
      (d (allocationD (Num.const _) (Num.const _) (FnV.fixed b) x)).neg) (interruptL _ _ _ _)
    · intro x p q
      exact p ((h _).mpr q)
    intro x
    refine ⟨fun _ => or_iff_not_imp_left.mpr fun y => ?_,fun _ => trivial⟩
    exact (h _).mp (not_not.mp y)
  exact ll (add_bound e (refl _)) (ll (.inl z.symm) (size_le (univR _) _))

theorem spill_thin (d : Region M E) (l : Local k E) (u : ratioOK (size E k) i m w) :
    Thin (spillDraw E k m w) (S i) := by
  have b := scaled_in (slots_in d k) w
  apply clopen_thin (n:=m) (fun x =>
    (d (allocationD (Num.const _) (Num.const _) (FnV.fixed b) x)).neg)
  · intro x y v
    unfold spillDraw
    rw [allocationL _ _ _ _ _ v]
    exact id
  rw [stretch_eq]
  apply pad _ _ _ (add_bound (mul_lle (pow (S i)) (spill_count d l u)) u.2)
  grind only

end Game

end Observation

end Directed
