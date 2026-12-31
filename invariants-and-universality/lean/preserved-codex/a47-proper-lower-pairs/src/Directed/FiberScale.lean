import Directed.FiberSlots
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

def ratioOK (s i m w : N M) :=
  w*s ≤ pow m ∧ pow (S i)*pow m ≤ pow (S i)*(w*s) + pow m

theorem find_ratio (a : 0 < s) (i : N M) : ∃ z, ratioOK s i (lo z) (hi z) := by
  obtain ⟨m,w,r,_,e,v⟩ := Product.precision a (S i)
  rw [stretch_eq] at v
  change w*s + r = pow m at e
  refine ⟨cp m w,?_⟩
  rw [lo_cp,hi_cp]
  constructor
  · rw [← e]; exact leP _ _
  apply pad _ _ _ v
  rw [←e]
  grind only

theorem ratio_half (l : ratioOK s i m w) : pow m ≤ 2*(w*s) := by
  have u := l.2
  rw [dbl_pow] at u
  have q := mul_rle (show (1:N M) ≤ pow i from Sle.mpr (pow_pos _)) (pow m)
  apply dropL (pow_pos i)
  apply pad _ _ _ (add_bound u q)
  grind only

theorem ratio_pos (l : ratioOK s i m w) : 0 < w := by
  rcases casesN w with e|⟨n,e⟩
  · have t := ratio_half l
    rw [e,show (2:N M)*(0*s)=0 by grind only] at t
    exact (nlt t (pow_pos m)).elim
  rw [e]
  exact ltS.mpr (zle _)

def portions (E : Real M → Prop) (k w : N M) := scaled w (slots E k)

theorem portions_sum (d : Region M E) (l : Local k E) (w : N M) :
    sigma (pow k) (portions E k w) = w*size E k := by
  unfold portions scaled
  rw [Energy.sigma_times _ (slots_in d k),slots_sum d l]
  rfl

theorem cost_under (d : Region M E) (l : Local k E) (u : ratioOK (size E k) i m w)
    (a : lo t ≤ k) :
    w * size (meet E (fun x => ¬Shift.panel t x)) k ≤ size (interrupt t k m (portions E k w)) m := by
  rw [← fee_sum d l a,← fee_scaled (slots_in d k)]
  exact interrupt_count (scaled_in (slots_in d k) w)
    (by rw [← portions,portions_sum d l]; exact u.1) _

end Game

end Observation

end Directed
