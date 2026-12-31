import Directed.DualAllocation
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

theorem margin {z₀ : N M} (p : 0 < m) (e : w*u + z₀ = m) (q : 32*z₀ ≤ m)
    (a : 9*u < 16*v*b₁) (b : w*b₁ ≤ c₁) : 17*m < 32*v*c₁ := by
  have l : 17*m ≤ 18*(w*u) := by
    have y : 18*z₀ ≤ m := ll (slack (14*z₀) (by grind only)) q
    apply pad _ _ _ y
    rw [←e]
    grind only
  have t : 0 < w := by
    rcases casesN w with rfl|⟨j,rfl⟩
    · have y : 0 < 17*m := mul_pos (by exact ltS.mpr (zle _)) p
      rw [show (18:N M)*(0*u)=0 by grind only] at l
      exact (nlt l y).elim
    exact ltS.mpr (zle _)
  have r := mul_llt (mul_pos (show (0:N M)<2 from ltS.mpr (zle _)) t) a
  rw [show 2*w*(9*u)=18*(w*u) by grind only,
    show 2*w*(16*v*b₁)=32*v*(w*b₁) by grind only] at r
  exact llt l (tll r (mul_lle _ b))

def scaled (w : N M) (g : Fn M) (j : N M) := times w (g j)

theorem scaled_in (h : Inside f) (w : N M) : Inside (scaled w f) :=
  graph_exists (timesD (Num.const _) ((FnV.fixed h).call (Num.norm (V.root M))))

theorem fee_scaled (h : Inside f) (w k t : N M) :
    sigma (pow k) (fee (scaled w f) k t) = w*sigma (pow k) (fee f k t) := by
  have e : fee (scaled w f) k t = scaled w (fee f k t) := by
    funext j
    unfold scaled fee
    split
    · exact (times_zero _).symm
    rfl
  rw [e]
  exact Energy.sigma_times w (fee_in h _ _) _

def marginAt (U : N M → Prop) (n k m : N M) (f : Fn M) :=
  ∀ t, U t → t < k → 17*pow m < 32*pow (S (S n))*size (interrupt t k m f) m

theorem finite_distribution (a : LocalPred M U₀) (z : blocked U₀ n) (k : N M) :
    ∃ m f, Inside f ∧ marginAt U₀ n k m f := by
  obtain ⟨g,h,l,b⟩ := finite_vector a z k
  obtain ⟨m,w,r,_,e,q⟩ := Product.precision l (S (S (S (S (S 0)))))
  have u : sigma (pow k) (scaled w g) ≤ pow m := by
    unfold scaled
    rw [←e,Energy.sigma_times _ h]
    exact leP _ _
  have t : 32*r ≤ pow m := by
    rw [stretch_eq,dbl_pow,dbl_pow,dbl_pow,dbl_pow,dbl_pow,
      show pow (M:=M) 0 = 1 from stretch_zero _] at q
    rwa [show (2:N M)*(2*(2*(2*(2*1))))=32 by grind only] at q
  refine ⟨m,scaled w g,scaled_in h w,fun j x v => ?_⟩
  have i := interrupt_count (scaled_in h w) u j
  rw [fee_scaled h] at i
  exact margin (pow_pos m) e t ((total _ _).resolve_left (b j x v)) i

end Game

end Observation

end Directed
