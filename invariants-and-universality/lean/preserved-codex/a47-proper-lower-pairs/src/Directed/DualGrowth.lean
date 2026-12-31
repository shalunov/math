import Directed.ObservationBoundary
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

theorem psum (i : N M) : S i = i+1 := (plus_one i).symm

theorem dbl_pow (i : N M) : pow (S i) = 2 * pow i := by
  change stretch 1 (S i) = 2*stretch 1 i
  rw [stretch_s,plus_eq]
  grind only

theorem stretch_eq (a b : N M) : stretch a b = pow b * a := (power_left _ _).symm

theorem growth32 (p : 23*a₁ ≤ 32*b₁) (q : 23*b₁ ≤ 32*c₁) : 33*a₁ ≤ 64*c₁ := by
  apply dropL (x:=16) (by exact ltS.mpr (zle _))
  calc
    _ ≤ 23*(23*a₁) := slack a₁ (by grind only)
    _ ≤ 23*(32*b₁) := mul_lle _ p
    _ = 32*(23*b₁) := by grind only
    _ ≤ 32*(32*c₁) := mul_lle _ q
    _ = _ := by grind only

def controlled (f : Fn M) (n : N M) :=
  (∀ i j, i ≤ j → f i ≤ f j) ∧
  ∀ i, (16*pow (S (S n))) * f (S i) ≤ (16*pow (S (S n))) * f i + 9*f i

theorem growth_piece (d : Inside f) (h : controlled f n) (i r : N M) :
    (16*pow (S (S n))) * f (i+r) ≤
      (16*pow (S (S n))) * f i + 9*r*f (i+r) := by
  let a := 16*pow (S (S n))
  let P := fun r => a * f (i+r) ≤ a * f i + 9*r*f (i+r)
  have l : LocalPred M P := by
    intro Γ A _ r
    let c := (FnV.fixed d).call ((Num.const i).add r)
    exact (timesD (Num.const a) c).le ((Num.const (a*f i)).add
      (timesD (timesD (Num.const 9) r) c))
  apply D.ind (r:=P) (l (Num.norm (V.root M))) _ _ r
  · unfold P
    rw [show i+0 = i from p0 i]
    exact leP _ _
  intro j ih
  change a * f (plus i (S j)) ≤ a * f i + 9*S j*f (plus i (S j))
  rw [ps,psum j]
  have e := mul_lle (9*j+9) (h.1 (i+j) (S (i+j)) (le_of_lt (next _)))
  calc
    _ ≤ a*f (i+j)+9*f (i+j) := h.2 _
    _ ≤ (a*f i+9*j*f (i+j))+9*f (i+j) := add_bound ih (refl _)
    _ = a*f i+(9*j+9)*f (i+j) := by grind only
    _ ≤ a*f i+(9*j+9)*f (S (i+j)) := add_bound (refl _) e
    _ = _ := by rw [plus_eq];grind only

theorem growth_half (d : Inside f) (h : controlled f n) (i : N M) :
    23*f (i+pow (S n)) ≤ 32*f i := by
  have t := growth_piece d h i (pow (S n))
  rw [dbl_pow (S n)] at t
  apply dropL (pow_pos (S n))
  apply pad _ _ _ t
  grind only

theorem growth_period (d : Inside f) (h : controlled f n) (i : N M) :
    33*f (i+pow (S (S n))) ≤ 64*f i := by
  have t := growth32 (growth_half d h (i+pow (S n))) (growth_half d h i)
  rw [show i+pow (S n)+pow (S n) = i+pow (S (S n)) by rw [dbl_pow (S n)];grind only] at t
  exact t

end Game

end Observation

end Directed
