import Directed.DualGrowth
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

theorem growth_next (p : 33*a₁ ≤ 64*b₁) (q : (32+i)*b₁ ≤ c₁) :
    (32+(i+1))*a₁ ≤ 2*c₁ := by
  apply dropL (x:=32) (by exact ltS.mpr (zle _))
  calc
    _ ≤ (32+i)*(33*a₁) := slack (i*a₁) (by grind only)
    _ ≤ (32+i)*(64*b₁) := mul_lle _ p
    _ = 64*((32+i)*b₁) := by grind only
    _ ≤ 64*c₁ := mul_lle _ q
    _ = _ := by grind only

theorem growth_many (d : Inside f) (h : controlled f n) (i r : N M) :
    (32+r)*f (i+r*pow (S (S n))) ≤ 32*pow r*f i := by
  let L := pow (S (S n))
  let P := fun j => (32+j)*f (i+j*L) ≤ 32*pow j*f i
  have v : LocalPred M P := by
    intro Γ A _ j
    let w := (FnV.fixed d).call ((Num.const i).add (timesD j (Num.const L)))
    exact (timesD ((Num.const 32).add j) w).le
      (timesD (timesD (Num.const 32) (stretchD (Num.const 1) j)) (Num.const _))
  apply D.ind (r:=P) (v (Num.norm (V.root M))) _ _ r
  · unfold P
    rw [show i+0*L = i by grind only,show pow (M:=M) 0 = 1 from stretch_zero _]
    exact Or.inl (by grind only)
  intro j q
  unfold P at *
  rw [dbl_pow,psum j,show i+(j+1)*L = i+j*L+L by grind only,
    show 32*(2*pow j)*f i = 2*(32*pow j*f i) by grind only]
  exact growth_next (growth_period d h (i+j*L)) q

theorem growth_batch (d : Inside f) (h : controlled f n) (i : N M) :
    2*f (i+32*pow (S (S n))) ≤ pow 32*f i := by
  have t := growth_many d h i 32
  apply dropL (x:=32) (by exact ltS.mpr (zle _))
  apply pad _ _ _ t
  grind only

theorem growth_chain (d : Inside f) (h : controlled f n) (r : N M) :
    pow r*f ((r*32)*pow (S (S n))) ≤ pow (r*32)*f 0 := by
  let L := pow (S (S n))
  let P := fun i => pow i*f (i*32*L) ≤ pow (i*32)*f 0
  have v : LocalPred M P := by
    intro Γ A _ j
    let i := timesD j (Num.const 32)
    exact (timesD (stretchD (Num.const 1) j)
      ((FnV.fixed d).call (timesD i (Num.const L)))).le
      (timesD (stretchD (Num.const 1) i) (Num.const _))
  apply D.ind (r:=P) (v (Num.norm (V.root M))) _ _ r
  · unfold P
    rw [show (0:N M)*32*L = 0 by grind only,show (0:N M)*32 = 0 by grind only]
    exact refl _
  intro i e
  unfold P at *
  have w := mul_lle (pow i) (growth_batch d h (i*32*L))
  have y := mul_lle (pow 32) e
  rw [dbl_pow,psum i,show (i+1)*32*L=i*32*L+32*L by grind only,
    show (i+1)*32=plus (i*32) 32 by rw [plus_eq];grind only,
    show pow (plus (i*32) 32) = pow 32*pow (i*32) by
      change stretch 1 (plus (i*32) 32) = _
      rw [stretch_assoc,stretch_eq (stretch _ _)];rfl]
  apply ll _ (ll w _)
  · exact Or.inl (by change 2*pow i*f (i*32*L+32*L) = pow i*(2*f (i*32*L+32*L));grind only)
  exact ll (Or.inl (by change pow i*(pow 32*f (i*32*L)) = pow 32*(pow i*f (i*32*L));grind only))
    (ll y (Or.inl (by grind only)))

end Game

end Observation

end Directed
