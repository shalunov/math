import Directed.GatherPaid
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


namespace Predictor
open RR.Internal.Consumer RR.Internal.Reading Labels MaskRead
variable {D : Real M → Prop} {F : Real M → Real M}
variable {b₀ : N M}
set_option maxHeartbeats 1400000
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid
open FirstJump.Transfer.Internal (plus_eq)
variable {a₁ a₂ b₁ b₂ x₁ x₂ α β γ δ ε ρ ξ θ ζ η ω χ ν μ κ : N M}
set_option maxHeartbeats 2500000
set_option maxRecDepth 4800
variable {D₀ E R₀ S₀ : Real M → Prop} {L r : N M}

variable {Q₀ : N M → Real M → Prop}

def Account (α β L b n : N M) (E D : Real M → Prop) :=
  let z := (α+β)*pow L
  pow (plus b n) * (α*size E L) + z ≤ pow (plus b n) * (β*size (meet E D) L) + pow n * z

theorem accountD (q : ChoiceDef M Q₀) (d : Region M D) (α β L b : N M) (j : Num A p) :
    IU823FO.D A (fun w => Account α β L b (p w) (gather Q₀ (p w)) D) :=
  let z := Num.const (A:=A) ((α+β)*pow L)
  let t := stretchD (Num.const 1) ((Num.const b).add j)
  ((timesD t (timesD (Num.const _) (gatheredD q _ j))).add z).le
    ((timesD t (timesD (Num.const _) (gatheredMeetD q d _ j))).add
      (timesD (stretchD (Num.const 1) j) z))

theorem double_power (n : N M) : pow (S n) = 2*pow n := by
  have e : pow (S n) = plus (pow n) (pow n) := stretch_s _ _
  rw [e,plus_eq];grind

theorem account_next {a b c d r v t : N M}
    (g : v*(α*a)+r ≤ v*(β*b)+t*r)
    (h : (2*v)*(α*c) ≤ (2*v)*(β*d)+r) :
    (2*v)*(α*(a+c))+r ≤ (2*v)*(β*(b+d))+(2*t)*r := by
  have q := sum_mono (mul_lle 2 g) h
  simp only [plus_eq] at q
  apply pad _ _ _ q
  grind

theorem accounts (q : ChoiceDef M Q₀) (r : ∀ i, Local L (Q₀ i)) (v : Disjoint Q₀)
    (d : Region M D) (w : Local L D)
    (s : ∀ i, i < n → pow (plus (S b₀) i) * (α*size (Q₀ i) L) ≤
       pow (plus (S b₀) i) * (β*size (meet (Q₀ i) D) L) + (α+β)*pow L) :
    Account α β L b₀ n (gather Q₀ n) D := by
  suffices h : ∀ j, j ≤ n → Account α β L b₀ j (gather Q₀ j) D from h n (refl _)
  intro j
  apply IU823FO.D.ind (r:=fun j => j ≤ n → Account α β L b₀ j (gather Q₀ j) D) _ _ _ j
  · let z := Num.norm (V.root M)
    exact (z.le (Num.const n)).imp (accountD q d _ _ _ _ z)
  · intro _
    unfold Account
    rw [gather_zero,meet_gather,gather_zero,show pow (0:N M) = 1 from stretch_zero 1]
    exact Or.inl (by grind)
  intro j ih c
  have t := s _ (Sle.mp c)
  rw [sp,double_power] at t
  unfold Account
  rw [gather_step q r v,meet_step q r v d w,ps,double_power,double_power]
  exact account_next (ih (le_of_lt (Sle.mp c))) t

end Predictor

end Directed
