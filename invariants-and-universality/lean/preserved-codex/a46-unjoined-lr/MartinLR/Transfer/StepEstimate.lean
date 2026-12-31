import MartinLR.Transfer.Estimate

/-! Cost of one assignment when its parameters may depend on the
earlier output. The copy and change cases use the same proof. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 330000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid MartinLR.Hyp Schedule Schedule.Replay Schedule.Walk
open RR.Internal RR.Internal.Cubical RR.Internal.Listing.Lottery.Shift.Energy

namespace Register
variable {K : Real M} {U W : N M → Prop} {i j r k l m n h y : N M} {f b g o : Fn M}

open CDF.Kernel
variable {T T' Y R X Z : Real M} {I J : Γ → N M} {X' Y' : Γ → Real M}

variable {a b' u q t : N M} {P Q : Fn M} {W' : N M → Fn M}
  {F : Real M → N M}
open Mesh
variable {G : Real M → N M} {d θ μ s s' t' : N M} {L L' : Real M → Real M → Prop}
  {c : Coins r} {D E : Γ → N M}

theorem yield_bound (p : 0<s) (b : 0<d)
    (h : s'*(t*(d*d+1)) ≤ t'*(s*(d*d)))
    (e : s*(d*d)*a ≤ t*(d*d+1)*μ) :
    s'*a ≤ t'*μ := by
  apply dropL (mul_pos p (mul_pos b b))
  rw [show s*(d*d)*(s'*a)=s'*(s*(d*d)*a) by grind]
  apply ll (mul_lle _ e)
  rw [show s'*(t*(d*d+1)*μ)=s'*(t*(d*d+1))*μ by grind,
    show s*(d*d)*(t'*μ)=t'*(s*(d*d))*μ by grind]
  exact mul_rle h _

theorem Estimate.step (z : Estimate c k L s t) (v : Full K) (w : LocalPred M U)
    (h : k≤c.width) (j : cp l (n+k)≤c.width)
    (p : 2≤d) (b : 0<s)
    (a' : s'*(t*(d*d+1)) ≤ t'*(s*(d*d)))
    (u : ∀ X Y, L X Y → ∃ (g : Fn M) (θ : N M) (side : Prop), Inside g ∧
      ∀ R B, Trial.Map (tally U l) n d g θ side R B →
        L' (replace K U l R X) (replace K U l B Y)) :
    Estimate c k L' s' t' := by
  intro a μ x y f
  let F := observe k y
  let G := observe k x
  let m := count (n+k) (tally U l)
  let A := mean K U l (n+k)
  have rate : ∀ X Y, L X Y → d*d*a*(A F Y*A F Y) ≤ (d*d+1)*μ*m*A G X := by
    intro X Y i
    obtain ⟨g,θ,side,t,q⟩ := u X Y i
    rw [show d*d*a*(A F Y*A F Y)=d*d*(a*(A F Y*A F Y)) by grind,
      show (d*d+1)*μ*m*A G X=(d*d+1)*(μ*(A G X*m)) by grind]
    exact mean_step v w (observeM _ _) (observeW _ _) (observeM _ _) (observeW _ _)
      p t (fun R B e => f _ _ (q R B e))
  have e : Measured (observe k y) := observeM k y
  have i : Measured (observe k x) := observeM k x
  have S := z.bound (meanD K w l (n+k) e) (meanW K w l (n+k) e (observeW k y))
    (meanD K w l (n+k) i) (meanW K w l (n+k) i (observeW k x)) rate
  have f' (y : N M) : Window c.width (observe k y) :=
    fun x z a => observeW k y _ _ (a.mono h)
  rw [mean_mass v w c j e (f' _),mean_mass v w c j i (f' _)] at S
  apply yield_bound b (tll (show (0:N M)<2 from ltS.mpr (zle _)) p) a'
  apply dropL (mul_pos (count_pos (n+k) (tally U l)) (count_pos (n+k) (tally U l)))
  rw [show s*(d*d*a*(m*Energy.mass c F*(m*Energy.mass c F)))=
      m*m*(s*(d*d)*(a*(Energy.mass c F*Energy.mass c F))) by grind,
    show t*((d*d+1)*μ*m*(m*Energy.mass c G*r))=
      m*m*(t*(d*d+1)*(μ*(Energy.mass c G*r))) by grind] at S
  exact S

theorem Estimate.weaken (z : Estimate c k L s t) (p : 0<s)
    (u : ∀ X Y, L X Y → L' X Y) (a : s'*t ≤ t'*s) :
    Estimate c k L' s' t' := by
  intro x y i j f
  apply dropL p
  let A := x*(Energy.mass c (observe k j)*Energy.mass c (observe k j))
  let B := y*(Energy.mass c (observe k i)*r)
  rw [show s*(s'*A)=s'*(s*A) by grind]
  apply ll (mul_lle _ (z _ _ _ _ (fun X Y h => f _ _ (u X Y h))))
  rw [show s'*(t*B)=s'*t*B by grind,show s*(t'*B)=t'*s*B by grind]
  exact mul_rle a _

end Register
end MartinLR.Transfer
