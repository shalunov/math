import MartinLR.Transfer.CounterCost

/-! Integrate the conditional estimate over the copied row without
choosing an inverse, including when the chosen schedule varies by row. -/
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

theorem integrate {V : Real M → Real M → Real M → Prop}
    (h : k≤c.width) (d : LocalPred M U) (e : ∀ R, Estimate c k (V R) s t)
    (p : ∀ R X Y, V R X Y → L (fill U R X) (fill U R Y)) :
    Estimate c k L s t := by
  intro a μ p' q f
  let F := observe k q
  let G := observe k p'
  let A := Schedule.score c U F
  let B := Schedule.score c U G
  have z (i) (_ : i<r) : s*a*(A (Energy.point c i)*A (Energy.point c i)) ≤
      t*μ*r*B (Energy.point c i) := by
    let R := Energy.point c i
    have d' (j : N M) : Measured (fun Y => observe k j (fill U R Y)) :=
      fun y => observeM k j (fillD d (RV.const _) y)
    rw [show s*a*(A R*A R)=s*(a*(A R*A R)) by grind,
      show t*μ*r*B R=t*(μ*(B R*r)) by grind]
    exact (e R).bound (d' q) (fill_window d R (observeW _ _))
      (d' p') (fill_window d R (observeW _ _)) (fun X Y y => f _ _ (p R X Y y))
  have y := Comparison.plain (measured_in c (Schedule.scoreD c d (observeM k p')))
    (measured_in c (Schedule.scoreD c d (observeM k q))) z
  change s*a*(Energy.mass c A*Energy.mass c A) ≤ t*μ*r*(Energy.mass c B*r) at y
  have fair (j) : Energy.mass c (Schedule.score c U (observe k j))=
      r*Energy.mass c (observe k j) :=
    Schedule.fair_fill c d (observeM k j) (fun _ _ l => observeW _ _ _ _ (l.mono h))
  rw [fair q,fair p'] at y
  have g : 0<r := (Successor.coin_size c).symm ▸ pow_pos c.width
  apply dropL (mul_pos g g)
  rw [show s*a*(r*Energy.mass c F*(r*Energy.mass c F))=
    r*r*(s*(a*(Energy.mass c F*Energy.mass c F))) by grind,
    show t*μ*r*(r*Energy.mass c G*r)=r*r*(t*(μ*(Energy.mass c G*r))) by grind] at y
  exact y

open RR.Internal.Rounding
theorem clopen {P Q : Real M → Prop} (z : Estimate c k L 1 2) (h : k≤c.width)
    (p : Region M P) (l : Local k P) (q : Region M Q) (u : Local k Q)
    (forced : ∀ X Y, L X Y → Q Y → P X) :
    IU821FO.size Q k*IU821FO.size Q k ≤ 2*(IU821FO.size P k*pow k) := by
  have d (X Y) (a : L X Y) : 1*(Energy.ind Q Y*Energy.ind Q Y) ≤ 1*Energy.ind P X := by
    by_cases y : Q Y
    · rw [Energy.ind,Energy.ind,ite_eq_left y,ite_eq_left (forced _ _ a y)]
      exact .inl (by grind)
    rw [Energy.ind,ite_eq_right y,show 1*(0*0:N M)=0 by grind]
    exact zle _
  have r' := z.bound (indM q) (indW u) (indM p) (indW l) d
  rw [ind_mass c q (u.upward h),ind_mass c p (l.upward h)] at r'
  obtain ⟨w,e⟩ := apart h
  rw [e,(Successor.coin_size c).trans (congrArg pow e),size_scale q u,size_scale p l,plus_eq,powPlus,
    ←times_pow,←times_pow,Limit.mul_bridge,Limit.mul_bridge] at r'
  apply dropL (mul_pos (pow_pos w) (pow_pos w))
  rw [show 1*(1*(pow w*IU821FO.size Q k*(pow w*IU821FO.size Q k)))=
    pow w*pow w*(IU821FO.size Q k*IU821FO.size Q k) by grind,
    show 2*(1*(pow w*IU821FO.size P k*(pow k*pow w)))=
    pow w*pow w*(2*(IU821FO.size P k*pow k)) by grind] at r'
  exact r'

end Register
end MartinLR.Transfer
