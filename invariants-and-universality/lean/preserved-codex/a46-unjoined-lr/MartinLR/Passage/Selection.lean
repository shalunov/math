import MartinLR.Passage.Closed
import FirstJump.Internal.Shifted.Adjoin
import FirstJump.Internal.Shifted.Random
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift.Energy
noncomputable section
namespace MartinLR.Weighted
universe u
variable {M : Model.{u}}
open Classical Computes
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {o a b c d : Fn M} {B X Y : Real M}
variable {n m s t h p q v w x y z : N M}
open Shift
open RR.Internal.Listing.Lottery.Shift.Energy (cond)
variable {C e l : N M} {L : Real M → Table M}

open FirstJump.Internal.Shifted (AE AdjoinsAE fair_adjoining random_adjoin)
variable {H : Reports M} {P : Return M} {F : Real M → M.obj}
variable {Z f : Real M}

/-- Both sums in the scheduling input, in units of 2^(-2n).
All programs issue their prices with parameter X before the return. -/
def totalCost (H : Reports M) (P : Return M) :=
  together (finalB H P) (finalQ H)

theorem joint_price (ad : AD M) (p : Presentation B X P H C) (a : Tables H) :
    AE (fun x => ¬OpenAt B 0 x → simultaneousPaid X (totalCost H P) x) := by
  intro l
  apply ((ranks_conull ad p a (S l)).either (width_conull ad X a p.realized (S l))).sub
  intro x b
  apply Classical.byContradiction
  intro y
  apply b
  intro h e L v
  have r : simultaneousPaid X (finalB H P) x :=
    not_not.mp fun q => y (.inl ⟨h,q⟩)
  have u : simultaneousPaid X (finalQ H) x :=
    not_not.mp fun q => y (.inr q)
  exact (r e L v).add (u e L v) (a.finalBD P) a.finalD v

structure Selected (F : Real M → M.obj) (B X f Z : Real M) (P : Return M)
    (H : Reports M) (r : Real M) : Prop where
  onPiece : ¬OpenAt B 0 r
  retains : MartinLof (join X r) Z
  adjoining : F (join X r) = degree (join f r)
  costs : simultaneousPaid X (totalCost H P) r
  cut : ∀ n, P.done n r → exponent H P n r ≤ n ∧
    H n (exponent H P n r) (P.word n r) (P.time n r) r
  sizes : ∀ n i, i ≤ n → Card (inUnion H n i r) (unionCount H n i r) ∧
    stretch (unionCount H n i r) (ev (IU823FO.cut n i)) ≤ finalQ H n r

theorem select_at (ad : AD M) (a : Tables H) (p : Presentation B X P H C)
    (h : ¬Thin (fun r => ¬OpenAt B 0 r) l) (z : MartinLof X Z)
    (v : AdjoinsAE F X) (g : F X = degree f) :
    ∃ r, Selected F B X f Z P H r := by
  have q := ((joint_price ad p a).both (random_adjoin z)).both (show AE _ from v)
  apply Classical.byContradiction
  intro y
  apply h
  apply (q l).sub
  rintro r b ⟨⟨w,u⟩,s⟩
  exact y ⟨r,b,u,s _ g,w b,fun n e => (a.firstCut e).1,
    fun _ _ k => ⟨a.unionCard _ _ _,a.union_bound r k⟩⟩

/-- The cone is obtained from the checked fixed-slice adjoining result.
The returned tape simultaneously satisfies all prior price systems. -/
theorem final_tape (ad : AD M) (dc : DC M) (d : DegreeMap F) (u : OnCone (Raises F)) :
    ∃ b, ∀ X, TLe b X → ∀ (B f Z : Real M) (P : Return M) (H : Reports M) (C l : N M),
      F X = degree f → MartinLof X Z → Tables H → Presentation B X P H C →
      ¬Thin (fun r => ¬OpenAt B 0 r) l → ∃ r, Selected F B X f Z P H r := by
  obtain ⟨b,h⟩ := fair_adjoining ad dc d u
  exact ⟨b,fun X x _ _ _ _ _ _ _ g z a p r => select_at ad a p r z (h X x) g⟩

end MartinLR.Weighted
