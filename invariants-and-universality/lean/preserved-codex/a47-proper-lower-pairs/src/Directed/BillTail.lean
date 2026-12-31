import Directed.BillBudget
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
variable {R : N M → N M → Real M → Prop} {P₀ : N M → Prop} {Q₀ : N M → N M → Prop}
variable {G₀ : Real M → Real M} {g₀ : Fn M} {U₀ : N M → N M → Real M → Prop}

theorem tailNested (h : RowsAt F D f R) (g : RowsAt F E f U₀)
    (e : N M) : nested (excessTail h g e) := by
  rintro m n p x ⟨k,t⟩
  refine ⟨k,fun j l => ?_⟩
  obtain ⟨s,u,w⟩ := t j l
  have a : Live (pathTrack h x) j n := fun i _ =>
    amount_pos (chooseR (rowD h.test j) _) s i _
  have b : Live (pathTrack g x) j n := fun i _ =>
    amount_pos (chooseR (rowD g.test j) _) u i _
  exact ⟨s,u,horizon_increases a b p w⟩

theorem tailThin (ad : AD M) (a : MapD F) (h : RowsAt F D f R) (g : RowsAt F E f U₀)
    (r : ∀ j, j ≤ f j) (e : N M) :
    Thin (discarded (excessTail h g (S (S (S e))))) e := by
  apply FirstJump.Internal.Estimates.nested_price ad (tailDef a h g _) (tailNested h g _)
  intro m
  let Q := fun j => excessive h g (S (S (S e))) m (plus m j)
  have u : ChoiceDef M Q := fun j x =>
    excessiveD a h g _ (Num.const _) ((Num.const m).add j) x
  have v (j) : Thin (Q j) (S (S e)) :=
    excessive_thin h g (ll (leP _ _) (r (plus m j))) (S (S e))
  apply (eventually_thin ad u v).sub
  rintro x ⟨i,t⟩
  exact ⟨i,fun j l => t _ (ll l (leQ _ _))⟩

theorem recurrent_path (ad : AD M) (a : MapD F) (d : Region M D) (y : Region M E)
    (h : RowsAt F D f R) (g : RowsAt F E f U₀) (r : ∀ j, j ≤ f j) :
    AE (fun x => D x → E x → RecurrentBill (pathTrack h x) (pathTrack g x)) := by
  have o : AE (fun x => ∃ e, ¬discarded (excessTail h g e) x) := by
    intro b
    apply (tailThin ad a h g r b).sub
    intro x t
    exact not_not.mp fun w => t ⟨_,w⟩
  apply (o.both ((rows_eventually ad a d h).both (rows_eventually ad a y g))).mono
  rintro x ⟨⟨e,t⟩,v,w⟩ u p
  obtain ⟨k,s⟩ := v u
  obtain ⟨l,z⟩ := w p
  refine ⟨boundFactor e,fun m n => ?_⟩
  apply Classical.byContradiction
  intro q
  apply t
  refine ⟨m,plus n (plus k l),fun j c => ?_⟩
  have b := ll (leQ _ _) c
  exact ⟨s _ (ll (leP _ _) b),z _ (ll (leQ _ _) b),
    (total _ _).resolve_left (fun y => q ⟨_,ll (leP _ _) c,y⟩)⟩

theorem restriction_law (ad : AD M) (a : MapD F) (d : Region M D) (y : Region M E)
    (h : RowsAt F D f R) (g : RowsAt F E f U₀) (r : ∀ j, j ≤ f j) :
    AE (fun x => D x → E x → LimitedBill (pathTrack h x) (pathTrack g x)) := by
  have t := (active_path ad a d h).both (track_self ad a d h r)
  have q := (active_path ad a y g).both (track_self ad a y g r)
  apply ((t.both q).both (recurrent_path ad a d y h g r)).mono
  rintro x ⟨⟨⟨p,v⟩,w,z⟩,s⟩ l c
  exact regularize (p l) (w c) (v l) (z c) (s l c)

end Predictor

end Directed
