import Directed.RealizedTrack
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

structure PrefixAction (φ : Real M → Real M) : Prop where
  field : MapD φ
  level : ∀ x y m, Agree x y m ↔ Agree (φ x) (φ y) m
  count : ∀ D, Region M D → ∀ n, Local n D → size (fun x => D (φ x)) n = size D n
  thin : ∀ D, Region M D → ∀ n, Thin D n → Thin (fun x => D (φ x)) n

theorem toggle_action (C : Real M) : PrefixAction (fun x => Inverse.toggle x C) := by
  refine ⟨fun x => toggleD x (RV.const C),?_,?_,fun _ _ _ => flip_thin C⟩
  · intro x y n
    apply Iff.intro (fun h => toggle_local h C)
    intro h
    simpa only [toggle_cancel] using toggle_local h C
  intro D d n _
  apply anti (flip_size C d n)
  have p : Region M (fun x => D (Inverse.toggle x C)) := fun x => d (toggleD x (RV.const C))
  simpa only [toggle_cancel] using flip_size (D₀:=fun x => D (Inverse.toggle x C)) C p n

variable {φ : Real M → Real M}

theorem pull_rows (a : PrefixAction φ) (t : MapD F) (d : Region M D) (h : RowsAt F D f R) :
    RowsAt (fun x => F (φ x)) (fun x => D (φ x)) f (fun j i x => R j i (φ x)) where
  level := h.level
  test := fun j i x => h.test j i (a.field x)
  clopen := fun j i x y l => h.clopen j i _ _ ((a.level _ _ _).mp l)
  disjoint := fun j i l x => h.disjoint j i l (φ x)
  correct := by
    intro j
    apply a.thin _ _ _ (h.correct j)
    intro Γ A _ x
    apply IU823FO.D.neg
    apply IU823FO.D.allN
    let i := Num.norm (V.last A)
    exact (h.test (Num.const j) i x.up).iff
      ((d x.up).and (i.eq (cylD (t x.up) (Num.const j))))

theorem pull_mass (a : PrefixAction φ) (d : Region M D) (s : Local L D)
    (v : m ≤ L) (X : Real M) :
    amt (fun x => D (φ x)) X m L = amt D (φ X) m L := by
  have w : onBlock (fun x => D (φ x)) X m = fun x => onBlock D (φ X) m (φ x) := by
    funext x
    exact propext (and_congr_left' (a.level _ _ _))
  unfold amt
  rw [w]
  exact a.count _ (blockR d _ _) _ (blockL s _ v)

end Predictor

end Directed
