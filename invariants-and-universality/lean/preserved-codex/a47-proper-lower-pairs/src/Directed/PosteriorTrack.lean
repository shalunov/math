import Directed.TrackHorizon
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

def pathTrack (h : RowsAt F D f R) (X : Real M) : Track M where
  num := leftCount R f (F X) X
  den := parentCount R f (F X) X
  numD := fun j m => leftCountD h (RV.const _) (RV.const _) j m
  denD := fun j m => parentCountD h (RV.const _) (RV.const _) j m

theorem rows_eventually (ad : AD M) (a : MapD F) (d : Region M D)
    (h : RowsAt F D f R) :
    AE (fun x => D x → ∃ n, ∀ j, n ≤ j → R j (Cyl (F x) j) x) := by
  intro b
  let E := fun i x => D x ∧ ¬ R (plus b i) (Cyl (F x) (plus b i)) x
  have p : ChoiceDef M E := fun i x =>
    let j := (Num.const b).add i
    (d x).and (h.test j (cylD (a x) j) x).neg
  have w (i) : Thin (E i) (plus b (S i)) := by
    rw [ps]
    exact (h.correct (plus b i)).sub fun x e y => e.2 ((y _).mpr ⟨e.1,rfl⟩)
  apply (thin_sum ad p w).sub
  intro x t
  apply Classical.byContradiction
  intro v
  apply t
  intro z
  refine ⟨b,fun j e => ?_⟩
  obtain ⟨i,rfl⟩ := apart e
  exact not_not.mp fun q => v ⟨i,z,q⟩

theorem amount_pos (d : Region M D) (x : D X) (i L : N M) :
    0 < amt D X i L := by
  obtain ⟨_,a⟩ := size_card (blockR d X i) L
  obtain ⟨j,u,_⟩ := (a.2 (Cyl X L)).mp ⟨X,rfl,(fun _ _ => rfl),x⟩
  exact llt (zle _) u

theorem active_path (ad : AD M) (a : MapD F) (d : Region M D)
    (h : RowsAt F D f R) : AE (fun x => D x → ActiveTail (pathTrack h x)) := by
  apply (rows_eventually ad a d h).mono
  intro x u t m
  obtain ⟨n,v⟩ := u t
  exact ⟨n,fun j l i _ => amount_pos (chooseR (rowD h.test j) _) (v j l) i _⟩

theorem track_together (ad : AD M) (a : MapD F) (b : MapD G₀)
    (d : Region M D) (h : RowsAt F D f R) (g : RowsAt G₀ D g₀ U₀)
    (v : ∀ x y, D x → D y → (F x = F y ↔ G₀ x = G₀ y))
    (r : ∀ j, j ≤ f j) (w : ∀ j, j ≤ g₀ j) :
    AE (fun x => D x → Together (pathTrack h x) (pathTrack g x)) :=
  side_agreement ad a b d h g v r w

theorem track_self (ad : AD M) (a : MapD F) (d : Region M D)
    (h : RowsAt F D f R) (r : ∀ j, j ≤ f j) :
    AE (fun x => D x → Together (pathTrack h x) (pathTrack h x)) :=
  track_together ad a a d h h (fun _ _ _ _ => Iff.rfl) r r

end Predictor

end Directed
