import Directed.SideScale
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

def leftCount (R : N M → N M → Real M → Prop) (f : Fn M) (Y X : Real M) (j m : N M) :=
  share (R j) (Cyl Y j) X m (f j) 0

def parentCount (R : N M → N M → Real M → Prop) (f : Fn M) (Y X : Real M) (j m : N M) :=
  amt (R j (Cyl Y j)) X m (f j)

def sideAgreement (R : N M → N M → Real M → Prop) (f : Fn M) (Y : Real M)
    (U₀ : N M → N M → Real M → Prop) (g : Fn M) (Z X : Real M) (m β : N M) :=
  ∃ n, ∀ j l, n ≤ j → n ≤ l → closeCounts (leftCount R f Y X j m) (parentCount R f Y X j m)
    (leftCount U₀ g Z X l m) (parentCount U₀ g Z X l m) β

theorem frequency_at (ad : AD M) (a : MapD F) (b : MapD G₀)
    (d : Region M D) (h : RowsAt F D f R) (g : RowsAt G₀ D g₀ U₀)
    (v : ∀ x y, D x → D y → (F x = F y ↔ G₀ x = G₀ y))
    (r : ∀ j, j ≤ f j) (w : ∀ j, j ≤ g₀ j) (β m : N M) (Y : Real M) :
    AE (fun x => D x → Agree Y x m → sideAgreement R f (F x) U₀ g₀ (G₀ x) x m β) := by
  have z := row_on h (cylinderR Y m) (cylinderL _ _)
  have y := row_on g (cylinderR Y m) (cylinderL _ _)
  have p := posterior_cauchy ad a b (meetR d (cylinderR Y m)) z y
    (fun x y u t => v x y u.1 t.1) (leftBitR m) (fun _ => (leftBitL _).upward (leP _ _))
    (fun _ => (leftBitL _).upward (leP _ _)) β
  apply p.mono
  intro x o l u
  obtain ⟨n,c⟩ := o ⟨l,u⟩
  refine ⟨plus n (S m),fun j k j₀ k₀ => ?_⟩
  have t := c _ _ (ll (leP _ _) j₀) (ll (leP _ _) k₀)
  have e : cylinder Y m = cylinder x m := by
    funext z
    exact propext ⟨fun h i g => (u i g).symm.trans (h i g),fun h i g => (u i g).trans (h i g)⟩
  have z₁ := ll (ll (leQ _ _) j₀) (r j)
  have z₂ := ll (ll (leQ _ _) k₀) (w k)
  have s : Region M (R j (Cyl (F x) j)) := chooseR (rowD h.test j) (Cyl (F x) j)
  have q : Region M (U₀ k (Cyl (G₀ x) k)) := chooseR (rowD g.test k) (Cyl (G₀ x) k)
  dsimp only at t
  rw [e,left_scale s (h.clopen j _) z₁, left_scale q (g.clopen k _) z₂,
    mass_scale s (h.clopen j _) (ll (le_of_lt (next _)) z₁),
    mass_scale q (g.clopen k _) (ll (le_of_lt (next _)) z₂)] at t
  exact close_scale (pow_pos _) t

end Predictor

end Directed
