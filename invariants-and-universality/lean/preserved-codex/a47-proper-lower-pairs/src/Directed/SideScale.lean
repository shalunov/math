import Directed.ObservationGate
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

def cylinder (Y : Real M) (m : N M) (x : Real M) := Agree Y x m
def leftBit (m : N M) (x : Real M) := bit x m = 0

theorem cylinderR (Y : Real M) (m : N M) : Region M (cylinder Y m) :=
  fun x => agreeD (RV.const _) x (Num.const _)

theorem cylinderL (Y : Real M) (m : N M) : Local (S m) (cylinder Y m) :=
  fun _ _ t q i p => (q i p).trans (t i (IU823FO.trans p (next _)))

theorem leftBitR (m : N M) : Region M (leftBit m) :=
  fun x => (bitD x (Num.const _)).eq (Num.const _)

theorem leftBitL (m : N M) : Local (S m) (leftBit m) :=
  fun _ _ t q => (t m (next _)).symm.trans q

theorem mass_scale (d : Region M D) (s : Local L D) (w : m ≤ L) (X : Real M) (n : N M) :
    size (meet D (cylinder X m)) (plus n L) = pow n * amt D X m L := by
  have e : meet D (cylinder X m) = onBlock D X m := by
    funext x
    exact propext and_comm
  rw [e,comm n,size_scale (blockR d _ _) (blockL s _ w),←MartinLR.Grid.mul_eq,power_left]
  rfl

theorem left_scale {E₀ : N M → Real M → Prop} (d : Region M (E₀ i))
    (s : Local L (E₀ i)) (w : S m ≤ L) (X : Real M) (n : N M) :
    size (meet (meet (E₀ i) (cylinder X m)) (leftBit m)) (plus n L) =
      pow n * share E₀ i X m L 0 := by
  have e : meet (meet (E₀ i) (cylinder X m)) (leftBit m) =
      meet (meet (leftBit m) (E₀ i)) (cylinder X m) := by
    funext x
    exact propext ⟨fun h => ⟨⟨h.2,h.1.1⟩,h.1.2⟩,fun h => ⟨⟨h.1.2,h.2⟩,h.1.1⟩⟩
  rw [e,mass_scale (meetR (leftBitR m) d) (meetL ((leftBitL m).upward w) s)
    (ll (le_of_lt (next _)) w)]
  rfl

theorem diff_unique (p : α = β + γ ∨ β = α + γ) : diff α β = γ := by
  rcases p with p|p <;> rcases diff_spec α β with t|t <;> have := zle γ <;>
    have := zle (diff α β) <;> grind only

theorem close_scale (p : 0 < ω) (q : closeCounts (ω*a₁) (ω*a₂) (ω*b₁) (ω*b₂) β) :
    closeCounts a₁ a₂ b₁ b₂ β := by
  have s : diff (ω*a₁*(ω*b₂)) (ω*b₁*(ω*a₂)) = ω*ω*diff (a₁*b₂) (b₁*a₂) := by
    apply diff_unique
    rcases diff_spec (a₁*b₂) (b₁*a₂) with t|t
    · left;grind
    right;grind
  unfold closeCounts at *
  rw [s] at q
  apply dropL (mul_pos p p)
  apply ll _ (ll q _)
  · exact Or.inl (by grind)
  exact Or.inl (by grind)

end Predictor

end Directed
