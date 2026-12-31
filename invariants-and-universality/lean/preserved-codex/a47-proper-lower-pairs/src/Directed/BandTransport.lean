import Directed.WaveMirror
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

namespace PrefixGap
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid
open FirstJump.Transfer.Internal (plus_eq)
open Energy
variable {F G H₀ L U₀ V₀ : Real M → N M} {C₀ : Coins m} {φ ψ : Real M → Real M}
set_option maxHeartbeats 2400000
set_option maxRecDepth 4400
variable {c : Coins m}
open Weight
open Wave
variable {A₁ A₂ B₁ B₂ : Weight c} {U₁ V₁ W₁ : Wave c}

variable {T₁ T₂ : Mirror M}

def Moves (T : Mirror M) (i k : N M) :=
  (∀ x y, (∀ j, k ≤ j → bit x j = bit y j) →
    ∀ j, i ≤ j → bit (T.run x) j = bit (T.run y) j) ∧
  (∀ x j, i ≤ j → bit (T.run (flip k x)) j = bit (flip i (T.run x)) j)

theorem moves_mode (h : Moves T₁ i k) (p : Mode i U₁) : Mode k (actW T₁ U₁) := by
  refine ⟨fun x y a => p.1 _ _ (h.1 x y a),fun x y a => p.2.1 _ _ (h.1 x y a),?_⟩
  intro x
  simp only [actW,pullW]
  rw [p.1 _ _ (h.2 x),p.2.1 _ _ (h.2 x)]
  exact p.2.2 _

theorem moves_cross (h : Moves T₁ i k) (A : Weight c) :
    cross (actW T₁ (band A i)) (band A k) + cross (band A i) (band (pullW T₁ A) i).swap =
    cross (actW T₁ (band A i)) (band A k).swap + cross (band A i) (band (pullW T₁ A) i) := by
  have a := mode_dot (moves_mode h (band_mode A i)) A
  have b := mode_dot (band_mode A i) (pullW T₁ A)
  rw [inner_move,inner_move] at b
  change _ + m * inner (pullW T₁ (band A i).neg) A =
    _ + m * inner (pullW T₁ (band A i).pos) A at a
  grind only

def charge (T : Mirror M) (A : Weight c) := loss A (pullW T A)

theorem moves_energy (h : Moves T₁ i k) (A : Weight c) :
    7*(band A i).sq + 8*cross (actW T₁ (band A i)) (band A k).swap ≤
      8*cross (actW T₁ (band A i)) (band A k) + 16*charge T₁ A i := by
  have := moves_cross h A
  unfold charge
  apply pad _ _ _ (band_energy A (pullW T₁ A) i)
  grind only

theorem coupled (a : Moves T₁ i k) (b : Moves T₂ j k) (A : Weight c)
    (o : cross (actW T₁ (band A i)) (actW T₂ (band A j)) =
      cross (actW T₁ (band A i)) (actW T₂ (band A j)).swap) :
    5*((band A i).sq+(band A j).sq) ≤
      8*(band A k).sq + 16*(charge T₁ A i + charge T₂ A j) := by
  have v := young_bound ((actW T₁ (band A i)).plusW (actW T₂ (band A j))) (band A k) 1 2
  have z := sq_sum (actW T₁ (band A i)) (actW T₂ (band A j))
  rw [o,act_sq,act_sq] at z
  rw [cross_add,cross_add] at v
  have p := sum_mono (moves_energy a A) (moves_energy b A)
  have q := sum_mono p (sum_mono v v)
  simp only [plus_eq] at q
  apply pad _ _ _ q
  grind only

end PrefixGap

end Directed
