import Directed.ShearMode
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
open Product.Letter
variable {T₁ T₂ : Mirror M} {r r₁ r₂ : N M}

theorem one_lt_three (M : Model.{u}) : (1 : N M) < 3 :=
  ltS.mpr (le_of_lt (next 1))

theorem two_pos (M : Model.{u}) : (0 : N M) < 2 := ltS.mpr (zle _)
theorem two_lt_three (M : Model.{u}) : (2 : N M) < 3 := next _

def prev1 (r : N M) := mirror one_pos (one_lt_three _) r
def prev2 (r : N M) := mirror (two_pos _) (two_lt_three _) r

theorem succ_add (i : N M) : S i = 1+i := by
  rw [←plus_eq,comm,plus_one]

theorem next_pair (A : Weight c) (k : N M) :
    5*((band A (S k)).sq+(band A (S (S k))).sq) ≤ 8*(band A k).sq +
      16*(charge (prev1 (residue (S k))) A (S k) +
        charge (prev2 (residue (S (S k)))) A (S (S k))) := by
  let i := S k
  let j := S i
  have a : i = 1+k := succ_add _
  have b : j = 2+k := by rw [show j = 1+i from succ_add _,a];grind only
  apply coupled (shear_moves one_pos (one_lt_three _) a)
    (shear_moves (two_pos _) (two_lt_three _) b)
  have x : trig 1 (residue i) i := ⟨ll (leP 1 k) (.inl a.symm),rfl⟩
  have z : residue (2+i) ≠ residue j := by
    rw [show 2+i = 1+j from by rw [b,a]; grind only]
    exact separates one_pos (one_lt_three _) j
  have s (y l) (t : j ≤ l) := shear_skip z (tll (next i) t) y
  have h := band_mode A j
  apply flip_orth (i:=i)
  · intro y
    simp only [actW,pullW,mirror,shear_tip x one_pos (one_lt_three _)]
    exact (band_mode A i).2.2 _
  · exact fun y => h.1 _ _ (s y)
  exact fun y => h.2.1 _ _ (s y)

end PrefixGap

end Directed
