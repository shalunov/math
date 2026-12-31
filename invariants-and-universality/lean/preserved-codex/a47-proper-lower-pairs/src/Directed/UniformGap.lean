import Directed.PrefixEnergy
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

theorem bill_le (A : Weight c) (i : N M) : bill A (S i) ≤ bill A i :=
  ll (leP _ _) (.inl ((comm _ _).trans (cost_drop _ _ _)))

theorem fixed_bill (A : Weight c) (i : N M) (h : firstFlip i ∈ system M) :
    (band A i).sq ≤ bill A i :=
  ll (root_charge A i) (ll (cuts_mem _ _ _ h) (ll (leP _ _) (.inl (cost_drop _ _ _))))

theorem terminal (A : Weight c) (l : c.width ≤ i) :
    variance A i = m*(mass c A.val*mass c A.val) := by
  change dot c (back c A.val i) (back c A.val i) = _
  rw [back_end _ A.win l]
  rfl

theorem at_root (A : Weight c) : variance A 0 = m*m*inner A A := by
  change dot c (back c A.val 0) (back c A.val 0) = _
  rw [back_start]
  exact dot_scaled _ _ A.read A.read

theorem ends (A : Weight c) :
    2*variance A 0 ≤ 2*variance A c.width + 47*bill A 0 := by
  have a := telescope A c.width
  unfold lhs rhs at a
  have p : variance A (S c.width) = variance A c.width :=
    (terminal _ (le_of_lt (next _))).trans (terminal _ (refl _)).symm
  have q : variance A (S (S c.width)) = variance A c.width :=
    (terminal _ (le_of_lt (IU823FO.trans (next _) (next _)))).trans (terminal _ (refl _)).symm
  rw [p,q] at a
  have b : (band A 0).sq ≤ bill A 0 := fixed_bill _ _ (by simp [system])
  have e : (band A 1).sq ≤ bill A 0 :=
    ll (fixed_bill _ _ (by simp [system])) (bill_le _ 0)
  have u : bill A 1 ≤ bill A 0 := bill_le _ 0
  have v : bill A 2 ≤ bill A 0 := ll (bill_le _ 1) u
  have g : (band A 0).sq + variance A 1 = variance A 0 := band_sq A 0
  have h : (band A 1).sq + variance A 2 = variance A 1 := band_sq A 1
  have w := add_bound a (add_bound (add_bound (mul_lle 10 b) (mul_lle 5 e))
    (mul_lle 16 (add_bound u v)))
  have z := add_bound w (zle (16*(bill A (S c.width)+bill A (S (S c.width)))))
  apply pad _ _ _ z
  grind only

theorem uniform_gap (A : Weight c) (z : 0 < m) :
    2*m*inner A A ≤ 2*(mass c A.val*mass c A.val) + 47*m*taxes A (system M) := by
  have h := ends A
  unfold bill at h
  rw [at_root,terminal _ (refl _),initial] at h
  apply dropL z
  apply pad _ _ _ h
  grind only

end PrefixGap

end Directed
