import Directed.ShearTape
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

theorem sub_eq (a : d ≤ j) : d + IU823FO.cut j d = j := by
  obtain ⟨k,rfl⟩ := apart a
  rw [cut_plus]
  rfl

theorem free_bit (h : ¬trig d r j) (x : Real M) :
    bit (shear d r x) j = bit x j := by
  rw [shear_bit,control,ite_eq_right h]
  rcases alternatives x j with a|a <;> simp [a,IU823FO.bx,unit_ne]

theorem cut_free (u : 0 < d) (v : d < 3) (a : trig d r j) :
    ¬trig d r (IU823FO.cut j d) := by
  have h := separates u v (IU823FO.cut j d)
  rw [sub_eq a.1,a.2] at h
  exact fun p => h p.2.symm

theorem shear_twice (u : 0 < d) (v : d < 3) (r : N M) (x : Real M) :
    shear d r (shear d r x) = x := by
  apply Real.by_bit
  intro j
  have e : control d r (shear d r x) j = control d r x j := by
    unfold control
    split
    · exact free_bit (cut_free u v ‹_›) x
    rfl
  rw [shear_bit,e,shear_bit,bxlaw,bit_bool]

theorem shear_near (r d : N M) (h : Agree X Y n) : Agree (shear d r X) (shear d r Y) n := by
  intro j l
  rw [shear_bit,shear_bit,h _ l,control,control]
  split
  · rename_i a
    have e := sub_eq a.1
    have t : IU823FO.cut j d ≤ j := ll (leP _ _) (Or.inl ((comm _ _).trans e))
    rw [h _ (llt t l)]
  rfl

def mirror (u : 0 < d) (v : d < 3) (r : N M) : Mirror M where
  run := shear d r
  read := shearD d r
  twice := shear_twice u v r
  near _ _ _ := shear_near r d

theorem shear_tip (h : trig d r i) (u : 0 < d) (v : d < 3) (x : Real M) :
    shear d r (flip i x) = flip i (shear d r x) := by
  apply Real.by_bit
  intro j
  have e : control d r (flip i x) j = control d r x j := by
    unfold control
    split
    · rename_i a
      rw [flip_bit,ite_eq_right (show IU823FO.cut j d ≠ i from fun g =>
        cut_free u v a (g.symm ▸ h))]
    rfl
  rw [shear_bit,e,flip_bit,flip_bit,shear_bit]
  split
  · unfold control
    split
    · rcases alternatives x j with a|a <;> rcases alternatives x (IU823FO.cut j d) with b|b <;>
        simp [a,b,IU823FO.bx,other,unit_ne]
    rcases alternatives x j with a|a <;> simp [a,IU823FO.bx,other,unit_ne]
  rfl

end PrefixGap

end Directed
