import Directed.ShearMirror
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

theorem shear_moves (u : 0 < d) (v : d < 3) (t : i = d+k) :
    Moves (mirror u v (residue i)) i k := by
  have n : k < i := by
    rw [t,←plus_eq,comm]
    simpa only [p0] using strictR k u
  have a : trig d (residue i) i := ⟨ll (leP d k) (Or.inl t.symm),rfl⟩
  have b : IU823FO.cut i d = k := by rw [t];exact cut_plus _ _
  constructor
  · intro x y h j l
    change bit (shear _ _ _) _ = bit (shear _ _ _) _
    rw [shear_bit,shear_bit,h _ (le_of_lt (tll n l)),control,control]
    split
    · rename_i p
      have z : k ≤ IU823FO.cut j d := by
        apply Energy.strip (d:=d)
        exact ll (.inl t.symm) (ll l (.inl (sub_eq p.1).symm))
      rw [h _ z]
    rfl
  intro x j l
  change bit (shear _ _ _) _ = bit (flip _ (shear _ _ _)) _
  rw [shear_bit,flip_bit,ite_eq_right (Ne.symm (ne_of_lt (tll n l))),flip_bit,shear_bit]
  by_cases e : j = i
  · subst j
    rw [ite_eq_left rfl,control,control,ite_eq_left a,ite_eq_left a,b,flip_bit,ite_eq_left rfl]
    rcases alternatives x i with l|l <;> rcases alternatives x k with s|s <;>
      simp [l,s,IU823FO.bx,other,unit_ne]
  rw [ite_eq_right e,control,control]
  split
  · rename_i t₁
    have g : IU823FO.cut j d ≠ k :=
      fun y => e ((sub_eq t₁.1).symm.trans ((congrArg (fun x => d+x) y).trans t.symm))
    rw [flip_bit,ite_eq_right g]
  rfl

theorem shear_skip (t : residue (d+i) ≠ r) (v : i < j) (x : Real M) :
    bit (shear d r (flip i x)) j = bit (shear d r x) j := by
  rw [shear_bit,shear_bit,flip_bit,ite_eq_right (Ne.symm (ne_of_lt v)),control,control]
  split
  · rename_i a
    have z : IU823FO.cut j d ≠ i := by
      intro e
      have b := sub_eq a.1
      rw [e] at b
      exact t (b.symm ▸ a.2)
    rw [flip_bit,ite_eq_right z]
  rfl

theorem flip_orth (p : ∀ x, U₁.pos.val x + U₁.pos.val (flip i x) =
    U₁.neg.val x + U₁.neg.val (flip i x))
    (h : ∀ x, V₁.pos.val (flip i x) = V₁.pos.val x)
    (t : ∀ x, V₁.neg.val (flip i x) = V₁.neg.val x) :
    Wave.cross U₁ V₁ = Wave.cross U₁ V₁.swap := by
  have eq (A : Weight c) (v : ∀ x, A.val (flip i x) = A.val x) :
      inner U₁.pos A = inner U₁.neg A :=
    Energy.dot_eq c U₁.pos.read U₁.pos.win U₁.neg.read U₁.neg.win A.read A.win i v p
  simp only [Wave.cross,swap,eq _ h,eq _ t]
  exact comm _ _
end PrefixGap

end Directed
