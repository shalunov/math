import Directed.CheckedIndex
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


namespace Product
variable {π u v x₀ y₀ r₀ : Fn M} {r : N M}
set_option maxHeartbeats 1400000

variable {g : Arithmetic M} {D₀ : Design M}

variable {L : Real M → Fn M} {T₀ : Fn M → Fn M}

variable {h₀ p₀ a₀ b₀ c₀ : N M}

open RR.Internal.Cubical
open FirstJump.Scalar.Internal (NonDyadic random_nondyadic rankPC)

open IU8114.Finite RR.Internal.Representation
variable {p₁ q₁ l₁ : Fn M} {e₁ e₂ e₃ : N M}

variable {I : Type u} {t₀ : I → Real M} {u₁ v₁ w₁ z₁ : I → Fn M}
variable {Y₀ X₀ : I → Real M}

variable {P₁ Q₁ : I → N M → Prop}

namespace SI

theorem phaseAt (a : SI t₀ u₁) : SI t₀ (fun x i => phase (u₁ x i)) :=
  ((stable compDiv).ap a).right

theorem questionAt (v : Effective π) (a : SI t₀ u₁) (b : SI t₀ v₁) :
    SI t₀ (fun x i => question π (u₁ x) (v₁ x i)) :=
  let r := b.left.left
  let p := b.left.right
  let h := a.ap r.left
  let d := r.left.right.ifz h (((stable compDiv).ap h).left)
  let z := (stable v).ap (r.pair (a.ap ((r.pair p.left).pair (num 0))))
  b.right.ifz ((r.right.le (num 1)).choose
    ((z.eq p.right).choose (num 1) (num 0))
    ((d.eq p).choose (num 1) (num 0))) (a.ap b).phaseAt

theorem toName (v : Effective π) (a : SI t₀ u₁) :
    SI t₀ (fun x => bit (name π (u₁ x))) :=
  (questionAt v a idn).congr (fun x i => (name_bit v (a.1 x).1 i).symm)

theorem fromName (v : Effective π) (a : ∀ x, Inside (u₁ x))
    (h : SI t₀ (fun x => bit (name π (u₁ x)))) : SI t₀ u₁ := by
  let E := fun x i z => bit (name π (u₁ x)) (bank i z) = 1
  have c : SC t₀ (fun x i => E x (lo i) (hi i)) :=
    (h.ap (((idn.left.pair (num (S 1))).pair idn.right).pair (num 0))).eq (num 1)
  have v₀ (x : I) (i z : N M) : E x i z ↔ data i (u₁ x i) = z := by
    simp only [E,name_bit v (a x),question_saved]
    split
    · rename_i d;exact iff_of_true rfl d
    rename_i d
    exact iff_of_false (Ne.symm nz) d
  obtain ⟨f,u,p⟩ := c.select (E:=E) (fun x i => ⟨_,(v₀ x i _).mpr rfl⟩)
  have d : SI t₀ (fun x i => data i (u₁ x i)) :=
    u.congr fun x i => ((v₀ x i _).mp (p x i)).symm
  have j : SI t₀ (fun x i => fuse (data i (u₁ x i)) (bit (name π (u₁ x)) i)) :=
    h.ifz (d.add d) (d.add d).succ
  apply (idn.right.ifz d j).congr
  intro x i
  unfold data
  split
  · rfl
  next l =>
    rw [name_bit v (a x)]
    simp only [question,ite_eq_right l,fuse_parts]

end SI

end Product

end Directed
