import AlgebraAPI1645
import Test1645
import WeakUpper1645

/-! Embedding and projecting the two ordinal carriers in the Boolean
extension, and gluing names on complementary conditions. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1645
open Cardinal IU1631 IU1632
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {a κ : Cardinal.{u}}

structure Pad (B : Type u) [CompleteBooleanAlgebra B] (a κ : Cardinal.{u}) where
  E : Val B a → Val B κ
  D : Val B κ → Val B a
  ED : ∀ x, D (E x) = x
  E_agree : ∀ x y, (E x).agree (E y) = x.agree y
  D_agree : ∀ x y, x.agree y ≤ (D x).agree (D y)

namespace Pad

def cut (p : B) (x y : Val B κ) : Val B κ :=
  (Test.switch p).mix (fun i => if i.down then x else y)

theorem cut_on (p : B) (x y : Val B κ) : p ≤ (cut p x y).agree x :=
  (Test.switch p).mix_at (fun i => if i.down then x else y) ⟨true⟩

theorem cut_off (p : B) (x y : Val B κ) : pᶜ ≤ (cut p x y).agree y :=
  (Test.switch p).mix_at (fun i => if i.down then x else y) ⟨false⟩

theorem split {q b : B} (p : B) (h : q ⊓ p ≤ b) (g : q ⊓ pᶜ ≤ b) : q ≤ b := by
  exact (sup_inf_inf_compl (x := q) (y := p)).ge.trans (sup_le h g)

end Pad
end IU1645
end
