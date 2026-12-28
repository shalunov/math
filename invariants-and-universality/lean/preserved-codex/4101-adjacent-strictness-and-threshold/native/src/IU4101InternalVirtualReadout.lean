import IU4101InternalDiagonal
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101InternalDiagonal
open IU4102 IU4103 IU4103.Form
universe u
variable {V : Type u} [Membership V V]

theorem no_power_decoded_readout (H : ZF V) {a : V} {R : V → V → Prop}
    (p : F) (s : Nat → V)
    (pair_code : ∀ x q : V, sat p (push q (push x s)) ↔ ∃ y, pair q x y ∧ R x y)
    (total : ∀ x, sub x a → ∃ y, R x y)
    (typed : ∀ x y, sub x a → R x y → y ∈ a)
    (coherent : ∀ x y z, sub x a → R x y → R x z → y = z)
    (separates : ∀ x x' y, sub x a → sub x' a → R x y → R x' y → x = x') : False := by
  obtain ⟨P,hP⟩ := H.2.2.2.2.2.1 a
  obtain ⟨g,hg,read⟩ := makeGraph (A := fun x => sub x a) (B := el a)
    H ⟨P,hP⟩ R p s pair_code typed (by
      intro x hx
      obtain ⟨y,hy⟩ := total x hx
      exact ⟨y,fun z => ⟨fun hz => coherent x z y hx hz hy,fun e => e.symm ▸ hy⟩⟩)
  refine no_power_embedding H a ⟨g,hg,?_⟩
  intro x x' y a' b'
  obtain ⟨sx,rx⟩ := (read x y).mp a'
  obtain ⟨sx',rx'⟩ := (read x' y).mp b'
  exact separates x x' y sx sx' rx rx'

end IU4101InternalDiagonal
