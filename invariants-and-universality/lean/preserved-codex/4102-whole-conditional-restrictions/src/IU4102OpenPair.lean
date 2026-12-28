import IU4102TypedReprefix
import IU4102EqualAtLimit
import IU4102JointLiftTests
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

structure OpenPair (w I z o N X V₀ V₁ : V) : Prop where
  graphs : RawChart w X V₀ V₁
  keep : ∀ s Y Z r Y' Z' d, val V₀ s Y → val V₁ s Z → val V₀ r Y' → val V₁ r Z' →
    d ∈ w → SameWord s r d → Near w I z o N d Y Y' ∧ Near w I z o N d Z Z'
  reopen : ∀ s Y Z r Y' Z' d, val V₀ s Y → val V₁ s Z → val V₀ r Y' → val V₁ r Z' →
    d ∈ w → Near w I z o N d Y Y' → Near w I z o N d Z Z' →
    ∃ t, maps t w w ∧ SameWord s t d ∧ val V₀ t Y' ∧ val V₁ t Z'

end IU4102.Native
