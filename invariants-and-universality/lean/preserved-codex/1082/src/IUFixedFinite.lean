import IUFixedValuation
import IUFixedTraces
import IUFixedSquare
import IUFixedStreams
import IUFixedPool

/-!
# The extension operations for the source decoder
-/

set_option autoImplicit false
noncomputable section
namespace IU1082.Conventional
open IUActualGroundForcing IUActualGroundForcing.Membership ZFSet

theorem finite_of_sentences {M : ZFSet.{0}} (P : InternalForcing M) (hM : ModelsGround M)
    (ht : ∀ s ∈ tableSentences, s.Realize M [])
    (hn : ∀ s ∈ nameSentences, s.Realize M [])
    (hp : ∀ s ∈ powerSentences, s.Realize M [])
    (hm : ∀ s ∈ moveSentences, s.Realize M [])
    (ha : ∀ s ∈ poolSentences, s.Realize M [])
    (hw : ZFSet.omega ∈ M) {G : Set P.Conditions} (hG : Generic P G) :
    FiniteFragment (extension P G) := by
  have B := extension_bounded P hM ht hw hG hn hp
  obtain ⟨T,hT,eq⟩ := addTable P hM ha hw
  have H : ∃ T ∈ extension P G, ∀ i j k,
      pair (pair (nat i) (nat j)) (nat k) ∈ T ↔ i + j = k :=
    ⟨T,ground_subset_extension P (hM.checkFragment P) hG hT,eq⟩
  exact {
    base := B.toGroundBase
    traces := traces_of_bounded B (extension_cover P hM ht hG hm)
    prepend := prepend_of_bounded B
    zeros := zeros_of_bounded B
    drop := drop_of_bounded B H
    comp := comp_of_bounded B
    branch := branch_of_bounded B H
    test := test_of_bounded B
    cylinder := cylinder_of_bounded B
    inverseImage := inverseImage_of_bounded B
    constant := constant_of_bounded B
    choose := choose_of_bounded B
    recursion := recursion_of_bounded B }

end IU1082.Conventional
