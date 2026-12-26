import IU892BothArms
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
noncomputable section
namespace IU892Transfer
open IU.SmallTests IU.SmallTests.DMeasure
open IU823FO (N S plus)
universe u
variable {X : Type u} [L.Structure X] {w c mu f g F G a b d v x y z i j k m n t s u' H U V R T : X}
variable (Z : ZF X) (hw : Omega w) (hc : CantorSpace c w) (hm : Probability mu c w)
local notation "B" => native Z hw

/-- Choosing small tests, inv:l:small, both clauses. The quantified
model and the exact statement are those of IU892MStatement. -/
theorem printed_choosing_small_tests_8_9_2 (M : Type u) [L.Structure M] :
    ChoosingSmallTests M := by
  intro zf ω omega det C len P space prod target cantor pref dom pairs total thin
  exact ⟨first_arm zf omega cantor det pref dom pairs total thin,
    second_arm zf omega cantor det pref dom pairs total thin⟩

/-- Realization of the retained membership-language sentence witness
for this structure, with full ZF schemas in the metatheoretic context. -/
theorem printed_sentence (M : Type u) [L.Structure M] (zf : ZF M) :
    (Classical.choose (formula_for_claim M)).Realize M :=
  (Classical.choose_spec (formula_for_claim M)).mpr (printed_choosing_small_tests_8_9_2 M zf)

#check printed_choosing_small_tests_8_9_2
#check printed_sentence
#print axioms printed_choosing_small_tests_8_9_2
#print axioms printed_sentence
#print IU.SmallTests.ChoosingSmallTests
#print IU.SmallTests.InModel
#print IU.SmallTests.SmallTestsAt
#print IU.SmallTests.FirstArm
#print IU.SmallTests.SecondArm
#print IU.SmallTests.VerticalNull
#print IU.SmallTests.Avoids
#print IU.SmallTests.ManyThin
#print IU.SmallTests.Prefix
#print IU.SmallTests.Large
#print IU.SmallTests.AD
#print IU.SmallTests.ZF
end IU892Transfer
