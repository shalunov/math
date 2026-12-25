import IU1581ActualFreeArm
import IU1581ActualPathUpper

set_option autoImplicit false

open scoped Cardinal

noncomputable section

namespace InvariantsUniversality.LastLayer1581

open IU.Root IU.Root.Packing IU.Root.Ch17.JointGroups

universe u

def actualFreeInternalNumber (r : ℕ) (exactClass : Bool) (a b : Cardinal.{u}) : Cardinal.{u} :=
  sInf {q | actualFreeInternalCover r exactClass a b q}

def actualFreeExternalNumber (r : ℕ) (exactClass : Bool) (a b : Cardinal.{u}) : Cardinal.{u} :=
  sInf {q | actualFreeExternalCover r exactClass a b q}

theorem printed_1581_exact_last_layer_width {r : ℕ} (hr2 : 2 ≤ r)
    {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hab : a ≤ b) (hpow : b ^ ℵ₀ = b)
    (exactClass : Bool) :
    let hr : 0 < r := by omega
    (actualFreeExternalNumber r exactClass a b = WeakArrayNumber r a b ∧
      actualFreeInternalNumber r exactClass a b = WeakArrayNumber r a b) ∧
    (actualPathExternalNumber hr exactClass a b = WeakArrayNumber r a b ∧
      actualPathInternalNumber hr exactClass a b = WeakArrayNumber r a b) := by
  exact ⟨printed_1581_exact_free_arm_width hr2 ha hab hpow exactClass,
    printed_1581_exact_path_arm_width hr2 ha hab hpow exactClass⟩

#check weakCover_gives_actualPathInternal
#check printed_1581_exact_last_layer_width
#print axioms printed_1581_exact_last_layer_width

end InvariantsUniversality.LastLayer1581
end
