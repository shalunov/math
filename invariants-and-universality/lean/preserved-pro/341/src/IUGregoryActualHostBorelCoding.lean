import IUGregoryFragmentRecords
import Mathlib.MeasureTheory.Constructions.Polish.Basic

universe x

namespace InvariantsUniversality.HomogeneousHost
open Set Function MeasureTheory
open InvariantsUniversality.GregoryFragment
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

/-- A fixed Borel presentation in the literal binary array space,
with a Borel inverse on its Borel image and a default outside it. -/
structure HostBorelCoding (X : Type x) [MeasurableSpace X] where
  code : X→ValueList
  embedding : MeasurableEmbedding code
  back : ValueList→X
  backBorel : Measurable back
  back_code : LeftInverse back code

def HostBorelCoding.make (X : Type x) [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X] :
    HostBorelCoding X := by
  let _ := upgradeStandardBorel X
  let q := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  let f := q.choose
  have mf := q.choose_spec.1
  have if' := q.choose_spec.2
  let code : X→ValueList := fun x _=>f x
  have m : Measurable code := measurable_pi_iff.mpr (fun _=>mf)
  have i : Injective code := fun _ _ h=>if' (congrFun h 0)
  let e := m.measurableEmbedding i
  exact ⟨code,e,e.invFun,e.measurable_invFun,e.leftInverse_invFun⟩

namespace HostBorelCoding
variable {X : Type x} [MeasurableSpace X] (C : HostBorelCoding X)

theorem code_image_borel {H : Set X} (h : MeasurableSet H) :
    MeasurableSet (C.code '' H) := C.embedding.measurableSet_image.mpr h

theorem back_image_mem {H : Set X} {q : ValueList} (h : q∈C.code '' H) :
    C.back q∈H := by
  obtain ⟨p,hp,rfl⟩:=h
  rw [C.back_code]
  exact hp

end HostBorelCoding
end
end InvariantsUniversality.HomogeneousHost
#print axioms InvariantsUniversality.HomogeneousHost.HostBorelCoding.make
