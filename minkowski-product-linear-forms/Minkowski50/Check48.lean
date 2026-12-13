module

public import Minkowski50.Profiles

@[expose] public section

/- Generated arithmetic certificate. All proof decisions check by kernel reduction. -/
namespace Inhomogeneous.Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 0
set_option linter.style.longLine false
def card48 : Card := ⟨746,2860,3569,268836,[⟨746,963,143019,40011752,65544533,1008548,564,[⟨1,1926001,74424⟩,⟨47,1387806,0⟩]⟩,
  ⟨963,1340,143019,65544533,98581681,1014042,732,[⟨4,2680001,263498⟩,⟨47,1217944,0⟩]⟩,
  ⟨1340,2860,268836,98581681,174396882,1021195,1026,[⟨7,5720001,783887⟩,⟨46,1243584,466763⟩,⟨47,1037804,386414⟩]⟩]⟩
theorem card48_ok : Card.ok 48 profiles card48 = true := by decide +kernel
end Inhomogeneous.Cert
