module

public import Minkowski50.Profiles

@[expose] public section

/- Generated arithmetic certificate. All proof decisions check by kernel reduction. -/
namespace Inhomogeneous.Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 0
set_option linter.style.longLine false
def card47 : Card := ⟨746,2820,3508,386414,[⟨746,1026,143019,40011752,71881494,1008735,564,[⟨1,2052001,106060⟩,⟨46,1432482,0⟩]⟩,
  ⟨1026,1495,386414,71881494,109527340,1015748,781,[⟨4,2990001,417594⟩,⟨46,1244901,235299⟩]⟩,
  ⟨1495,2820,386414,109527340,172988408,1024095,1148,[⟨9,5640001,796537⟩,⟨45,1188854,540419⟩,⟨46,1038324,493371⟩]⟩]⟩
theorem card47_ok : Card.ok 47 profiles card47 = true := by decide +kernel
end Inhomogeneous.Cert
