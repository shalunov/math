module

public import Minkowski50.Profiles

@[expose] public section

/- Generated arithmetic certificate. All proof decisions check by kernel reduction. -/
namespace Inhomogeneous.Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 0
set_option linter.style.longLine false
def card49 : Card := ⟨760,2893,3630,142149,[⟨760,981,142149,41871035,67396438,1008760,574,[⟨1,1962001,82855⟩,⟨48,1400716,0⟩]⟩,
  ⟨981,1741,142149,67396438,124760686,1014138,746,[⟨3,3482001,435188⟩,⟨48,1366022,143019⟩]⟩,
  ⟨1741,2893,142149,124760686,175544122,1026331,1340,[⟨42,5786001,768568⟩,⟨47,1041670,271419⟩,⟨48,1037250,268836⟩]⟩]⟩
theorem card49_ok : Card.ok 49 profiles card49 = true := by decide +kernel
end Inhomogeneous.Cert
