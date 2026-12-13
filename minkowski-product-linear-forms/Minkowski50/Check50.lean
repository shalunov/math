module

public import Minkowski50.Profiles

@[expose] public section

/- Generated arithmetic certificate. All proof decisions check by kernel reduction. -/
namespace Inhomogeneous.Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 0
set_option linter.style.longLine false
def card50 : Card := ⟨1000,2931,3691,2000,[⟨1000,2011,2000,69314720,139177931,1014245,760,[⟨3,4022002,495790⟩,⟨49,1416156,127588⟩]⟩,
  ⟨2011,2931,2000,139177931,176849086,1028809,1551,[⟨43,5862001,752460⟩,⟨49,1041013,142149⟩]⟩]⟩
theorem card50_ok : Card.ok 50 profiles card50 = true := by decide +kernel
end Inhomogeneous.Cert
