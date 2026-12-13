module

public import Minkowski50.Profiles

@[expose] public section

/- Generated arithmetic certificate. All proof decisions check by kernel reduction. -/
namespace Inhomogeneous.Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 0
set_option linter.style.longLine false
def card46 : Card := ⟨746,2786,3447,493371,[⟨746,781,143019,40011752,44596707,1008930,564,[⟨45,1562001,0⟩]⟩,
  ⟨781,1026,235299,44596707,71881494,1009958,591,[⟨2,2052001,152041⟩,⟨45,1270749,24552⟩]⟩,
  ⟨1026,1291,493371,71881494,94856431,1016100,781,[⟨4,2582001,378611⟩,⟨45,1208904,269943⟩]⟩,
  ⟨1291,2046,493371,94856431,140903386,1021301,988,[⟨7,4092001,630562⟩,⟨45,1192594,450762⟩]⟩,
  ⟨2046,2786,493371,140903386,171775407,1031806,1583,[⟨42,5572001,808970⟩,⟨45,1040758,591680⟩]⟩]⟩
theorem card46_ok : Card.ok 46 profiles card46 = true := by decide +kernel
end Inhomogeneous.Cert
