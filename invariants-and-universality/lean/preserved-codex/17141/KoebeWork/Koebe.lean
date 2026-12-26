import KoebeWork.Radii
import KoebeWork.Realize

namespace PlanarHost
universe u

/-- Circle packing for the original marked combinatorial sphere. -/
theorem koebe : Koebe.{u} := by
  intro V _ G a b c S
  let := Fintype.ofFinite V
  obtain ⟨P⟩ := S.packingData
  obtain ⟨r,hr⟩ := P.solveRadii
  obtain ⟨x,y,h₁,h₂,h₃⟩ := P.realize hr
  exact ⟨x,y,r,hr.1,h₁,h₂,h₃⟩

end PlanarHost
