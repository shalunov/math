import RR.ModelGridRecovery
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
open Consumer Chart
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500

/-- The tape and its exceptional set precede the representative and the
recovered record. The positive event can be at any internal level. -/
theorem extraction : Extraction.{u} := by
  intro M ad _ b
  obtain ⟨W,h⟩ := Cubical.random_tape ad b
  obtain ⟨U,c,D,t,d,j,k,_⟩ := Energy.law_extraction ad b W
  exact ⟨name (law b U) (reader M),D,t,d,j,k,
    fun G E R f e _ u s => h U c G E R f e u s⟩

end RR.Internal
