import SliceBridge
import IU881Omit
namespace IU872.ZF.To823
open IU823FO IU881 IU881.Freeze
universe u
variable {X : Type u} {E : X → X → Prop} (z : ZFAD E)
set_option maxHeartbeats 2000000
theorem marked_failsSlice {D q L : X} (obj : z.model.Degrees D q L)
    (bad : z.model.MarkGap D q L) : IU881.Freeze.failsSlice (face z) := by
  obtain ⟨b,K,m,diff,miss⟩ := marked_relabel z obj bad
  refine ⟨b,K,m,?_,miss⟩
  intro t h
  obtain ⟨y,ne,e⟩ := IU881.Freeze.realize ((diff t).inter h)
  exact ne e
end IU872.ZF.To823
