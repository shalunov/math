import IU884Packed
import IU884Readout
import IU884Histories
import IU884Cover
import J821Paste

namespace InvariantsUniversality.Internal884
open ZF InvariantsUniversality.Internal884.Bind IU821FO
universe u

theorem Bind.selector (M : Type u) [lang.Structure M] [ZF M] : MeasureSelector M := by
  intro ad I a F f _ ha hF hf inj _
  obtain ⟨R,t,u,e⟩ := packed ha hF (f:=f) ⟨hf,inj⟩
  obtain ⟨G,C,B,g,s,h⟩ :=
    printed_local_selection_measure_821 (model M) (history_AD ad) R t u
  obtain ⟨codes,r⟩ := readout g
  obtain ⟨E,b,d,c⟩ := conull s
  refine ⟨G,codes,E,r,b,d,?_⟩
  intro z y hz k
  obtain ⟨p,q⟩ := r.1.typed k
  let x : Bitstream M := ⟨z,power_spec.mp p⟩
  let v : Bitstream M := ⟨y,q⟩
  exact (e x v).mp (h x v ((c x).mp hz) (edge_iff.mp k))

theorem printed_8_8_4 (M : Type u) [lang.Structure M] [ZF M] :
    InvariantsUniversality.Internal884.Whole M :=
  Pieces.whole_of_selector M (Bind.selector M)

end InvariantsUniversality.Internal884
