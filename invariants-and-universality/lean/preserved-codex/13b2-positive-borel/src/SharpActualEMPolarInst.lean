import SharpActualEMPolar
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 22000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A i j K O C E S W Q D F T d a y : V.obj}

/-- The push at an old value is the same internal map in both cuts. -/
theorem sharp_actual_em_universal_inst (G : SharpEMDecoder V)
    (f : sharpEMCutFrame V A i K O C E S) (g : sharpEMCutFrame V A j W Q D F T)
    (ij : V.mem i j) (pos : sharpEMUniversal G d) (am : V.Map a V.omega K)
    (yk : V.mem y K) (sat : sharpEMInst V W T d a y) : sharpEMInst V K S d a y := by
  have kw := sharp_actual_em_cut_sub f g ij
  obtain ⟨u,um,au⟩ := sharp_assignment_push_exists yk am
  obtain ⟨v,vm,av,t⟩ := sat
  have eq := sharp_assignment_push_unique (sharp_em_map_widen am kw) vm
    (sharp_em_map_widen um kw) av au
  exact ⟨u,um,au,sharp_actual_em_universal G f g ij pos um (eq ▸ t)⟩

theorem sharp_actual_em_existential_inst (G : SharpEMDecoder V)
    (f : sharpEMCutFrame V A i K O C E S) (g : sharpEMCutFrame V A j W Q D F T)
    (ij : V.mem i j) (neg : sharpEMExistential G d) (am : V.Map a V.omega K)
    (yk : V.mem y K) (sat : sharpEMInst V K S d a y) : sharpEMInst V W T d a y := by
  have kw := sharp_actual_em_cut_sub f g ij
  obtain ⟨u,um,au⟩ := sharp_assignment_push_exists yk am
  obtain ⟨v,vm,av,s⟩ := sat
  have eq := sharp_assignment_push_unique am vm um av au
  exact ⟨u,sharp_em_map_widen um kw,au,sharp_actual_em_existential G f g ij neg um (eq ▸ s)⟩

end IU13B2.Dyadic.InternalTree.Loom
