import SharpActualEMGuardTransfer
import SharpActualEMPolarInst
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 27000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A i j K W O Q C D E F S T d a y : V.obj}

/-- Agreement at a true cut includes the original pushed instance
with the very same trial, body and parameters. -/
theorem sharp_actual_em_escape_instance (G : SharpEMDecoder V)
    (f : sharpEMCutFrame V A i K O C E S) (g : sharpEMCutFrame V A j W Q D F T)
    (ij : V.mem i j) (cl : sharpEMNegativeClosed G K W Q T)
    (dc : V.mem d G.C) (am : V.Map a V.omega K) (yk : V.mem y K) :
    sharpEMInst V K S d a y ↔ sharpEMInst V W T d a y := by
  have kw := sharp_actual_em_cut_sub f g ij
  obtain ⟨s,sm,as'⟩ := sharp_assignment_push_exists yk am
  have sw := sharp_em_map_widen sm kw
  have eq := (sharp_actual_em_negative_closed_iff G f g ij).mp cl d s
    ((sharp_actual_em_internal_frame_codes G f.2).symm ▸ dc)
    ((sharp_actual_em_cut_stock f _).mpr sm)
  constructor
  · rintro ⟨u,um,au,yes⟩
    exact ⟨_,sw,as',eq.mp (sharp_assignment_push_unique am um sm au as' ▸ yes)⟩
  rintro ⟨u,um,au,yes⟩
  exact ⟨_,sm,as',eq.mpr (sharp_assignment_push_unique (sharp_em_map_widen am kw) um sw au as' ▸ yes)⟩

/-- If a least failure escapes, no trial in the smaller carrier fails. -/
theorem sharp_actual_em_all_inside (f : sharpEMCutFrame V A i K O C E S)
    (g : sharpEMCutFrame V A j W Q D F T) (ij : V.mem i j)
    (fail : sharpEMLeastFailure V W Q T d a y) (out : ¬ V.mem y K) :
    ∀ x, V.mem x K → sharpEMInst V W T d a x := by
  obtain ⟨kw,_,less⟩ := sharp_actual_em_canonical_prior f.1.1 g.1.1
    ((V.mem_succ _ _).mpr (.inl ij)) f.1.2 g.1.2
  intro x xk
  apply Classical.byContradiction
  intro no
  rcases fail.2.2 x (kw _ xk) no with e|yx
  · exact out (e.symm ▸ xk)
  obtain ⟨_,_,hist,rfl,rfl,_⟩ := g.1.2
  exact (sharp_actual_em_ticket_cap_minima g.1.1 hist).1 _ _ fail.1 (kw _ xk)
    yx (less _ _ xk fail.1 out)
end IU13B2.Dyadic.InternalTree.Loom
