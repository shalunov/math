import SharpActualEMProfile
import SharpActualEMProfileCopy
import SharpActualEMFailurePrefix
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 25000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A i j K O C E S W Q D F T d a x : V.obj}

/-- A least failure for a quantifier-free body already lies in the smaller
limit level. An outside failure would have a copy with the same profile
over the reading prefix, strictly earlier in the canonical order. -/
theorem sharp_actual_em_quantifier_return (G : SharpEMDecoder V)
    (f : sharpEMCutFrame V A i K O C E S) (g : sharpEMCutFrame V A j W Q D F T)
    (ij : V.mem i j) (lim : ¬ ∃ z, V.mem z i ∧ i = V.succ z) (ak : V.mem A K)
    (dc : V.mem d G.C) (qf : sharpEMNoQuantifier V G.C G.Fl G.Fr G.Bdy d)
    (gm : V.Map a V.omega K) (fail : sharpEMLeastFailure V W Q T d a x) :
    V.mem x K := by
  apply Classical.byContradiction
  intro outside
  obtain ⟨kw,_,prior⟩ := sharp_actual_em_canonical_prior f.1.1 g.1.1
    ((V.mem_succ _ _).mpr (.inl ij)) f.1.2 g.1.2
  obtain ⟨H,hist,last⟩ := sharp_actual_em_order_last f.1.2
  have tr := (sharp_actual_em_history_stages f.1.1 hist i
    ((V.mem_succ _ _).mpr (.inr rfl)) K last).1
  obtain ⟨n,nw,read⟩ := sharp_actual_em_failure_prefix G dc
  obtain ⟨h,y,hm,same,yk,_,ay,profile⟩ := sharp_actual_em_profile_copy f lim ak gm nw x
  have hw := sharp_em_map_widen hm kw
  have least := (read _ _ _ _ _ _ _ _ _ g (sharp_em_map_widen gm kw) hw same x).mp fail
  have agree : sharpEMInst V W T d h x ↔ sharpEMInst V W T d h y := by
    refine sharp_actual_em_profile_inst G g.2 qf hw least.1 (kw _ yk)
      (fun xa => outside (tr _ ak _ xa)) ay ?_
    intro k kω
    obtain ⟨ne,ny,eq⟩ := profile _ kω
    have vk := (hm.2 _ kω).1
    exact ⟨fun e => outside (e.symm ▸ vk),ne,fun xv => outside (tr _ vk _ xv),ny,eq⟩
  rcases least.2.2 y (kw _ yk) (fun yes => least.2.1 (agree.mpr yes)) with eq|xy
  · exact outside (eq.symm ▸ yk)
  · have wo := (sharp_actual_em_canonical_initial g.1.1 g.1.2 g.1.1
      (.inl rfl) (sharp_actual_em_order_last g.1.2)).2.1
    exact wo.1 _ _ (kw _ yk) least.1 (prior _ _ yk least.1 outside) xy

end IU13B2.Dyadic.InternalTree.Loom
