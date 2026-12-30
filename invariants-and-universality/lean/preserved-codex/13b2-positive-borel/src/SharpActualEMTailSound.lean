import SharpActualEMTailTest
import SharpActualEMFrameGoodAt
import SharpActualEMPoint
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 19000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {B : V.obj} {J : V.obj → Prop}

theorem sharp_actual_em_tail_sound (h : sharpEMTailTest V B J) : groundGood V B J := by
  obtain ⟨⟨γ,og,bg,ord⟩,blocks,compat,tuples⟩ := h
  refine sharp_actual_em_receiver_chain og bg (fun _ hi => (ord _ hi).1)
    (fun _ hi => (ord _ hi).2.1) blocks (fun _ hi => (ord _ hi).2.2) ?_ ?_
  · intro i j U W hi hj ij lu lw
    obtain ⟨O,C,E,S,f,env⟩ := sharp_actual_em_cut_frame (ord _ hi).1 lu
    obtain ⟨R,D,F,T,g,_⟩ := sharp_actual_em_cut_frame (ord _ hj).1 lw
    have sub := (sharp_actual_em_canonical_prior f.1.1 g.1.1
      ((V.mem_succ _ _).mpr (.inl ij)) f.1.2 g.1.2).1
    have agree := compat i j hi hj ij U O C E S W R D F T f g
    exact (sharp_actual_em_pairwise_elementary sub f.2 g.2
      (fun c a cc am => agree c a cc ((env a).mpr am))).2
  · intro j W hj lw
    obtain ⟨oj,gj,_⟩ := ord j hj
    obtain ⟨tr,bw,sub,_⟩ := sharp_actual_em_history_mark bg oj gj lw
    obtain ⟨R,D,F,T,g,_⟩ := sharp_actual_em_cut_frame oj lw
    exact sharp_actual_em_frame_good_at g.2 bw (fun _ hi => sub _ hi.2)
      (fun _ hi => tr _ (sub _ hi.2)) (tuples _ hj _ _ _ _ _ g)
