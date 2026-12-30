import SharpActualEMDepthBase
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 25000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}

/-- Pushing a common trial value preserves agreement on an internal
prefix. The same bound from the rooted code works for all trials. -/
theorem sharp_actual_em_instance_prefix (G : SharpEMDecoder V) {d : V.obj}
    (dc : V.mem d G.C) :
    ∃ n, V.mem n V.omega ∧ ∀ A W D F T g h,
      sharpEMTicketFrame V A W D F T → V.Map g V.omega W → V.Map h V.omega W →
      (∀ k, V.mem k n → V.app g k = V.app h k) →
      ∀ y, V.mem y W → (sharpEMInst V W T d g y ↔ sharpEMInst V W T d h y) := by
  obtain ⟨n,nw,read⟩ := sharp_actual_em_internal_prefix_decoder G dc
  refine ⟨n,nw,?_⟩
  intro A W D F T g h frame gm hm same y yw
  obtain ⟨s,sm,gs⟩ := sharp_assignment_push_exists yw gm
  obtain ⟨t,tm,ht⟩ := sharp_assignment_push_exists yw hm
  have st (k : V.obj) (kn : V.mem k n) : V.app s k = V.app t k := by
    rcases V.pred k (V.omega_ord.1 _ nw _ kn) with rfl | ⟨l,lw,rfl⟩
    · rw [map_at sm gs.1,map_at tm ht.1]
    · have ln := (ord_mem V.omega_ord nw).1 _ kn l ((V.mem_succ _ _).mpr (.inr rfl))
      rw [map_at sm (gs.2 _ _ _ lw rfl (gm.2 _ lw).2),
        map_at tm (ht.2 _ _ _ lw rfl (hm.2 _ lw).2)]
      exact same l ln
  have agree := (read _ _ _ _ _ frame).2 s t sm tm st
  constructor
  · rintro ⟨u,um,gu,sat⟩
    exact ⟨t,tm,ht,agree.mp (sharp_assignment_push_unique gm um sm gu gs ▸ sat)⟩
  · rintro ⟨u,um,hu,sat⟩
    exact ⟨s,sm,gs,agree.mpr (sharp_assignment_push_unique hm um tm hu ht ▸ sat)⟩

/-- The least failed instance itself is preserved, including the
comparison with every competing failed instance in the same cut. -/
theorem sharp_actual_em_failure_prefix (G : SharpEMDecoder V) {d : V.obj}
    (dc : V.mem d G.C) :
    ∃ n, V.mem n V.omega ∧ ∀ A j W Q D F T g h,
      sharpEMCutFrame V A j W Q D F T → V.Map g V.omega W → V.Map h V.omega W →
      (∀ k, V.mem k n → V.app g k = V.app h k) →
      ∀ y, sharpEMLeastFailure V W Q T d g y ↔ sharpEMLeastFailure V W Q T d h y := by
  obtain ⟨n,nw,read⟩ := sharp_actual_em_instance_prefix G dc
  refine ⟨n,nw,?_⟩
  intro A j W Q D F T g h cut gm hm same y
  have agree := read _ _ _ _ _ _ _ cut.2 gm hm same
  unfold sharpEMLeastFailure
  refine and_congr_right fun yw => and_congr (not_congr (agree _ yw)) ?_
  exact forall_congr' fun z => imp_congr_right fun zw =>
    imp_congr (not_congr (agree z zw)) Iff.rfl

variable {A i j K O C E S W Q D F T d a y : V.obj}

/-- Replace the assignment by one from a strictly earlier level of the
same history while keeping the selector value in the larger cut. -/
theorem sharp_actual_em_failure_shrink (G : SharpEMDecoder V)
    (f : sharpEMCutFrame V A i K O C E S) (g : sharpEMCutFrame V A j W Q D F T)
    (ij : V.mem i j) (lim : ¬ ∃ z, V.mem z i ∧ i = V.succ z)
    (dc : V.mem d G.C) (gm : V.Map a V.omega K)
    (fail : sharpEMLeastFailure V W Q T d a y) :
    ∃ b X h, V.mem b i ∧ relativeLast V (sharpMarkedDefBase V A) b X ∧
      V.Map h V.omega X ∧ sharpEMLeastFailure V W Q T d h y := by
  obtain ⟨n,nw,read⟩ := sharp_actual_em_failure_prefix G dc
  obtain ⟨b,X,h,bi,level,hm,same⟩ := sharp_actual_em_internal_assignment_bound
    f.1.1 lim (sharp_actual_em_order_last f.1.2) gm nw
  have xk := (sharp_actual_em_canonical_initial f.1.1 f.1.2 (ord_mem f.1.1 bi)
    (.inr bi) level).1
  have kw := sharp_actual_em_cut_sub f g ij
  have hw := sharp_em_map_widen hm (fun x xx => kw x (xk x xx))
  exact ⟨b,X,h,bi,level,hm,(read _ _ _ _ _ _ _ _ _ g (sharp_em_map_widen gm kw) hw same y).mp fail⟩

end IU13B2.Dyadic.InternalTree.Loom
