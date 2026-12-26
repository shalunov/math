import SINMergeAlloc16410

/-! Actual concatenation of the weighted words at their genuine summed
cost. Both original words, every level, each product and each assigned
numerator block are retained, on one model-internal concatenated order. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4400000

namespace IU16410.SINMetric
open ZFCModel
variable {M : ZFCModel.{0}}

def CostSum (M : ZFCModel.{0}) (a b c d e f : M.obj) : Prop :=
  ∃ L R T P, M.Product a d L ∧ M.Product c b R ∧ Tagged M L R T ∧
    M.Product b d P ∧ M.Equinum T e ∧ M.Equinum P f

theorem radius_sum_costSum (q r s : Radius M) (h : q.sum r s) :
    CostSum M q.num q.den r.num r.den s.num s.den := h

theorem weighted_word_sum (G : GroupCode M) {basis powers x y a b c d : M.obj}
    (wa : M.mem a M.omega) (wb : M.mem b M.omega) (wc : M.mem c M.omega) (wd : M.mem d M.omega)
    (bp : b ≠ M.empty) (dp : d ≠ M.empty)
    (X : WeightedWord M M.empty M.omega G.carrier G.mul G.id basis powers x a b)
    (Y : WeightedWord M M.empty M.omega G.carrier G.mul G.id basis powers y c d) :
    ∃ e f, M.mem e M.omega ∧ M.mem f M.omega ∧ f ≠ M.empty ∧ CostSum M a b c d e f ∧
      WeightedWord M M.empty M.omega G.carrier G.mul G.id basis powers (G.prod x y) e f := by
  obtain ⟨n,l,lv,al,hn,lm,vl,lx,el,pal⟩ := X
  obtain ⟨k,r,rv,ar,hk,rm,vr,ry,er,par⟩ := Y
  obtain ⟨offset,off⟩ := nat_offset_exists hn
  obtain ⟨p,pm⟩ := join_maps off hk lm rm
  obtain ⟨pv,vm⟩ := join_maps off hk vl vr
  have fx := (raw_word_value G hn lm).mp lx
  have fy := (raw_word_value G hk rm).mp ry
  have wω := (off.map.2 _ hk).1
  have fxgy := (raw_word_value G wω pm.map).mpr (joined_word_value G hn hk off pm fx fy)
  obtain ⟨L,hL⟩ := M.cartesian a d
  obtain ⟨R,hR⟩ := M.cartesian c b
  obtain ⟨T,⟨e,he,nrep⟩,hT⟩ := finite_tagged_sum
    (finite_radius_product wa wd hL) (finite_radius_product wc wb hR)
  obtain ⟨P,hP⟩ := M.cartesian b d
  obtain ⟨f,hf,drep⟩ := finite_radius_product wb wd hP
  have nonempty (u : M.obj) (q : u ≠ M.empty) : ∃ x, M.mem x u := by
    apply Classical.byContradiction
    intro h
    apply q
    exact M.laws.ext _ _ fun x => ⟨fun p => (h ⟨x,p⟩).elim,fun p => (M.laws.empty_spec _ p).elim⟩
  obtain ⟨u,hu⟩ := nonempty b bp
  obtain ⟨v,hv⟩ := nonempty d dp
  have hp0 := (hP (M.ordered u v)).mpr ⟨u,v,hu,hv,rfl⟩
  obtain ⟨numf,numM,numI,numO⟩ := nrep
  obtain ⟨denf,denM,denI,denO⟩ := drep
  have fn : f ≠ M.empty := nonempty_set (denM.2 _ hp0).1
  obtain ⟨A,alloc⟩ := merge_word_allocation hk off vm vl vr pal par hL hR hT hP numM numI numO
  -- The allocation above has denominator P; transport every exact
  -- cardinal equation to the chosen finite ordinal f.
  have alloc' : WordAllocation M powers pv (M.app offset k) e f A :=
    ⟨alloc.1,alloc.2.1,fun i w d ii iw wd => by
      obtain ⟨S,Z,hS,hZ,eZ⟩ := alloc.2.2 i w d ii iw wd
      exact ⟨S,Z,hS,hZ,equinum_transitive eZ ⟨denf,denM,denI,denO⟩⟩⟩
  refine ⟨e,f,he,hf,fn,⟨L,R,T,P,hL,hR,hT,hP,⟨numf,numM,numI,numO⟩,⟨denf,denM,denI,denO⟩⟩,
    M.app offset k,p,pv,A,wω,pm.map,vm.map,fxgy,?_ ,alloc'⟩
  intro i z j U hi iz ij jU
  rcases (nat_offset_partition off hk i).mp hi with inl|⟨q,qk,qi⟩
  · have le := (pm.left i inl).symm.trans (map_at pm.map iz)
    have lev := (vm.left i inl).symm.trans (map_at vm.map ij)
    exact el i z j U inl (le ▸ (lm.2 i inl).2) (lev ▸ (vl.2 i inl).2) jU
  · have shift := map_at off.map qi
    have re := (pm.right q qk).symm.trans ((congrArg (M.app p) shift).trans (map_at pm.map iz))
    have rev := (vm.right q qk).symm.trans ((congrArg (M.app pv) shift).trans (map_at vm.map ij))
    exact er q z j U qk (re ▸ (rm.2 q qk).2) (rev ▸ (vr.2 q qk).2) jU

end IU16410.SINMetric

#print axioms IU16410.SINMetric.radius_sum_costSum
#print axioms IU16410.SINMetric.weighted_word_sum
