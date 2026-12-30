import SharpActualEMCompatibilitySteps
import SharpActualEMTupleRepeat
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {P : V.obj → Prop}
  {B γ w i j v k s t u K d U O C E S : V.obj}

theorem sharp_actual_em_high_blocks (ord : ∀ i, P i → V.Ordinal i)
    (blocks : longBlocks V P) (ou : V.Ordinal u) :
    longBlocks V (fun i => P i ∧ V.mem u i) := by
  intro a b oa ob
  have bound : ∃ z, V.Ordinal z ∧ ∀ j, P j → V.mem z j → V.mem u j ∧ V.mem b j := by
    rcases sharp_actual_em_receiver_compare ou ob with eq|lt|gt
    · exact ⟨u,ou,fun _ _ h => ⟨h,eq ▸ h⟩⟩
    · exact ⟨b,ob,fun _ pj h => ⟨(ord _ pj).1 _ h _ lt,h⟩⟩
    · exact ⟨u,ou,fun _ pj h => ⟨h,(ord _ pj).1 _ h _ gt⟩⟩
  obtain ⟨z,oz,high⟩ := bound
  obtain ⟨F,Y,fm,grow,inc⟩ := blocks a z oa oz
  refine ⟨F,Y,fm,fun r ra => ?_,inc⟩
  obtain ⟨pr,zr⟩ := grow _ ra
  obtain ⟨ur,br⟩ := high _ pr zr
  exact ⟨⟨pr,ur⟩,br⟩

theorem sharp_actual_em_later_cut (ls : sharpEMFrameLater V u (fun x => P x ∧ V.mem x u) i v s)
    (uj : V.sub u j) (ju : V.sub j U) :
    sharpEMFrameLater V U (fun x => P x ∧ V.mem x j) i v s :=
  ⟨⟨ls.1.1,fun h hv => ⟨ju _ (uj _ (ls.1.2 h hv).1),(ls.1.2 h hv).2⟩⟩,
    fun _ hv => ⟨⟨(ls.2.1 _ hv).1.1,uj _ (ls.2.1 _ hv).1.2⟩,(ls.2.1 _ hv).2⟩,ls.2.2⟩

/-- No coordinated choice of ambient assignments is required. Every
assignment varying on the two tuples already has its values in K. -/
theorem sharp_actual_em_tuple_narrow {a b : V.obj}
    (bk : V.mem B K) (ik : V.sub i K) (sk : V.Map s v K)
    (am : V.Map a V.omega U)
    (ab : ∀ h, V.mem h V.omega → sharpEMFrameVaries V B i v s t (V.app a h) (V.app b h)) :
    V.Map a V.omega K := by
  refine ⟨am.1,fun h hw => ⟨?_,(am.2 _ hw).2⟩⟩
  rcases ab h hw with ⟨_,e|e⟩|⟨p,pv,pa,_⟩
  · exact e.symm ▸ bk
  · exact ik _ e
  · rw [← pa]
    exact (sk.2 _ pv).1

/-- A step in a common literal slice holds with all the assignments of
every actual marked frame realizing that slice. -/
theorem sharp_actual_em_tuple_lift (G : SharpEMDecoder V)
    (bk : V.mem B K) (ik : V.sub i K) (sk : V.Map s v K) (tk : V.Map t v K)
    (step : sharpEMTupleAgreement V B i v K G.C d s t)
    (slice : sharpEMCutSlice V B K j d) (cut : sharpEMCutFrame V B j U O C E S) :
    sharpEMTupleAgreement V B i v U C S s t := by
  intro a b am bm ab c cc
  have ak := sharp_actual_em_tuple_narrow bk ik sk am ab
  have bb := sharp_actual_em_tuple_narrow bk ik tk bm (sharp_actual_em_tuple_symm ab)
  have gc : V.mem c G.C := sharp_actual_em_internal_frame_codes G cut.2 ▸ cc
  have read := (sharp_actual_em_slice_read cut slice).2
  exact (read c a cc ak).symm.trans ((step a b ak bb ab c gc).trans (read c b cc bb))

end IU13B2.Dyadic.InternalTree.Loom
