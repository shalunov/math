import IU13BNativePackedChainFusion

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B.ModelBT.Wadge
namespace IU13B1.NativeProjection
variable {M : ZFCModel.{0}}

def PackedClosedUnderCuts (M : ZFCModel.{0}) (T : M.obj) :=
  ∀ p : PackedTrack M, M.mem p.code T → ∀ n, M.mem n M.omega → M.sub n p.n →
    ∃ q : PackedTrack M, q.n = n ∧ M.mem q.code T ∧ q.reads p.l p.r p.z p.a p.x p.g

theorem actual_packed_closed_under_cuts {π κ F d Y R U V C T : M.obj}
    (ru : RankedTree M F d κ U) (rv : SectionReadTree M F d Y R V)
    (cv : CorrespondingProduct M U V C) (t : PackedGameTree M π C T) :
    PackedClosedUnderCuts M T := by
  intro p hp n nw sub
  obtain ⟨l,r,z,a,x,g,rl,rr,rz,ra,rx,rg,h⟩ := packed_game_prefix ru rv cv t hp n nw sub
  exact ⟨⟨n,l,r,z,a,x,g⟩,rfl,h,rl,rr,rz,ra,rx,rg⟩

private theorem bits_at_fuse {a b c n m : M.obj}
    (ab : BitsAt M a m b) (bc : BitsAt M b n c) (nm : M.sub n m) :
    BitsAt M a n c :=
  ⟨bc.1,fun k kn => (bc.2 k kn).trans (ab.2 k (nm k kn))⟩

/-- True packed branch at every original internal level from the
fused actual cofinal sequence. All shortening occurs in the same tree. -/
theorem fused_packed_is_branch {κ T S l r z a x f : M.obj}
    (sm : M.Map S M.omega T) (tc : PackedClosedUnderCuts M T)
    (s : FusedPackedChain M κ S l r z a x f) : PackedGameBranch M κ T l r := by
  obtain ⟨_,_,zr,ar,xr,fm,d,dm,inc,st⟩ := s
  refine ⟨z,a,x,f,zr,ar,xr,fm,?_⟩
  intro n nw
  obtain ⟨j,jw,nj⟩ := native_omega_strict_cofinal dm inc _ nw
  obtain ⟨p,ps,pn,pr⟩ := st _ jw
  have np : M.mem n p.n := pn.symm ▸ nj
  have ns : M.sub n p.n :=
    (ord_mem M.omega_ord (pn.symm ▸ (dm.2 _ jw).1)).1 _ np
  obtain ⟨q,qn,qt,lq,rq,zq,aq,xq,gq⟩ := tc p (ps.symm ▸ (sm.2 _ jw).1) n nw ns
  refine ⟨q.l,q.r,q.z,q.a,q.x,q.g,?_,?_,?_,?_,?_,fun v vg => pr.2.2.2.2.2 _ (gq _ vg),?_⟩
  · exact qn ▸ bits_at_fuse pr.1 lq (qn.symm ▸ ns)
  · exact qn ▸ bits_at_fuse pr.2.1 rq (qn.symm ▸ ns)
  · exact qn ▸ bits_at_fuse pr.2.2.1 zq (qn.symm ▸ ns)
  · exact qn ▸ bits_at_fuse pr.2.2.2.1 aq (qn.symm ▸ ns)
  · exact qn ▸ bits_at_fuse pr.2.2.2.2.1 xq (qn.symm ▸ ns)
  · exact qn ▸ qt

end IU13B1.NativeProjection

