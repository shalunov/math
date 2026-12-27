import IU13BLFits

/-! A hit is absolute, even for a partial last tape. An old graph
edge recovers the entire packet, including its internal length. -/
namespace IU13B.ModelBT.Wadge.Projective
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
variable {M E : ZFCModel.{0}} (e : Inclusion M E)
  {F d k r x y a b n s t p q z u v i j W : M.obj}

theorem hit_image (N : Numbering M k) :
    Hit E E.omega (e.j k) (e.j r) (e.j x) (e.j y) (e.j a) (e.j b) ↔
    Hit M M.omega k r x y a b := by
  obtain ⟨D,m,_,all⟩ := N
  constructor
  · rintro ⟨n',s',t',p',q',z',i',h,f,g,c⟩
    obtain ⟨z,i,mz,rfl,rfl⟩ := Emb.Eval.old_edge e g
    obtain ⟨n,s,t,p,q,u⟩ := (all z).mp (pair_domain m mz).1
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := packet_unique (packet_image e u) h
    exact ⟨_,_,_,_,_,_,_,u,(fits_image e).mp f,mz,(e.mem _ _).mp c⟩
  · rintro ⟨n,s,t,p,q,z,i,h,f,g,c⟩
    exact ⟨_,_,_,_,_,_,_,packet_image e h,(fits_image e).mpr f,
      (e.graph _ _ _).mpr g,(e.mem _ _).mpr c⟩

theorem tree_image (N : Numbering M k) (h : BadTree M F d k r x y a z) :
    BadTree E (e.j F) (e.j d) (e.j k) (e.j r) (e.j x) (e.j y) (e.j a) (e.j z) := by
  refine ⟨real_image e h.1,fun i => ?_⟩
  constructor
  · intro p
    obtain ⟨n,mn,rfl⟩ := (e.members _ _).mp p
    obtain ⟨q,j,l,k⟩ := (h.2 _).mp mn
    exact ⟨_,(e.mem _ _).mpr j,(e.graph _ _ _).mpr l,fun s => k ((hit_image e N).mp s)⟩
  · rintro ⟨q,mq,rq,k⟩
    obtain ⟨u,n,g,rfl,rfl⟩ := Emb.Eval.old_edge e rq
    exact (e.mem _ _).mpr ((h.2 _).mpr ⟨_,(e.mem _ _).mp mq,g,fun s => k ((hit_image e N).mpr s)⟩)

end IU13B.ModelBT.Wadge.Projective
