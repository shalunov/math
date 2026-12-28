import IU13BNativeClosedSectionTree
import IU13BNativeOrdinalProduct

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

open IU16410 IU16410.ZFCModel
open IU13B.ModelBT.Wadge

namespace IU13B1.NativeProjection
variable {M : ZFCModel.{0}} {F d Y R H a x : M.obj}

private def WindowTests (M : ZFCModel.{0}) (o F d Y R n u p : M.obj) :=
  ∀ m s j, M.mem m o → M.Map s m o → M.mem s F → M.atPair d s j →
    M.mem j n → M.sub m n →
    (M.mem j p ↔ ∃ b f, M.sub b o ∧ same M m u b ∧
      M.mem f Y ∧ M.sub s f ∧ M.atPair R b f)

def SectionReadTree (M : ZFCModel.{0}) (F d Y R H : M.obj) :=
  ∀ z, M.mem z H ↔ ∃ n u p, z = M.ordered n (M.ordered p u) ∧
    M.mem n M.omega ∧ M.sub u n ∧ M.sub p n ∧ WindowTests M M.omega F d Y R n u p

theorem exists_sectionReadTree (M : ZFCModel.{0}) (F d Y R : M.obj) :
    ∃ H, SectionReadTree M F d Y R H := by
  let c := M.power M.omega
  obtain ⟨K,k⟩ := M.cartesian c c
  obtain ⟨Q,q⟩ := M.cartesian M.omega K
  obtain ⟨H,h⟩ := M.cut Q (push F (push d (push Y (push R (M.env M.omega)))))
    (fun e => ∃ n u p b, e 0 = M.ordered n b ∧ b = M.ordered p u ∧ M.mem n (e 5) ∧
      M.sub u n ∧ M.sub p n ∧ WindowTests M (e 5) (e 1) (e 2) (e 3) (e 4) n u p)
    (by unfold WindowTests same; sets16410)
  refine ⟨H,fun z => (h z).trans ⟨?_,?_⟩⟩
  · rintro ⟨_,n,u,p,b,rfl,rfl,hn,su,sp,test⟩
    exact ⟨n,u,p,rfl,hn,su,sp,test⟩
  · rintro ⟨n,u,p,rfl,hn,su,sp,test⟩
    have uc : M.mem u c := (M.laws.power_spec _ _).mpr (fun i hi => M.omega_ord.1 _ hn _ (su _ hi))
    have pc : M.mem p c := (M.laws.power_spec _ _).mpr (fun i hi => M.omega_ord.1 _ hn _ (sp _ hi))
    exact ⟨(q _).mpr ⟨n,_,hn,(k _).mpr ⟨p,u,pc,uc,rfl⟩,rfl⟩,
      n,u,p,_,rfl,rfl,hn,su,sp,test⟩

private theorem sectionReadTree_at (h : SectionReadTree M F d Y R H) (n u p : M.obj) :
    M.mem (M.ordered n (M.ordered p u)) H ↔
      M.mem n M.omega ∧ M.sub u n ∧ M.sub p n ∧ WindowTests M M.omega F d Y R n u p := by
  refine (h _).trans ⟨?_,fun e => ⟨n,u,p,rfl,e⟩⟩
  rintro ⟨m,v,q,e,g⟩
  obtain ⟨e₁,e₂⟩ := ordered_inj (M := M) e
  obtain ⟨e₃,e₄⟩ := ordered_inj (M := M) e₂
  exact e₁.symm ▸ e₄.symm ▸ e₃.symm ▸ g

def ReadBranch (M : ZFCModel.{0}) (H a x : M.obj) :=
  ∀ n, M.mem n M.omega → ∃ u p, BitsAt M a n u ∧ BitsAt M x n p ∧
    M.mem (M.ordered n (M.ordered p u)) H

private theorem domain_eq {s n m : M.obj} (hn : M.Map s n M.omega) (hm : M.Map s m M.omega) :
    n = m :=
  M.laws.ext _ _ fun _ => ⟨fun hi => (pair_domain hm (hn.2 _ hi).2).1,
    fun hi => (pair_domain hn (hm.2 _ hi).2).1⟩

private theorem window_mono {u n m s b f : M.obj} (mN : M.sub m n)
    (uBit : BitsAt M a n u) (ab : same M m a b)
    (r : M.atPair R b f) (hy : M.mem f Y) (sf : M.sub s f)
    (br : real M b) :
    ∃ c g, M.sub c M.omega ∧ same M m u c ∧ M.mem g Y ∧ M.sub s g ∧ M.atPair R c g :=
  ⟨b,f,(M.laws.power_spec _ _).mp br,
    fun i hi => (uBit.2 i (mN i hi)).trans (ab i hi),hy,sf,r⟩

theorem readBranch_iff_closedSectionTree (dt : SectionReadTree M F d Y R H)
    (w : words M F) (dm : M.Map d F M.omega) (di : M.InjOn d F)
    (donto : M.Onto d F M.omega) (xr : real M x) :
    ReadBranch M H a x ↔ ClosedSectionTree M F d Y R a x := by
  constructor
  · intro h j
    constructor
    · intro jx
      have jw := (M.laws.power_spec _ _).mp xr _ jx
      obtain ⟨s,hs,es⟩ := donto j jw
      have ds : M.atPair d s j := es ▸ (dm.2 _ hs).2
      obtain ⟨m,mw,sm⟩ := (w s).mp hs
      have ωo := M.omega_ord
      obtain ⟨n,nw,jn,mn⟩ : ∃ n, M.mem n M.omega ∧ M.mem j n ∧ M.sub m n := by
        rcases ωo.2.2 _ _ mw jw with e|e|e
        · exact ⟨M.succ j,M.laws.infinity.1.2 _ jw,(M.mem_succ _ _).mpr (.inr rfl),
            fun k hk => (M.mem_succ _ _).mpr (.inl (e ▸ hk))⟩
        · exact ⟨M.succ j,M.laws.infinity.1.2 _ jw,(M.mem_succ _ _).mpr (.inr rfl),
            fun k hk => (M.mem_succ _ _).mpr (.inl (ωo.2.1 _ jw _ e _ hk))⟩
        · exact ⟨m,mw,e,fun _ p => p⟩
      obtain ⟨u,p,ub,pb,node⟩ := h _ nw
      have rows := ((sectionReadTree_at dt _ _ _).mp node).2.2.2
      obtain ⟨b,f,br,ub',fy,sf,r⟩ := (rows _ _ _ mw sm hs ds jn mn).mp ((pb.2 _ jn).mpr jx)
      exact ⟨jw,m,s,b,f,mw,sm,hs,ds,(M.laws.power_spec _ _).mpr br,
        (fun i hi => ((ub.2 _ (mn _ hi)).symm.trans (ub' _ hi))),fy,sf,r⟩
    · rintro ⟨jw,m,s,b,f,mw,sm,hs,ds,br,ab,fy,sf,r⟩
      have ωo := M.omega_ord
      obtain ⟨n,nw,jn,mn⟩ : ∃ n, M.mem n M.omega ∧ M.mem j n ∧ M.sub m n := by
        rcases ωo.2.2 _ _ mw jw with e|e|e
        · exact ⟨M.succ j,M.laws.infinity.1.2 _ jw,(M.mem_succ _ _).mpr (.inr rfl),
            fun k hk => (M.mem_succ _ _).mpr (.inl (e ▸ hk))⟩
        · exact ⟨M.succ j,M.laws.infinity.1.2 _ jw,(M.mem_succ _ _).mpr (.inr rfl),
            fun k hk => (M.mem_succ _ _).mpr (.inl (ωo.2.1 _ jw _ e _ hk))⟩
        · exact ⟨m,mw,e,fun _ p => p⟩
      obtain ⟨u,p,ub,pb,node⟩ := h _ nw
      have rows := ((sectionReadTree_at dt _ _ _).mp node).2.2.2
      exact (pb.2 _ jn).mp ((rows _ _ _ mw sm hs ds jn mn).mpr (window_mono mn ub ab r fy sf br))
  · intro h n hn
    obtain ⟨u,ua⟩ := M.cut n (M.env a) (fun s => M.mem (s 0) (s 1)) (by sets16410)
    obtain ⟨p,px⟩ := M.cut n (M.env x) (fun s => M.mem (s 0) (s 1)) (by sets16410)
    have ub : BitsAt M a n u :=
      ⟨fun i hi => ((ua i).mp hi).1,fun i hi => (ua i).trans (and_iff_right hi)⟩
    have pb : BitsAt M x n p :=
      ⟨fun i hi => ((px i).mp hi).1,fun i hi => (px i).trans (and_iff_right hi)⟩
    refine ⟨u,p,ub,pb,(sectionReadTree_at dt _ _ _).mpr ⟨hn,ub.1,pb.1,?_⟩⟩
    intro m s j mw sm hs ds jn mn
    refine (pb.2 _ jn).trans ⟨?_,?_⟩
    · intro jx
      obtain ⟨_,m',s',b,f,_,sm',hs',ds',br,ab,fy,sf,r⟩ := (h j).mp jx
      have e := di _ _ hs hs' ((map_at dm ds).trans (map_at dm ds').symm)
      subst s'
      have e := domain_eq sm sm'
      subst m'
      exact window_mono mn ub ab r fy sf br
    · rintro ⟨b,f,br,ab,fy,sf,r⟩
      exact (h j).mpr ⟨(pair_domain dm ds).2,m,s,b,f,mw,sm,hs,ds,
        (M.laws.power_spec _ _).mpr br,fun i hi => ((ub.2 _ (mn _ hi)).symm.trans (ab _ hi)),fy,sf,r⟩

end IU13B1.NativeProjection
