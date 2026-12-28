import IU13BNativeMSPackedActiveLift
import IU13BNativeMSPreparedKeyMap
import IU13BNativeFiniteInclusion

import IU13BWordUpMaps
namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Extension
open IU13B1.Large
open IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
variable {M E : ZFCModel.{0}}

theorem actual_all_earlier_windows_are_check (e : Inclusion M E) {H j n : M.obj}
    (hm : M.Map H M.omega M.omega) (jw : M.mem j M.omega) :
    AllEarlierWindows E (e.j H) (e.j j) (e.j n) ↔ AllEarlierWindows M H j n := by
  constructor
  · intro aw k kJ
    have kw : M.mem k M.omega := kJ.elim (fun h => M.omega_ord.1 _ jw _ h) (fun h => h.symm ▸ jw)
    obtain ⟨v,kv,sub⟩ := aw (e.j k) (kJ.elim (fun h => .inl ((e.mem _ _).mpr h))
      (fun h => .inr (congrArg e.j h)))
    have eq := ((map_at (map_image e hm) kv).symm.trans (app_image e hm kw)).symm
    exact ⟨M.app H k,(hm.2 _ kw).2,
      fun x xi => (e.mem _ _).mp (sub _ (eq ▸ (e.mem _ _).mpr xi))⟩
  · intro aw k h
    have lift : ∃ a, (M.mem a j ∨ a = j) ∧ e.j a = k := by
      rcases h with kj | kEq
      · obtain ⟨a,aj,rfl⟩ := (e.members _ _).mp kj
        exact ⟨a,.inl aj,rfl⟩
      · exact ⟨j,.inr rfl,kEq.symm⟩
    obtain ⟨k,kh,rfl⟩ := lift
    obtain ⟨v,hv,sub⟩ := aw _ kh
    exact ⟨e.j v,(e.graph _ _ _).mpr hv,sub_image e sub⟩

theorem actual_eligible_weak_key_stock_is_check (e : Inclusion M E)
    {H K : M.obj} (hm : M.Map H M.omega M.omega)
    (stock : ∀ s, M.mem s K ↔ WeakKeyEligible M H s M.omega) :
    ∀ s, E.mem s (e.j K) ↔ WeakKeyEligible E (e.j H) s E.omega := by
  intro s
  constructor
  · intro h
    obtain ⟨t,tk,rfl⟩ := (e.members _ _).mp h
    obtain ⟨j,n,z,a,k,jw,nw,jn,zs,as',w⟩ := (stock _).mp tk
    exact ⟨_,_,_,_,weak_stage_key_image e k,e.natural ▸ (e.mem _ _).mpr jw,
      e.natural ▸ (e.mem _ _).mpr nw,sub_image e jn,sub_image e zs,sub_image e as',
      (actual_all_earlier_windows_are_check e hm jw).mpr w⟩
  · rintro ⟨j,n,z,a,key,jw,nw,jn,zs,as',w⟩
    obtain ⟨j,J,rfl⟩ := (e.members _ _).mp (e.natural.symm ▸ jw)
    obtain ⟨n,N,rfl⟩ := (e.members _ _).mp (e.natural.symm ▸ nw)
    obtain ⟨z,Z,_,rfl⟩ := inclusion_finite_old e zs (finite_of_le (sub_bound zs) nw)
    obtain ⟨a,A,_,rfl⟩ := inclusion_finite_old e as' (finite_of_le (sub_bound as') nw)
    let v := M.ordered z a
    let u := M.ordered n v
    let t := M.ordered j u
    have ts : s = e.j t := by
      obtain ⟨p,r,rfl,rfl,rfl⟩ := key
      dsimp [t,u,v]
      rw [e.ordered,e.ordered,e.ordered]
    have kt : WeakStageKey M t j n z a := ⟨v,u,rfl,rfl,rfl⟩
    have tk : M.mem t K := (stock _).mpr ⟨_,_,_,_,kt,J,N,
      fun x hj => (e.mem _ _).mp (jn _ ((e.mem _ _).mpr hj)),Z,A,
      (actual_all_earlier_windows_are_check e hm J).mp w⟩
    exact ts.symm ▸ (e.mem _ _).mpr tk

theorem actual_prepared_raw_key_image (e : Inclusion M E)
    {H s t : M.obj} (h : PreparedRawKey M H s t) :
    PreparedRawKey E (e.j H) (e.j s) (e.j t) := by
  obtain ⟨j,n,z,a,m,u,k,graph,p,rfl⟩ := h
  refine ⟨e.j j,e.j n,e.j z,e.j a,e.j m,e.j u,weak_stage_key_image e k,
    (e.graph _ _ _).mpr graph,?_,e.ordered _ _⟩
  intro v
  constructor
  · intro vu
    obtain ⟨x,xu,rfl⟩ := (e.members _ _).mp vu
    obtain ⟨xm,xa⟩ := (p _).mp xu
    exact ⟨(e.mem _ _).mpr xm,(e.mem _ _).mpr xa⟩
  · rintro ⟨vm,va⟩
    obtain ⟨x,xm,rfl⟩ := (e.members _ _).mp vm
    exact (e.mem _ _).mpr ((p _).mpr ⟨xm,(e.mem _ _).mp va⟩)

end IU13B1.NativeProjection
