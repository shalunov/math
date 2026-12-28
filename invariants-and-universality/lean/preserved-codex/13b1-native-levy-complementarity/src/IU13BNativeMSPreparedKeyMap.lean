import IU13BNativeMSEligibleVisibleKeys

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
open IU13B1.Large
variable {M : ZFCModel.{0}}

theorem actual_eligible_stage_enumeration {H : M.obj} (hm : M.Map H M.omega M.omega) :
    ∃ K F, M.AtMost K M.omega ∧ M.Map F M.omega K ∧ M.Onto F M.omega K ∧
      ∀ s, M.mem s K ↔ WeakKeyEligible M H s M.omega := by
  obtain ⟨K,ks,read⟩ := actual_prewindowed_key_stock M H
  have zw := M.laws.infinity.1.1
  obtain ⟨n,nw,zn,win⟩ := all_earlier_raw_windows_bounded hm zw
  have emp : M.sub M.empty n := fun _ h => (M.laws.empty_spec _ h).elim
  let s := M.ordered M.empty (M.ordered n (M.ordered M.empty M.empty))
  have ss : M.mem s K := (read _).mpr
    ⟨M.empty,n,M.empty,M.empty,⟨_,_,rfl,rfl,rfl⟩,zw,nw,emp,emp,emp,win⟩
  obtain ⟨F,fm,fo⟩ := onto_of_small ks ⟨_,ss⟩
  exact ⟨K,F,ks,fm,fo,read⟩

def PreparedRawKey (M : ZFCModel.{0}) (H s t : M.obj) :=
  ∃ j n z a m u, WeakStageKey M s j n z a ∧ M.atPair H j m ∧
    ExactBitPrefix M m a u ∧ t = M.ordered j u

theorem actual_prepared_stage_to_raw_key {H K Bank : M.obj}
    (hm : M.Map H M.omega M.omega)
    (candidate : ∀ s, M.mem s K → WeakKeyEligible M H s M.omega)
    (bank : M.Product M.omega (M.power M.omega) Bank) :
    ∃ P, M.Map P K Bank ∧ ∀ s, M.mem s K → PreparedRawKey M H s (M.app P s) := by
  obtain ⟨R,r⟩ := M.relate K Bank (M.env H) (fun q => PreparedRawKey M (q 2) (q 0) (q 1))
    (by unfold PreparedRawKey WeakStageKey ExactBitPrefix; sets16410)
  change M.Rel K Bank R (PreparedRawKey M H) at r
  obtain ⟨P,pm,p⟩ := select r (by
    intro s sk
    obtain ⟨j,n,z,a,key,jw,_,_,_,_,_⟩ := candidate _ sk
    let m := M.app H j
    obtain ⟨u,h⟩ := M.cut m (M.env a) (fun q => M.mem (q 0) (q 1)) (by sets16410)
    change ExactBitPrefix M m a u at h
    have ureal : real M u := (M.laws.power_spec _ _).mpr
      (fun v vu => M.omega_ord.1 _ (hm.2 _ jw).1 _ ((h _).mp vu).1)
    exact ⟨_,(bank _).mpr ⟨_,_,jw,ureal,rfl⟩,_,_,_,_,_,_,key,(hm.2 _ jw).2,h,rfl⟩)
  exact ⟨P,pm,p⟩

end IU13B1.NativeProjection
