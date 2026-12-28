import IU13BNativeMSPackedRankDef

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
open IU13B1.Large
variable {M : ZFCModel.{0}}

def WeakKeyEligible (M : ZFCModel.{0}) (H s w : M.obj) :=
  ∃ j n z a, WeakStageKey M s j n z a ∧ M.mem j w ∧ M.mem n w ∧ M.sub j n ∧
    M.sub z n ∧ M.sub a n ∧ AllEarlierWindows M H j n

theorem actual_prewindowed_key_stock (M : ZFCModel.{0}) (H : M.obj) :
    ∃ K, M.AtMost K M.omega ∧ ∀ s, M.mem s K ↔ WeakKeyEligible M H s M.omega := by
  obtain ⟨I,k,read⟩ := actual_weak_stage_keys_countable M
  obtain ⟨K,h⟩ := M.cut I (push H (M.env M.omega))
    (fun q => WeakKeyEligible M (q 1) (q 0) (q 2))
    (by unfold WeakKeyEligible WeakStageKey AllEarlierWindows; sets16410)
  refine ⟨K,IU16410.ZFCModel.trans (sub_bound (fun s ks => ((h s).mp ks).1)) k,?_⟩
  intro s
  exact (h s).trans ⟨And.right,fun a => by
    obtain ⟨j,n,z,a',key,jw,nw,sl,zs,as',all⟩ := a
    exact ⟨(read _).mpr ⟨_,_,_,_,key,jw,nw,zs,as'⟩,_,_,_,_,key,jw,nw,sl,zs,as',all⟩⟩

theorem actual_prewindowed_visible_key_stock {H K : M.obj}
    (k : ∀ s, M.mem s K ↔ WeakKeyEligible M H s M.omega) (π l r : M.obj) :
    ∃ S, (∀ s, M.mem s S ↔ M.mem s K ∧
      WeakKeyActive M π l r M.omega s M.empty M.one M.two) ∧
    ∀ s, M.mem s S → ∃ j n z a, WeakStageKey M s j n z a ∧
      WeakCandidateStage M π H l r M.omega j n z a ∧ AllEarlierWindows M H j n := by
  obtain ⟨S,h⟩ := M.cut K (push π (push l (push r (push M.omega
    (push M.empty (push M.one (M.env M.two)))))))
    (fun q => WeakKeyActive M (q 1) (q 2) (q 3) (q 4) (q 0) (q 5) (q 6) (q 7))
    (by unfold WeakKeyActive WeakStageKey Address; sets16410)
  change ∀ s, M.mem s S ↔ M.mem s K ∧ WeakKeyActive M π l r M.omega s M.empty M.one M.two at h
  refine ⟨S,h,fun s ss => ?_⟩
  obtain ⟨sk,act⟩ := (h _).mp ss
  obtain ⟨j,n,z,a,key,jw,nw,sub,zs,as',all⟩ := (k _).mp sk
  obtain ⟨j',n',z',a',key',_,obs⟩ := act
  obtain ⟨rfl,rfl,rfl,rfl⟩ := weak_stage_key_unique key' key
  exact ⟨_,_,_,_,key,⟨jw,nw,sub,all _ (.inr rfl),zs,as',obs⟩,all⟩

end IU13B1.NativeProjection
