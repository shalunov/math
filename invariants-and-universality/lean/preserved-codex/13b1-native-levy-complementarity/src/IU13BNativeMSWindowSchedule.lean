import IU13BNativeMSStageWindows
import IU13BNativeMSPairProjection

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B1.Large
variable {M : ZFCModel.{0}}

def WeakWindowStep (M : ZFCModel.{0}) (H x y : M.obj) :=
  ∃ j n j' n', x = M.ordered j n ∧ y = M.ordered j' n' ∧ j' = M.succ j ∧
    M.mem n n' ∧ M.mem j' n' ∧ AllEarlierWindows M H j' n'

theorem actual_prepared_window_schedule {H : M.obj} (hm : M.Map H M.omega M.omega) :
    ∃ L, M.Map L M.omega M.omega ∧
      (∀ j, M.mem j M.omega → M.mem j (M.app L j) ∧ AllEarlierWindows M H j (M.app L j)) ∧
      ∀ j, M.mem j M.omega → M.mem (M.app L j) (M.app L (M.succ j)) := by
  obtain ⟨P,p⟩ := M.cartesian M.omega M.omega
  obtain ⟨R,r⟩ := M.relate P P (M.env H) (fun q => WeakWindowStep M (q 2) (q 0) (q 1))
    (by unfold WeakWindowStep AllEarlierWindows; sets16410)
  change M.Rel P P R (WeakWindowStep M H) at r
  obtain ⟨F,fm,step⟩ := select r (by
    intro x xp
    obtain ⟨j,n,jw,nw,rfl⟩ := (p _).mp xp
    have sw := M.laws.infinity.1.2 _ jw
    obtain ⟨m,mw,jm,w⟩ := all_earlier_raw_windows_bounded hm sw
    have pick : ∃ i, M.mem i M.omega ∧ M.mem n i ∧ M.sub m i := by
      rcases M.omega_ord.2.2 _ _ nw mw with eq | lt | gt
      · exact ⟨M.succ n,M.laws.infinity.1.2 _ nw,(M.mem_succ _ _).mpr (.inr rfl),
          fun i im => (M.mem_succ _ _).mpr (.inl (eq.symm ▸ im))⟩
      · exact ⟨m,mw,lt,fun _ x => x⟩
      · exact ⟨M.succ n,M.laws.infinity.1.2 _ nw,(M.mem_succ _ _).mpr (.inr rfl),fun i im =>
          (M.mem_succ _ _).mpr (.inl (M.omega_ord.2.1 _ nw _ gt _ im))⟩
    obtain ⟨i,iw,ni,mi⟩ := pick
    refine ⟨_,(p _).mpr ⟨M.succ j,i,sw,iw,rfl⟩,_,_,_,_,rfl,rfl,rfl,ni,mi _ jm,?_⟩
    intro k kj
    obtain ⟨v,h,vm⟩ := w _ kj
    exact ⟨v,h,fun z zv => mi _ (vm _ zv)⟩)
  obtain ⟨n,nw,zn,win⟩ := all_earlier_raw_windows_bounded hm M.laws.infinity.1.1
  have initial : M.mem (M.ordered M.empty n) P := (p _).mpr
    ⟨_,_,M.laws.infinity.1.1,nw,rfl⟩
  obtain ⟨A,am,it⟩ := M.iterate fm initial
  have state : ∀ j, M.mem j M.omega → ∀ a, M.atPair A j a →
    ∃ n, a = M.ordered j n ∧ M.mem j n ∧ AllEarlierWindows M H j n := by
    refine M.induct (push A (M.env H))
      (fun q => ∀ a, M.atPair (q 1) (q 0) a → ∃ n, a = M.ordered (q 0) n ∧
        M.mem (q 0) n ∧ AllEarlierWindows M (q 2) (q 0) n)
      (by unfold AllEarlierWindows; sets16410) ?_ ?_
    · intro a at'
      exact ⟨n,(map_at am at').symm.trans (map_at am it.1),zn,win⟩
    · intro j jw ih a at'
      obtain ⟨m,e,_,_⟩ := ih _ (am.2 _ jw).2
      obtain ⟨j',m',v,w,x,y,jS,_,jv,more⟩ := step _ (am.2 _ jw).1
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) (e.symm.trans x)
      subst v
      have h := (map_at am at').symm.trans (M.run_eval fm am it _ jw)
      exact ⟨w,h.trans y,jv,more⟩
  obtain ⟨L,lm,read⟩ := actual_pair_component_map .right p am
  have exactState j (jw : M.mem j M.omega) :
      M.app A j = M.ordered j (M.app L j) ∧
      M.mem j (M.app L j) ∧ AllEarlierWindows M H j (M.app L j) := by
    obtain ⟨n,e,jn,w⟩ := state _ jw _ (am.2 _ jw).2
    have r : M.app L j = n := read _ _ _ jw e
    exact ⟨r.symm ▸ e,r.symm ▸ jn,r.symm ▸ w⟩
  refine ⟨L,lm,fun j jw => (exactState _ jw).2,fun j jw => ?_⟩
  obtain ⟨i,n,i',n',old,new,_,lt,_,_⟩ := step _ (am.2 _ jw).1
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) (old.symm.trans (exactState _ jw).1)
  have e := (M.run_eval fm am it _ jw).symm.trans (exactState _ (M.laws.infinity.1.2 _ jw)).1
  obtain ⟨_,rfl⟩ := ordered_inj (M := M) (new.symm.trans e)
  exact lt

end IU13B1.NativeProjection
