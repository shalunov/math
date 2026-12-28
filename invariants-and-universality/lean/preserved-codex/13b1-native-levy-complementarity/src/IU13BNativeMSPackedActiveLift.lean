import IU13BNativeMSPackedRankBranches
import IU13BNativeMSObservedInputsLift
import IU13BPrefixRaw

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
open IU13B1.Large
variable {M E : ZFCModel.{0}}

theorem weak_stage_key_image (e : Inclusion M E) {s j n z a : M.obj}
    (h : WeakStageKey M s j n z a) :
    WeakStageKey E (e.j s) (e.j j) (e.j n) (e.j z) (e.j a) := by
  obtain ⟨v,u,rfl,rfl,rfl⟩ := h
  rw [e.ordered,e.ordered,e.ordered]
  exact ⟨_,_,rfl,rfl,rfl⟩

theorem weak_key_active_check (e : Inclusion M E) {π l r n s j m z a : M.obj}
    (key : WeakStageKey M s j m z a) :
    WeakKeyActive E (e.j π) (e.j l) (e.j r) (e.j n) (e.j s) E.empty E.one E.two ↔
    WeakKeyActive M π l r n s M.empty M.one M.two := by
  constructor
  · rintro ⟨j',m',z',a',k,sub,h⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ := weak_stage_key_unique k (weak_stage_key_image e key)
    have sc : M.sub m n := fun x xm => (e.mem _ _).mp (sub _ ((e.mem _ _).mpr xm))
    exact ⟨_,_,_,_,key,sc,(game_observed_inputs_is_check e).mp h⟩
  · rintro ⟨j',m',z',a',k,sub,h⟩
    exact ⟨_,_,_,_,weak_stage_key_image e k,sub_image e sub,(game_observed_inputs_is_check e).mpr h⟩

theorem weak_active_index_check (e : Inclusion M E) {π F C l r n i : M.obj}
    (fm : M.Map F M.omega C) (iw : M.mem i M.omega)
    (shape : ∀ s, M.mem s C → ∃ j m z a, WeakStageKey M s j m z a) :
    WeakActiveIndex E (e.j π) (e.j F) (e.j l) (e.j r) (e.j n) (e.j i) E.empty E.one E.two ↔
    WeakActiveIndex M π F l r n i M.empty M.one M.two := by
  have fs := fm.2 _ iw
  obtain ⟨j,m,z,a,key⟩ := shape _ fs.1
  constructor
  · rintro ⟨s,p,act⟩
    have e' : s = e.j (M.app F i) := (map_at (map_image e fm) p).symm.trans (app_image e fm iw)
    subst s
    exact ⟨_,fs.2,(weak_key_active_check e key).mp act⟩
  · rintro ⟨s,p,act⟩
    have e' := map_at fm p
    rw [e'] at key
    exact ⟨_,(e.graph _ _ _).mpr p,(weak_key_active_check e key).mpr act⟩

end IU13B1.NativeProjection
