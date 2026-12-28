import IU13BNativeMSPackedChecksLift

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B1.Large
variable {M E : ZFCModel.{0}}

theorem weak_packed_node_check (e : Inclusion M E) {n l r g : M.obj} :
    e.j (PackNode M n l r M.empty M.empty M.empty g) =
      PackNode E (e.j n) (e.j l) (e.j r) E.empty E.empty E.empty (e.j g) := by
  unfold PackNode
  repeat rw [e.ordered]
  rw [e.zero]

theorem actual_weak_packed_tree_is_same_check (e : Inclusion M E) {π F O J C θ T : M.obj}
    (fm : M.Map F M.omega C)
    (shape : ∀ s, M.mem s C → ∃ j m z a, WeakStageKey M s j m z a)
    (code : WeakPackedCode M π F O J θ T) :
    WeakPackedCode E (e.j π) (e.j F) (e.j O) (e.j J) (e.j θ) (e.j T) := by
  intro t
  constructor
  · intro tT
    obtain ⟨t,tT',rfl⟩ := (e.members _ _).mp tT
    obtain ⟨n,l,r,g,rfl,nw,ln,rn,gm,checks⟩ := (code _).mp tT'
    exact ⟨_,_,_,_,weak_packed_node_check e,e.natural ▸ (e.mem _ _).mpr nw,
      sub_image e ln,sub_image e rn,map_image e gm,(weak_packed_rank_checks_are_check e fm nw shape).mpr checks⟩
  · rintro ⟨n,l,r,g,rfl,nw,ln,rn,gm,checks⟩
    obtain ⟨n,nOld,rfl⟩ := (e.members _ _).mp (e.natural.symm ▸ nw)
    obtain ⟨l,ln',_,rfl⟩ := inclusion_finite_old e ln (finite_of_le (sub_bound ln) nw)
    obtain ⟨r,rn',_,rfl⟩ := inclusion_finite_old e rn (finite_of_le (sub_bound rn) nw)
    obtain ⟨g,gm',rfl⟩ := inclusion_finite_map_old e nOld gm
    rw [←weak_packed_node_check e]
    exact (e.mem _ _).mpr ((code _).mpr ⟨_,_,_,_,rfl,nOld,ln',rn',gm',
      (weak_packed_rank_checks_are_check e fm nOld shape).mp checks⟩)

end IU13B1.NativeProjection
