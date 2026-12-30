import IU13BNativeScopedPrefixRank

set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel
namespace IU13B1.RankClock
variable {V : ZFCModel.{0}}

/-- Bounded reading of a tag. Every ordered pair used to certify
membership has its witness in p itself. -/
def ScopedTaggedSlot (V : ZFCModel.{0}) (Small Zero One i x p : V.obj) : Prop :=
  (∀ y, V.mem y p → (V.mem y x ∧ ¬ V.mem y Small) ∨ y = V.ordered i Zero ∨
    ∃ z, V.mem z x ∧ V.mem z Small ∧ y = V.ordered z One) ∧
  (∀ y, V.mem y x → ¬ V.mem y Small → V.mem y p) ∧
  (∃ y, V.mem y p ∧ y = V.ordered i Zero) ∧
  ∀ z, V.mem z x → V.mem z Small → ∃ y, V.mem y p ∧ y = V.ordered z One

theorem native_bounded_tagged_slot_iff {Small Zero One i x p : V.obj} :
    ScopedTaggedSlot V Small Zero One i x p ↔ NativeTaggedSlot V Small Zero One i x p := by
  constructor
  · rintro ⟨read,untagged,⟨u,mark,rfl⟩,tagged⟩ y
    refine ⟨read _ ,?_⟩
    rintro (⟨yx,ys⟩ | rfl | ⟨z,zx,zs,rfl⟩)
    · exact untagged _ yx ys
    · exact mark
    · obtain ⟨_,mem,rfl⟩ := tagged _ zx zs
      exact mem
  · intro read
    exact ⟨fun y => (read y).mp,fun y yx ys => (read y).mpr (.inl ⟨yx,ys⟩),
      ⟨_,(read _).mpr (.inr (.inl rfl)),rfl⟩,
      fun z zx zs => ⟨_,(read _).mpr (.inr (.inr ⟨z,zx,zs,rfl⟩)),rfl⟩⟩

def ScopedTaggedRead (V : ZFCModel.{0}) (Small Zero One t i x : V.obj) : Prop :=
  ∃ p, V.mem p t ∧ ScopedTaggedSlot V Small Zero One i x p

/-- When decoded by the bounded test, the tag set reads the original
assignment below the true prefix arity, with empty padding elsewhere.
No quantified variable ranges over the original assignment graph. -/
theorem native_moving_prefix_bounded_read
    {θ W ξ q g : V.obj}
    (o : V.Ordinal θ)
    (h : (∃ B, V.Map W (V.succ θ) B) ∧
      ∀ a, V.mem a (V.succ θ) → ∀ x,
        V.mem x (V.app W a) ↔ ∃ b, V.mem b a ∧ V.sub x (V.app W b))
    (bt : V.mem (V.succ (V.succ ξ)) (V.succ θ))
    (wb : V.mem V.omega (V.succ ξ)) (incl : V.sub q V.omega)
    (gm : V.Map g V.omega (V.app W (V.succ (V.succ ξ))))
    (kept : ∀ i, V.mem i q → V.mem (V.app g i) (V.app W (V.succ ξ))) :
    ∃ a t, NativePaddedDcpPrefix V (V.app W (V.succ ξ)) V.omega V.empty q g a ∧
      V.mem t (V.app W (V.succ (V.succ ξ))) ∧
      ∀ i x, V.mem i V.omega → V.mem x (V.app W (V.succ ξ)) →
        (ScopedTaggedRead V (V.app W V.omega) V.empty V.one t i x ↔
          (V.mem i q ∧ V.atPair g i x) ∨ (¬ V.mem i q ∧ x = V.empty)) := by
  obtain ⟨a,t,cut,tu,_,read⟩ := native_scoped_successor_rank_prefix o h bt wb incl gm kept
  refine ⟨a,t,cut,tu,?_⟩
  intro i x iw xl
  refine Iff.trans ?_ (read _ _ iw xl).symm
  exact exists_congr fun _ => and_congr_right fun _ => native_bounded_tagged_slot_iff

end IU13B1.RankClock
