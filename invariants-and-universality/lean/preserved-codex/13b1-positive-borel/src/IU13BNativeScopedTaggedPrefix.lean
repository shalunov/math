import IU13BNativeScopedAssignmentBounds

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000

open IU16410 IU16410.ZFCModel
namespace IU13B1.RankClock
variable {V : ZFCModel.{0}}

/-- Retain the part of x outside Small and use ordered pairs only
inside Small. The tags distinguish the index marker from members of x. -/
def NativeTaggedSlot (V : ZFCModel.{0}) (Small Zero One i x p : V.obj) : Prop :=
  ∀ y, V.mem y p ↔ (V.mem y x ∧ ¬ V.mem y Small) ∨ y = V.ordered i Zero ∨
    ∃ z, V.mem z x ∧ V.mem z Small ∧ y = V.ordered z One

private theorem tagged_slot_injective
    {Small i x j y p : V.obj} (nat : V.sub V.omega Small)
    (pairs : ∀ u v, V.mem u Small → V.mem v Small → V.mem (V.ordered u v) Small)
    (iw : V.mem i V.omega)
    (a : NativeTaggedSlot V Small V.empty V.one i x p)
    (b : NativeTaggedSlot V Small V.empty V.one j y p) :
    i = j ∧ x = y := by
  have zero := nat _ V.laws.infinity.1.1
  have one : V.mem V.one Small := nat _ (V.laws.infinity.1.2 _ V.laws.infinity.1.1)
  have ne : V.one ≠ V.empty := V.succ_ne V.empty
  have idx : i = j := by
    have atI := (a (V.ordered i V.empty)).mpr (.inr (.inl rfl))
    rcases (b _).mp atI with bad | eq | ⟨z,_,_,eq⟩
    · exact (bad.2 (pairs _ _ (nat _ iw) zero)).elim
    · exact (ordered_inj (M := V) eq).1
    · exact (ne (ordered_inj (M := V) eq).2.symm).elim
  subst j
  have sub {u v : V.obj}
      (c : NativeTaggedSlot V Small V.empty V.one i u p)
      (d : NativeTaggedSlot V Small V.empty V.one i v p) : V.sub u v := by
    intro z zu
    by_cases zs : V.mem z Small
    · have read := (c (V.ordered z V.one)).mpr (.inr (.inr ⟨z,zu,zs,rfl⟩))
      rcases (d _).mp read with bad | eq | ⟨t,tv,_,eq⟩
      · exact (bad.2 (pairs _ _ zs one)).elim
      · exact (ne (ordered_inj (M := V) eq).2).elim
      · exact (ordered_inj (M := V) eq).1.symm ▸ tv
    · have read := (c z).mpr (.inl ⟨zu,zs⟩)
      rcases (d z).mp read with good | eq | ⟨t,_,ts,eq⟩
      · exact good.1
      · exact (zs (eq.symm ▸ pairs _ _ (nat _ iw) zero)).elim
      · exact (zs (eq.symm ▸ pairs _ _ ts one)).elim
  exact ⟨rfl,V.laws.ext _ _ (fun z => ⟨sub a b z,sub b a z⟩)⟩

/-- At β = ξ+1 put X = V_ξ and Small = V_δ with δ ≤ ξ.
For every genuine lower assignment a the code t belongs to V_(β+1),
even if a itself is too high. The biconditional decodes all slots.
The ordinary graph is used only to construct and verify t. -/
theorem native_scoped_successor_assignment
    {X Small a : V.obj} (nat : V.sub V.omega Small) (sx : V.sub Small X)
    (pairs : ∀ u v, V.mem u Small → V.mem v Small → V.mem (V.ordered u v) Small)
    (am : V.Map a V.omega (V.power X)) :
    ∃ t, V.mem t (V.power (V.power X)) ∧
      (∀ p, V.mem p t → ∃ i x, V.mem i V.omega ∧ V.mem x (V.power X) ∧
        V.atPair a i x ∧ NativeTaggedSlot V Small V.empty V.one i x p) ∧
      ∀ i x, V.mem i V.omega → V.mem x (V.power X) →
        (x = V.app a i ↔ ∃ p, V.mem p t ∧ NativeTaggedSlot V Small V.empty V.one i x p) := by
  have zero := nat _ V.laws.infinity.1.1
  have one : V.mem V.one Small := nat _ (V.laws.infinity.1.2 _ V.laws.infinity.1.1)
  have build (i x) (iw : V.mem i V.omega) (xx : V.mem x (V.power X)) :
      ∃ p, V.mem p (V.power X) ∧ NativeTaggedSlot V Small V.empty V.one i x p := by
    obtain ⟨p,r⟩ := V.cut X (push x (push Small (push i (push V.empty (V.env V.one)))))
      (fun s => (V.mem (s 0) (s 1) ∧ ¬ V.mem (s 0) (s 2)) ∨ s 0 = V.ordered (s 3) (s 4) ∨
        ∃ z, V.mem z (s 1) ∧ V.mem z (s 2) ∧ s 0 = V.ordered z (s 5)) (by sets16410)
    change ∀ y, V.mem y p ↔ V.mem y X ∧ ((V.mem y x ∧ ¬ V.mem y Small) ∨
      y = V.ordered i V.empty ∨ ∃ z, V.mem z x ∧ V.mem z Small ∧ y = V.ordered z V.one) at r
    refine ⟨p,(V.laws.power_spec _ _).mpr (fun y yp => ((r y).mp yp).1),?_⟩
    intro y
    refine (r y).trans ⟨And.right,fun hy => ⟨?_,hy⟩⟩
    rcases hy with val | eq | ⟨z,_,zs,eq⟩
    · exact (V.laws.power_spec _ _).mp xx _ val.1
    · exact eq.symm ▸ sx _ (pairs _ _ (nat _ iw) zero)
    · exact eq.symm ▸ sx _ (pairs _ _ zs one)
  obtain ⟨t,r⟩ := V.cut (V.power X)
    (push V.omega (push (V.power X) (push a (push Small (push V.empty (V.env V.one))))))
    (fun s => ∃ i x, V.mem i (s 1) ∧ V.mem x (s 2) ∧ V.atPair (s 3) i x ∧
      NativeTaggedSlot V (s 4) (s 5) (s 6) i x (s 0))
    (by unfold NativeTaggedSlot; sets16410)
  change ∀ p, V.mem p t ↔ V.mem p (V.power X) ∧ ∃ i x, V.mem i V.omega ∧
    V.mem x (V.power X) ∧ V.atPair a i x ∧ NativeTaggedSlot V Small V.empty V.one i x p at r
  refine ⟨t,(V.laws.power_spec _ _).mpr (fun p pt => ((r p).mp pt).1),
    fun p pt => ((r p).mp pt).2,?_⟩
  intro i x iw xx
  constructor
  · intro ix
    obtain ⟨p,px,tag⟩ := build i x iw xx
    exact ⟨p,(r p).mpr ⟨px,i,x,iw,xx,ix.symm ▸ (am.2 _ iw).2,tag⟩,tag⟩
  · rintro ⟨p,pt,tag⟩
    obtain ⟨_,j,y,_,_,jy,tag'⟩ := (r p).mp pt
    obtain ⟨rfl,rfl⟩ := tagged_slot_injective nat pairs iw tag tag'
    exact (map_at am jy).symm

end IU13B1.RankClock

