import WeftClosed
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open IU13B1.Large
variable {δ α κ η ρ : V.obj}

theorem iso_elementary (e : Inclusion V E) (t : Function.Surjective e.j)
    (u : IU13B1.Large.Elementary V X Y j) :
    IU13B1.Large.Elementary E (e.j X) (e.j Y) (e.j j) := by
  refine ⟨lift_map e u.1,lift_inj e u.1 u.2.1,?_⟩
  intro n n₀ L R x y d f w s q h k c
  obtain ⟨n,a,rfl⟩ := (digit e _).mp n₀
  obtain ⟨L,rfl⟩ := t L
  obtain ⟨R,rfl⟩ := t R
  obtain ⟨d,rfl⟩ := t d
  obtain ⟨f,rfl⟩ := t f
  obtain ⟨s,h₀,rfl⟩ := (e.members _ _).mp h
  obtain ⟨q,k₀,rfl⟩ := (e.members _ _).mp k
  have l := (iso_codes e t _ _ _).mp x
  have r := (iso_codes e t _ _ _).mp y
  rw [e.mem,e.mem]
  refine u.2.2 _ a _ _ l r _ _ (fun _ z => (e.graph _ _ _).mp (w _ (iso_closed e t l r z)))
    _ _ h₀ k₀ ?_
  intro i b
  have v := c _ ((e.mem _ _).mpr b)
  have m := (l _).mp h₀
  rw [lift_app e ((r _).mp k₀) b,lift_app e m b,lift_app e u.1 (m.2 _ b).1] at v
  exact e.inj _ _ v

theorem iso_levels (e : Inclusion V E) (t : Function.Surjective e.j)
    (o : V.Ordinal δ) (w : levels V δ H) : levels E (e.j δ) (e.j H) := by
  obtain ⟨⟨B,m⟩,v⟩ := w
  unfold levels
  rw [←e.succ]
  refine ⟨⟨_,lift_map e m⟩,?_⟩
  intro a i x
  obtain ⟨a,a₀,rfl⟩ := (e.members _ _).mp i
  obtain ⟨x,rfl⟩ := t x
  rw [lift_app e m a₀,e.mem,v _ a₀]
  have k (b) (h : V.mem b a) : V.mem b (V.succ δ) := by
    rcases (V.mem_succ _ _).mp a₀ with u|rfl
    · exact (V.mem_succ _ _).mpr (.inl (o.1 _ u _ h))
    exact (V.mem_succ _ _).mpr (.inl h)
  constructor
  · rintro ⟨b,h,z⟩
    refine ⟨_,(e.mem _ _).mpr h,?_⟩
    rw [lift_app e m (k b h),transferSub]
    exact z
  rintro ⟨b,h,z⟩
  obtain ⟨b,b₀,rfl⟩ := (e.members _ _).mp h
  rw [lift_app e m (k b b₀),transferSub] at z
  exact ⟨b,b₀,z⟩

end IU13B2.Dyadic.InternalTree.Loom
