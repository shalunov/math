import NativeReserve1634
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
noncomputable section
namespace Lock
variable {V : ZFCModel.{0}} {T B k K A d r i p q t : V.obj}
variable {v : Scale V} {D : Orders v}

variable {j x : V.obj}

abbrev omegaInf (V : ZFCModel.{0}) : V.InfiniteCard V.omega := ⟨V.omega_card,.inl rfl⟩

def Has (V : ZFCModel.{0}) (p i x : V.obj) := V.atPair (pts V p) i x

theorem Has.down (f : Has V p i x) (h : Refines D.plain q p) : Has V q i x :=
  (row_le (pieces_le h).2.2).2.1 _ f

theorem Has.occupied (f : Has V p i x) (h : D.plain.valid p) : V.mem i (dom V p) :=
  ((row_data (omegaInf V) V.laws.omegaOne_spec (pieces h).inner).keys f).1

theorem twin_data (hi : V.mem i v.c) (hj : V.mem j v.c) (hx : V.mem x V.omegaTwo) :
    ∃ T, Data V v.c V.omegaTwo V.omega (V.pair i j) T ∧
      ∀ t, V.mem t T ↔ t = V.ordered i x ∨ t = V.ordered j x := by
  obtain ⟨T,k⟩ := V.cartesian (V.pair i j) (V.singleton x)
  have a : V.AtMost (V.pair i j) V.omega := by
    apply IU16410.ZFCModel.trans (sub_bound ?_) (join_bound (omegaInf V)
      (finite_low (V.finite_single i) (omegaInf V)) (finite_low (V.finite_single j) (omegaInf V)))
    intro z hz
    rw [join_iff,V.singleton_iff_mem,V.singleton_iff_mem]
    exact (V.laws.pair_spec _ _ _).mp hz
  refine ⟨T,⟨?_,a,?_,product_low k (omegaInf V) a (finite_low (V.finite_single _) (omegaInf V))⟩,?_⟩
  · intro z hz
    rcases (V.laws.pair_spec _ _ _).mp hz with rfl|rfl
    · exact hi
    exact hj
  · intro t ht
    obtain ⟨u,w,hu,hw,e⟩ := (k _).mp ht
    exact ⟨u,w,hu,by rwa [(V.singleton_iff_mem _ _).mp hw],e⟩
  intro t
  rw [k]
  constructor
  · rintro ⟨y,z,hy,hz,rfl⟩
    rw [(V.singleton_iff_mem _ _).mp hz]
    rcases (V.laws.pair_spec _ _ _).mp hy with rfl|rfl
    · exact .inl rfl
    exact .inr rfl
  · rintro (rfl|rfl)
    · exact ⟨i,x,(V.laws.pair_spec _ _ _).mpr (.inl rfl),(V.singleton_iff_mem _ _).mpr rfl,rfl⟩
    · exact ⟨j,x,(V.laws.pair_spec _ _ _).mpr (.inr rfl),(V.singleton_iff_mem _ _).mpr rfl,rfl⟩

theorem twin_add (hp : D.plain.valid p) (hi : V.mem i v.c) (hj : V.mem j v.c)
    (hx : V.mem x V.omegaTwo) (a : V.atPair (allPts V p) i x) (b : V.atPair (allPts V p) j x)
    (unused : ¬Used V p x) (newrow : ¬ V.mem j (dom V p)) :
    ∃ q, Refines D.plain q p ∧ Has V q i x ∧ Has V q j x := by
  obtain ⟨T,t,r⟩ := twin_data hi hj hx
  have w := pieces hp
  have u := row_data (omegaInf V) V.laws.omegaOne_spec w.inner
  have d := valid_row (omegaInf V) V.laws.omegaOne_spec (u.join (omegaInf V) t)
  have sub : V.sub (join V (pts V p) T) (allPts V p) := by
    intro v hv
    rcases (join_iff _ _ _ _).mp hv with h|h
    · exact w.incl _ h
    rcases (r _).mp h with rfl|rfl
    · exact a
    exact b
  have g : V.sub (pts V p) (join V (pts V p) T) := fun _ h => (join_iff _ _ _ _).mpr (.inl h)
  have e : preserve V V.omegaTwo (join V (dom V p) (V.pair i j)) (join V (pts V p) T)
      (dom V p) (pts V p) := by
    refine ⟨fun _ h => (join_iff _ _ _ _).mpr (.inl h),g,?_⟩
    intro y z hy hz ne s _
    have key {y} (h : V.mem y (dom V p)) (k : V.atPair T y s) : y = i ∧ s = x := by
      rcases (r _).mp k with m|m
      · exact ordered_inj (M:=V) m
      exact (newrow ((ordered_inj (M:=V) m).1 ▸ h)).elim
    refine ⟨?_,fun h => ⟨g _ h.1,g _ h.2⟩⟩
    rintro ⟨l,f⟩
    rcases (join_iff _ _ _ _).mp l with h|h <;> rcases (join_iff _ _ _ _).mp f with k|k
    · exact ⟨h,k⟩
    · exact (unused ⟨y,(key hz k).2 ▸ h⟩).elim
    · exact (unused ⟨z,(key hy h).2 ▸ k⟩).elim
    exact (ne ((key hy h).1.trans (key hz k).1.symm)).elim
  have f : Refines (Inner v) _ (lower V p) :=
    ⟨d,w.inner,_,_,_,_,rfl,row_eq w.inner,e⟩
  refine ⟨_,build_le hp (self w.first) (self w.outer) f (by rw [π₁_pair]; exact sub),?_⟩
  simp only [Has,pts,lower,res,mk,π₁_pair]
  exact ⟨(join_iff _ _ _ _).mpr (.inr ((r _).mpr (.inl rfl))),
         (join_iff _ _ _ _).mpr (.inr ((r _).mpr (.inr rfl)))⟩

end Lock
end
end IU1634.Native
