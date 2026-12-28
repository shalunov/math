import EdgeLaw1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {i j x y z c W D R Z : ZFSet.{u}}

def signalAt (i : ZFSet.{u}) := pair (pair i ∅) ∅
def signalTest (M i D : ZFSet.{u}) := ∃ z ∈ M, z = pair i ∅ ∧ pair z ∅ ∈ D
def RowClock (M c i D : ZFSet.{u}) := ∀ j ∈ M, j ∈ c → (j ∈ i ↔ signalTest M j D)
def RowTag (M i z : ZFSet.{u}) :=
  ∃ u ∈ M, ∃ x ∈ M, ∃ y ∈ M, u = pair i x ∧ z = pair u y
def Tick (M c R : ZFSet.{u}) :=
  fun D z => ∃ i ∈ M, i ∈ c ∧ RowClock M c i D ∧ RowTag M i z ∧
    ((∃ u ∈ M, u = pair i ∅ ∧ z = pair u ∅) ∨ pair D z ∈ R)

theorem row_tag (t : RowTag M i (pair (pair j x) y)) : j = i := by
  obtain ⟨_,_,_,_,_,_,rfl,k⟩ := t
  exact (pair_inj.mp (pair_inj.mp k).1).1

include B in
theorem tagged_in (m : pair (pair j x) y ∈ M) : RowTag M j (pair (pair j x) y) := by
  obtain ⟨u,v⟩ := B.unpair m
  exact ⟨_,u,_,(B.unpair u).2,_,v,rfl,rfl⟩

include B in
theorem signal_iff (im : i ∈ M) : signalTest M i D ↔ signalAt i ∈ D := by
  refine ⟨?_,fun p => ⟨_,B.space.pairing im (B.transitive B.nat omega_zero),rfl,p⟩⟩
  rintro ⟨_,_,rfl,h⟩
  exact h

include B in
theorem tick_in {V} (cm : c ∈ M) (wm : W ∈ M) (vm : V ∈ M) (rm : R ∈ M) :
    relation V W (Tick M c R) ∈ M := by
  have z := B.transitive B.nat omega_zero
  apply B.rel vm wm
  unfold Tick RowClock signalTest RowTag
  internal_def

def Ticks (M c W R Z : ZFSet.{u}) :=
  ∀ i ∈ c, ∀ z ∈ W, pair i z ∈ Z ↔ Tick M c R (PastRows M W Z i) z

include B in
theorem tick_clock (cm : c ∈ M) (o : OrdinalSet c) (wm : W ∈ M)
    (h : ∀ i ∈ c, signalAt i ∈ W) (k : Ticks M c W R Z) :
    ∀ i ∈ c, RowClock M c i (PastRows M W Z i) ∧
      ∀ j ∈ c, RowClock M c j (PastRows M W Z i) → i = j := by
  refine byOrdinal (C := fun i => RowClock M c i (PastRows M W Z i) ∧
      ∀ j ∈ c, RowClock M c j (PastRows M W Z i) → i = j) o ?_
  intro i ic ih
  have clock : RowClock M c i (PastRows M W Z i) := by
    intro j jm jc
    rw [signal_iff B jm]
    constructor
    · intro t
      have u := (ih j t).1
      have a := B.space.pairing jm (B.transitive B.nat omega_zero)
      exact mem_sep.mpr ⟨h _ jc,j,jm,t,(k j jc _ (h _ jc)).mpr
        ⟨j,jm,jc,u,tagged_in B (B.transitive wm (h _ jc)),.inl ⟨_,a,rfl,rfl⟩⟩⟩
    intro t
    obtain ⟨_,r,_,l,m⟩ := mem_sep.mp t
    have rc := o.1 _ ic _ l
    obtain ⟨w,_,u,q,n,_⟩ := (k _ rc _ (h _ jc)).mp m
    obtain rfl := (ih _ l).2 _ u q
    exact (row_tag n).symm ▸ l
  refine ⟨clock,?_⟩
  intro j jc f
  exact ZFSet.ext fun x => ⟨fun m => (f _ (B.transitive cm (o.1 _ ic _ m))
    (o.1 _ ic _ m)).mpr ((clock _ (B.transitive cm (o.1 _ ic _ m)) (o.1 _ ic _ m)).mp m),
    fun m => (clock _ (B.transitive cm (o.1 _ jc _ m)) (o.1 _ jc _ m)).mpr
      ((f _ (B.transitive cm (o.1 _ jc _ m)) (o.1 _ jc _ m)).mp m)⟩

end IU1634.Internal
