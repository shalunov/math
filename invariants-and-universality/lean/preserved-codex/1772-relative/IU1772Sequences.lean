import IU1772Tests
/-! Ordered products, internal function spaces and tests for cardinal and cofinality witnesses in either membership structure. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV.Ground.Relative
open IUActualGroundForcing ZFSet
variable {M : ZFSet.{u}} (P : InternalForcing M)


variable {N : ZFSet.{u}} {A : Type (u+1)} {c : Env N A} {x y z : A → ZFSet.{u}} (U : Space N)

theorem Params.cons {x : ZFSet.{u}} {v} (h : Params N v) (hx : x ∈ N) : Params N (push x v) := by
  rintro (_|i)
  · exact hx
  · exact h i

theorem two {X Y : ZFSet.{u}} (hx : X ∈ N) (hy : Y ∈ N) : Params N (push X (fun _ => Y)) :=
  Params.cons (fun _ => hy) hx

include U

def Test.prod (hx : Slot c x) (hy : Slot c y) (hz : Slot c z) :
    Test c (fun w => z w ∈ ZFSet.prod (x w) (y w)) := by
  apply (Test.someIn U hx (Test.someIn U hy.up
    (Test.pairIs U Slot.new.up Slot.new hz.up.up))).iff_of
  intro w _; rw [mem_prod]

theorem Space.pairing {X Y : ZFSet.{u}} (hx : X ∈ N) (hy : Y ∈ N) : pair X Y ∈ N := by
  have s := U.double hx hx
  rw [pair_eq_singleton] at s
  exact U.double s (U.double hx hy)

theorem Space.prod {X Y : ZFSet.{u}} (hx : X ∈ N) (hy : Y ∈ N) : ZFSet.prod X Y ∈ N := by
  obtain ⟨T,hT,ht⟩ := U.power (U.union hx hy)
  obtain ⟨D,hD,hd⟩ := U.power hT
  have hv := two hx hy
  obtain ⟨R,hR,hr⟩ := select U hD hv (Test.prod U (parameter hv 0) (parameter hv 1) input)
  suffices R = ZFSet.prod X Y by exact this ▸ hR
  apply ZFSet.ext
  intro z
  rw [hr]
  change z ∈ D ∧ z ∈ ZFSet.prod X Y ↔ z ∈ ZFSet.prod X Y
  refine and_iff_right_of_imp ?_
  intro hz
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_prod.mp hz
  have da := U.down hx ha
  have db := U.down hy hb
  refine (hd _).mpr ⟨U.pairing da db,?_⟩
  intro t ht'
  rcases mem_pair.mp ht' with rfl|rfl
  · have s := U.double da da
    rw [pair_eq_singleton] at s
    exact (ht _).mpr ⟨s,fun w hw => mem_union.mpr (.inl ((mem_singleton.mp hw).symm ▸ ha))⟩
  · refine (ht _).mpr ⟨U.double da db,?_⟩
    intro w hw
    rcases mem_pair.mp hw with rfl|rfl
    · exact mem_union.mpr (.inl ha)
    · exact mem_union.mpr (.inr hb)

def Test.func (hx : Slot c x) (hy : Slot c y) (hz : Slot c z) :
    Test c (fun w => IsFunc (x w) (y w) (z w)) := by
  have sub := Test.every U hz (Test.prod U hx.up hy.up Slot.new)
  have funn := Test.every U hx (Test.someIn U hy.up
    ((Test.edge U Slot.new.up Slot.new hz.up.up).and
      (Test.every U hy.up.up
        ((Test.edge U Slot.new.up.up Slot.new hz.up.up.up).imp (Test.eq Slot.new Slot.new.up)))))
  apply (sub.and funn).iff_of
  intro w _
  constructor
  · rintro ⟨s,h⟩
    have hs : z w ⊆ ZFSet.prod (x w) (y w) := fun t => s t
    refine ⟨hs,fun t ht => ?_⟩
    obtain ⟨u,_,he,k⟩ := h t ht
    exact ⟨u,he,fun v hv => k v (pair_mem_prod.mp (hs hv)).2 hv⟩
  · rintro ⟨s,h⟩
    refine ⟨fun t ht => s ht,fun t ht => ?_⟩
    obtain ⟨u,he,k⟩ := h t ht
    exact ⟨u,(pair_mem_prod.mp (s he)).2,he,fun v _ hv => k v hv⟩

def Test.inj (hx : Slot c x) (hy : Slot c y) (hz : Slot c z) :
    Test c (fun w => Injects (x w) (y w) (z w)) := by
  have inj := Test.every U hx (Test.every U hx.up (Test.every U hy.up.up
    ((Test.edge U Slot.new.up.up Slot.new hz.up.up.up).imp
    ((Test.edge U Slot.new.up Slot.new hz.up.up.up).imp (Test.eq Slot.new.up.up Slot.new.up)))))
  apply ((Test.func U hx hy hz).and inj).iff_of
  intro w _
  apply and_congr_right
  intro h
  constructor
  · intro k a b d e f
    obtain ⟨ha,hd⟩ := pair_mem_prod.mp (h.1 e)
    exact k a ha b (pair_mem_prod.mp (h.1 f)).1 d hd e f
  · exact fun k a _ b _ d _ => k a b d

def Test.cof (hx : Slot c x) (hy : Slot c y) (hz : Slot c z) :
    Test c (fun w => Cofinal (x w) (y w) (z w)) :=
  (Test.func U hx hy hz).and (Test.every U hy (Test.someIn U hx.up (Test.someIn U hy.up.up
    ((Test.edge U Slot.new.up Slot.new hz.up.up.up).and
    ((Test.eq Slot.new.up.up Slot.new).or (Test.mem Slot.new.up.up Slot.new))))))

def Sequences (N X Y D : ZFSet.{u}) := D ∈ N ∧ ∀ f, f ∈ D ↔ f ∈ N ∧ IsFunc X Y f

theorem Space.sequences {X Y : ZFSet.{u}} (hx : X ∈ N) (hy : Y ∈ N) : ∃ D, Sequences N X Y D := by
  obtain ⟨T,hT,ht⟩ := U.power (U.prod hx hy)
  have hv := two hx hy
  obtain ⟨D,hD,hd⟩ := select U hT hv (Test.func U (parameter hv 0) (parameter hv 1) input)
  refine ⟨D,hD,fun f => ?_⟩
  rw [hd,ht]
  exact ⟨fun ⟨⟨h,_⟩,e⟩ => ⟨h,e⟩,fun ⟨h,e⟩ => ⟨⟨h,e.1⟩,e⟩⟩

theorem Space.restrict {D : ZFSet.{u}} (hd : D ∈ N) {v} (hv : Params N v)
    {d : ZFSet.{u} → Prop} (df : Test (root N v) d) (sub : ∀ z ∈ N, d z → z ∈ D) :
    ∃ Y ∈ N, ∀ z, z ∈ Y ↔ z ∈ N ∧ d z := by
  obtain ⟨Y,hy,h⟩ := select U hd hv df
  exact ⟨Y,hy,fun z => (h z).trans
    ⟨fun e => ⟨U.down hd e.1,e.2⟩,fun e => ⟨sub z e.1 e.2,e.2⟩⟩⟩

end MixedBV.Ground.Relative
end
