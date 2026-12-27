import CodedMaps1634
import IU1772Sequences

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet
universe u
variable {M : ZFSet.{u}}

open MixedBV.Ground MixedBV.Ground.Relative
variable (U : Space M) {A : Type (u+1)} {e : Env M A}
    {a b d x y z t : A → ZFSet.{u}}

def subtest (hx : Slot e x) (hy : Slot e y) :
    Test e (fun w => x w ⊆ y w) :=
  (Test.every U hx (Test.mem Slot.new hy.up)).iff_of (fun _ _ => Iff.rfl)

def decodePair {f : ZFSet.{u} → ZFSet.{u} → A → Prop}
    (ha : Slot e a) (hb : Slot e b) (hz : Slot e z)
    (k : Test e.more.more (fun w => f w.2.1 w.1 w.2.2)) :
    Test e (fun w => ∃ r ∈ a w, ∃ s ∈ b w, z w = pair r s ∧ f r s w) :=
  Test.someIn U ha (Test.someIn U hb.up
    ((Test.pairIs U Slot.new.up Slot.new hz.up.up).and k))

def relation (X Y : ZFSet.{u}) (F : ZFSet.{u} → ZFSet.{u} → Prop) :=
  ZFSet.sep (fun z => ∃ x ∈ X, ∃ y ∈ Y, z = pair x y ∧ F x y) (prod X Y)

variable {X Y Z W : ZFSet.{u}} {F : ZFSet.{u} → ZFSet.{u} → Prop}

theorem rel_mem {x y : ZFSet.{u}} :
    pair x y ∈ relation X Y F ↔ x ∈ X ∧ y ∈ Y ∧ F x y := by
  rw [relation,mem_sep]
  constructor
  · rintro ⟨_,a,ha,b,hb,e,h⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact ⟨ha,hb,h⟩
  exact fun ⟨hx,hy,h⟩ => ⟨pair_mem_prod.mpr ⟨hx,hy⟩,x,hx,y,hy,rfl,h⟩

include U in
theorem coded {D : ZFSet.{u}} (hD : D ∈ M) {v} (hv : Params M v)
    {f : ZFSet.{u} → Prop} (hf : Test (root M v) f) : ZFSet.sep f D ∈ M := by
  obtain ⟨C,hC,h⟩ := select U hD hv hf
  exact (ZFSet.ext fun z => (h z).trans mem_sep.symm) ▸ hC

include U in
theorem relation_mem (hx : X ∈ M) (hy : Y ∈ M)
    {v} (hv : Params M v)
    (h : Test (root M (push X (push Y v))).more.more
      (fun w => F w.2.1 w.1)) : relation X Y F ∈ M := by
  have hv' := (hv.cons hy).cons hx
  exact coded U (U.prod hx hy) hv' (decodePair U (f := fun r s _ => F r s)
    (parameter hv' 0) (parameter hv' 1) input h)

def orderIn (hX : X ∈ M) (hF : relation X X F ∈ M)
    (re : ∀ p ∈ X, F p p)
    (tr : ∀ p ∈ X, ∀ q ∈ X, ∀ r ∈ X, F p q → F q r → F p r) :
    InternalForcing M where
  down := U.down
  carrier := X
  orderCode := relation X X F
  carrier_mem := hX
  order_mem := hF
  order_sub := fun _ h => (mem_sep.mp h).1
  refl := fun p => rel_mem.mpr ⟨p.property,p.property,re _ p.property⟩
  trans := fun {p q r} h k => rel_mem.mpr ⟨p.property,r.property,
    tr _ p.property _ q.property _ r.property (rel_mem.mp h).2.2 (rel_mem.mp k).2.2⟩

theorem order_read (hX : X ∈ M) (hF : relation X X F ∈ M) (re tr)
    (p q : (orderIn U hX hF re tr).Conditions) :
    (orderIn U hX hF re tr).le p q ↔ F p.val q.val :=
  ⟨fun h => (rel_mem.mp h).2.2, fun h => rel_mem.mpr ⟨p.property,q.property,h⟩⟩

include U
theorem singleton_in (h : X ∈ M) : ({X} : ZFSet.{u}) ∈ M := by
  have k := U.double h h
  rwa [pair_eq_singleton] at k

theorem insert_in (h : X ∈ M) (k : Y ∈ M) : insert X Y ∈ M := by
  rw [insert_eq]
  exact U.union (singleton_in U h) k

end IU1634.Internal
