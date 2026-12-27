import IU1772ResolveSuccessor
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 4800000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed
open IUActualGroundForcing ZFSet
variable {M D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {P : InternalForcing M}


namespace Fusion
variable {d h l s Z I B₀ : ZFSet.{u}}

abbrev El (I : ZFSet.{u}) := {i : ZFSet.{u} // i ∈ I}
def Encoded (M : ZFSet.{u}) {I : ZFSet.{u}} (v : El I → ZFSet.{u}) :=
  ∃ F ∈ M, ∀ i : El I, ∀ z, pair i.val z ∈ F ↔ z = v i
def Merged {I : ZFSet.{u}} (v : El I → ZFSet.{u}) (a : ZFSet.{u}) :=
  ∀ x, x ∈ a ↔ ∃ i, x ∈ v i
def Summable (M I n : ZFSet.{u}) :=
  ∀ {U R}, Indexed M U → R ∈ M → (∀ i ∈ I, SmallIn M n (payload U R i)) →
    SmallIn M n (collect U I R)

variable (W : Space M) {v₁ v₂ : El I → ZFSet.{u}}
include W

theorem Encoded.mem (h : Encoded M v₁) (i : El I) : v₁ i ∈ M := by
  obtain ⟨F,m,k⟩ := h
  exact edge_right W m ((k i _).mpr rfl)

theorem unpack (hm : I ∈ M) (hx : X ∈ M) (hy : Y ∈ M)
    (bx : ∀ i, v₁ i ∈ X) (by' : ∀ i, v₂ i ∈ Y)
    (h : Encoded M (fun i => pair (v₁ i) (v₂ i))) : Encoded M v₁ ∧ Encoded M v₂ := by
  obtain ⟨F,fm,r⟩ := h
  have v := (two hx hy).cons fm
  let L := pairSep (fun i x => ∃ y ∈ Y, pair i (pair x y) ∈ F) I X
  let R := pairSep (fun i y => ∃ x ∈ X, pair i (pair x y) ∈ F) I Y
  have lm : L ∈ M := relation W hm hx v _ (Test.someIn W (parameter v 2).up.up
    (markTest W Slot.new.up.up Slot.new.up Slot.new (parameter v 0).up.up.up))
  have rm : R ∈ M := relation W hm hy v _ (Test.someIn W (parameter v 1).up.up
    (markTest W Slot.new.up.up Slot.new Slot.new.up (parameter v 0).up.up.up))
  refine ⟨⟨L,lm,?_⟩,R,rm,?_⟩
  · intro i z
    refine rel_pair.trans ⟨fun ⟨_,_,_,_,k⟩ => (pair_inj.mp ((r i _).mp k)).1,?_⟩
    rintro rfl
    exact ⟨i.property,bx i,_,by' i,(r i _).mpr rfl⟩
  intro i z
  refine rel_pair.trans ⟨fun ⟨_,_,_,_,k⟩ => (pair_inj.mp ((r i _).mp k)).2,?_⟩
  rintro rfl
  exact ⟨i.property,by' i,_,bx i,(r i _).mpr rfl⟩

theorem Encoded.rows (hm : I ∈ M) (hu : U ∈ M) (h : Encoded M v₁)
    (sub : ∀ i, v₁ i ⊆ U) :
    ∃ R ∈ M, ∀ i : El I, payload U R i.val = v₁ i := by
  have m := Encoded.mem W h
  obtain ⟨F,fm,r⟩ := h
  let R := pairSep (fun i x => ∃ y ∈ M, pair i y ∈ F ∧ x ∈ y) I U
  have v := two fm hu
  have rm : R ∈ M := relation W hm hu v _ (((Test.edge W Slot.new.up.up Slot.new
    (parameter v 0).up.up.up).and (Test.mem Slot.new.up Slot.new)).ex)
  refine ⟨R,rm,fun i => ZFSet.ext ?_⟩
  intro x
  rw [payload_iff,rel_pair]
  refine ⟨fun ⟨_,_,_,y,_,k,l⟩ => (r i y).mp k ▸ l,
    fun k => ⟨sub i k,i.property,sub i k,_,m i,(r i _).mpr rfl,k⟩⟩

theorem Encoded.row (hm : I ∈ M) (ht : t ∈ M) (hj : j ∈ M)
    (h : Encoded M v₁) :
    Encoded M (fun i => payload t (v₁ i) j) := by
  have em := Encoded.mem W h
  obtain ⟨F,fm,r⟩ := h
  obtain ⟨Y,hy⟩ := W.power ht
  let A := pairSep (fun i z => ∃ y ∈ M, pair i y ∈ F ∧ z = payload t y j) I Y
  have v := (two fm ht).cons hj
  have am : A ∈ M := relation W hm hy.1 v _
    (((Test.edge W Slot.new.up.up Slot.new (parameter v 1).up.up.up).and
      (payloadTest W (parameter v 2).up.up.up Slot.new (parameter v 0).up.up.up Slot.new.up)).ex)
  refine ⟨A,am,?_⟩
  intro i z
  rw [rel_pair]
  constructor
  · rintro ⟨_,_,y,_,k,rfl⟩
    rw [(r i _).mp k]
  rintro rfl
  exact ⟨i.property,(hy.2 _).mpr ⟨payload_mem' W ht (em i) hj,fun _ k => (payload_iff.mp k).1⟩,
    _,em i,(r i _).mpr rfl,rfl⟩

theorem Encoded.merge (hm : I ∈ M) (hu : U ∈ M) (h : Encoded M v₁)
    (sub : ∀ i, v₁ i ⊆ U) : ∃ a ∈ M, Merged v₁ a := by
  obtain ⟨R,rm,row⟩ := Encoded.rows W hm hu h sub
  refine ⟨_,collect_mem W hu hm rm,?_⟩
  intro x
  rw [collect_iff]
  constructor
  · rintro ⟨xu,i,hi,k⟩
    exact ⟨⟨i,hi⟩,by rw [← row]; exact payload_iff.mpr ⟨xu,k⟩⟩
  rintro ⟨i,k⟩
  rw [← row] at k
  exact ⟨(payload_iff.mp k).1,_,i.property,(payload_iff.mp k).2⟩

theorem Merged.small (hm : I ∈ M) (hu : Indexed M U) (sum : Summable M I n)
    (h : Encoded M v₁) (sub : ∀ i, v₁ i ⊆ U) (sm : ∀ i, SmallIn M n (v₁ i))
    (k : Merged v₁ a) : SmallIn M n a := by
  obtain ⟨R,rm,row⟩ := Encoded.rows W hm hu.1 h sub
  have m : a = collect U I R := by
    refine ZFSet.ext fun x => (k x).trans ?_
    rw [collect_iff]
    constructor
    · rintro ⟨i,l⟩
      rw [← row] at l
      exact ⟨(payload_iff.mp l).1,_,i.property,(payload_iff.mp l).2⟩
    rintro ⟨xu,i,hi,l⟩
    exact ⟨⟨i,hi⟩,by rw [← row]; exact payload_iff.mpr ⟨xu,l⟩⟩
  rw [m]
  exact sum hu rm fun i hi => (row ⟨i,hi⟩).symm ▸ sm ⟨i,hi⟩

end Fusion

end MixedBV.Ground.Relative.Native.Signed
end
