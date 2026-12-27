import GroundIncluded1794

/-! Read the poset from the ground carrier and order, modulo extensional
equality of representatives. The completion is the actual regular-open
presentation, with the given filter on exactly these conditions. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

class Separated (C R : Obj.{u}) : Prop where
  refl : ∀ x ∈ C, pairSet x x ∈ R
  trans : ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, pairSet x y ∈ R → pairSet y z ∈ R → pairSet x z ∈ R
  anti : ∀ x ∈ C, ∀ y ∈ C, pairSet x y ∈ R → pairSet y x ∈ R → x.Equiv y
  separate : ∀ x ∈ C, ∀ y ∈ C, (∀ z ∈ C, pairSet z x ∈ R →
    ∃ w ∈ C, pairSet w z ∈ R ∧ pairSet w y ∈ R) → pairSet x y ∈ R

def coequal (C : Obj.{u}) : Setoid C.Type where
  r i j := (C.Func i).Equiv (C.Func j)
  iseqv := ⟨fun _ => .refl _,fun h => h.symm,fun h k => h.trans k⟩

structure Point (C R : Obj.{u}) where
  index : Quotient (coequal C)

def repr (p : Point C R) : Obj.{u} := C.Func p.index.out

theorem repr_mem (p : Point C R) : repr p ∈ C := PSet.mem_def.mpr ⟨_,.refl _⟩

theorem repr_all (R : Obj.{u}) (hx : x ∈ C) : ∃ p : Point C R, x.Equiv (repr p) := by
  obtain ⟨i,ei⟩ := PSet.mem_def.mp hx
  let t := Quotient.mk (coequal C) i
  have h : (C.Func i).Equiv (C.Func t.out) := Quotient.exact (Quotient.out_eq t).symm
  exact ⟨⟨t⟩,ei.trans h⟩

theorem repr_inj {p q : Point C R} (h : (repr p).Equiv (repr q)) : p = q := by
  have he : p.index = q.index := (Quotient.out_eq p.index).symm.trans
    ((Quotient.sound h).trans (Quotient.out_eq q.index))
  cases p
  cases q
  exact congrArg Point.mk he

variable [d : Separated C R]

instance pointOrder : PartialOrder (Point C R) where
  le p q := pairSet (repr p) (repr q) ∈ R
  le_refl p := d.refl _ (repr_mem p)
  le_trans p q s := d.trans _ (repr_mem p) _ (repr_mem q) _ (repr_mem s)
  le_antisymm p q h k := repr_inj (d.anti _ (repr_mem p) _ (repr_mem q) h k)

theorem point_code : OrderCode C R (@repr C R) :=
  ⟨fun _ => ⟨repr_all R,fun ⟨p,e⟩ => (PSet.Mem.congr_left e).mpr (repr_mem p)⟩,
    fun _ _ => Iff.rfl⟩

open EastonGround in
theorem regular_reflects : Reflects (regular (Point C R)) := by
  intro p q h
  refine d.separate _ (repr_mem p) _ (repr_mem q) ?_
  intro z hz he
  obtain ⟨s,es⟩ := repr_all R hz
  have sp : s ≤ p := (PSet.Mem.congr_left (pairSet_congr es (.refl _))).mp he
  have sq : condition s ≤ condition q := (condition_mono sp).trans h
  obtain ⟨t,ts,tq⟩ := (lower_mem_double (principalDown _ q) s).mp
    ((condition_le_iff _ _).mp sq) s le_rfl
  exact ⟨_,repr_mem t,(PSet.Mem.congr_left (pairSet_congr (.refl _) es)).mpr ts,tq⟩

theorem of_order (dV : Ground V) (hc : C ∈ V) (hr : R ∈ V) (h : SetGeneric V C R g) :
    Context V C R g (regular (Point C R)) (@repr C R) :=
  ⟨dV,hc,hr,point_code,regular_reflects,h⟩

end IU1794.Extension.Internal.Ordinary.Total
end
