import IU1772SignedPrefix
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 4600000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed
open IUActualGroundForcing ZFSet
variable {M D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {P : InternalForcing M}

/-! Read the marks of an actual successor condition. No enumeration
of the successor, its filter, or its alphabet is needed. -/

namespace Inputs
variable (d : Inputs P n t j U F H)
include d

def TagEvents : ZFSet.{u} :=
  pairSep (fun a r => split M r fun _ f => pair j a ∈ f) (letters t) d.next.carrier

theorem tagEvents_mem : d.TagEvents ∈ M := by
  have v := two d.index d.vertices
  exact relation d.space (letters_mem d.space d.vertices) d.next.carrier_mem v _
    (splitTest d.space Slot.new (fun y _ f => pair j y.2.1 ∈ f)
      (Test.edge d.space (parameter v 0).up.up.up.up Slot.new.up.up.up Slot.new))

theorem tagEvents_sub : d.TagEvents ⊆ prod (letters t) d.next.carrier := rel_sub

theorem letter_of_entry (m : pair p f ∈ d.next.carrier) (e : pair j a ∈ f) :
    a ∈ letters t :=
  (pair_mem_prod.mp ((short_iff.mp (d.carrier.mp m).2.1).1 e)).2

theorem tagEvent_iff : pair a (pair p f) ∈ d.TagEvents ↔
    pair p f ∈ d.next.carrier ∧ pair j a ∈ f := by
  refine rel_pair.trans ⟨fun h => ⟨h.2.1,(split_iff.mp h.2.2).2.2⟩,?_⟩
  rintro ⟨m,h⟩
  obtain ⟨hp,hf,_⟩ := d.carrier.mp m
  exact ⟨d.letter_of_entry m h,m,split_iff.mpr
    ⟨P.down P.carrier_mem hp,(short_iff.mp hf).2.1,h⟩⟩

def Marks (G : Set d.next.Conditions) (a : ZFSet.{u}) :=
  ∃ r ∈ G, ∃ p f, r.val = pair p f ∧ pair j a ∈ f

theorem marks_iff {G : Set d.next.Conditions} :
    d.Marks G a ↔ ∃ r ∈ G, pair a r.val ∈ d.TagEvents := by
  refine exists_congr fun r => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨p,f,e,l⟩
    rw [e]
    exact d.tagEvent_iff.mpr ⟨e ▸ r.property,l⟩
  · intro h
    obtain ⟨p,_,f,_,e,_⟩ := mem_pairSep.mp r.property
    rw [e] at h
    exact ⟨p,f,e,(d.tagEvent_iff.mp h).2⟩

theorem tag_name (B : GroundZF M) :
    ∃ Z : Code d.next, ReadsTable d.next d.TagEvents Z ∧
      ∀ G : Set d.next.Conditions, Generic d.next G →
        ∀ a, a ∈ Z.get G ↔ d.Marks G a := by
  obtain ⟨Z,h⟩ := reify d.next B (letters_mem d.space d.vertices) d.tagEvents_mem d.tagEvents_sub
  exact ⟨Z,h,fun _ g _ => (h g _).trans (d.marks_iff).symm⟩

/-- A ground subset of the actual successor for each target. -/
def markedAt (z : ZFSet.{u}) :=
  ZFSet.sep (fun r => ∃ x ∈ insert t t, pair (pair x z) r ∈ d.TagEvents) d.next.carrier

theorem markedAt_mem (hz : z ∈ t) : d.markedAt z ∈ M := by
  have W := d.space
  have v := (two (W.down d.vertices hz) d.tagEvents_mem).cons (insert_mem W d.vertices d.vertices)
  obtain ⟨X,hx,e⟩ := select W d.next.carrier_mem v
    (Test.someIn W (parameter v 0)
      (doubleEdge W Slot.new (parameter v 1).up input.up (parameter v 2).up))
  have eq : X = d.markedAt z := by
    apply ZFSet.ext
    intro x
    rw [markedAt,mem_sep]
    exact e x
  exact eq ▸ hx

theorem markedAt_iff : pair p f ∈ d.markedAt z ↔
    pair p f ∈ d.next.carrier ∧ ∃ x ∈ insert t t, pair j (pair x z) ∈ f := by
  refine mem_sep.trans (and_congr_right fun h => exists_congr fun _ => and_congr_right fun _ => ?_)
  exact d.tagEvent_iff.trans (and_iff_right h)

end Inputs

end MixedBV.Ground.Relative.Native.Signed
end
