import EvaluatedNames1794

/-! Ground poset names as ordinary hereditary sets of ordered pairs.
The valuation depends on the condition filter alone. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632
universe u
variable {B I P : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}}
  {κ θ : Cardinal.{u}} {G : Generic M B}

universe v

def Slots (k : P → PSet.{v}) (a : PSet.{v}) :=
  {s : a.Type × P // ∃ b, (a.Func s.1).Equiv (groundPair b (k s.2))}

namespace Slots
variable {k : P → PSet.{v}} {a : PSet.{v}} (s : Slots k a)

def cond : P := s.val.2
def child : PSet.{v} := s.property.choose

theorem entry : groundPair s.child (k s.cond) ∈ a :=
  PSet.mem_def.mpr ⟨s.val.1,s.property.choose_spec.symm⟩

theorem select {b : PSet.{v}} {p : P} (h : groundPair b (k p) ∈ a) :
    ∃ t : Slots k a, t.cond = p ∧ b.Equiv t.child := by
  obtain ⟨i,hi⟩ := PSet.mem_def.mp h
  let t : Slots k a := ⟨(i,p),b,hi.symm⟩
  exact ⟨t,rfl,(groundPair_inj (hi.trans t.property.choose_spec)).1⟩

theorem lt : Relation.TransGen (fun x y : PSet.{v} => x ∈ y) s.child a := by
  have h : s.child ∈ ({s.child} : PSet.{v}) := PSet.mem_singleton.mpr (.refl _)
  have g : ({s.child} : PSet.{v}) ∈ groundPair s.child (k s.cond) :=
    PSet.mem_pair.mpr (Or.inl (.refl _))
  exact .tail (.tail (.single h) g) s.entry
end Slots

def key (M : Hull.{u}) (p : P) := old M (Raw.label p)

variable [Preorder P] (H : FilterOn M P)

def val : SetObj.{u} → SetObj.{u} :=
  PSet.mem_wf.transGen.fix (C := fun _ => SetObj.{u}) fun a rec =>
    .mk {s : Slots (key (P := P) M) a // s.cond ∈ H.carrier}
      fun s => rec _ s.val.lt

theorem val_aux (z a : SetObj.{u}) :
    z ∈ val H a ↔ ∃ s : Slots (key (P := P) M) a,
      s.cond ∈ H.carrier ∧ z.Equiv (val H s.child) := by
  rw [show val H a = PSet.mk {s : Slots (key (P := P) M) a // s.cond ∈ H.carrier}
    (fun s => val H s.val.child) from WellFounded.fix_eq _ _ _,PSet.mem_def]
  exact ⟨fun ⟨s,h⟩ => ⟨_,s.property,h⟩,fun ⟨s,h,ez⟩ => ⟨⟨s,h⟩,ez⟩⟩

theorem val_congr {a b : SetObj.{u}} (h : a.Equiv b) : (val H a).Equiv (val H b) := by
  induction a using PSet.mem_wf.transGen.induction generalizing b with
  | h a ih =>
    apply PSet.Mem.ext
    intro z
    rw [val_aux,val_aux]
    constructor
    · rintro ⟨s,hs,ez⟩
      obtain ⟨t,ht,et⟩ := Slots.select ((PSet.Mem.congr_right h).mp s.entry)
      exact ⟨t,ht.symm ▸ hs,ez.trans (ih s.child s.lt et)⟩
    · rintro ⟨t,ht,ez⟩
      obtain ⟨s,hs,es⟩ := Slots.select ((PSet.Mem.congr_right h).mpr t.entry)
      exact ⟨s,hs.symm ▸ ht,ez.trans (ih s.child s.lt es.symm).symm⟩

theorem val_mem (z a : SetObj.{u}) :
    z ∈ val H a ↔ ∃ b p, groundPair b (key M p) ∈ a ∧ p ∈ H.carrier ∧ z.Equiv (val H b) := by
  rw [val_aux]
  constructor
  · rintro ⟨s,hs,ez⟩
    exact ⟨_,_,s.entry,hs,ez⟩
  · rintro ⟨b,p,h,hp,ez⟩
    obtain ⟨s,hs,es⟩ := Slots.select h
    exact ⟨s,hs.symm ▸ hp,ez.trans (val_congr H es)⟩

def Hereditary (M : Hull.{u}) (P : Type u) (a : SetObj.{u}) :=
  ∃ S : Set SetObj.{u}, (∃ b ∈ S, a.Equiv b) ∧
    ∀ b ∈ S, ∀ z ∈ b, ∃ c ∈ S, ∃ p : P, Has M p ∧ z.Equiv (groundPair c (key M p))

def extension : SetObj.{u} :=
  .mk {a : PSet.{u} // Own M a ∧ Hereditary M P (old M a)} fun a => val H (old M a.val)

theorem extension_mem (z : SetObj.{u}) :
    z ∈ extension H ↔ ∃ a ∈ base M, Hereditary M P a ∧ z.Equiv (val H a) := by
  rw [extension,PSet.mem_def]
  constructor
  · rintro ⟨a,ez⟩
    exact ⟨_,(base_mem _).mpr ⟨_,a.property.1,.refl _⟩,a.property.2,ez⟩
  · rintro ⟨a,ha,⟨S,⟨b,hb,eb⟩,hs⟩,ez⟩
    obtain ⟨t,ht,et⟩ := (base_mem _).mp ha
    exact ⟨⟨t,ht,S,⟨b,hb,et.symm.trans eb⟩,hs⟩,ez.trans (val_congr H et)⟩
end IU1794.Extension.Internal.Ordinary
end
