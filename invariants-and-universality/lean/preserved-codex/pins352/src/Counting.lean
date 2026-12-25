import Signature

open Set Filter Function Cardinal
open scoped Classical
namespace Pins
noncomputable section
universe u x
variable {X : Type x} [MeasurableSpace X] {F : Setoid X}

/-- A set of distinct representatives meeting every virtual class.
The domain of forcing presentations itself may live in a higher universe. -/
structure Catalogue (F : Setoid X) where
  I : Type u
  rep : I → Virtual.{u,x} F
  sep : ∀ i j, Eqv F (rep i).t (rep j).t → i = j
  total : ∀ a : Virtual.{u,x} F, ∃ i, Eqv F a.t (rep i).t

theorem has_catalogue [StandardBorelSpace X]
    (mF : MeasurableSet {p : X × X | F.r p.1 p.2}) : Nonempty (Catalogue.{u,x} F) := by
  obtain ⟨A,c,hc⟩ := small_signature.{u,x} F mF
  let t (i : range c) := i.property.choose
  have hit (a : Virtual.{u,x} F) : ∃ i, Eqv F a.t (t i).t := by
    let i : range c := ⟨c a,mem_range_self a⟩
    exact ⟨i,hc _ _ i.property.choose_spec.symm⟩
  let R : Setoid (range c) :=
    ⟨fun i j => Eqv F (t i).t (t j).t, fun i => (t i).stable,
      fun h => h.flip, fun h k => virtual_trans mF h k⟩
  refine ⟨⟨Quotient R,fun i => t i.out,fun i j h => Quotient.out_equiv_out.mp h,?_⟩⟩
  intro a
  obtain ⟨i,hi⟩ := hit a
  let j := Quotient.mk R i
  have e : R.r i j.out := Quotient.exact j.out_eq.symm
  exact ⟨j,virtual_trans mF hi e⟩

def vCard (F : Setoid X) : Cardinal.{u} :=
  sInf (range (fun c : Catalogue.{u,x} F => #c.I))

def uCard (F : Setoid X) : Cardinal.{u} :=
  sInf {μ : Cardinal.{u} | ℵ₀ ≤ μ ∧ Supports μ F}

/-- The strict inequality is inside the quantifier over classes. -/
def StrictBound (κ : Cardinal.{u}) (F : Setoid X) : Prop :=
  ∀ a : Virtual.{u,x} F, ∃ b : Virtual.{u,x} F, #b.P < κ ∧ Eqv F a.t b.t

def pinCard (F : Setoid X) : Cardinal.{u} :=
  sInf {κ : Cardinal.{u} | StrictBound κ F}

theorem Catalogue.v_eq (c : Catalogue.{u,x} F)
    (mF : MeasurableSet {p : X × X | F.r p.1 p.2}) : vCard.{u,x} F = #c.I := by
  apply IsLeast.csInf_eq
  refine ⟨mem_range_self c,?_⟩
  rintro _ ⟨d,rfl⟩
  choose f hf using fun i => d.total (c.rep i)
  apply mk_le_of_injective (f := f)
  intro i j he
  have hi := hf i
  rw [he] at hi
  exact c.sep _ _ (virtual_trans mF hi (hf j).flip)

theorem supports_iff_reps {μ : Cardinal.{u}} :
    Supports μ F ↔ ∀ a : Virtual.{u,x} F, ∃ b : Virtual.{u,x} F, #b.P ≤ μ ∧ Eqv F a.t b.t := by
  constructor
  · intro h a
    obtain ⟨Q,o,e,k,s,ns,ss,ts⟩ := h a.P a.t a.name a.stable
    exact ⟨⟨Q,s,ns,ss⟩,k,ts⟩
  · intro h P o e t nt tt
    obtain ⟨b,k,eq⟩ := h ⟨P,t,nt,tt⟩
    exact ⟨b.P,b.ord,b.ne,k,b.t,b.name,b.stable,eq⟩

theorem supports_mono {μ ν : Cardinal.{u}} (h : Supports μ F) (le : μ ≤ ν) :
    Supports ν F := by
  rw [supports_iff_reps] at *
  intro a
  obtain ⟨b,hb,eq⟩ := h a
  exact ⟨b,hb.trans le,eq⟩

theorem strict_succ_iff {μ : Cardinal.{u}} :
    StrictBound (Order.succ μ) F ↔ Supports μ F := by
  rw [supports_iff_reps]
  simp only [StrictBound,Order.lt_succ_iff]

end
end Pins
#print axioms Pins.has_catalogue
#print axioms Pins.Catalogue.v_eq
#print axioms Pins.strict_succ_iff
