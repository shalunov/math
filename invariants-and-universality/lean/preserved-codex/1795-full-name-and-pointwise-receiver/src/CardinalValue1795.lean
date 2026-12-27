import FaceValuesMinimum1795

/-! The size of an arbitrary bound name is counted after evaluation.
Its active indices are identified exactly by equality at this point. -/
noncomputable section
namespace IU1795.Full
open Cardinal EastonBV EastonBV.Name EastonBV.SetFormula IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Full
universe u
variable {Ω X Y Z I : Type u} {κ θ q : Cardinal.{u}} {w : Ω}
variable {T : Obj Ω}

abbrev Active (w : Ω) (T : Obj Ω) := {i : T.idx // w ∈ T.weight i}

def atRel (w : Ω) (T : Obj Ω) : Setoid (Active w T) where
  r i j := EqAt w (T.item i.val) (T.item j.val)
  iseqv := ⟨fun _ => .refl _,fun h => EqAt.symm h,fun h k => EqAt.trans h k⟩

abbrev Elements (w : Ω) (T : Obj Ω) := Quotient (atRel w T)
abbrev sizeAt (w : Ω) (T : Obj Ω) : Cardinal.{u} := #(Elements w T)

def actual (w : Ω) (T : Obj Ω) : Code w T (Elements w T) where
  put x := T.item x.out.val
  typed x := by
    unfold Holds mem
    exact (supAt _ _).mpr ⟨x.out.val,x.out.property,EqAt.refl _⟩
  inj := by
    intro x y h
    have e : Quotient.mk (atRel w T) x.out = Quotient.mk (atRel w T) y.out := Quotient.sound h
    exact x.out_eq.symm.trans (e.trans y.out_eq)
  cover z h := by
    unfold Holds mem at h
    obtain ⟨i,hi,e⟩ := (supAt _ _).mp h
    let a : Active w T := ⟨i,hi⟩
    let x := Quotient.mk (atRel w T) a
    have eq : EqAt w (T.item x.out.val) (T.item a.val) := Quotient.exact x.out_eq
    exact ⟨x,EqAt.trans e eq.symm⟩

theorem Code.size (r : Code w T X) : sizeAt w T = #X := by
  have h (i : Elements w T) := r.cover _ ((actual w T).typed i)
  choose f hf using h
  have hi : Function.Injective f := by
    intro i j e
    have hi := hf i
    rw [e] at hi
    exact (actual w T).inj (hi.trans (hf j).symm)
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨i,hx⟩ := (actual w T).cover _ (r.typed x)
    exact ⟨i,r.inj ((hf i).symm.trans hx.symm)⟩
  exact Cardinal.eq.mpr ⟨Equiv.ofBijective _ ⟨hi,hs⟩⟩

theorem sizeChecked (w : Ω) (X : Type u) : sizeAt w (checkedCarrier (Set Ω) X) = #X :=
  (codes w X).size

theorem sizeOrdinal (w : Ω) (θ : Cardinal.{u}) : sizeAt w (ord (Set Ω) θ) = θ :=
  (colors w θ).size.trans (mk_ord_toType _)

variable {B : Type u} [CompleteBooleanAlgebra B]

/-- Only the exact Boolean tests used by the guest argument. The third
argument is a name for a set, with no designated cardinal attached. -/
def dataValue (κ q : Cardinal.{u}) (T : Name B) : B :=
  continuum B κ ⊓ ((⨆ f : Color q → Name B, bij (Power.name B κ) f) ⊓
    ((Power.onto (ord B κ) T)ᶜ ⊓ allValues κ q T))

theorem dataOfNames (h : AllNames B κ θ) :
    dataValue κ (2 ^ κ) (ord B θ) = continuum B κ := by
  obtain ⟨e⟩ := h.2.1.enumeration
  obtain ⟨_,_,_,_,_,hx⟩ := h.2.2 2 le_rfl
  apply le_antisymm inf_le_left
  refine le_inf le_rfl (le_inf (le_iSup_of_le e.val (le_top.trans (bij_top e).ge))
    (le_inf ?_ (valuesOfNames h)))
  change continuum B κ ≤ (Power.onto (ord B κ) (ord B θ))ᶜ
  rw [show Power.onto (ord B κ) (ord B θ) = ⊥ from hx.sizes.strict,compl_bot]
  exact le_top

theorem dataAt (w : Ω) (T : Obj Ω) (κ q : Cardinal.{u}) :
    w ∈ dataValue κ q T ↔
      κ = 𝔠 ∧ q = 2 ^ κ ∧ sizeAt w T < κ ∧ IU179.FaceNumbers κ (sizeAt w T) := by
  rw [dataValue,meetAt,continuumAt,meetAt,powerAt,meetAt,Set.mem_compl_iff,
    ontoAt (colors w κ) (actual w T),mk_ord_toType,not_le]
  constructor
  · rintro ⟨e,rfl,h,u⟩
    exact ⟨e,rfl,h,(valuesAt (actual w T) e).mp u⟩
  · rintro ⟨e,rfl,h,u⟩
    exact ⟨e,rfl,h,(valuesAt (actual w T) e).mpr u⟩

end IU1795.Full
