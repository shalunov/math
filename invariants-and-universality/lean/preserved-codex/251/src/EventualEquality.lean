import IdealPrimeInput

open Function Set

namespace LS.IdealPrime

universe v u

/-- ls:idealfield, with the original field input and whole-cell law. -/
def IdealField (J : Type) : Prop :=
  ∀ {Y : Type u} [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (K : X J → SmallIdeal Y) (R : Set (X J × Y)), FieldInput.{v,u} K R →
    ∃ r : X J → X J, Continuous r ∧ Injective r ∧
      (∀ x y c, r x c = r y c ↔ x c = y c) ∧ ∃ y, ∀ x, (r x,y) ∈ R

variable {J : Type} {Y : Type u} {F : Setoid Y}

theorem distinct_classes : ¬ P (0 : X OneColumn) 1 := by
  intro h
  obtain ⟨m,hm⟩ := (h ⟨0,rfl⟩).exists
  exact (zero_ne_one : (0 : ZMod 2) ≠ 1) (congrFun hm 0)

def DirectedPrime (J : Type) [MeasurableSpace Y] (F : Setoid Y) : Prop :=
  ∀ f : X J → Y, Measurable f → Hom F f →
    ∃ g : X J → X J, Measurable g ∧ (∀ x y, P (g x) (g y) ↔ P x y) ∧
      ∃ y, MapsTo f (range g) (cls F y)

theorem directed [Countable J] [MeasurableSpace Y]
    (h : ∀ f : X J → Y, Measurable f → Hom F f → SingleClass F f) :
    DirectedPrime J F := by
  intro f hf hh
  obtain ⟨g,hg,y,hy⟩ := h f hf hh
  refine ⟨g,hg.1.measurable,hg.2.2,y,?_⟩
  rintro _ ⟨x,rfl⟩
  exact F.iseqv.symm (hy x)

variable [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]

theorem finish_prepared (field : IdealField.{v,u} J) {I : Idealistic F}
    {f : X J → Y} (p : Prepared.{v,u} I f) : SingleClass F f := by
  rcases p with done | ⟨g,hg,_,_,_,hin,_⟩
  · exact done
  · obtain ⟨r,hr,_,hc,y,hy⟩ := field (ideals I.toAssignment (f ∘ g)) (relation F (f ∘ g)) hin
    exact ⟨g ∘ r, hg.comp (copy_of_cells hr hc), y, hy⟩

theorem idealprime_one (field : IdealField.{v,u} OneColumn) (I : Idealistic F)
    (f : X OneColumn → Y) (hf : Measurable f) (hh : Hom F f) : SingleClass F f :=
  finish_prepared field (prepare_one I hf hh)

theorem idealprime_omega (field : IdealField.{v,u} ℕ) (I : Idealistic F)
    (f : X ℕ → Y) (hf : Measurable f) (hh : Hom F f) : SingleClass F f :=
  finish_prepared field (prepare_omega I hf hh)

theorem directed_one (field : IdealField.{v,u} OneColumn) (I : Idealistic F) :
    DirectedPrime OneColumn F := directed (idealprime_one field I)

theorem directed_omega (field : IdealField.{v,u} ℕ) (I : Idealistic F) :
    DirectedPrime ℕ F := directed (idealprime_omega field I)

theorem cmr45_6 (field : IdealField.{v,u} OneColumn) (I : Idealistic F) :
    ¬ ∃ f : X OneColumn → Y, Measurable f ∧ ∀ x y, P x y ↔ F.r (f x) (f y) := by
  rintro ⟨f,hf,hred⟩
  have hh : Hom F f := fun x y => (hred x y).mp
  obtain ⟨g,hg,y,hy⟩ := idealprime_one field I f hf hh
  have hne : ¬ P (g 0) (g 1) := fun h => distinct_classes ((hg.2.2 0 1).mp h)
  exact hne ((hred _ _).mpr (F.iseqv.trans (hy 0) (F.iseqv.symm (hy 1))))

end LS.IdealPrime
