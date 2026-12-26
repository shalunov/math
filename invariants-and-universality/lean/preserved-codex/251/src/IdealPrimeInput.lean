import ClassField

/-! The direct consumer of ls:injective for the two original sources.
No common-point theorem or axiom is introduced here. -/

open Set Function

namespace LS.IdealPrime

universe v u

variable {J : Type} {Y : Type u} {F : Setoid Y} {f : X J → Y}

/-- The continuous injective copy required in lines 1055–1057. -/
def SingleClass (F : Setoid Y) (f : X J → Y) : Prop :=
  ∃ g : X J → X J, Copy g ∧ ∃ y, ∀ x, F.r (f (g x)) y

/-- Receive a point in the intersection of the sections of this particular
relation, on the indicated cellwise copy. The composite is the required copy. -/
theorem receive_point {g r : X J → X J} (hg : Copy g)
    (hr : Continuous r) (hc : ∀ x y c, r x c = r y c ↔ x c = y c)
    (hp : (⋂ x, {y | (r x,y) ∈ relation F (f ∘ g)}).Nonempty) :
    Copy (g ∘ r) ∧ ∃ y, ∀ x, F.r (f ((g ∘ r) x)) y := by
  obtain ⟨y,hy⟩ := hp
  exact ⟨hg.comp (copy_of_cells hr hc), y, fun x => mem_iInter.mp hy x⟩

variable [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- The residual branch exhibits the actual first copy g and every field
premise for the continuous injective homomorphism f ∘ g. The final implication
only consumes the output of the separate common-point problem. -/
def Prepared (I : Idealistic F) (f : X J → Y) : Prop :=
  SingleClass F f ∨
    ∃ g : X J → X J, Copy g ∧ Hom F (f ∘ g) ∧
      Continuous (f ∘ g) ∧ Injective (f ∘ g) ∧
      FieldInput.{v,u} (ideals I.toAssignment (f ∘ g)) (relation F (f ∘ g)) ∧
      (∀ r : X J → X J, Continuous r → Injective r →
        (∀ x y c, r x c = r y c ↔ x c = y c) →
        (⋂ x, {y | (r x,y) ∈ relation F (f ∘ g)}).Nonempty → SingleClass F f)

theorem prepare_idealprime [Countable J] [Nonempty J] (hJ : Finite J → Subsingleton J)
    (I : Idealistic F) (hf : Measurable f) (hh : Hom F f) : Prepared.{v,u} I f := by
  obtain ⟨g,hg,hhom,hcase⟩ := prepare_hom hJ hf hh
  rcases hcase with done | ⟨hc,hi⟩
  · exact Or.inl ⟨g,hg,done⟩
  · refine Or.inr ⟨g,hg,hhom,hc,hi,class_field I hc hi hhom,?_⟩
    intro r hr _ hcell hpoint
    exact ⟨g ∘ r,receive_point hg hr hcell hpoint⟩

/-- The literal singleton column set, for E₁. -/
theorem prepare_one (I : Idealistic F) {h : X OneColumn → Y}
    (hf : Measurable h) (hh : Hom F h) : Prepared.{v,u} I h :=
  prepare_idealprime (fun _ => inferInstance) I hf hh

/-- Countably many columns, for the countable power of E₁. -/
theorem prepare_omega (I : Idealistic F) {h : X ℕ → Y}
    (hf : Measurable h) (hh : Hom F h) : Prepared.{v,u} I h :=
  prepare_idealprime (fun _ => (_root_.not_finite ℕ).elim) I hf hh

end LS.IdealPrime
