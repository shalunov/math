import ConstantOrInjective

/-! Least-Supports, proof of ls:idealprime. Restrict the given homomorphism
to a copy of the original source by applying ls:injective once. -/

namespace LS.IdealPrime

def Copy {J : Type} (g : X J → X J) : Prop :=
  Continuous g ∧ Function.Injective g ∧ ∀ x y, P (g x) (g y) ↔ P x y

def Hom {J : Type} {Y : Type*} (F : Setoid Y) (f : X J → Y) : Prop :=
  ∀ x y, P x y → F.r (f x) (f y)

theorem Copy.comp {J : Type} {g h : X J → X J} (hg : Copy g) (hh : Copy h) :
    Copy (g ∘ h) :=
  ⟨hg.1.comp hh.1, hg.2.1.comp hh.2.1, fun x y => (hg.2.2 _ _).trans (hh.2.2 x y)⟩

theorem copy_of_cells {J : Type} {g : X J → X J} (h : Continuous g)
    (hc : ∀ x y c, g x c = g y c ↔ x c = y c) : Copy g := by
  refine ⟨h, fun x y he => funext fun c => (hc x y c).mp (congrFun he c), ?_⟩
  intro x y
  unfold P
  simp only [hc]

/-- In the constant case the copy is already mapped into one F-class.
In the other case we retain the homomorphism on the entire new domain. -/
theorem prepare_hom {J : Type} [Countable J] [Nonempty J]
    {Y : Type*} [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (hJ : Finite J → Subsingleton J) {F : Setoid Y} {f : X J → Y}
    (hf : Measurable f) (hhom : Hom F f) :
    ∃ g : X J → X J, Copy g ∧ Hom F (f ∘ g) ∧
      ((∃ y, ∀ x, F.r (f (g x)) y) ∨ (Continuous (f ∘ g) ∧ Function.Injective (f ∘ g))) := by
  obtain ⟨g, hc, hi, hp, hcase⟩ := constant_or_injective hJ f hf
  refine ⟨g, ⟨hc, hi, hp⟩, fun x y h => hhom _ _ ((hp x y).mpr h), ?_⟩
  rcases hcase with ⟨y, hy⟩ | ⟨hfc, hfi⟩
  · left
    refine ⟨y, fun x => ?_⟩
    rw [hy _ ⟨x, rfl⟩]
  · right
    exact ⟨hfc.comp_continuous hc (fun x => ⟨x, rfl⟩),
      fun x y h => hi (hfi ⟨x, rfl⟩ ⟨y, rfl⟩ h)⟩

end LS.IdealPrime
