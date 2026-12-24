import Mathlib.MeasureTheory.Constructions.Polish.Basic

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Set Function MeasureTheory
open scoped Classical
noncomputable section

variable {X : Type u} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]

def printedRelNeighbors (E : X→X→Prop) (A : Set X) : Set X :=
  {y | ∃ x∈A,E x y}

theorem printedRelNeighbors_analytic {E : X→X→Prop} {A : Set X}
    (hE : MeasurableSet {p : X×X | E p.1 p.2}) (hA : AnalyticSet A) :
    AnalyticSet (printedRelNeighbors E A) := by
  rw [AnalyticSet] at hA
  rcases hA with rfl|⟨f,hf,rfl⟩
  · have z : printedRelNeighbors E (∅ : Set X)=∅ := by ext y; simp [printedRelNeighbors]
    rw [z]
    exact MeasurableSet.empty.analyticSet
  · have h : MeasurableSet {p : (ℕ→ℕ)×X | E (f p.1) p.2} :=
      hE.preimage ((hf.measurable.comp measurable_fst).prodMk measurable_snd)
    have e : printedRelNeighbors E (range f) = Prod.snd '' {p : (ℕ→ℕ)×X | E (f p.1) p.2} := by
      ext y
      constructor
      · rintro ⟨_,⟨a,rfl⟩,hy⟩
        exact ⟨(a,y),hy,rfl⟩
      · rintro ⟨⟨a,b⟩,hy,rfl⟩
        exact ⟨f a,mem_range_self _,hy⟩
    rw [e]
    exact h.analyticSet_image measurable_snd

/-- A symmetric Borel binary relation has a Borel independent hull
of each analytic independent set. Two Lusin separations suffice. -/
theorem printedAnalytic_independent_borel_hull {E : X→X→Prop} {A : Set X}
    (hE : MeasurableSet {p : X×X | E p.1 p.2}) (hS : ∀ {x y},E x y→E y x) (hA : AnalyticSet A)
    (hFree : ∀ x∈A,∀ y∈A,¬E x y) :
    ∃ B : Set X,MeasurableSet B ∧ A⊆B ∧ ∀ x∈B,∀ y∈B,¬E x y := by
  have h₁ : Disjoint A (printedRelNeighbors E A) := by
    rw [disjoint_left]
    rintro y hy ⟨x,hx,he⟩
    exact hFree x hx y hy he
  obtain ⟨B,hB,hBD,mB⟩ := hA.measurablySeparable (printedRelNeighbors_analytic hE hA) h₁
  have h₂ : Disjoint A (printedRelNeighbors E B) := by
    rw [disjoint_left]
    rintro y hy ⟨x,hx,he⟩
    exact (disjoint_left.mp hBD.symm) hx ⟨y,hy,hS he⟩
  obtain ⟨C,hC,hCD,mC⟩ := hA.measurablySeparable (printedRelNeighbors_analytic hE mB.analyticSet) h₂
  refine ⟨B∩C,mB.inter mC,fun x hx=>⟨hB hx,hC hx⟩,?_⟩
  intro x hx y hy he
  exact (disjoint_left.mp hCD.symm) hy.2 ⟨x,hx.1,he⟩

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printedAnalytic_independent_borel_hull
