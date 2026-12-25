import Coding

namespace SingleRows
open FirstOrder MeasureTheory

variable {L : Language.{0,0}} [∀ k, Countable (L.Functions k)]
  [∀ k, Countable (L.Relations k)] {X : Type*} [MeasurableSpace X]
  {M N : X → L.Structure ℕ}

/-- The witness relation lives on actual sequences of matched tuples. -/
theorem branch_borel [MeasurableSpace Node] [MeasurableSingletonClass Node]
    (m : Reading M) (n : Reading N) :
    MeasurableSet {p : X × (ℕ → Node) | Branch (M p.1) (N p.1) p.2} := by
  have coord (i : ℕ) : Measurable (fun p : X × (ℕ → Node) => p.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have edge : Measurable (fun q : X × (Node × Node) => Child (M q.1) (N q.1) q.2.1 q.2.2) :=
    measurable_from_prod_countable_left fun u =>
      measurableSet_setOfPred.mp (child_borel m n u.1 u.2)
  exact (((coord 0).eq_const []).and (.forall fun i =>
    edge.comp (measurable_fst.prodMk ((coord (i+1)).prodMk (coord i))))).setOf

theorem branches_analytic [TopologicalSpace X] [PolishSpace X] [BorelSpace X]
    (m : Reading M) (n : Reading N) :
    AnalyticSet {x | ∃ f, Branch (M x) (N x) f} := by
  let : MeasurableSpace Node := ⊤
  let : MeasurableSingletonClass Node := ⟨fun _ => trivial⟩
  have e : {x | ∃ f, Branch (M x) (N x) f} =
      Prod.fst '' {p : X × (ℕ → Node) | Branch (M p.1) (N p.1) p.2} := by
    ext x
    exact ⟨fun ⟨f,h⟩ => ⟨(x,f), h, rfl⟩, by rintro ⟨⟨z,f⟩,h,rfl⟩; exact ⟨f,h⟩⟩
  rw [e]
  exact (branch_borel m n).analyticSet_image measurable_fst

end SingleRows
