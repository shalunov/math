import IUGregoryPrintedFirstJumpConditionalThreeArms

namespace InvariantsUniversality.HomogeneousHost

open Set Function MeasureTheory
open InvariantsUniversality.GregoryFragment
open scoped Classical

variable {X : Type*} [MeasurableSpace X]

/-- Either one coordinate already takes uncountably many values, or the
whole invariant is a subset of a single countable set. In the latter case
its membership bits separate the classes. -/
private theorem borel_marker (F : Setoid X) (below : PrintedInjectiveFirstJumpReduction F)
    (many : ¬ Countable (Quotient F)) :
    ∃ s : X → Cantor, ∃ g : X → ValueList, Measurable s ∧ Measurable g ∧
      ¬ (range s).Countable ∧ ∀ x y, F.r x y → ∃ i, s x = g y i := by
  obtain ⟨f,mf,red⟩ := below
  let g (x : X) := (f x).val
  have mg : Measurable g := measurable_subtype_coe.comp mf
  by_cases small : ∀ i, (range (fun x => g x i)).Countable
  · let S := ⋃ i, range (fun x => g x i)
    have mem (x : X) (i : ℕ) : g x i ∈ S := mem_iUnion.mpr ⟨i,mem_range_self x⟩
    obtain ⟨x₀⟩ : Nonempty X := by
      cases isEmpty_or_nonempty X with
      | inl h => exact (many inferInstance).elim
      | inr h => exact h
    let _ : Countable S := (countable_iUnion small).to_subtype
    let _ : Nonempty S := ⟨⟨g x₀ 0,mem x₀ 0⟩⟩
    obtain ⟨e,onto⟩ := exists_surjective_nat S
    let s (x : X) (n : ℕ) := decide ((e n).val ∈ range (g x))
    have ms : Measurable s := by
      refine measurable_pi_iff.mpr fun n => ?_
      have test : MeasurableSet {x | (e n).val ∈ range (g x)} := by
        change MeasurableSet {x | ∃ i, g x i = (e n).val}
        rw [ofPred_exists]
        exact MeasurableSet.iUnion fun i =>
          ((measurable_pi_apply i).comp mg) (measurableSet_singleton (e n).val)
      refine measurable_to_countable' fun b => ?_
      change MeasurableSet {x | s x n = b}
      cases b
      · simp only [s,decide_eq_false_iff_not]
        exact test.compl
      · simp only [s,decide_eq_true_eq]
        exact test
    have eqv (x y : X) : F.r x y ↔ s x = s y := by
      rw [red]
      change range (g x) = range (g y) ↔ s x = s y
      constructor
      · intro h
        funext n
        exact congrArg (fun P : Prop => decide P) (propext (by rw [h]))
      · intro h
        have sub (v w : X) (k : s v = s w) : range (g v) ⊆ range (g w) := by
          rintro _ ⟨i,rfl⟩
          obtain ⟨n,hn⟩ := onto ⟨g v i,mem v i⟩
          have a : (e n).val = g v i := congrArg Subtype.val hn
          have hit : s v n = true := by
            apply decide_eq_true
            rw [a]
            exact mem_range_self i
          rw [k] at hit
          have out : (e n).val ∈ range (g w) := of_decide_eq_true hit
          rwa [a] at out
        exact Subset.antisymm (sub x y h) (sub y x h.symm)
    refine ⟨s,fun x _ => s x,ms,measurable_pi_iff.mpr (fun _ => ms),?_,
      fun x y h => ⟨0,(eqv x y).mp h⟩⟩
    intro smallS
    let _ : Countable (range s) := smallS.to_subtype
    let r (q : Quotient F) : range s := ⟨s q.out,mem_range_self q.out⟩
    have inj : Injective r := by
      intro q t h
      have rel := (eqv q.out t.out).mpr (congrArg Subtype.val h)
      exact (Quotient.out_eq q).symm.trans ((Quotient.sound rel).trans (Quotient.out_eq t))
    exact many inj.countable
  · obtain ⟨i,hi⟩ := not_forall.mp small
    refine ⟨fun x => g x i, g, (measurable_pi_apply i).comp mg, mg, hi, ?_⟩
    intro x y h
    have same : range (g x) = range (g y) := (red x y).mp h
    obtain ⟨j,hj⟩ : g x i ∈ range (g y) := by rw [← same]; exact mem_range_self i
    exact ⟨j,hj.symm⟩

/-- A single continuous parametrization of the graph keeps the marker and
the entire covering list attached to the same original point. -/
theorem host_marker {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    (F : Setoid X) (below : PrintedInjectiveFirstJumpReduction F)
    (many : ¬ Countable (Quotient F)) :
    ∃ p : (ℕ → ℕ) → X, Measurable p ∧
      ∃ s : (ℕ → ℕ) → (ℕ → Bool), ∃ g : (ℕ → ℕ) → ℕ → (ℕ → Bool),
        Continuous s ∧ Continuous g ∧ ¬ (Set.range s).Countable ∧
        ∀ x y, F.r (p x) (p y) → ∃ i, s x = g y i := by
  obtain ⟨s,g,ms,mg,large,hit⟩ := borel_marker F below many
  let _ := upgradeStandardBorel X
  let h (x : X) := (x,s x,g x)
  have mh : Measurable h := measurable_id.prodMk (ms.prodMk mg)
  have graph : AnalyticSet (range h) := by
    simpa only [image_univ] using MeasurableSet.univ.analyticSet_image mh
  rw [AnalyticSet] at graph
  rcases graph with empty | ⟨f,cf,rf⟩
  · refine (large ?_).elim
    refine countable_empty.mono ?_
    rintro _ ⟨x,rfl⟩
    exact (show h x ∈ (∅ : Set (X × Cantor × ValueList)) by rw [← empty]; exact mem_range_self x).elim
  have read (u : ℕ → ℕ) : s (f u).1 = (f u).2.1 ∧ g (f u).1 = (f u).2.2 := by
    obtain ⟨x,hx⟩ : f u ∈ range h := by rw [← rf]; exact mem_range_self u
    rw [← hx]
    exact ⟨rfl,rfl⟩
  refine ⟨fun x => (f x).1,cf.fst.measurable,fun x => (f x).2.1,fun y => (f y).2.2,
    cf.snd.fst,cf.snd.snd,?_,?_⟩
  · intro small
    apply large
    apply small.mono
    rintro _ ⟨x,rfl⟩
    obtain ⟨u,hu⟩ : h x ∈ range f := by rw [rf]; exact mem_range_self x
    exact ⟨u,congrArg (fun z : X × Cantor × ValueList => z.2.1) hu⟩
  · intro x y hxy
    change ∃ i, (f x).2.1 = (f y).2.2 i
    rw [← (read x).1,← (read y).2]
    exact hit _ _ hxy

end InvariantsUniversality.HomogeneousHost

#print axioms InvariantsUniversality.HomogeneousHost.host_marker
