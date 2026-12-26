import IU931MeasureCategory

/-! §9.3.1, product arm. A finite family of countable relations and a
single joint smooth invariant give a countable Borel target. -/

namespace InvariantsUniversality.ProductsAndOrbit931
open Set MeasureTheory HKLColoring

universe u v

def EC {X : Type u} [MeasurableSpace X] (E : Setoid X) : Prop :=
  ∃ (Z : Type v) (_ : MeasurableSpace Z) (_ : StandardBorelSpace Z)
    (R : Setoid Z) (f : X → Z), MeasureCategory.Reduction E R f ∧
      ∀ z, {w | R z w}.Countable

def Smooth {X : Type u} [MeasurableSpace X] (E : Setoid X) : Prop :=
  ∃ f : X → ℝ, Measurable f ∧ ∀ x y, E x y ↔ f x = f y

def productRel {X : ℕ → Type u} (E : ∀ n, Setoid (X n)) : Setoid ((n : ℕ) → X n) :=
  ⟨fun x y => ∀ n, E n (x n) (y n),
    ⟨fun x n => (E n).refl (x n), fun h n => (E n).symm (h n),
      fun h k n => (E n).trans (h n) (k n)⟩⟩

private theorem pi_borel {I : Type} [Countable I] {X : I → Type u}
    [∀ n, MeasurableSpace (X n)] {E : ∀ n, Setoid (X n)}
    (h : ∀ n, MeasurableSet (graphOf (E n))) :
    MeasurableSet {p : (∀ i, X i) × (∀ i, X i) | ∀ n, E n (p.1 n) (p.2 n)} := by
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun n => (h n).preimage
    (((measurable_pi_apply n).comp measurable_fst).prodMk
      ((measurable_pi_apply n).comp measurable_snd))

variable {X : ℕ → Type u} [∀ n, MeasurableSpace (X n)] {E : ∀ n, Setoid (X n)}

theorem product_borel (h : ∀ n, MeasurableSet (graphOf (E n))) :
    MeasurableSet (graphOf (productRel E)) :=
  pi_borel h

/-- Keep the given countable targets at exactly the nonsmooth indices.
All smooth indices contribute just one tuple, fixed throughout a class. -/
theorem finite_ec [∀ n, StandardBorelSpace (X n)]
    (h : ∀ n, EC.{u,v} (E n)) (fin : {n | ¬ Smooth (E n)}.Finite) :
    EC.{u,v} (productRel E) := by
  let I := {n | ¬ Smooth (E n)}
  let J := {n | Smooth (E n)}
  let : Finite I := fin.to_subtype
  choose Z mZ sZ R f d hc using h
  let : ∀ n, MeasurableSpace (Z n) := mZ
  let : ∀ n, StandardBorelSpace (Z n) := sZ
  have hj (j : J) : Smooth (E j) := j.property
  choose g mg eg using hj
  let A := (i : I) → Z i
  let B := J → ℝ
  let T : Setoid A :=
    ⟨fun a b => ∀ i : I, R i (a i) (b i),
      ⟨fun a i => (R i).refl (a i), fun h' i => (R i).symm (h' i),
        fun h' k i => (R i).trans (h' i) (k i)⟩⟩
  let S := Setoid.prod T (⟨Eq, eq_equivalence⟩ : Setoid B)
  let F (x : ∀ n, X n) : A × B := (fun i => f i (x i), fun j => g j (x j))
  have mT : MeasurableSet (graphOf T) := pi_borel (E := fun i : I => R i)
    (fun i => (d i).target)
  refine ⟨A × B, inferInstance, inferInstance, S, F,
    ⟨product_borel (fun n => (d n).source), ?_, ?_, ?_⟩, ?_⟩
  · exact (mT.preimage ((measurable_fst.comp measurable_fst).prodMk
      (measurable_fst.comp measurable_snd))).inter
      (measurableSet_eq_fun (measurable_snd.comp measurable_fst)
        (measurable_snd.comp measurable_snd))
  · exact (measurable_pi_iff.mpr fun i : I => (d i).borel.comp (measurable_pi_apply i.val)).prodMk
      (measurable_pi_iff.mpr fun j : J => (mg j).comp (measurable_pi_apply j.val))
  · intro x y
    constructor
    · intro e
      exact ⟨fun i => ((d i).rel _ _).mp (e i),
        funext fun j => (eg j _ _).mp (e j)⟩
    · intro e n
      by_cases hs : Smooth (E n)
      · exact (eg ⟨n, hs⟩ _ _).mpr (congrFun e.2 ⟨n, hs⟩)
      · exact ((d n).rel _ _).mpr (e.1 ⟨n, hs⟩)
  · intro z
    have ct : {a : A | T z.1 a}.Countable :=
      countable_pi (s := fun i : I => {w | R i (z.1 i) w}) fun i => hc i _
    have cp := ct.prod (countable_singleton z.2)
    refine Set.Countable.mono ?_ cp
    intro w hw
    exact ⟨hw.1, hw.2.symm⟩

end InvariantsUniversality.ProductsAndOrbit931
