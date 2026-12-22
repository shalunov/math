module

public import TableReduction

@[expose] public section

open Set Function Filter MeasureTheory

set_option linter.style.haveILetI false

namespace InvariantsUniversality.ChartTable

/-- File-local meaning of the book's finite approximation. Each stage
preserves the actual compared tuples and refines the base comparison. -/
def approximate {X : ℕ → Type*} {n : ℕ} (F : ∀ i, X i → X i → Prop)
    (e : ∀ i, ℕ → X i → X i) (G : ℕ → ∀ i, X i → X i → Prop)
    (m : ℕ) (a b : Table (n := n) e) : Prop :=
  compare F e a b ∧ ∀ i : Fin n, G m i.val (a.val.1 i) (b.val.1 i)

/-- Countable coherent table relations inherit finite Borel approximants.
The result intentionally does not invoke Dougherty–Jackson–Kechris. -/
theorem finite_borel_approximants
    {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]
    {F : ∀ i, X i → X i → Prop} {e : ∀ i, ℕ → X i → X i}
    (hF : ∀ i, Equivalence (F i)) (hB : ∀ i, MeasurableSet {p : X i × X i | F i p.1 p.2})
    (he : ∀ i x y, F i x y ↔ ∃ j, e i j x = y) (heB : ∀ i j, Measurable (e i j))
    (G : ℕ → ∀ i, X i → X i → Prop)
    (hG : ∀ m i, Equivalence (G m i))
    (hGB : ∀ m i, MeasurableSet {p : X i × X i | G m i p.1 p.2})
    (hfin : ∀ m i x, {y | G m i x y}.Finite)
    (hmono : ∀ m m', m ≤ m' → ∀ i x y, G m i x y → G m' i x y)
    (hexh : ∀ i x y, F i x y → ∃ m, G m i x y) (n : ℕ) :
    (∀ m, Equivalence (approximate (n := n) F e G m)) ∧
    (∀ m, MeasurableSet {p : Table (n := n) e × Table (n := n) e |
      approximate F e G m p.1 p.2}) ∧
    (∀ m (a : Table (n := n) e), {b | approximate F e G m a b}.Finite) ∧
    (∀ m m', m ≤ m' → ∀ a b : Table (n := n) e,
      approximate F e G m a b → approximate F e G m' a b) ∧
    ∀ a b : Table (n := n) e, compare F e a b ↔ ∃ m, approximate F e G m a b := by
  classical
  let hf := compare_equivalence hF he n
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro m
    exact ⟨fun a => ⟨hf.refl a,fun i => (hG m i.val).refl _⟩,
      fun h => ⟨hf.symm h.1,fun i => (hG m i.val).symm (h.2 i)⟩,
      fun h h' => ⟨hf.trans h.1 h'.1,fun i => (hG m i.val).trans (h.2 i) (h'.2 i)⟩⟩
  · intro m
    rw [show {p : Table (n := n) e × Table (n := n) e | approximate F e G m p.1 p.2} =
      {p | compare F e p.1 p.2} ∩
        (⋂ i : Fin n, {p | G m i.val (p.1.val.1 i) (p.2.val.1 i)}) by
          ext; simp [approximate]]
    refine (measurableSet_compare heB n hB).inter (MeasurableSet.iInter fun i => ?_)
    have hp : Measurable (fun a : Table (n := n) e × Table (n := n) e =>
        (a.1.val.1 i,a.2.val.1 i)) :=
      ((((measurable_pi_apply i).comp measurable_fst).comp
        (measurable_subtype_coe.comp measurable_fst)).prodMk
       (((measurable_pi_apply i).comp measurable_fst).comp
        (measurable_subtype_coe.comp measurable_snd)))
    exact (hGB m i.val).preimage hp
  · intro m a
    let D := {b | approximate F e G m a b}
    let B (i : Fin n) := {y | G m i.val (a.val.1 i) y}
    let f (b : D) : ∀ i, B i := fun i => ⟨b.val.val.1 i,b.property.2 i⟩
    haveI (i : Fin n) : Finite (B i) := (hfin m i.val _).to_subtype
    haveI : Finite D := Finite.of_injective f (by
      intro b c hbc
      have heq : b.val.val.1 = c.val.val.1 :=
        funext fun i => congrArg Subtype.val (congrFun hbc i)
      have hcmp : compare F e b.val c.val := hf.trans (hf.symm b.property.1) c.property.1
      exact Subtype.ext (Subtype.ext (Prod.ext heq (funext fun k => funext fun t =>
        hcmp.2 k t t (congrArg (fun v => decode e v t) heq)))))
    exact D.toFinite
  · intro m m' h a b hab
    exact ⟨hab.1,fun i => hmono m m' h _ _ _ (hab.2 i)⟩
  · intro a b
    constructor
    · intro hab
      choose m hm using fun i : Fin n => hexh i.val _ _ (hab.1 i)
      let M := Finset.univ.sup m
      exact ⟨M,hab,fun i => hmono (m i) M (Finset.le_sup (Finset.mem_univ i)) _ _ _ (hm i)⟩
    · rintro ⟨m,hm⟩
      exact hm.1

end InvariantsUniversality.ChartTable

end

