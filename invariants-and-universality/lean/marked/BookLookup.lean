module

public import HKLEmbedding
public import AnchorObstruction
public import AnchorAdapter

@[expose] public section

open Set Function MeasureTheory

namespace InvariantsUniversality.HKLEmbedding

open AnchorLookup ChartTable

/-- Book label mr:kz-lookup. Whole compatible fibers need only be separately
smooth. The classifier is jointly Borel on the actual Borel anchor subtype;
there is no supplied family of classifiers or countable witness set. -/
theorem exists_anchored_classifier_of_smooth_fibers
    {Y P : Type*} [MeasurableSpace Y] [StandardBorelSpace Y]
    [MeasurableSpace P] [StandardBorelSpace P]
    {S : Set (Y × P)} (hS : MeasurableSet S) (E : P → P → Prop)
    (hE : Equivalence E) (hEB : MeasurableSet {v : P × P | E v.1 v.2})
    (hsm : FiberSmooth S E) :
    ∃ c : S → JPCube.Cantor, Measurable c ∧
      ∀ a b : S, c a = c b ↔ anchoredCompare E a b := by
  have := hS.standardBorel
  obtain ⟨hEq,hB⟩ := anchoredCompare_borel_equivalence S E hE hEB
  let A : Setoid S := ⟨anchoredCompare E,hEq⟩
  rcases hkl_standardBorel A hB with h | ⟨r,hr,_,hR⟩
  · exact h
  · exfalso
    refine no_e0_reduction_to_smooth_fiber_anchor hsm ⟨r,hr,fun x y => ?_⟩
    exact (TauCeti.eZero_iff_finite (x := x) (y := y)).symm.trans (hR x y)

/-- Book label mr:kz-smooth through its countable Borel trace quotient.
Unlike the earlier countable-witness specialization, this theorem needs
only the smoothness of each entire compatible fiber. No DJK endpoint at
the degree E₃ is imported or inferred here. -/
theorem exists_countable_borel_tables_of_smooth_fibers
    {P : Type*} [MeasurableSpace P] [StandardBorelSpace P] (E : P → P → Prop)
    (hE : Equivalence E) (hEB : MeasurableSet {v : P × P | E v.1 v.2})
    {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]
    (F : ∀ i, X i → X i → Prop) (hF : ∀ i, Equivalence (F i))
    (hFB : ∀ i, MeasurableSet {p : X i × X i | F i p.1 p.2})
    (hcnt : ∀ i x, {y | F i x y}.Countable)
    (h : P → ∀ i, X i) (hh : Measurable h)
    (hHom : ∀ p q, E p q → ∀ i, F i (h p i) (h q i))
    (hsm : FiberSmooth {v : (∀ i, X i) × P | ∀ i, F i (h v.2 i) (v.1 i)} E) :
    ∃ e : ∀ i, ℕ → X i → X i,
      (∀ i j, Measurable (e i j)) ∧ (∀ i x y, F i x y ↔ ∃ j, e i j x = y) ∧
      ∃ T : ∀ n, P → Table (n := n) e,
        (∀ n, StandardBorelSpace (Table (n := n) e)) ∧ (∀ n, Measurable (T n)) ∧
        (∀ n, Equivalence (compare (n := n) F e)) ∧
        (∀ n, MeasurableSet {a : Table (n := n) e × Table (n := n) e | compare F e a.1 a.2}) ∧
        (∀ n (a : Table (n := n) e), {b | compare F e a b}.Countable) ∧
        (∀ n p, (T n p).val.1 = fun i : Fin n => h p i.val) ∧
        ∀ p q, E p q ↔ ∀ n, compare F e (T n p) (T n q) := by
  let S : Set ((∀ i, X i) × P) := {v | ∀ i, F i (h v.2 i) (v.1 i)}
  have hS : MeasurableSet S := by
    rw [show S = ⋂ i, {v | F i (h v.2 i) (v.1 i)} by ext; simp [S]]
    refine MeasurableSet.iInter fun i => ?_
    have hi : Measurable (fun v : (∀ i, X i) × P => (h v.2 i,v.1 i)) :=
      (((measurable_pi_apply i).comp hh).comp measurable_snd).prodMk
        ((measurable_pi_apply i).comp measurable_fst)
    exact (hFB i).preimage hi
  obtain ⟨c,hc,hs⟩ := exists_anchored_classifier_of_smooth_fibers hS E hE hEB hsm
  let swapA (v : AnchorDomain F h) : S := ⟨v.val.swap,v.property⟩
  have hswap : Measurable swapA :=
    ((measurable_snd.prodMk measurable_fst).comp measurable_subtype_coe).subtype_mk
  exact exists_countable_borel_table_reduction_of_anchored E F hF hFB hcnt h hh hHom
    (c ∘ swapA) (hc.comp hswap) (fun p q x hp hq =>
      (hs (swapA ⟨(p,x),hp⟩) (swapA ⟨(q,x),hq⟩)).trans
        ⟨fun h => h.2,fun h => ⟨rfl,h⟩⟩)

end InvariantsUniversality.HKLEmbedding
end
