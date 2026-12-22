module

public import TableReduction

@[expose] public section

open Set Function MeasureTheory

namespace InvariantsUniversality.ChartTable

/-- Anchored classifier domain. The anchor is the actual tuple, and only
members of the same product class belong to this domain. -/
abbrev AnchorDomain {P : Type*} {X : ℕ → Type*} (F : ∀ i, X i → X i → Prop)
    (h : P → ∀ i, X i) :=
  {v : P × (∀ i, X i) // ∀ i, F i (h v.1 i) (v.2 i)}

theorem exists_countable_borel_table_reduction_of_anchored
    {P : Type*} [MeasurableSpace P] [StandardBorelSpace P] (E : P → P → Prop)
    {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]
    (F : ∀ i, X i → X i → Prop) (hF : ∀ i, Equivalence (F i))
    (hFB : ∀ i, MeasurableSet {p : X i × X i | F i p.1 p.2})
    (hcnt : ∀ i x, {y | F i x y}.Countable)
    (h : P → ∀ i, X i) (hh : Measurable h)
    (hHom : ∀ p q, E p q → ∀ i, F i (h p i) (h q i))
    (L : AnchorDomain F h → JPCube.Cantor) (hL : Measurable L)
    (hsep : ∀ p q (x : ∀ i, X i) (hp : ∀ i, F i (h p i) (x i))
      (hq : ∀ i, F i (h q i) (x i)), L ⟨(p,x),hp⟩ = L ⟨(q,x),hq⟩ ↔ E p q) :
    ∃ e : ∀ i, ℕ → X i → X i,
      (∀ i j, Measurable (e i j)) ∧ (∀ i x y, F i x y ↔ ∃ j, e i j x = y) ∧
      ∃ T : ∀ n, P → Table (n := n) e,
        (∀ n, StandardBorelSpace (Table (n := n) e)) ∧ (∀ n, Measurable (T n)) ∧
        (∀ n, Equivalence (compare (n := n) F e)) ∧
        (∀ n, MeasurableSet {a : Table (n := n) e × Table (n := n) e | compare F e a.1 a.2}) ∧
        (∀ n (a : Table (n := n) e), {b | compare F e a b}.Countable) ∧
        (∀ n p, (T n p).val.1 = fun i : Fin n => h p i.val) ∧
        ∀ p q, E p q ↔ ∀ n, compare F e (T n p) (T n q) := by
  classical
  let A : Set (P × (∀ i, X i)) := {v | ∀ i, F i (h v.1 i) (v.2 i)}
  have hA : MeasurableSet A := by
    rw [show A = ⋂ i, {v | F i (h v.1 i) (v.2 i)} by ext; simp [A]]
    refine MeasurableSet.iInter fun i => ?_
    have hi : Measurable (fun v : P × (∀ i, X i) => (h v.1 i,v.2 i)) :=
      (((measurable_pi_apply i).comp hh).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)
    exact (hFB i).preimage hi
  let L0 (p : P × (∀ i, X i)) : JPCube.Cantor :=
    if hp : p ∈ A then L ⟨p,hp⟩ else fun _ => false
  have hL0 : Measurable L0 := hL.dite (measurable_const.comp measurable_subtype_coe) hA
  apply exists_countable_borel_table_reduction E F hF hFB hcnt h hh hHom L0 hL0
  intro p q hpq x hp
  have hq (i : ℕ) := (hF i).trans ((hF i).symm (hpq i)) (hp i)
  have hpA : (p,x) ∈ A := hp
  have hqA : (q,x) ∈ A := hq
  simpa [L0,hpA,hqA] using hsep p q x hp hq

end InvariantsUniversality.ChartTable

end

