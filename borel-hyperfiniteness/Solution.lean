module

public import BorelProof.Clusters

/-!
# Hyperfiniteness for nilpotent extensions of finitely generated nilpotent groups

The full construction is in the BorelProof modules. Here we unpack the
exhaustion directly, with no local vocabulary in the target statement.
-/

@[expose] public section

namespace Weiss

/-- A case of Weiss's problem for countable groups. The nilpotent kernel
can have arbitrary rank. Every point is included, and the action need not
be free. The increasing finite-class relations are Borel as subsets of
the product space. -/
theorem nilpotent_extensions {G X : Type*} [Group G] [Countable G]
    [MeasurableSpace X] [StandardBorelSpace X] [MulAction G X]
    (K : Subgroup G) [K.Normal] [Group.IsNilpotent K]
    [Group.IsNilpotent (G ⧸ K)] [Group.FG (G ⧸ K)]
    (h : ∀ g : G, Measurable (fun x : X => g • x)) :
    ∃ R : ℕ → X → X → Prop,
      (∀ n, Equivalence (R n) ∧ MeasurableSet {p : X × X | R n p.1 p.2} ∧
        ∀ x, {y | R n x y}.Finite) ∧
      (∀ n x y, R n x y → R (n+1) x y) ∧
      ∀ x y : X, (∃ g : G, g • x = y) ↔ ∃ n, R n x y := by
  have e := hyperfinite_nil_by_fg_nil K (show BorelAction G X from h)
  rw [← orbit_eq] at e
  obtain ⟨R,r,mono,ex⟩ := e
  exact ⟨R,fun n => ⟨(r n).equiv,(r n).borel,(r n).finite⟩,mono,ex⟩

end Weiss
end
