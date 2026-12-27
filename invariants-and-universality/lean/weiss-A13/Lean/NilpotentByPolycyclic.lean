module

public import PolycyclicRules

/-!
Every Borel action of a countable nilpotent-by-polycyclic group has
hyperfinite orbit equivalence relation. The first statement uses the
solvable maximal-condition characterization of polycyclic groups.
Only Mathlib primitives appear in the statement of the second theorem.
-/

@[expose] public section
namespace Weiss

open Window

theorem hyperfinite_nil_by_polycyclic {G X : Type*} [Group G] [Countable G]
    [MeasurableSpace X] [StandardBorelSpace X] [MulAction G X]
    (K : Subgroup G) [K.Normal] [Group.IsNilpotent K]
    [Group.IsSolvable (G ⧸ K)] (fg : MaxGroups (G ⧸ K))
    (ha : BorelAction G X) : Hyperfinite (MulAction.orbitRel G X).r := by
  have : Countable (G ⧸ K) := (QuotientGroup.mk'_surjective K).countable
  exact transfer fg ha (QuotientGroup.mk' K) (QuotientGroup.mk'_surjective K)
    (QuotientGroup.ker_mk' K).symm polycyclicRules

/-- No freeness, exceptional set or finite generation of the kernel. -/
theorem nilpotent_by_polycyclic {G X : Type*} [Group G] [Countable G]
    [MeasurableSpace X] [StandardBorelSpace X] [MulAction G X]
    (K : Subgroup G) [K.Normal] [Group.IsNilpotent K]
    [Group.IsSolvable (G ⧸ K)] (fg : ∀ H : Subgroup (G ⧸ K), H.FG)
    (h : ∀ g : G, Measurable (fun x : X => g • x)) :
    ∃ R : ℕ → X → X → Prop,
      (∀ n, Equivalence (R n) ∧ MeasurableSet {p : X × X | R n p.1 p.2} ∧
        ∀ x, {y | R n x y}.Finite) ∧
      (∀ n x y, R n x y → R (n+1) x y) ∧
      ∀ x y : X, (∃ g : G, g • x = y) ↔ ∃ n, R n x y := by
  have e := hyperfinite_nil_by_polycyclic K fg (show BorelAction G X from h)
  rw [← orbit_eq] at e
  obtain ⟨R,r,mono,ex⟩ := e
  exact ⟨R,fun n => ⟨(r n).equiv,(r n).borel,(r n).finite⟩,mono,ex⟩

end Weiss
end
