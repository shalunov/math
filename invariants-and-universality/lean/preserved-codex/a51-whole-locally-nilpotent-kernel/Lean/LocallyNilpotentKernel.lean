module

public import Ambient
public import Exhaust

/-!
Pointwise Borel hyperfiniteness for locally nilpotent kernels and
finitely generated nilpotent quotients. The expanded endpoint uses
only Lean and Mathlib vocabulary. It includes eventual capture at
each point for each group element.
-/
@[expose] public section
namespace Weiss

theorem hyperfinite_locally_nil_by_fg_nil {G X : Type*} [Group G] [Countable G]
    [MeasurableSpace X] [StandardBorelSpace X] [MulAction G X]
    (N : Subgroup G) [N.Normal] (nil : LocallyNilpotent N)
    [Group.IsNilpotent (G ⧸ N)] [Group.FG (G ⧸ N)]
    (ha : BorelAction G X) : Hyperfinite (MulAction.orbitRel G X).r :=
  Ordered.outer (K := N) ha fun _ _ _ _ _ _ _ c => Lift.ambient ha nil c

/-- Every finitely generated subgroup of N may have its own nilpotence
class. The orbit relation of every Borel action is exhausted everywhere,
including at points with nontrivial stabilizer. -/
theorem locally_nilpotent_by_fg_nilpotent {G X : Type*} [Group G] [Countable G]
    [MeasurableSpace X] [StandardBorelSpace X] [MulAction G X]
    (N : Subgroup G) [N.Normal]
    (nil : ∀ H : Subgroup G, H ≤ N → H.FG → Group.IsNilpotent H)
    [Group.IsNilpotent (G ⧸ N)] [Group.FG (G ⧸ N)]
    (h : ∀ g : G, Measurable (fun x : X => g • x)) :
    ∃ R : ℕ → X → X → Prop,
      (∀ n, Equivalence (R n) ∧ MeasurableSet {p : X × X | R n p.1 p.2} ∧
        ∀ x, {y | R n x y}.Finite) ∧
      (∀ n x y, R n x y → R (n+1) x y) ∧
      (∀ n x y, R n x y → ∃ g : G, g • x = y) ∧
      (∀ x : X, ∀ g : G, ∃ n, ∀ m ≥ n, R m x (g • x)) ∧
      ∀ x y : X, (∃ g : G, g • x = y) ↔ ∃ n, R n x y := by
  have e := hyperfinite_locally_nil_by_fg_nil N nil (show BorelAction G X from h)
  rw [← orbit_eq] at e
  obtain ⟨R,r,mono,ex⟩ := e
  refine ⟨R,fun n => ⟨(r n).equiv,(r n).borel,(r n).finite⟩,mono,
    fun n x y p => (ex x y).mpr ⟨n,p⟩,?_,ex⟩
  intro x g
  obtain ⟨n,p⟩ := (ex _ _).mp ⟨g,rfl⟩
  refine ⟨n,fun m l => ?_⟩
  induction l with
  | refl => exact p
  | step _ ih => exact mono _ _ _ ih

end Weiss
