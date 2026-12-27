module

public import NilpotentByPolycyclic

/-!
The series definition of a polycyclic quotient. Successive normality
is inside the preceding group only. Factors may be infinite cyclic.
-/

@[expose] public section
namespace Weiss

open Window
universe u

def CyclicSeries : ℕ → (P : Type u) → [Group P] → Prop
  | 0, P, _ => Subsingleton P
  | n+1, P, _ => ∃ (N : Subgroup P) (_ : N.Normal), IsCyclic (P ⧸ N) ∧ CyclicSeries n N

theorem cyclic_max (P : Type u) [Group P] [IsCyclic P] : MaxGroups P := by
  intro H
  have : IsCyclic H := H.isCyclic
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := H)
  refine (Subgroup.fg_iff H).mpr ⟨{g.val},?_,Set.finite_singleton _⟩
  rw [← Subgroup.zpowers_eq_closure]
  refine le_antisymm (Subgroup.zpowers_le.mpr g.property) ?_
  intro x hx
  obtain ⟨n,e⟩ := hg ⟨x,hx⟩
  exact ⟨n,congrArg Subtype.val e⟩

theorem of_cyclicSeries {P : Type u} [Group P] {n : ℕ} (s : CyclicSeries n P) :
    Group.IsSolvable P ∧ MaxGroups P := by
  induction n generalizing P with
  | zero =>
    have : Subsingleton P := s
    refine ⟨Group.isSolvable_of_comm (fun _ _ => Subsingleton.elim _ _),?_⟩
    intro H
    exact (Subgroup.fg_iff H).mpr ⟨∅,by
      rw [Subgroup.closure_empty]; exact (H.eq_bot_iff_forall.mpr
        (fun _ _ => Subsingleton.elim _ _)).symm,Set.finite_empty⟩
  | succ n ih =>
    obtain ⟨N,norm,cyc,series⟩ := s
    obtain ⟨solv,noeth⟩ := ih series
    let π := QuotientGroup.mk' N
    have : IsMulCommutative (P ⧸ N) := IsCyclic.isMulCommutative
    have : Group.IsSolvable (P ⧸ N) := Group.isSolvable_of_comm (fun a b => IsMulCommutative.is_comm.comm a b)
    refine ⟨Group.isSolvable_of_ker_le_range N.subtype π ?_,?_⟩
    · rw [Subgroup.range_subtype]
      exact (QuotientGroup.ker_mk' N).le
    intro H
    refine fg_from_image π (cyclic_max _ _) ?_
    have sub := fg_image N.subtype (noeth (H.subgroupOf N))
    rw [Subgroup.subgroupOf_map_subtype] at sub
    rwa [show π.ker = N from QuotientGroup.ker_mk' N]

/-- The statement with a finite subnormal series of cyclic factors. -/
theorem nilpotent_by_cyclic_series {G X : Type*} [Group G] [Countable G]
    [MeasurableSpace X] [StandardBorelSpace X] [MulAction G X]
    (K : Subgroup G) [K.Normal] [Group.IsNilpotent K]
    (series : ∃ n, CyclicSeries n (G ⧸ K))
    (h : ∀ g : G, Measurable (fun x : X => g • x)) :
    ∃ R : ℕ → X → X → Prop,
      (∀ n, Equivalence (R n) ∧ MeasurableSet {p : X × X | R n p.1 p.2} ∧
        ∀ x, {y | R n x y}.Finite) ∧
      (∀ n x y, R n x y → R (n+1) x y) ∧
      ∀ x y : X, (∃ g : G, g • x = y) ↔ ∃ n, R n x y := by
  obtain ⟨n,s⟩ := series
  obtain ⟨solv,fg⟩ := of_cyclicSeries s
  exact nilpotent_by_polycyclic K fg h

end Weiss
end
