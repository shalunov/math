module
public import IU157Classes

/-! Interpret the reduct tests as formulas of the guest language. This works
for arbitrary language maps and arbitrary intermediate classes. -/
@[expose] public section
open FirstOrder FirstOrder.Language
universe u
namespace IU.Root.Ch17.JointGroups.Boundary.Olive

variable {L L' : Language.{u,u}} {n : ℕ}

def Included (C H : Class L) : Prop := ∀ M s, C M s → H M s

def WeakRelative (ρ : L →ᴸ L') (C : Class L') (H : Class L) : Prop :=
  ∃ n, ∃ p : Tests L n, p.QF ∧ p.FiniteDiagrams (reducts ρ C) ∧ p.Weak H

namespace Tests
variable (p : Tests L n) (ρ : L →ᴸ L')

def expand : Tests L' n where
  phi b := ρ.onFormula (p.phi b)
  psi := ρ.onFormula p.psi

theorem map_qf {α : Type} {φ : L.Formula α} (h : φ.IsQF) : (ρ.onFormula φ).IsQF := by
  induction h with
  | falsum => exact .falsum
  | of_isAtomic h =>
    cases h with
    | equal => exact .of_isAtomic (.equal _ _)
    | rel => exact .of_isAtomic (.rel _ _)
  | imp _ _ ih jh => exact .imp ih jh

theorem expand_qf (h : p.QF) : (p.expand ρ).QF :=
  ⟨fun b => map_qf ρ (h.1 b),map_qf ρ h.2⟩

theorem expand_pair (M : Type u) [L'.Structure M] :
    (p.expand ρ).pair M = @Tests.pair _ _ p M (ρ.reduct M) := by
  let := ρ.reduct M
  funext b x y
  apply propext
  exact ρ.realize_onFormula (p.phi b)

theorem expand_triple (M : Type u) [L'.Structure M] :
    (p.expand ρ).triple M = @Tests.triple _ _ p M (ρ.reduct M) := by
  let := ρ.reduct M
  funext x y z
  apply propext
  exact ρ.realize_onFormula p.psi

theorem expand_finite {C : Class L'} (h : p.FiniteDiagrams (reducts ρ C)) :
    (p.expand ρ).FiniteDiagrams C := by
  intro k f
  obtain ⟨M,s,⟨t,hM,rfl⟩,a,ha⟩ := h k f
  refine ⟨M,t,hM,a,?_⟩
  rw [p.expand_pair,p.expand_triple]
  exact ha

end Tests

variable {ρ : L →ᴸ L'} {C : Class L'} {H A : Class L}

theorem External.restrict (h : External ρ C A) (e : Included H A) : External ρ C H := by
  obtain ⟨n,p,q,d,s⟩ := h
  exact ⟨n,p,q,d,fun M t hM => s M (e M t hM)⟩

theorem External.weak (h : External ρ C H) : WeakRelative ρ C H := by
  obtain ⟨n,p,q,d,s⟩ := h
  exact ⟨n,p,q,d,s.weak⟩

theorem External.internal (h : External ρ C H) (e : Included (reducts ρ C) H) :
    StrongQF C := by
  obtain ⟨n,p,q,d,s⟩ := h
  refine ⟨n,p.expand ρ,p.expand_qf ρ q,p.expand_finite ρ d,?_⟩
  intro M t hM
  rw [p.expand_pair,p.expand_triple]
  exact @s M (ρ.reduct M) (e M _ ⟨t,hM,rfl⟩)

theorem WeakRelative.internal (h : WeakRelative ρ C H) (e : Included (reducts ρ C) H) :
    WeakQF C := by
  obtain ⟨n,p,q,d,s⟩ := h
  refine ⟨n,p.expand ρ,p.expand_qf ρ q,p.expand_finite ρ d,?_⟩
  intro M t hM
  rw [p.expand_pair,p.expand_triple]
  exact @s M (ρ.reduct M) (e M _ ⟨t,hM,rfl⟩)

#print axioms External.internal
#print axioms WeakRelative.internal
end IU.Root.Ch17.JointGroups.Boundary.Olive
