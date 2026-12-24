import SameGraphEnvelope

namespace InvariantsUniversality.MarkedFreeze.TailTurbulence
open Set Filter Function Topology TopologicalSpace MeasureTheory
open PolishPermutation (permTopology continuous_perm_symm_apply)
open scoped Classical Topology
noncomputable section
universe u
variable {L : Type u}

abbrev RelModel (arity : L→ℕ) := (Σ i : L, Fin (arity i)→ℕ)→Bool

local instance : TopologicalSpace (Equiv.Perm ℕ) := permTopology

instance relModelAction (arity : L→ℕ) : MulAction (Equiv.Perm ℕ) (RelModel arity) where
  smul g M := fun t=>M ⟨t.1,g.symm ∘ t.2⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem relModelAction_apply (arity : L→ℕ) (g : Equiv.Perm ℕ) (M : RelModel arity)
    (i : L) (t : Fin (arity i)→ℕ) : (g • M) ⟨i,t⟩=M ⟨i,g.symm ∘ t⟩ := rfl

instance relModelContinuousSMul (arity : L→ℕ) : ContinuousSMul (Equiv.Perm ℕ) (RelModel arity) := by
  constructor
  apply continuous_pi
  rintro ⟨i,t⟩
  apply continuous_iff_continuousAt.mpr
  intro p
  let r : Fin (arity i)→ℕ := p.1.symm ∘ t
  have he (j : Fin (arity i)) : ∀ᶠ q : Equiv.Perm ℕ×RelModel arity in 𝓝 p,
      q.1.symm (t j)=r j := by
    have hc : Continuous (fun q : Equiv.Perm ℕ×RelModel arity=>q.1.symm (t j)) :=
      (continuous_perm_symm_apply (t j)).comp continuous_fst
    exact hc.continuousAt.eventually ((isOpen_discrete ({r j} : Set ℕ)).mem_nhds rfl)
  have h := eventually_all.mpr he
  apply ((continuous_apply (⟨i,r⟩ : Σ i : L, Fin (arity i)→ℕ)).comp continuous_snd).continuousAt.congr_of_eventuallyEq
  filter_upwards [h] with q hq
  have he' : q.1.symm ∘ t=r := funext hq
  change (q.1 • q.2) ⟨i,t⟩=q.2 ⟨i,r⟩
  rw [relModelAction_apply,he']

theorem relModel_polish [Countable L] (arity : L→ℕ) : PolishSpace (RelModel arity) := by
  let : PolishSpace Bool := PolishSpace.mk
  infer_instance

def RelIso (arity : L→ℕ) (M N : RelModel arity) : Prop :=
  ∃ g : Equiv.Perm ℕ,∀ (i : L) (u : Fin (arity i)→ℕ),M ⟨i,u⟩=N ⟨i,g ∘ u⟩

theorem relIso_eq_actual_orbit (arity : L→ℕ) (M N : RelModel arity) :
    RelIso arity M N ↔ ∃ g : Equiv.Perm ℕ,g • M=N := by
  constructor
  · rintro ⟨g,hg⟩
    refine ⟨g,funext fun ⟨i,t⟩=>?_⟩
    rw [relModelAction_apply,hg i (g.symm ∘ t)]
    congr 2
    exact funext fun j=>g.apply_symm_apply (t j)
  · rintro ⟨g,rfl⟩
    refine ⟨g,fun i u=>?_⟩
    rw [relModelAction_apply]
    congr 2
    exact (funext fun j=>g.symm_apply_apply (u j)).symm

end
end InvariantsUniversality.MarkedFreeze.TailTurbulence

#print axioms InvariantsUniversality.MarkedFreeze.TailTurbulence.relIso_eq_actual_orbit
