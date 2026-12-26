import IU15125Whole
import IU15125FMUpper

/-! §15.12.5, uni:mb:whole. Internal hosts for the entire variety. -/

open scoped Cardinal Classical

namespace InvariantsUniversality.ResidualDetector.Whole
universe u v
noncomputable section

variable {σ : Signature.{v}} {E : Set (Equation σ)}

/-- The pair formulation of subdirect irreducibility says exactly
that the actual congruence lattice has a least nonzero element. -/
theorem si_iff_monolith (A : Type u) [AlgebraOf σ A] :
    SI σ A ↔ ∃ μ : Congruence σ A, IsLeast {θ | θ ≠ zeroCon σ A} μ := by
  have test (θ : Congruence σ A) :
      θ ≠ zeroCon σ A ↔ ∃ x y, x ≠ y ∧ θ.Rel x y := by
    constructor
    · intro h
      by_contra k
      apply h
      refine Congruence.extensional fun x y => ⟨fun hxy => ?_,fun he => ?_⟩
      · exact Classical.byContradiction (fun hn => k ⟨x,y,hn,hxy⟩)
      · change x = y at he
        exact he ▸ θ.refl x
    · rintro ⟨x,y,hxy,h⟩ rfl
      exact hxy h
  constructor
  · rintro ⟨a,b,hne,h⟩
    exact ⟨principalCon σ a b,(test _).mpr ⟨a,b,hne,fun _ k => k⟩,
      fun c hc _ _ hxy => hxy c (h c ((test _).mp hc))⟩
  · rintro ⟨μ,hμ,hm⟩
    obtain ⟨x,y,hxy,h⟩ := (test μ).mp hμ
    exact ⟨x,y,hxy,fun c hc => (hm ((test c).mpr hc)) h⟩

/-- The full printed corollary. The last clause treats the trivial
variety separately from nonempty lists of nontrivial SI types. -/
theorem printed_whole_equational_variety_15_12_5_exact [Finite σ.Op] {n : ℕ}
    (G : Fin n → Type u) [∀ i, AlgebraOf σ (G i)] [∀ i, Nonempty (G i)] [∀ i, Finite (G i)]
    (hg : Generates E G)
    (hCM : EquationsCongruenceModular E (PUnit.{u+1}))
    (hrs : ∃ ρ : Cardinal.{u}, ∀ (A : Type u) [AlgebraOf σ A],
      ModelsEquations E A → SI σ A → #A ≤ ρ)
    («λ» κ : Cardinal.{u}) (hlam : Cardinal.aleph0 ≤ «λ») (hlamκ : «λ» ≤ κ) :
    ∃ R : Roster.{u,v} E,
      (∀ (A : Type u) [AlgebraOf σ A] [Nontrivial A],
        (ModelsEquations E A → R.Subdirect A) ∧ (R.Mixed A ↔ ModelsEquations E A)) ∧
      IsLeast (WholeHostCosts E «λ» κ)
        (if R.m = 0 then 1 else
          Cardinal.sum (MixedProfiles.maximalProfilePrintedCost (σ:=σ) R.A «λ» κ)
            + (if R.isolated then 1 else 0)) ∧
      (R.m = 0 ↔ TrivialVariety.{u,v} E) ∧
      (TrivialVariety.{u,v} E → IsLeast (WholeHostCosts E «λ» κ) 1) ∧
      (CommonZero.{u,v} E →
        (∀ hm : R.m ≠ 0, R.UniqueMaximum hm ∧ ¬ R.isolated ∧ R.correction = 0) ∧
        IsLeast (WholeHostCosts E «λ» κ)
          (if AllAbelian.{u,v} E then 1 else sInf (BooleanHostCosts «λ» κ))) := by
  have h := freese_mckenzie_10_15_finite_bound G hg hCM hrs
  obtain ⟨R⟩ := existsRoster h
  have hc := R.printed_cost_isLeast hCM «λ» κ hlam hlamκ
  refine ⟨R,fun _ _ _ => ⟨R.subdirect,R.mixed_iff⟩,hc,R.empty_iff_trivial,?_,?_⟩
  · intro ht
    rw [Roster.printedCost,ite_eq_left (R.empty_iff_trivial.mpr ht)] at hc
    exact hc
  · intro hz
    rw [R.printed_cost_zero hz] at hc
    refine ⟨fun hm => ?_,hc⟩
    have hn : ¬ R.isolated := fun hi => hi (R.singleton_mixed hz hm)
    exact ⟨R.unique_maximum hz hm,hn,ite_eq_right hn⟩

end
end InvariantsUniversality.ResidualDetector.Whole

#print axioms InvariantsUniversality.ResidualDetector.Whole.printed_whole_equational_variety_15_12_5_exact
