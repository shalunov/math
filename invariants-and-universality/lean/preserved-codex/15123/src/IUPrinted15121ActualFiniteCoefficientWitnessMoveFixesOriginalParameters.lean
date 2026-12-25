import IUPrinted15121ActualPointedCoefficientTensorTransportAcrossStonePowers
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Finset.Union

open Set

namespace InvariantsUniversality.ResidualDetector.ActualAffineCoefficient

universe u v w
noncomputable section

/-- The literal finite-support move in §15.12.1(iii): keep all named
support indices fixed, and move the new witness support into the same
infinite source roster. The only choices are fresh indices there. -/
theorem permute_finite_witness_into_infinite_roster
    {I : Type u} {J : Type v} [Infinite I] (e : I ↪ J) (s t : Finset J)
    (hs : (s : Set J) ⊆ Set.range e) :
    ∃ p : Equiv.Perm J, (∀ j ∈ s, p j = j) ∧ ∀ j ∈ t, p j ∈ Set.range e := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨Equiv.refl J,fun _ _ => rfl,fun j hj => (Finset.notMem_empty j hj).elim⟩
  | insert j t hj ih =>
    obtain ⟨p,hfix,hmove⟩ := ih
    by_cases h : p j ∈ Set.range e
    · refine ⟨p,hfix,fun k hk => ?_⟩
      rcases Finset.mem_insert.1 hk with eq | hk
      · exact eq.symm ▸ h
      · exact hmove k hk
    · let forbidden := (s : Set J) ∪ (t.image p : Set J)
      have hfin : forbidden.Finite := s.finite_toSet.union (t.image p).finite_toSet
      obtain ⟨i,hi⟩ := (hfin.preimage_embedding e).exists_notMem
      have fresh : e i ∉ forbidden := hi
      let q := p.trans (Equiv.swap (p j) (e i))
      refine ⟨q,?_,?_⟩
      · intro k hk
        have hA : k ≠ p j := fun eq => h (eq ▸ hs hk)
        have hB : k ≠ e i := fun eq => fresh (Or.inl (eq ▸ hk))
        change Equiv.swap (p j) (e i) (p k) = k
        rw [hfix k hk,Equiv.swap_apply_of_ne_of_ne hA hB]
      · intro k hk
        rcases Finset.mem_insert.1 hk with eq | hk
        · subst k
          change Equiv.swap (p j) (e i) (p j) ∈ Set.range e
          rw [Equiv.swap_apply_left]
          exact Set.mem_range_self i
        · have hA : p k ≠ p j := fun eq => h (eq ▸ hmove k hk)
          have hB : p k ≠ e i := fun eq => fresh (Or.inr (eq ▸ Finset.mem_image_of_mem p hk))
          change Equiv.swap (p j) (e i) (p k) ∈ Set.range e
          rw [Equiv.swap_apply_of_ne_of_ne hA hB]
          exact hmove k hk

variable {R : Type w} [CommSemiring R] {M : Type u} [AddCommMonoid M] [Module R M]
variable {I J : Type v}

/-- The moved witness is literally in the actual coefficient inclusion;
all original parameters are fixed, including the distinguished index. -/
theorem actual_coefficient_witness_move [Infinite I] (e : I ↪ J)
    {n : ℕ} (pars : Fin n → I →₀ M) (w : J →₀ M) (j₀ : J) (hj₀ : j₀ ∈ Set.range e) :
    ∃ (p : Equiv.Perm J) (w' : I →₀ M), p j₀ = j₀ ∧
      (∀ i, (actualCoefficientRosterInclusion (R := R) e (pars i)).mapDomain p =
        actualCoefficientRosterInclusion (R := R) e (pars i)) ∧
      w.mapDomain p = actualCoefficientRosterInclusion (R := R) e w' := by
  classical
  let s := insert j₀ (Finset.univ.biUnion
    (fun i : Fin n => (actualCoefficientRosterInclusion (R := R) e (pars i)).support))
  have hin (i : Fin n) {j : J} (hj : j ∈ (actualCoefficientRosterInclusion (R := R) e (pars i)).support) :
      j ∈ Set.range e := by
    change j ∈ ((pars i).mapDomain e).support at hj
    rw [Finsupp.support_mapDomain_embedding] at hj
    obtain ⟨k,_,hk⟩ := Finset.mem_map.1 hj
    exact ⟨k,hk⟩
  have hs : (s : Set J) ⊆ Set.range e := by
    intro j hj
    rcases Finset.mem_insert.1 hj with h | h
    · exact h.symm ▸ hj₀
    · obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.1 h
      exact hin i hi
  obtain ⟨p,hfix,hm⟩ := permute_finite_witness_into_infinite_roster e s w.support hs
  have hp : ((w.mapDomain p).support : Set J) ⊆ Set.range e := by
    intro j hj
    change j ∈ (w.mapDomain p.toEmbedding).support at hj
    rw [Finsupp.support_mapDomain_embedding] at hj
    obtain ⟨k,hk,rfl⟩ := Finset.mem_map.1 hj
    exact hm k hk
  let w' := (w.mapDomain p).comapDomain e e.injective.injOn
  refine ⟨p,w',hfix _ (Finset.mem_insert_self _ _),?_,?_⟩
  · intro i
    let a := actualCoefficientRosterInclusion (R := R) e (pars i)
    change a.mapDomain p = a
    calc
      _ = a.mapDomain id := Finsupp.mapDomain_congr (fun j hj => hfix j
        (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨i,Finset.mem_univ i,hj⟩)))
      _ = a := Finsupp.mapDomain_id
  · exact (Finsupp.mapDomain_comapDomain e e.injective (w.mapDomain p) hp).symm

end
end InvariantsUniversality.ResidualDetector.ActualAffineCoefficient

#print axioms InvariantsUniversality.ResidualDetector.ActualAffineCoefficient.actual_coefficient_witness_move
