module
public import PID.Fraction

/-! Literal finite-support copies and point separation for the alternative
socle argument of §15.3.6. -/

@[expose] public section
namespace PIDVariant
open Cardinal
open scoped Classical nonZeroDivisors
noncomputable section
universe u

variable (R M α : Type u) [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]

abbrev Cogenerator := FractionRing R × FracQuot R

theorem fracQuot_torsion : Module.IsTorsion R (FracQuot R) := by
  intro x
  obtain ⟨z, rfl⟩ := (integralCopy R).mkQ_surjective x
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective R z
  have hb0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := FractionRing R) hb
  refine ⟨⟨b,hb⟩, ?_⟩
  change b • (integralCopy R).mkQ _ = 0
  rw [← map_smul, Algebra.smul_def, mul_div_cancel₀ _ hb0, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  exact ⟨a, rfl⟩

omit [IsDomain R] in
def combine : FreeHost R α →ₗ[R] (α →₀ Cogenerator R) :=
  (Finsupp.mapRange.linearMap (LinearMap.inl R (FractionRing R) (FracQuot R))).coprod
    (Finsupp.mapRange.linearMap (LinearMap.inr R (FractionRing R) (FracQuot R)))

omit [IsDomain R] in
theorem combine_apply (x : FreeHost R α) (i : α) : combine R α x i = (x.1 i, x.2 i) := by
  change (x.1 i, (0 : FracQuot R)) + ((0 : FractionRing R), x.2 i) = _
  simp

/-- Separating the supports of the two components gives exactly the
finite-support module in the paper. -/
def combineEquiv : FreeHost R α ≃ₗ[R] (α →₀ Cogenerator R) where
  __ := combine R α
  invFun y := (Finsupp.mapRange (fun p => p.1) rfl y, Finsupp.mapRange (fun p => p.2) rfl y)
  left_inv x := by
    refine Prod.ext (Finsupp.ext fun i => ?_) (Finsupp.ext fun i => ?_)
    · exact congrArg Prod.fst (combine_apply R α x i)
    · exact congrArg Prod.snd (combine_apply R α x i)
  right_inv y := by
    refine Finsupp.ext fun i => ?_
    exact combine_apply R α _ i

theorem cogenerator_injective [IsPrincipalIdealRing R] : Module.Injective R (Cogenerator R) := by
  apply Module.Baer.injective
  apply baer_of_divisible
  intro a ha x
  obtain ⟨y, hy⟩ := fraction_divisible R ha x.1
  obtain ⟨z, hz⟩ := fracQuot_divisible R ha x.2
  exact ⟨(y,z), Prod.ext hy hz⟩

theorem literal_copies [IsPrincipalIdealRing R] [Countable R] [Infinite α] (h : #M ≤ #α) :
    #(α →₀ Cogenerator R) = #α ∧ Module.Injective R (α →₀ Cogenerator R) ∧
    ∃ f : M →ₗ[R] (α →₀ Cogenerator R), Function.Injective f := by
  let e := combineEquiv R α
  obtain ⟨g,hg⟩ := exists_host_embedding R M α h
  refine ⟨le_antisymm ?_ ?_, ?_, e.toLinearMap ∘ₗ g, e.injective.comp hg⟩
  · exact e.toEquiv.cardinal_eq.symm.trans_le (host_size R α)
  · rw [mk_finsupp_of_infinite]
    exact le_max_left _ _
  · exact (Module.Baer.of_equiv e (Module.Baer.of_injective (host_injective R α))).injective

/-- A single copy separates every distinct pair, by taking one coordinate
of the socle-and-rationalization embedding. -/
theorem cogenerator_separates [IsPrincipalIdealRing R] [Countable R] {x y : M} (h : x ≠ y) :
    ∃ f : M →ₗ[R] Cogenerator R, f x ≠ f y := by
  have hm : #M ≤ #(M × ℕ) :=
    mk_le_of_injective (show Function.Injective (fun z : M => (z,(0 : ℕ))) from
      fun _ _ he => congrArg Prod.fst he)
  obtain ⟨g,hg⟩ := (literal_copies R M (M × ℕ) hm).2.2
  by_contra! he
  apply h
  exact hg (Finsupp.ext fun i => he (Finsupp.lapply i ∘ₗ g))

theorem fraction_only [IsPrincipalIdealRing R] [Countable R] [Infinite α]
    (hR : IsField R) (h : #M ≤ #α) :
    Subsingleton (FracQuot R) ∧ #(α →₀ FractionRing R) = #α ∧
      Module.Injective R (α →₀ FractionRing R) ∧
      ∃ f : M →ₗ[R] (α →₀ FractionRing R), Function.Injective f := by
  have zero (x : FracQuot R) : x = 0 := by
    obtain ⟨z, rfl⟩ := (integralCopy R).mkQ_surjective x
    apply (Submodule.Quotient.mk_eq_zero (integralCopy R)).mpr
    exact (IsFractionRing.surjective_iff_isField.mpr hR) z
  have hs : Subsingleton (FracQuot R) := ⟨fun x y => (zero x).trans (zero y).symm⟩
  obtain ⟨g,hg⟩ := exists_host_embedding R M α h
  refine ⟨hs, le_antisymm (fraction_copies_size R α) ?_, ?_, (LinearMap.fst R _ _) ∘ₗ g, ?_⟩
  · rw [mk_finsupp_of_infinite]
    exact le_max_left _ _
  · exact (baer_of_divisible R (finsupp_divisible R (fraction_divisible R))).injective
  · exact fun _ _ he => hg (Prod.ext he (Subsingleton.elim _ _))

#print axioms fracQuot_torsion
#print axioms cogenerator_injective
#print axioms literal_copies
#print axioms cogenerator_separates
#print axioms fraction_only

end
end PIDVariant
