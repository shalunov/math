import IU1077FinitePeriod
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Filling
noncomputable section
open Function Subgroup Set

variable (A : Tower Seed)
theorem limit_generators [Infinite A.Limit]
    (t : ∀ u : Seed, ∃ i, A.atStage i u = 1 ∨
      normalClosure ({A.atStage i u} : Set (A.Stage i)) = ⊤) :
    IsSimpleGroup A.Limit := by
  constructor
  intro K hn
  by_cases ne : K = ⊥
  · exact Or.inl ne
  right
  obtain ⟨⟨v,hv⟩,nv⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp ne
  have nz : v ≠ 1 := fun e => nv (Subtype.ext e)
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective A.total v
  obtain ⟨i,u|g⟩ := t x
  · exact (nz ((congrArg (A.finish i) u).trans (map_one _))).elim
  have eq : normalClosure ({A.toLimit x} : Set A.Limit) = ⊤ := by
    have e := congrArg (Subgroup.map (A.finish i)) g
    rw [Subgroup.map_normalClosure _ _ (A.finish_onto i),Set.image_singleton,A.finish_at,
      Subgroup.map_top,MonoidHom.range_eq_top.mpr (A.finish_onto i)] at e
    exact e
  apply top_unique
  rw [← eq]
  exact normalClosure_le_normal (Set.singleton_subset_iff.mpr hv)

end
end IU1077.Cap.Filling
