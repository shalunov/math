module
public import StrictRegularTop14
@[expose] public section
noncomputable section
open Set Module
namespace EAC.ResultI.StrictCone
variable {n : ℕ}

/-- If every independent rational two-row map has full rank on the
complex linear span of the cone, existence of a good flat is unconditional. -/
theorem goodCone_rank_two {V W : Set (Point n)} {R} {X : Set (Vec n)}
    (h : FiberModel V R W) (hx : InitialComponent V X)
    (full : ∀ A : Rows 2 n, Indep A → (Submodule.span ℂ X).map (integralRows A) = ⊤) :
    GoodDirection W X := by
  obtain ⟨s,_⟩ := hx.2.2.2.1
  have card : 2 ≤ n := by simpa using Fintype.card_le_of_injective s s.injective
  obtain ⟨d,rfl⟩ : ∃ d, n = d+2 := ⟨n-2,by omega⟩
  obtain ⟨A,hi,hr⟩ := regular_flat_exists h.closed h.irred (by simpa using h.codim.1)
    (by simpa using h.codim.2)
  exact ⟨A,hi,projected_dominance hx.2.1 hx.2.2.2.2.2 (full A hi),hr⟩

theorem goodCone_spanning {V W : Set (Point n)} {R} {X : Set (Vec n)}
    (h : FiberModel V R W) (hx : InitialComponent V X) (sp : Submodule.span ℂ X = ⊤) :
    GoodDirection W X := by
  apply goodCone_rank_two h hx
  intro A hi
  rw [sp,Submodule.map_top]
  apply LinearMap.range_eq_top.mpr
  intro y
  obtain ⟨x,hx⟩ := hi y
  exact ⟨x,(integralRows_apply A x).trans hx⟩

end EAC.ResultI.StrictCone
end
