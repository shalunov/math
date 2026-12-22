module
public import StrictRationalTransverse14
@[expose] public section
noncomputable section
open Set Module
namespace EAC.ResultI.StrictCone
variable {d n : ℕ}

theorem independent_kernel_dim (C : Rows d (d+2)) (ind : Indep C) :
    finrank ℂ (integralRows C).ker = 2 := by
  have on : Function.Surjective (integralRows C) := fun y => by
    obtain ⟨z,eq⟩ := ind y
    exact ⟨z,(integralRows_apply C z).trans eq⟩
  have h := (integralRows C).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr on] at h
  simp at h
  omega

theorem plane_is_its_span {X : Set (Vec n)} {W : Set (Point n)} (hx : ClosedPrime X)
    (dim : finrank ℂ (Submodule.span ℂ X) = 2) (gd : GoodDirection W X) :
    X = (Submodule.span ℂ X : Set (Vec n)) := by
  obtain ⟨A,_,dom,_⟩ := gd
  obtain ⟨s,hs,hl⟩ := linear_sheet hx dim dom
  apply Set.Subset.antisymm Submodule.subset_span
  have hle : Submodule.span ℂ X ≤ s.range :=
    Submodule.span_le.mpr (fun x hx => ⟨addMap A x,hl x hx⟩)
  intro x hx
  obtain ⟨v,rfl⟩ := hle hx
  exact (hs v).1

set_option maxHeartbeats 600000 in
/-- Both exact ordinary-selector obligations in every dimension for rational
additive planes. The only case assumption is that n-2 independent integer
rows vanish on X. Neither transversality nor sheet existence is an input. -/
theorem ordinary_rational_plane {V W : Set (Point (d+2))} {R} {X : Set (Vec (d+2))}
    (h : FiberModel V R W) (hx : InitialComponent V X) (test : FiberTest W X)
    (C : Rows d (d+2)) (ind : Indep C) (ann : Annihilates X C) :
    GoodDirection W X ∧ OrdinarySheet W X := by
  have le : Submodule.span ℂ X ≤ (integralRows C).ker := Submodule.span_le.mpr
    (fun x hx => (integralRows_apply C x).trans (ann x hx))
  have dim := independent_kernel_dim C ind
  have eq : Submodule.span ℂ X = (integralRows C).ker :=
    Submodule.eq_of_le_of_finrank_le le (dim.le.trans (finrank_span_lower hx.2.2.2.1))
  have rk : finrank ℂ (Submodule.span ℂ X) = 2 := by rw [eq,dim]
  have gd := goodCone_character h hx C (rational_plane_quotient h test C ind ann) eq.ge
  refine ⟨gd,ordinary_real_plane hx.2.1 rk ?_ gd⟩
  intro x hX
  apply (plane_is_its_span hx.2.1 rk gd).ge
  apply eq.ge
  change integralRows C (conjugate x) = 0
  rw [integralRows_apply,addMap_conjugate,ann x hX]
  ext j; simp [conjugate]

end EAC.ResultI.StrictCone
end
