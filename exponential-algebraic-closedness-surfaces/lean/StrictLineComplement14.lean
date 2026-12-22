module
public import StrictRestrictedBasis14
@[expose] public section
noncomputable section
open Set Module
namespace EAC.ResultI.StrictCone
variable {n k d : ℕ}

theorem bad_projection_normal {H : Submodule ℂ (Vec n)} (A : Rows 2 n)
    (u : Row n) (inside : liftInteger u ∈ H) (outside : integralRows A (liftInteger u) ≠ 0)
    (bad : H.map (integralRows A) ≠ ⊤) :
    ∀ x ∈ H, lin (separatingNormal A u) x = 0 := by
  let F := integralRows A
  let y := F (liftInteger u)
  let G := H.map F
  have le : ℂ ∙ y ≤ G := (Submodule.span_singleton_le_iff_mem ..).mpr ⟨_,inside,rfl⟩
  have dimP := finrank_span_singleton (K := ℂ) (v := y) outside
  have dimG := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr bad)
  simp at dimG
  have same : ℂ ∙ y = G := Submodule.eq_of_le_of_finrank_le le (by
    change finrank ℂ (H.map (integralRows A)) ≤ finrank ℂ (ℂ ∙ y)
    omega)
  intro x hx
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp
    (show F x ∈ ℂ ∙ y from same ▸ (show F x ∈ G from ⟨x,hx,rfl⟩))
  have yv (i : Fin 2) : y i = (integerDot (A i) u:ℂ) :=
    (congrFun (integralRows_apply A _) i).trans (lin_integer _ _)
  have xv (i : Fin 2) : lin (A i) x = c*(integerDot (A i) u:ℂ) :=
    (congrFun (integralRows_apply A x) i).symm.trans ((congrFun hc i).symm.trans (congrArg (c*·) (yv i)))
  rw [separatingNormal_linear,xv,xv]
  ring

/-- If a full character basis kills a rational line, its selected regular
flat is transverse to that line. Every prefix present in the character
basis can be matched on that same flat. -/
theorem regular_complement_lines {W : Set (Point (d+2))}
    (hc : ClosedG W) (hir : Irred W) (hi : ¬ AtLeast W Prod.snd (d+1))
    (D : Rows d (d+2)) (dom : Dominant W (fun p => monMap D p.2)) (u : Row (d+2))
    (un : u ≠ 0) (kill : ∀ i, integerDot (D i) u = 0) :
    ∃ A : Rows 2 (d+2), Indep A ∧ (RegularFlat W A).Nonempty ∧
      integralRows A (liftInteger u) ≠ 0 ∧
      ∀ z : Vec (d+2), ∃ v ∈ (integralRows A).ker, integralRows D v = integralRows D z := by
  obtain ⟨A,ind,reg,surj⟩ := regular_flat_character hc hir D dom hi
  let G := (integralRows D).comp (integralRows A).ker.subtype
  have on : Function.Surjective G := complex_kernel_onto surj
  have dim : finrank ℂ (integralRows A).ker = finrank ℂ (Vec d) := by
    have eq := complex_ker_dim ind
    simp; omega
  have nonzero : liftInteger u ≠ 0 := by
    intro eq
    apply un
    funext i
    exact_mod_cast (show (u i:ℂ) = 0 from congrFun eq i)
  have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mpr on
  refine ⟨A,ind,reg,?_,fun z => ?_⟩
  · intro az
    let x : (integralRows A).ker := ⟨liftInteger u,az⟩
    have dx : G x = 0 := by
      change integralRows D (liftInteger u) = 0
      rw [integralRows_apply]
      exact funext fun j => (lin_integer (D j) u).trans (by rw [kill]; simp)
    exact nonzero (congrArg Subtype.val (inj (dx.trans G.map_zero.symm)))
  · obtain ⟨v,hv⟩ := on (integralRows D z)
    exact ⟨v.val,v.2,hv⟩

end EAC.ResultI.StrictCone
end
