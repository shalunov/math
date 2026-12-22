module
public import StrictHyperplaneLinear14
@[expose] public section
noncomputable section
open Set Module
namespace EAC.ResultI.StrictCone
variable {d n : ℕ}

/-- The good-cone implication for an arbitrary complex hyperplane span.
It need not be defined over the reals, rationals, or any given coefficient
field. If two transverse attempts both fail, their integral tangent vectors
force the hyperplane itself to be rational, a case already closed. -/
theorem goodCone_hyperplane {V W : Set (Point (d+2))} {R} {X : Set (Vec (d+2))}
    (h : FiberModel V R W) (hx : InitialComponent V X) (test : FiberTest W X)
    (dim : finrank ℂ (Submodule.span ℂ X) = d+1) : GoodDirection W X := by
  classical
  let H := Submodule.span ℂ X
  by_contra bad
  have blocked (A : Rows 2 (d+2)) (ind : Indep A) (reg : (RegularFlat W A).Nonempty) :
      (integralRows A).ker ≤ H := hyper_bad_contains dim ind (fun top => bad
        ⟨A,ind,projected_dominance hx.2.1 hx.2.2.2.2.2 top,reg⟩)
  obtain ⟨A,ind,reg⟩ := regular_flat_exists h.closed h.irred (by simpa using h.codim.1)
    (by simpa using h.codim.2)
  have hd : 0 < d := by have hh := finrank_span_lower hx.2.2.2.1; omega
  obtain ⟨B,bi,br,u,uk,sep⟩ := second_regular_flat h hd A ind
  let z := liftInteger u
  let F := integralRows A
  have hz : z ∈ (integralRows B).ker := by
    change integralRows B z = 0
    rw [integralRows_apply]
    exact funext fun j => (lin_integer (B j) u).trans (by rw [show integerDot (B j) u = 0 from uk j]; simp)
  have zh : z ∈ H := blocked B bi br hz
  have out : z ∉ F.ker := by
    intro eq
    obtain ⟨i,ne⟩ := sep
    have val := congrFun ((integralRows_apply A z).symm.trans eq) i
    have H0 : (integerDot (A i) u:ℂ)=0 := (lin_integer (A i) u).symm.trans val
    exact ne (by exact_mod_cast H0)
  let S := F.ker ⊔ ℂ ∙ z
  have inc : S ≤ H := sup_le (blocked A ind reg) ((Submodule.span_singleton_le_iff_mem ..).mpr zh)
  have gt : F.ker < S := lt_of_le_of_ne le_sup_left (fun eq => out (eq ▸
    (show z ∈ S from (show ℂ ∙ z ≤ S from le_sup_right) (Submodule.mem_span_singleton_self z))))
  have twice := complex_ker_dim ind
  have incdim := Submodule.finrank_lt_finrank_of_lt gt
  have eqH : S = H := Submodule.eq_of_le_of_finrank_le inc (by
    change finrank ℂ (Submodule.span ℂ X) ≤ finrank ℂ S
    change finrank ℂ (integralRows A).ker < finrank ℂ S at incdim
    omega)
  let a := separatingNormal A u
  let C : Rows 1 (d+2) := fun _ => a
  have ic : Indep C := singleton_indep (separatingNormal_nonzero A ind u sep)
  have has (x : Vec (d+2)) (hh : lin a x = 0) : x ∈ (integralRows C).ker :=
    (integralRows_apply C x).trans (funext fun _ => hh)
  have le : H ≤ (integralRows C).ker := by
    rw [← eqH]
    apply sup_le
    · intro x hk
      apply has
      change lin (separatingNormal A u) x = 0
      rw [separatingNormal_linear]
      have zero : addMap A x = 0 := (integralRows_apply A x).symm.trans hk
      rw [show lin (A 0) x = 0 from congrFun zero 0,show lin (A 1) x = 0 from congrFun zero 1]
      ring
    · apply (Submodule.span_singleton_le_iff_mem ..).mpr
      apply has
      change lin (separatingNormal A u) (liftInteger u) = _
      rw [separatingNormal_linear,lin_integer,lin_integer]
      ring
  have dimC := complex_ker_dim ic
  have all : H = (integralRows C).ker := Submodule.eq_of_le_of_finrank_le le (by
    change finrank ℂ _ ≤ finrank ℂ (Submodule.span ℂ X)
    omega)
  exact bad (goodCone_rational_span h hx test C ic all.symm)

end EAC.ResultI.StrictCone
end
