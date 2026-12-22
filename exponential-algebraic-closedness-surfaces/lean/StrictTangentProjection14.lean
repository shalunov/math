module
public import StrictCutDivisor14
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial
namespace EAC.ResultI.StrictCone
variable {n : ℕ} {X : Set (Vec n)} {A B : Rows 2 n} {O : Set (Vec 2)} {s : Vec 2 → Vec n}

/-- If a second projection has simple vertical equations, its differential
on any genuine local analytic chart has full rank. -/
theorem tangent_injective_of_simple (op : IsOpen O) (br : BranchOver X B O s)
    {y : Vec 2} (hy : y ∈ O) (p : Fin n → Polynomial BasePoly)
    (rel : ∀ x ∈ X, ∀ j, (specializeAt (p j) (addMap A x)).eval (x j) = 0)
    (simple : ∀ j, (specializeAt (p j) (addMap A (s y))).derivative.eval (s y j) ≠ 0) :
    Function.Injective (fderiv ℂ (fun t => addMap A (s t)) y) := by
  classical
  let F (t : Vec 2) := addMap A (s t)
  have sf := (br y hy).1
  have fa : AnalyticAt ℂ F y := by
    have H := ((integralRows A).toContinuousLinearMap.analyticAt _).comp sf
    change AnalyticAt ℂ (fun t => integralRows A (s t)) y at H
    simpa only [integralRows_apply,F] using H
  have roots (j : Fin n) : ∃ g : Vec 2 → ℂ, AnalyticAt ℂ g (F y) ∧
      ∀ᶠ v in 𝓝 y, g (F v) = s v j := by
    obtain ⟨g,ag,_,_,uniq⟩ := analytic_simple_branch (analytic_vertical (p := p j) (F y,s y j))
      (rel _ (br _ hy).2.1 j) ((specializeAt (p j) (F y)).hasDerivAt (s y j)) (simple j)
    have cf : ContinuousAt (fun v => (F v,s v j)) y :=
      fa.continuousAt.prodMk ((continuous_apply j).continuousAt.comp sf.continuousAt)
    refine ⟨g,ag,?_⟩
    filter_upwards [cf.eventually uniq,op.mem_nhds hy] with v hv hO
    exact hv (rel _ (br _ hO).2.1 j)
  choose g ag eq using roots
  let G (t : Vec 2) : Vec n := fun j => g j t
  let L (t : Vec 2) := addMap B (G t)
  have la : AnalyticAt ℂ L (F y) := by
    have H := ((integralRows B).toContinuousLinearMap.analyticAt _).comp (AnalyticAt.pi ag)
    change AnalyticAt ℂ (fun t => integralRows B (G t)) (F y) at H
    simpa only [integralRows_apply,L] using H
  have loc : L ∘ F =ᶠ[𝓝 y] id := by
    filter_upwards [eventually_all.mpr eq,op.mem_nhds hy] with v hv hO
    exact (congrArg (addMap B) (funext hv)).trans (br v hO).2.2.1
  have eq' := (la.differentiableAt.hasFDerivAt.comp y fa.differentiableAt.hasFDerivAt).congr_of_eventuallyEq loc.symm
  have der := eq'.unique (hasFDerivAt_id y)
  intro a b e
  have s := congrArg (fun l : (Vec 2) →L[ℂ] Vec 2 => l a = l b) der
  exact Eq.mp s (congrArg (fderiv ℂ L (F y)) e)

/-- A proper divisor on the *first* base controls the tangent rank of a
different two-row projection, uniformly over all actual inverse branches. -/
theorem tangent_rank_eliminant (hx : ClosedPrime X) (dim : ¬ AtLeast X id 3)
    (domB : Dominant X (addMap B)) (domA : Dominant X (addMap A)) :
    ∃ D : BasePoly, D ≠ 0 ∧ ∀ O : Set (Vec 2), IsOpen O →
      ∀ s : Vec 2 → Vec n, BranchOver X B O s → ∀ y ∈ O, eval y D ≠ 0 →
        Function.Injective (fderiv ℂ (fun t => addMap A (s t)) y) := by
  obtain ⟨p,Q,qn,rel,ok⟩ := regular_projection_equations hx dim A domA
  let f (x : Vec n) := eval (addMap A x) Q
  have poly : Poly f := (poly_eval Q).comp (addMap A) fun j => by
    simpa using poly_linear ((LinearMap.proj j).comp (integralRows A))
  have pt : ∃ x ∈ X, f x ≠ 0 := by
    by_contra! h
    apply qn
    apply MvPolynomial.funext
    intro y
    simpa only [map_zero] using domA _ (poly_eval Q) h y
  obtain ⟨D,dn,cut⟩ := proper_cut_eliminant hx dim B domB f poly pt
  refine ⟨D,dn,fun O op s br y hy ey => tangent_injective_of_simple op br hy p rel ?_⟩
  have sx := (br y hy).2
  have good : f (s y) ≠ 0 := fun he => ey (sx.2.1 ▸ cut _ sx.1 he)
  exact fun j => ok _ good j _ (rel _ sx.1 j)

end EAC.ResultI.StrictCone
end
