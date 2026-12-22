module
public import StrictCharacterBasis14
public import RelativeComponents14

@[expose] public section
noncomputable section
open Set MvPolynomial
open scoped Classical
namespace EAC.ResultI.StrictCone
variable {K : Type} [Field K] [Algebra ℂ K] {n : ℕ} {W : Set (Point n)}
    {q : (Point n → ℂ) →ₐ[ℂ] K}

/-- A common ordinary complex point for countably many genuine principal
    tests in the coordinate/character algebra of an irreducible torus
    variety. Extra inverse coordinates are adjoined before taking the
    complex residue. Each excluded locus is tested at the same generic
    point; no Baire claim about an unverified analytic chart is used. -/
theorem countable_generic_signal_open {ι : Type} [Countable ι] (hc : ClosedG W)
    (hq : Generic W q) (P : ι → MvPolynomial (Signals n) ℂ)
    (nz : ∀ i, aeval (values q) (P i) ≠ 0) :
    ∃ w ∈ W, ∀ i, eval (signals w) (P i) ≠ 0 := by
  classical
  let v := values q
  let t (i : ι) := (aeval v (P i))⁻¹
  let s := range v ∪ range t
  let S := Algebra.adjoin ℂ s
  let z (a : Signals n) : S := ⟨v a,Algebra.subset_adjoin (Or.inl (mem_range_self a))⟩
  obtain ⟨φ⟩ := complex_residue ((countable_range v).union (countable_range t))
  let y := φ ∘ z
  have inc (Q : MvPolynomial (Signals n) ℂ) : S.val (aeval z Q) = aeval v Q :=
    comp_aeval_apply _ _ _
  have ev (Q : MvPolynomial (Signals n) ℂ) : φ (aeval z Q) = eval y Q := by
    exact (DFunLike.congr_fun (comp_aeval z φ) Q).trans (congrFun (aeval_eq_eval y) Q)
  have eq (Q : MvPolynomial (Signals n) ℂ) (h : ∀ p ∈ W, eval (signals p) Q = 0) :
      eval y Q = 0 := by
    have e := hq.1 _ h
    rw [q_eval] at e
    have hv : aeval z Q = 0 := Subtype.ext ((inc Q).trans e)
    rw [← ev,hv,map_zero]
  obtain ⟨w,hw,hw'⟩ := signals_closed hc y eq
  refine ⟨w,hw,fun i => ?_⟩
  rw [hw',← ev]
  let a : S := ⟨t i,Algebra.subset_adjoin (Or.inr (mem_range_self i))⟩
  have inv : aeval z (P i) * a = 1 := by
    apply Subtype.ext
    change S.val (aeval z (P i)) * (aeval v (P i))⁻¹ = 1
    rw [inc,mul_inv_cancel₀ (nz i)]
  have e := congrArg φ inv
  rw [map_mul,map_one] at e
  exact left_ne_zero_of_mul (e.symm ▸ one_ne_zero)

end EAC.ResultI.StrictCone
end
