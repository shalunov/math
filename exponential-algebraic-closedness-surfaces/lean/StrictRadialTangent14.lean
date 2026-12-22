module
public import StrictSimultaneousTangent14
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial
namespace EAC.ResultI.StrictCone
variable {n : ℕ} {X : Set (Vec n)} {B : Rows 2 n}

/-- The genuine radial vector of a cone belongs to its actual analytic
tangent plane, with its precise parametrization on any inverse sheet. -/
theorem radial_tangent {O : Set (Vec 2)} {s : Vec 2 → Vec n} (br : BranchOver X B O s)
    (cone : ∀ x ∈ X, ∀ a : ℂ, a ≠ 0 → a • x ∈ X) {y} (hy : y ∈ O) :
    (fderiv ℂ s y) y = s y := by
  let x := s y
  have atx := br y hy
  have lim : Tendsto (fun a : ℂ => a • x) (𝓝 (1:ℂ)) (𝓝[X] x) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have h : Continuous (fun a : ℂ => a • x) := continuous_id.smul continuous_const
      simpa only [one_smul] using (h.continuousAt (x := 1)).tendsto
    · filter_upwards [eventually_ne_nhds (one_ne_zero : (1:ℂ) ≠ 0)] with a ha
      exact cone x atx.2.1 a ha
  have same : (fun a : ℂ => s (a • y)) =ᶠ[𝓝 (1:ℂ)] (fun a => a • x) := by
    filter_upwards [lim.eventually atx.2.2.2] with a h
    have eq : addMap B (a • x) = a • y := by
      rw [← integralRows_apply,map_smul,integralRows_apply,atx.2.2.1]
    simpa only [eq] using h
  have hd (m : ℕ) (v : Vec m) : HasDerivAt (fun a : ℂ => a • v) v 1 := by
    simpa using ((hasDerivAt_id (1:ℂ)).smul_const v)
  have hs : HasFDerivAt s (fderiv ℂ s y) ((1:ℂ) • y) := by
    simpa using atx.1.differentiableAt.hasFDerivAt
  exact ((hs.comp_hasDerivAt 1 (hd 2 y)).congr_of_eventuallyEq same.symm).unique (hd n x)

/-- In taking the simultaneous generic actual tangent, avoid *any*
countable collection of proper polynomial cuts on X at the same point. -/
theorem simultaneous_tangent_avoid {J : Type*} [Countable J] (f : J → Vec n → ℂ)
    (pf : ∀ i, Poly (f i)) (nz : ∀ i, ∃ x ∈ X, f i x ≠ 0)
    (hx : ClosedPrime X) (dim : ¬ AtLeast X id 3) (dom : Dominant X (addMap B)) :
    ∃ (t : Fin 2 → ℝ) (O : Set (Vec 2)) (s : Vec 2 → Vec n),
      IsOpen O ∧ imaginaryBase t ∈ O ∧ BranchOver X B O s ∧
      (∀ i, f i (s (imaginaryBase t)) ≠ 0) ∧
      ∀ A : Rows 2 n, Dominant X (addMap A) →
        Function.Injective (fderiv ℂ (fun v => addMap A (s v)) (imaginaryBase t)) := by
  classical
  obtain ⟨v,O,op,mem,s,br⟩ := imaginary_branch hx dim dom
  let I := {A : Rows 2 n // Dominant X (addMap A)}
  have : Countable (Rows 2 n) := by change Countable (Fin 2 → Fin n → ℤ); infer_instance
  have : Countable I := inferInstanceAs (Countable (Subtype _))
  choose P hp good using fun a : I => tangent_rank_eliminant hx dim dom a.2
  choose Q hq cut using fun j : J => proper_cut_eliminant hx dim B dom (f j) (pf j) (nz j)
  let D : I ⊕ J → BasePoly := Sum.elim P Q
  have hn (i) : D i ≠ 0 := by cases i with | inl a => exact hp a | inr j => exact hq j
  obtain ⟨t,ht,avoid⟩ := dense_iff_inter_open.mp (dense_avoids_countably_imaginary D hn)
    (imaginaryBase ⁻¹' O) (op.preimage continuous_imaginaryBase) ⟨v,mem⟩
  have h := br _ ht
  refine ⟨t,O,s,op,ht,br,fun j he => avoid (.inr j) ?_,fun A hA =>
    good ⟨A,hA⟩ _ op _ br _ ht (avoid (.inl ⟨A,hA⟩))⟩
  exact h.2.2.1 ▸ cut j _ h.2.1 he

end EAC.ResultI.StrictCone
end
