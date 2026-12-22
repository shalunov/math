module
public import StrictTangentProjection14
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial
namespace EAC.ResultI.StrictCone
variable {n : ℕ} {X : Set (Vec n)} {B : Rows 2 n}

/-- Countably many nonzero complex divisors can be avoided on a dense set
even on the totally real imaginary two-plane. -/
theorem dense_avoids_countably_imaginary {J : Type*} [Countable J]
    (D : J → BasePoly) (hn : ∀ j, D j ≠ 0) :
    Dense {v : Fin 2 → ℝ | ∀ j, eval (imaginaryBase v) (D j) ≠ 0} := by
  let U (j : J) := {v : Fin 2 → ℝ | eval (imaginaryBase v) (D j) ≠ 0}
  have op (j : J) : IsOpen (U j) := by
    have ct : Continuous (fun z : Vec 2 => eval z (D j)) :=
      continuous_iff_continuousAt.mpr fun z => (polynomial_analytic _ z).continuousAt
    exact isOpen_ne_fun (ct.comp continuous_imaginaryBase) continuous_const
  have de (j : J) : Dense (U j) := by
    rw [dense_iff_inter_open]
    intro V vo vn
    obtain ⟨v,hv,nz⟩ := imaginary_avoids_open (hn j) V vo vn
    exact ⟨v,hv,nz⟩
  have dd := dense_iInter_of_isOpen op de
  exact dd.mono fun v hh j => mem_iInter.mp hh j

/-- On every fixed genuine inverse sheet and on every open imaginary
patch of its base, *one tangent*, at an actual point of X, simultaneously
preserves the ranks of all dominant integral two-row projections. -/
theorem simultaneous_tangent_on_sheet (hx : ClosedPrime X) (dim : ¬ AtLeast X id 3)
    (dom : Dominant X (addMap B)) {O : Set (Vec 2)} (op : IsOpen O)
    {s : Vec 2 → Vec n} (br : BranchOver X B O s)
    {U : Set (Fin 2 → ℝ)} (uo : IsOpen U) (un : U.Nonempty)
    (sub : ∀ t ∈ U, imaginaryBase t ∈ O) :
    ∃ t ∈ U, ∀ A : Rows 2 n, Dominant X (addMap A) →
      Function.Injective (fderiv ℂ (fun v => addMap A (s v)) (imaginaryBase t)) := by
  classical
  let J := {A : Rows 2 n // Dominant X (addMap A)}
  haveI : Countable (Rows 2 n) := by change Countable (Fin 2 → Fin n → ℤ); infer_instance
  haveI : Countable J := inferInstanceAs (Countable (Subtype _))
  choose D dn good using fun a : J => tangent_rank_eliminant hx dim dom a.2
  obtain ⟨t,ht,ha⟩ := dense_iff_inter_open.mp (dense_avoids_countably_imaginary D dn) U uo un
  exact ⟨t,ht,fun A hA => good ⟨A,hA⟩ O op s br _ (sub t ht) (ha ⟨A,hA⟩)⟩

/-- An actual smooth point and local holomorphic chart of any algebraic
surface with two-dimensional dominant projection, simultaneously
noncritical for *every* dominant rational two-row projection. -/
theorem simultaneous_tangent (hx : ClosedPrime X) (dim : ¬ AtLeast X id 3)
    (dom : Dominant X (addMap B)) :
    ∃ (t : Fin 2 → ℝ) (O : Set (Vec 2)) (s : Vec 2 → Vec n),
      IsOpen O ∧ imaginaryBase t ∈ O ∧ BranchOver X B O s ∧
      ∀ A : Rows 2 n, Dominant X (addMap A) →
        Function.Injective (fderiv ℂ (fun v => addMap A (s v)) (imaginaryBase t)) := by
  obtain ⟨v,O,op,mem,s,br⟩ := imaginary_branch hx dim dom
  obtain ⟨t,ht,h⟩ := simultaneous_tangent_on_sheet hx dim dom op br
    (op.preimage continuous_imaginaryBase) (show (imaginaryBase ⁻¹' O).Nonempty from ⟨v,mem⟩)
    (fun _ u => u)
  exact ⟨t,O,s,op,ht,br,h⟩

end EAC.ResultI.StrictCone
end
