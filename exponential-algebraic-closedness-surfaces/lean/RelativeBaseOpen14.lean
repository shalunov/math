module
public import RelativeProjectionField14

@[expose] public section
noncomputable section
open Set Cardinal
open scoped Classical IntermediateField.algebraAdjoinAdjoin
namespace EAC.ResultI.Count.HP.Path.Relative
variable {K : Type} [Field K] [Algebra ℂ K] {n k : ℕ} {V : Set (Point n)}
  {q : (Point n → ℂ) →ₐ[ℂ] K}

def baseGenerator (q : (Point n → ℂ) →ₐ[ℂ] K) (A : Rows k n) (i : Coord k) : baseAffine q A :=
  ⟨baseTuple q A i,Algebra.subset_adjoin ⟨i,rfl⟩⟩

/-- A nonempty principal open in the abstract base ring gives the required
    principal condition on complex points of the actual image closure, with
    its coordinate map, not a new algebraically independent point. -/
theorem base_principal_specialization (hq : Generic V q) (hc : ClosedG V) (A : Rows k n)
    (d : baseAffine q A) (hd : d ≠ 0) :
    ∃ g, Principal (imageClosure V A) (fun p =>
      ∃ σ : baseAffine q A →ₐ[ℂ] ℂ, σ d ≠ 0 ∧ ∀ j, σ (baseGenerator q A j) = coords p j) g := by
  classical
  let e := baseEquiv hq hc A
  let D := e d
  obtain ⟨g,hg,eq⟩ := generated_rep (q := q) (F := block A) D.property
  refine ⟨g,hg,?_,?_⟩
  · by_contra! h
    apply hd
    apply e.injective
    rw [map_zero]
    exact Subtype.ext (eq.symm.trans (hq.1 _ (fun p hp => h _ (map_into hc A hp))))
  intro p hp hn
  obtain ⟨φ,hφ⟩ := evaluation (F := block A) (t := coords p) q
    (fun _ hu hz => hp.2 _ hu (q_project hc hq A hu hz))
  refine ⟨φ.comp e.toAlgHom,(hφ g hg D eq) ▸ hn,?_⟩
  intro j
  exact hφ _ (Poly.x j) _ (baseTuple_value hq hc A j).symm

end EAC.ResultI.Count.HP.Path.Relative
end
