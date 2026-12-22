module
public import StrictActualChowVector14
@[expose] public section
noncomputable section
open Set Topology MvPolynomial Algebra
open scoped Classical
namespace EAC.ResultI.Return14
variable {d n : ℕ} {ι : Type} [Fintype ι]

theorem projective_union (Y : ι→Set (Vec n)) : projectiveLocus (⋃i,Y i)=⋃i,projectiveLocus (Y i) := by
  simp only [projectiveLocus,image_iUnion,closure_iUnion_of_finite]

/-- Products of the actual projective incidence equations give an exact bank for a finite
pure cycle, without geometric irreducibility of the whole fibre. The empty fibre is represented
by the constant-one form. -/
theorem finite_pure_chow (Y : ι→Set (Vec n)) (pr : ∀i,ClosedPrime (Y i)) (low : ∀i,AtLeast (Y i) id d)
    (up : ∀i,¬AtLeast (Y i) id (d+1)) : ∃m,∃v : HExp (d+1) (n+1) m,∃c : Vec m,
    (∃H,HEval v c H≠0) ∧ ∀H,HEval v c H=0 ↔ ∃p∈projectiveLocus (⋃i,Y i),‖p‖=1 ∧ Through H p := by
  choose F prime inc using fun i=>actual_incidence_polynomial (Y i) (pr i) (low i) (up i)
  let G := ∏i,F i
  have ng : G≠0 := Finset.prod_ne_zero_iff.mpr fun i _=>(prime i).ne_zero
  obtain ⟨m,v,c,hc⟩:=chow_encoding (inHyperplaneVars G)
  have e (H : HBlocks (d+1) (n+1)) := (hc H).trans (same_eval _ H)
  refine ⟨m,v,c,?_,?_⟩
  · by_contra! gone
    apply ng
    apply MvPolynomial.funext
    intro x
    rw [map_zero]
    simpa only [coeff_rows] using (e (planeRows x)).symm.trans (gone (planeRows x))
  · intro H
    rw [e H,projective_union]
    simp only [G,map_prod,Finset.prod_eq_zero_iff,Finset.mem_univ,true_and,inc,Set.mem_iUnion]
    constructor
    · rintro ⟨i,p,mem,h⟩; exact ⟨p,⟨i,mem⟩,projective_norm _ mem,h⟩
    · rintro ⟨p,⟨i,mem⟩,_,h⟩; exact ⟨i,p,mem,h⟩
end EAC.ResultI.Return14
end
