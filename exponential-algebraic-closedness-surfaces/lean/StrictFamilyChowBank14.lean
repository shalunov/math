module
public import StrictFamilyChowDegree14
public import StrictUniversalChowBank14
public import StrictReducedChow14
@[expose] public section
noncomputable section
open Set MvPolynomial Algebra
open scoped Classical
namespace EAC.ResultI.Return14
variable {a n d : ℕ}

def PureFibre (X : Set (Vec n)) (d : ℕ) : Prop :=
  ∃k,∃Y : Fin k→Set (Vec n), X=⋃i,Y i ∧ ∀i,ClosedPrime (Y i) ∧ AtLeast (Y i) id d ∧ ¬AtLeast (Y i) id (d+1)

/-- One fixed finite coefficient bank for every pure d-dimensional fiber in one actual affine family.
The count, monomials and integral translation weights are independent of the point on the base,
including reducible fibers with arbitrary component counts and the empty fiber. No flatness input. -/
theorem family_chow_bank (Y : Set (Vec (a+n))) (pr : ClosedPrime Y) (d : ℕ) :
    ∃m,∃v : HExp (d+1) (n+1) m,∀b : Vec a, PureFibre (baseFibre Y b) d →
    ∃c : Vec m,(∃H,HEval v c H≠0) ∧ ∀H,HEval v c H=0 ↔
      ∃p∈projectiveLocus (baseFibre Y b), ‖p‖=1 ∧ Through H p := by
  obtain ⟨D,degree⟩:=family_chow_degree Y pr d
  obtain ⟨m,v,hv⟩:=uniform_chow_encoding (d:=d) (n:=n) D
  refine ⟨m,v,fun b ⟨k,Z,fibre,irre⟩=>?_⟩
  obtain ⟨G,nG,gen,hit⟩:=reduced_chow Z (fun i=>(irre i).1) (fun i=>(irre i).2.1) (fun i=>(irre i).2.2)
  rw [←fibre] at gen hit
  obtain ⟨c,hc⟩:=hv G (degree b G nG gen)
  refine ⟨c,?_,fun H=>?_⟩
  · by_contra! gone
    apply nG
    apply MvPolynomial.funext
    intro x
    rw [map_zero]
    simpa only [coeff_rows] using (hc (planeRows x)).symm.trans (gone (planeRows x))
  · rw [hc H,hit H]
    exact ⟨fun ⟨p,hp,h⟩=>⟨p,hp,projective_norm _ hp,h⟩,fun ⟨p,hp,_,h⟩=>⟨p,hp,h⟩⟩
end EAC.ResultI.Return14
end
