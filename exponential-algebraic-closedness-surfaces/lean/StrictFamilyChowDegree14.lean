module
public import StrictChevalleyPlaces14
@[expose] public section
noncomputable section
open Set MvPolynomial Algebra
open scoped Classical
namespace EAC.ResultI.Return14
variable {a n d : ℕ}

def fibreInc (Y : Set (Vec (a+n))) (b : Vec a) : Set (AllPlanes d n→ℂ) :=
  {v | ∃y∈baseFibre Y b,∃W,v=allObserved W y}

theorem fibre_ideal (Y : Set (Vec (a+n))) (b : Vec a) (P : MvPolynomial (AllPlanes d n) ℂ) :
    (∀x∈fibreInc Y b,eval x P=0) ↔ incEval (baseFibre Y b) P=0 := by
  rw [incEval_eq_zero]
  exact ⟨fun h y mem W=>h _ ⟨y,mem,W,rfl⟩,fun h x ⟨y,mem,W,e⟩=>e ▸ h y mem W⟩

/-- Every nonzero principal incidence ideal of every fiber of one fixed complex affine
algebraic family has a generator of uniformly bounded degree. The ceiling precedes the
base parameter; no flatness or hidden uniform degree assumption is used. -/
theorem family_chow_degree (Y : Set (Vec (a+n))) (pr : ClosedPrime Y) (d : ℕ) :
    ∃D,∀b : Vec a,∀F : MvPolynomial (AllPlanes d n) ℂ, F≠0 →
      (∀P,incEval (baseFibre Y b) P=0 ↔ F∣P) → F.totalDegree≤D := by
  letI : Algebra.FiniteType ℂ (FamilyRing (a:=a) (n:=n) d Y) := family_ft Y
  obtain ⟨C,hC⟩:=morphism_dnf (familyCoord (a:=a) (n:=n) (d:=d) Y)
  let J:=↥C
  let U:= (j:J) × Fin j.val.n
  choose B bound using fun z : U=>plug_uniform (σ:=AllPlanes d n) (z.1.val.g z.2)
  let M:=Finset.univ.sup B
  refine ⟨Fintype.card J*M,fun b F nf gen=>?_⟩
  apply constructible_degree (fun j:J=>j.val.n) M (fun j=>plugBase b j.val.f)
    (fun j i=>plugBase b (j.val.g i)) _ (fibreInc Y b) _ F nf (fun P=>(fibre_ideal Y b P).trans (gen P))
  · intro j i
    exact (bound ⟨j,i⟩ b).trans (Finset.le_sup (f:=B) (Finset.mem_univ (⟨j,i⟩ : U)))
  · intro x
    simp only [plug_eval]
    exact (family_coord_image Y pr b x).symm.trans (hC (Sum.elim b x))
end EAC.ResultI.Return14
end
