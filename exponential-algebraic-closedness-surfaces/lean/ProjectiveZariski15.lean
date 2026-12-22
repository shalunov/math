module
public import ProjectiveProperLift15
public import StrictPrimeEquation14
public import Mathlib.RingTheory.Spectrum.Prime.Topology
@[expose] public section
noncomputable section
open Set Topology TopologicalSpace MvPolynomial
namespace EAC.ResultI.Pivot15
open StrictInitial
variable {n:ℕ}
/-- Explicitly distinguish the algebraic closed-point topology from the
ordinary complex manifold topology on the very same coordinate functions. -/
def ZVec (n:ℕ):Type:=Vec n
def kernelPt (x:ZVec n):PrimeSpectrum (MvPolynomial (Fin n) ℂ):=
  ⟨RingHom.ker (eval x),RingHom.ker_isPrime _⟩
instance : TopologicalSpace (ZVec n):=TopologicalSpace.induced kernelPt inferInstance
def locus (S:Set (Vec n)):Set (ZVec n):=S
theorem closed_iff (S:Set (Vec n)) : IsClosed (locus S) ↔ hull S⊆S := by
  classical
  rw [isClosed_induced_iff]
  constructor
  · rintro ⟨Y,hy,e⟩
    obtain ⟨I,rfl⟩:=(PrimeSpectrum.isClosed_iff_zeroLocus _).mp hy
    intro z hz
    have mem:kernelPt z∈PrimeSpectrum.zeroLocus I:=by
      intro p hp
      apply hz (fun v=>eval v p) (poly_eval p)
      intro x hx;have m:x∈kernelPt ⁻¹' PrimeSpectrum.zeroLocus I:=by rw [e];exact hx
      exact m hp
    change z∈locus S;rw [←e];exact mem
  intro cl
  let I:=StrictCone.annIdeal S
  refine ⟨PrimeSpectrum.zeroLocus (I:Set _),PrimeSpectrum.isClosed_zeroLocus _,?_⟩
  ext x;constructor
  · intro hx;apply cl;intro f hf van
    obtain ⟨p,eq⟩:=as_polynomial hf
    exact (eq x).trans (hx (show p∈I from fun z hz=>(eq z).symm.trans (van z hz)))
  intro h p mem;exact mem x h

theorem zero_set {f:Vec n→ℂ} (hf:Poly f) : IsClosed (locus {x|f x=0}) :=
  (closed_iff _).mpr (fun z hz=>hz f hf (fun _ h=>h))

theorem topological_prime (S:Set (Vec n)) : ClosedPrime S ↔ IsClosed (locus S) ∧ IsIrreducible (locus S) := by
  constructor
  · rintro ⟨non,cl,pr⟩
    refine ⟨(closed_iff S).mpr cl,non,isPreirreducible_iff_isClosed_union_isClosed.mpr ?_⟩
    intro A B cA cB cov
    by_contra! nots
    obtain ⟨x,hx,xa⟩:=Set.not_subset.mp nots.1
    obtain ⟨y,hy,yb⟩:=Set.not_subset.mp nots.2
    have get {L:Set (ZVec n)} {v:Vec n} (cL:IsClosed L) (nv:v∉L):
        ∃f:Vec n→ℂ,Poly f ∧ (∀w∈L,f w=0) ∧ f v≠0:=by
      have nh:v∉hull L:=fun hv=>nv ((closed_iff L).mp cL hv)
      simp only [hull,mem_ofPred_eq,not_forall] at nh
      obtain ⟨f,hf,hv,no⟩:=nh
      exact ⟨f,hf,hv,no⟩
    obtain ⟨f,pf,vf,nf⟩:=get cA xa
    obtain ⟨g,pg,vg,ng⟩:=get cB yb
    have yes:=pr f g pf pg (fun z hz=>mul_eq_zero.mpr ((cov hz).imp (vf z) (vg z)))
    exact yes.elim (fun h=>nf (h x hx)) (fun h=>ng (h y hy))
  rintro ⟨cl,ir⟩
  refine ⟨ir.1,(closed_iff S).mp cl,?_⟩
  intro f g pf pg zero
  have cov:locus S⊆locus {x|f x=0}∪locus {x|g x=0}:=fun x hx=>mul_eq_zero.mp (zero x hx)
  exact isPreirreducible_iff_isClosed_union_isClosed.mp ir.2 _ _ (zero_set pf) (zero_set pg) cov

theorem boundary_closed (V:Set (Point n)) (a:Fin n) : IsClosed (locus (boundaryChart V a)) := by
  apply (closed_iff _).mpr
  intro z hz f hf van
  let g:=fun w:Vec n=>f (deform 0 w)
  have pg:Poly g:=hf.comp _ (fun j=>by cases j with | none=>exact Poly.c 0 | some i=>exact Poly.x i)
  exact hz g pg (fun w hw=>hw f hf van)
end EAC.ResultI.Pivot15
end
