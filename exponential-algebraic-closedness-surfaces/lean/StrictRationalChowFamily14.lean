module
public import StrictChowBaseMorph14
public import StrictChowLinearEncoding14
@[expose] public section
noncomputable section
open Set MvPolynomial Algebra
open scoped Classical
namespace EAC.ResultI.Return14
variable {a n : ℕ}

def DensePure (d:ℕ) (B:Set (Vec a)) (Y:Set (Vec (a+n))) := ∀h:CoordRing B,h≠0 →
  ∃τ:CoordRing B→ₐ[ℂ]ℂ, τ h≠0 ∧ PureFibre (baseFibre Y (baseSlot B τ)) d

/-- A single finite torus-weight bank and one vector of honest rational coefficient functions
on the original base. On every pure fiber of one nonempty principal open it gives exactly
the actual projective incidence hypersurface, including the hyperplane at infinity. -/
theorem rational_chow_family (d:ℕ) (B:Set (Vec a)) (bp:ClosedPrime B) (Y:Set (Vec (a+n)))
    (yp:ClosedPrime Y) (dom:ProjectsTo B Y) (dense:DensePure d B Y) :
    ∃m,∃v:HExp (d+1) (n+1) m,∃A Q:Fin m→CoordRing B,∃h:CoordRing B,h≠0 ∧
      ∀τ:CoordRing B→ₐ[ℂ]ℂ,τ h≠0 → (∀i,τ (Q i)≠0) ∧
      let c:=fun i=>τ (A i)/τ (Q i)
      (∃H,HEval v c H≠0) ∧
      (PureFibre (baseFibre Y (baseSlot B τ)) d → ∀H,HEval v c H=0 ↔
        ∃p∈projectiveLocus (baseFibre Y (baseSlot B τ)), ‖p‖=1 ∧ Through H p) := by
  let R:=CoordRing B
  let T:=FamilyRing (a:=a) (n:=n) d Y
  letI : (coordIdeal B).IsPrime:=coordPrime B bp
  letI : Algebra.FiniteType ℂ R := Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ (coordIdeal B)) (Ideal.Quotient.mkₐ_surjective ℂ _)
  letI : Algebra.FiniteType ℂ T := family_ft Y
  obtain ⟨D,degree⟩:=family_chow_degree Y yp d
  let g:=incidencePull d B Y dom
  let x : BoxSlot (AllPlanes d n) D→T := observedMonomial (planeSlot d Y)
  have generator (τ:R→ₐ[ℂ]ℂ) (pureF:PureFibre (baseFibre Y (baseSlot B τ)) d) :
      ∃F:MvPolynomial (AllPlanes d n) ℂ,boundedGenerator g x τ F ∧
      ∀H,eval (toCoeff H) F=0 ↔ ∃p∈projectiveLocus (baseFibre Y (baseSlot B τ)),Through H p := by
    obtain ⟨k,Z,eq,irr⟩:=pureF
    obtain ⟨F,nF,gen,hit⟩:=reduced_chow Z (fun i=>(irr i).1) (fun i=>(irr i).2.1) (fun i=>(irr i).2.2)
    rw [←eq] at gen hit
    refine ⟨F,⟨nF,degree _ _ nF gen,fun c=>?_⟩,hit⟩
    exact (ann_fiber d B Y dom yp τ c).trans (gen (pack c))
  obtain ⟨k,i,A,Q,h,nh,cert⟩:=rational_candidate g x (fun t nt=>by
    obtain ⟨τ,live,hp⟩:=dense t nt
    obtain ⟨F,hf,hit⟩:=generator τ hp
    exact ⟨τ,live,F,hf⟩)
  obtain ⟨m,v,e,sgn,formula⟩:=chow_linear_encoding (d:=d) (n:=n) D
  refine ⟨m,v,fun j=>A (e j)*algebraMap ℂ R (sgn j),fun j=>Q (e j),h,nh,fun τ live=>?_⟩
  obtain ⟨den,valid,uniq⟩:=cert τ live
  let coeff (j:BoxSlot (AllPlanes d n) D):=τ (A j)/τ (Q j)
  have same (j:Fin m) : τ (A (e j)*algebraMap ℂ R (sgn j))/τ (Q (e j))=coeff (e j)*sgn j := by
    rw [map_mul,show τ ((algebraMap ℂ R) (sgn j))=sgn j from τ.commutes (sgn j)]
    dsimp only [coeff]; ring
  have enc (H) : HEval v (fun j=>τ (A (e j)*algebraMap ℂ R (sgn j))/τ (Q (e j))) H =
      eval (toCoeff H) (pack coeff) := by simp_rw [same]; exact formula coeff H
  refine ⟨fun j=>den (e j),?_,fun hp H=>?_⟩
  · by_contra! gone
    have zero : pack coeff=0 := by
      apply MvPolynomial.funext
      intro z
      rw [map_zero]
      simpa only [coeff_rows] using (enc (planeRows z)).symm.trans (gone (planeRows z))
    have pivot : (pack coeff).coeff i.val=1 := (pack_at coeff i).trans valid.2.1
    rw [zero] at pivot
    exact zero_ne_one pivot
  · obtain ⟨F,gen,hit⟩:=generator τ hp
    obtain ⟨u,nu,eq⟩:=candidate_identifies g x τ F gen k i coeff valid uniq
    rw [enc,eq,map_mul,eval_C,mul_eq_zero,or_iff_right nu,hit]
    exact ⟨fun ⟨p,mem,th⟩=>⟨p,mem,projective_norm _ mem,th⟩,fun ⟨p,mem,_,th⟩=>⟨p,mem,th⟩⟩
end EAC.ResultI.Return14
end
