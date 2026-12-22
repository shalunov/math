module
public import ProjectivePeakDomain15
public import Mathlib.RingTheory.Localization.Away.AdjoinRoot
@[expose] public section
noncomputable section
open Set MvPolynomial
namespace EAC.ResultI.Pivot15
open Return14 StrictInitial
variable {n:ℕ} {V:Set (Point n)} {D:Set (Vec n)}
theorem original_chart_injects (hv:Irred V) (h:InitialComponent V D) (a:Fin n) (some:∃x∈D,x a≠0):
    let Y:=addClosure V
    letI:(coordIdeal Y).IsPrime:=coordPrime Y (additive_prime hv)
    let A:=CoordRing Y
    let F:=FractionRing A
    let X:Set (Vec (n+1)):=totalChart V a
    ∃f:CoordRing X→ₐ[ℂ]F, Function.Injective f ∧
      f (variableAt X 0)=(algebraMap A F (variableAt Y a))⁻¹ ∧
      ∀j,f (variableAt X j.succ)=algebraMap A F (variableAt Y j)/algebraMap A F (variableAt Y a):=by
  classical
  let Y:=addClosure V;let A:=CoordRing Y;let X:Set (Vec (n+1)):=totalChart V a
  letI:(coordIdeal Y).IsPrime:=coordPrime Y (additive_prime hv)
  letI:Algebra.FiniteType ℂ A:=Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ (coordIdeal Y)) (Ideal.Quotient.mkₐ_surjective ℂ _)
  let v:=variableAt Y;let s:=v a
  obtain ⟨y₀,hy₀,ny⟩:=pivot_affine_nonempty h a some
  have ns:s≠0:=fun e=>ny ((atPoint_var Y y₀ hy₀ a).symm.trans ((congrArg (atPoint Y y₀ hy₀) e).trans (map_zero _)))
  let S:=Localization.Away s
  letI:IsDomain S:=IsLocalization.isDomain_of_le_nonZeroDivisors S (powers_le_nonZeroDivisors_of_noZeroDivisors ns)
  letI:Algebra.FiniteType ℂ S:=inferInstanceAs (Algebra.FiniteType ℂ (Localization.Away s))
  let b:=IsScalarTower.toAlgHom ℂ A S
  let q:S:=IsLocalization.Away.invSelf s
  let u:Fin (n+1)→S:=Fin.cons q (fun j=>b (v j)*q)
  have one:b s*q=1:=IsLocalization.Away.mul_invSelf s
  have eq (τ:S→ₐ[ℂ]ℂ):
      let y:=fun j=>τ (b (v j))
      y∈Y ∧ y a≠0 ∧ (fun j=>τ (u j))=physical a y:=by
    let y:=fun j=>τ (b (v j))
    have t:=congrArg τ one
    rw [map_one,map_mul] at t
    have nz:y a≠0:=left_ne_zero_of_mul_eq_one t
    have iq:τ q=(y a)⁻¹:=by apply (mul_left_cancel₀ nz);change τ (b s)*τ q=_;rw [t,mul_inv_cancel₀ nz]
    refine ⟨coord_place_actual Y (additive_prime hv) (τ.comp b),nz,?_⟩
    funext j;cases j using Fin.cases with
    | zero=>exact iq
    | succ j=>change τ (b (v j)*q)=y j/y a;rw [map_mul,iq,div_eq_mul_inv]
  have image:(fun τ:S→ₐ[ℂ]ℂ=>fun j=>τ (u j)) '' univ=pack '' affineChart V a:=by
    ext z;constructor
    · rintro ⟨τ,_,rfl⟩;obtain ⟨wy,nz,ev⟩:=eq τ;change (fun j=>τ (u j))∈_;rw [ev];exact ⟨_,⟨_,wy,nz,rfl⟩,rfl⟩
    rintro ⟨w,⟨y,hy,ny,rfl⟩,rfl⟩
    let p:=atPoint Y y hy
    have us:IsUnit (p s):=isUnit_iff_ne_zero.mpr ((atPoint_var Y y hy a).symm ▸ ny)
    let τ:S→ₐ[ℂ]ℂ:=IsLocalization.Away.liftAlgHom s us
    have val (i):τ (b (v i))=y i:=(IsLocalization.Away.lift_eq s us (v i)).trans (atPoint_var Y y hy i)
    exact ⟨τ,trivial,(eq τ).2.2.trans (congrArg (physical a) (funext val))⟩
  have closed:X=hull ((fun τ:S→ₐ[ℂ]ℂ=>fun j=>τ (u j)) '' univ):=by rw [image];exact total_hull V a
  obtain ⟨G,gi,vu⟩:=dominant_pullback (Y:=X) u univ (fun p hp=>by
      by_contra np;obtain ⟨τ,ne⟩:=affine_nonzero_place S p np;exact ne (hp τ trivial))
    (fun τ _=>closed ▸ subset_hull _ ⟨τ,trivial,rfl⟩) closed.le
  let F:=FractionRing A
  let c:=IsScalarTower.toAlgHom ℂ A F
  have cs:IsUnit (c s):=isUnit_iff_ne_zero.mpr (fun z=>ns ((IsFractionRing.injective A F) (z.trans (map_zero _).symm)))
  let k:S→ₐ[ℂ]F:=IsLocalization.Away.liftAlgHom s cs
  have kb (r:A):k (b r)=c r:=IsLocalization.Away.lift_eq s cs r
  have ki:Function.Injective k:=by
    apply (IsLocalization.lift_injective_iff _).mpr;intro x y
    exact (IsLocalization.injective S (powers_le_nonZeroDivisors_of_noZeroDivisors ns)).eq_iff.trans (IsFractionRing.injective A F).eq_iff.symm
  have e:k q = (c s)⁻¹:=by
    apply mul_left_cancel₀ cs.ne_zero
    rw [mul_inv_cancel₀ cs.ne_zero,←kb,←map_mul,one,map_one]
  refine ⟨k.comp G,ki.comp gi,?_,?_⟩
  · change k (G _)=_;rw [vu];exact e
  intro j;change k (G _)=_;rw [vu];change k (b (v j)*q)=_
  rw [map_mul,kb,e,div_eq_mul_inv];rfl
end EAC.ResultI.Pivot15
end
