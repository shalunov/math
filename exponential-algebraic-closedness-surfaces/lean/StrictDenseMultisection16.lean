module
public import StrictPolynomialMultisection16
public import StrictGenericPrincipal15
@[expose] public section
noncomputable section
open Set Algebra MvPolynomial
namespace EAC.ResultI.Phase15
open Return14
variable {R J:Type} [CommRing R] [IsDomain R] [Algebra ℂ R] [Fintype J]
/-- From ANY universally specified affine algebraic family with dense
projection in the base to one finite multisection and one principal
open. No irreducibility, full image, or pre-chosen component required. -/
theorem dense_multisection (E:Set (MvPolynomial J R))
    (dense:∀r:R,r≠0→∃τ:R→ₐ[ℂ]ℂ,∃y:J→ℂ,τ r≠0∧∀p∈E,eval₂ τ.toRingHom y p=0):
    ∃P:J→Polynomial R,(∀i,P i≠0)∧∃h:R,h≠0∧∀τ:R→ₐ[ℂ]ℂ,τ h≠0→
       ∃y:J→ℂ,(∀p∈E,eval₂ τ.toRingHom y p=0)∧∀i,(P i).eval₂ τ.toRingHom (y i)=0:=by
  classical
  let A:=MvPolynomial J R
  let I:Ideal A:=Ideal.span E
  have base:I.comap (C:R→+*A)≤⊥:=by
    intro r hr;change r=0;by_contra ne
    obtain ⟨τ,y,live,checks⟩:=dense r ne
    let f:A→+*ℂ:=eval₂Hom τ.toRingHom y
    have inh:I≤RingHom.ker f:=Ideal.span_le.mpr (fun p hp=>checks p hp)
    have vanish:f (C r)=0:=inh hr
    exact live ((eval₂_C τ.toRingHom y r).symm.trans vanish)
  obtain ⟨K,inc,prime,dom⟩:=Ideal.exists_ideal_comap_le_prime (⊥:Ideal R) I base
  let S:=A⧸K
  let q:A→ₐ[R]S:=Ideal.Quotient.mkₐ R K
  letI : K.IsPrime:=prime
  have inj:Function.Injective (algebraMap R S):=by
    apply (injective_iff_map_eq_zero _).mpr
    intro r hz;have m:C r∈K:=Ideal.Quotient.eq_zero_iff_mem.mp (show Ideal.Quotient.mk K (C r)=0 from hz);exact dom m
  letI : FaithfulSMul R S:=(faithfulSMul_iff_algebraMap_injective R S).mpr inj
  let z:J→S:=fun i=>q (X i)
  have gen:adjoin R (range z)=⊤:=by
    change adjoin R (range (q∘X))=⊤
    rw [Set.range_comp,←AlgHom.map_adjoin,adjoin_range_X,Algebra.map_top]
    exact (AlgHom.range_eq_top q).mpr (Ideal.Quotient.mkₐ_surjective R K)
  obtain ⟨P,pn,h,hn,sel⟩:=polynomial_multisection z gen z
  refine ⟨P,pn,h,hn,fun τ good=>?_⟩
  obtain ⟨ω,bd,root⟩:=sel τ good
  let y:=fun i=>ω (z i)
  have eq:(ω.toRingHom.comp q.toRingHom)=eval₂Hom τ.toRingHom y:=by
    apply ringHom_ext
    · intro r;change ω (q (C r))=eval₂ _ _ (C r);rw [eval₂_C];exact bd r
    · intro i;change y i=eval₂ _ _ (X i);rw [eval₂_X]
  refine ⟨y,fun p hp=>?_,root⟩
  change eval₂Hom _ _ p=0;rw [←eq];change ω (q p)=0
  rw [show q p=0 from Ideal.Quotient.eq_zero_iff_mem.mpr (inc (Ideal.subset_span hp)),map_zero]
end EAC.ResultI.Phase15
end

