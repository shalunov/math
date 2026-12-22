module
public import StrictNormalizationSpread15
public import SlabSpread14
@[expose] public section
noncomputable section
open Set Algebra MvPolynomial
open scoped Classical
namespace EAC.ResultI.Return14
variable {A K H J : Type} [CommRing A] [Field K] [Field H] [Algebra K H] [Fintype J]
theorem normalized_finite_map [Algebra A K] [Algebra A H] [IsScalarTower A K H] (inj:Function.Injective (algebraMap A K))
    (z:J→H) {d:ℕ} (w:Fin d→H) (ind:AlgebraicIndependent K w) (hw:∀j,w j∈adjoin A (range z))
    (hz:∀i,IsIntegral (adjoin A (range w)) (z i)) :
    ∃g:MvPolynomial (Fin d) A→ₐ[A]adjoin A (range z),Function.Injective g ∧ g.toRingHom.IsIntegral := by
  let U:=adjoin A (range w)
  let S:=adjoin A (range z)
  let incl : U→ₐ[A]S:=Subalgebra.inclusion (adjoin_le (by rintro _ ⟨i,rfl⟩; exact hw i))
  let e: MvPolynomial (Fin d) A≃ₐ[A]U := (ind.restrictScalars inj).aevalEquiv
  have iint : incl.toRingHom.IsIntegral := by
    have contain : S ≤ (integralClosure U H).restrictScalars A := adjoin_le (by rintro _ ⟨i,rfl⟩; exact hz i)
    intro v
    have integ : IsIntegral U v.val:=contain v.property
    obtain ⟨P,mon,eq⟩:=integ
    exact ⟨P,mon,S.subtype_injective (by
      change S.val.toRingHom (P.eval₂ incl.toRingHom v)=0
      rw [Polynomial.hom_eval₂]; exact eq)⟩
  exact ⟨incl.comp e.toAlgHom,(show Function.Injective incl from fun a b eq=>Subtype.ext (congrArg (fun q:S=>q.val) eq)).comp e.injective,
    RingHom.IsIntegral.trans e.toRingHom incl.toRingHom (e.toRingHom.isIntegral_of_surjective e.surjective) iint⟩

/-- An actual Noether normalization of the full algebra after inverting one nonzero
function of the base ALONE, not a polynomial depending on a fiber coordinate. -/
theorem relative_finite_on_open {R:Type} [CommRing R] [IsDomain R] [Algebra R K] [IsFractionRing R K] (z:J→H) :
    ∃d:ℕ,∃h:R,h≠0 ∧ ∃φ:Localization.Away h→+*K,
      Function.Injective φ ∧ (∀a,φ (algebraMap R _ a)=algebraMap R K a) ∧
      letI : Algebra (Localization.Away h) K:=φ.toAlgebra
      letI : Algebra (Localization.Away h) H:=(algebraMap K H |>.comp φ).toAlgebra
      ∃g:MvPolynomial (Fin d) (Localization.Away h)→ₐ[Localization.Away h]adjoin (Localization.Away h) (range z),
        Function.Injective g ∧ g.toRingHom.IsIntegral := by
  obtain ⟨d,w,iw,C,spread⟩:=spread_normalization (K:=K) z
  obtain ⟨h,nh,φ,inj,base,ready⟩:=Count.HP.Path.Relative.Slab.spread_coefficients (R:=R) C
  refine ⟨d,h,nh,φ,inj,base,?_⟩
  let A:=Localization.Away h
  letI : Algebra A K:=φ.toAlgebra
  letI : Algebra A H:=((algebraMap K H).comp φ).toAlgebra
  letI : IsScalarTower A K H:=IsScalarTower.of_algebraMap_eq (fun x=>rfl)
  obtain ⟨hw,hz⟩:=spread A (fun c hc=>by obtain ⟨x,ex,_⟩:=ready c hc; exact ⟨x,ex⟩)
  exact normalized_finite_map inj z w iw hw hz
end EAC.ResultI.Return14
end
