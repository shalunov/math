module
public import ProjectiveActualPeak15
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
@[expose] public section
noncomputable section
open Set MvPolynomial
namespace EAC.ResultI.Pivot15
open Return14 StrictInitial Weighted15
variable {n:ℕ} {V:Set (Point n)} {D:Set (Vec n)}
theorem tail_embedding {L:Type} [Field L] [Algebra ℂ L] {Y:Set (Vec n)} {X:Set (Vec (n+1))}
    (sub:insert0 '' Y⊆X) (θ:CoordRing X→ₐ[ℂ]L)
    (ker:RingHom.ker θ.toRingHom=RingHom.ker (restrictCoord sub).toRingHom):
    ∃ι:CoordRing Y→ₐ[ℂ]L, Function.Injective ι ∧ ∀j,ι (variableAt Y j)=θ (variableAt X j.succ):=by
  let k (p:MvPolynomial (Fin n) ℂ):CoordRing X:=aeval (fun i=>variableAt X i.succ) p
  have ev (p:MvPolynomial (Fin n) ℂ) (y:Vec n) (hy:y∈Y):
      atPoint X (insert0 y) (sub ⟨y,hy,rfl⟩) (k p)=eval y p:=by
    change atPoint _ _ _ (aeval _ p)=_
    rw [MvPolynomial.comp_aeval_apply]
    exact congrArg (fun z:Vec n=>aeval (R:=ℂ) z p) (funext (fun i=>atPoint_var ..))
  have iff (p:MvPolynomial (Fin n) ℂ):aeval (fun i=>θ (variableAt X i.succ)) p=0 ↔ p∈coordIdeal Y:=by
    rw [←show θ (k p)=aeval (fun i=>θ (variableAt X i.succ)) p from MvPolynomial.comp_aeval_apply ..]
    change k p∈RingHom.ker θ.toRingHom ↔ _
    rw [ker];constructor
    · intro hz y hy
      rw [←ev p y hy,←restriction_eval sub (insert0 y) ⟨y,hy,rfl⟩,show restrictCoord sub (k p)=0 from hz,map_zero]
    intro h;apply points_separate;rintro _ ⟨y,hy,rfl⟩
    exact (restriction_eval sub _ ⟨y,hy,rfl⟩ _).trans ((ev p y hy).trans (h y hy))
  let ι:=Ideal.Quotient.liftₐ (coordIdeal Y) (aeval (fun i=>θ (variableAt X i.succ))) (fun p hp=>(iff p).mpr hp)
  refine ⟨ι,(injective_iff_map_eq_zero _).mpr ?_,fun i=>aeval_X _ _⟩
  rintro x;obtain ⟨p,rfl⟩:=Ideal.Quotient.mk_surjective x
  intro hz;exact Ideal.Quotient.eq_zero_iff_mem.mpr ((iff p).mp hz)
theorem total_unit (h:InitialComponent V D) (a:Fin n) (some:∃x∈D,x a≠0):
    variableAt (totalChart V a) a.succ=1:=by
  apply sub_eq_zero.mp;apply points_separate;intro x hx
  rw [map_sub,map_one]
  have atvar:=atPoint_var (totalChart V a) x hx a.succ
  rw [atvar]
  apply sub_eq_zero.mpr
  apply eq_of_sub_eq_zero
  exact hx (fun w=>w (Option.some a)-1) ((Poly.x _).sub (Poly.c 1))
    (by rintro _ ⟨z,hz,nz,rfl⟩;simp [deform,normalize,nz])
theorem peak_residue {A:Type} [CommRing A] [IsDomain A] [Algebra ℂ A]
    (Q:Ideal (integralClosure A (FractionRing A))) [Q.IsPrime] :
    ∃θ:A→ₐ[ℂ]Q.ResidueField, (∀x,θ x=algebraMap _ Q.ResidueField (algebraMap A (integralClosure A (FractionRing A)) x)) ∧
      RingHom.ker θ.toRingHom=Q.comap (algebraMap A (integralClosure A (FractionRing A))) := by
  let N:=integralClosure A (FractionRing A)
  let θ:A→ₐ[ℂ]Q.ResidueField:=IsScalarTower.toAlgHom ℂ A Q.ResidueField
  have eq (x:A):θ x=algebraMap N Q.ResidueField (algebraMap A N x):=
    IsScalarTower.algebraMap_apply A N Q.ResidueField x
  exact ⟨θ,eq,Ideal.ext (fun x=>by change θ x=0 ↔ _;rw [eq];exact Ideal.algebraMap_residueField_eq_zero)⟩
end EAC.ResultI.Pivot15
end
