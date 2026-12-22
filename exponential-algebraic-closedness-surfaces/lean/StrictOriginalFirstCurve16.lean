module
public import StrictFirstCurveSystem16
@[expose] public section
noncomputable section
open Set Algebra Cardinal Matrix
open scoped Classical
namespace EAC.ResultI.Weighted15.Leaf16.First
open Phase15 Return14 Normal14 StrictCone StrictCone.Freeze15 StrictCone.Freeze15.Rows Count.HP.Path.Relative.Slab
variable {K:Type} [Field K] {F:Type}[Field F][Algebra F K]{n k:ℕ}{V:Set (Point n)}
theorem pencil_parameter (v:Fin 2→K)(ind:AlgebraicIndependent F v)(c:F):
    let z:=v 0+algebraMap F K c*v 1
    let T:=IntermediateField.adjoin F {z}
    Transcendental (algebraicClosure T K) (v 1):=by
  intro z T
  let S:=IntermediateField.adjoin F {v 1}
  have h:=ind.transcendental_adjoin (s:={(1:Fin 2)}) (i:=0) (by simp)
  rw [image_singleton] at h
  have tr:Transcendental S (v 0):=IntermediateField.transcendental_adjoin_iff.mpr h
  let u:S:=⟨v 1,IntermediateField.subset_adjoin F _ (mem_singleton _)⟩
  have w:IsAlgebraic S (algebraMap F K c*v 1):=by
    simpa only [map_mul,←IsScalarTower.algebraMap_apply F S K,show algebraMap S K u=v 1 from rfl] using (isAlgebraic_algebraMap (A:=K) ((algebraMap F S c)*u))
  have tz:Transcendental S z:=fun az=>tr (by simpa [z] using az.sub w)
  exact (Algebra.IsAlgebraic.transcendental_iff T (algebraicClosure T K)).mp
    (transcendence_swap (v 1) z (ind.transcendental 1) tz)
def sliceRow (S:Set (Vec n))[(coordIdeal S).IsPrime]:Row n→+TF (CoordRing S) where
  toFun:=fun r=>algebraMap (CF (CoordRing S)) _ (rowVal S r)
  map_zero':=by simp [rowVal,rowPolynomial]
  map_add' r s:=by simp [rowVal,rowPolynomial,Pi.add_apply,add_mul,Finset.sum_add_distrib]
def rowBlock (A:Rows k n):Row k→+Row n:=A.vecMulLinear.toAddMonoidHom
theorem rowBlock_nz (A:Rows k n)(ai:Indep A)(r:Row k)(rn:r≠0):rowBlock A r≠0:=by
  let R:Rows 1 k:=fun _=>r
  have combine (x:Vec n):lin (rowBlock A r) x=lin r (addMap A x):=congrFun (add_comp R A x) 0
  intro bz;apply rn;ext j
  obtain ⟨x,e⟩:=ai (Pi.single j 1)
  have h:=combine x
  rw [bz,e] at h;simp [lin,Pi.single_apply,Finset.sum_ite_eq',mul_ite] at h
  change r j=0;exact_mod_cast h.symm
def HasSystem (F K:Type)[Field F][Field K][Algebra F K](u:K)(arg:Row k→+K):Prop:=
      ∃(δ:Derivation F K K)(D:Derivation F (LF K k) (LF K k)),δ u=1 ∧
        (∀p:LaurentRing K k,D (liftL p)=liftL (twisted δ (weight δ arg) p)) ∧
        (∀z:K,D (algebraMap K _ z)=algebraMap K _ (δ z)) ∧
        (∀z:LF K k,D z=0→∃a:F,z=algebraMap F _ a) ∧
        ∀i:Row k,D (liftL (AddMonoidAlgebra.single i 1))=algebraMap K _ (δ (arg i))*liftL (AddMonoidAlgebra.single i 1)
theorem relative_closed (G K:Type)[Field G][Field K][Algebra G K](y:K)
    (al:IsAlgebraic (algebraicClosure G K) y):∃a:algebraicClosure G K,y=algebraMap _ K a:=by
  have mem:y∈algebraicClosure (algebraicClosure G K) K:=mem_algebraicClosure_iff.mpr al
  rw [algebraicClosure.algebraicClosure_eq_bot] at mem
  obtain ⟨u,hu⟩:=IntermediateField.mem_bot.mp mem
  exact ⟨u,hu.symm⟩
theorem original_curve_system (sf:Surface V)(w:WeightedContact V)(base:w.onBase)(B:Rows k n)(bi:Indep B):
    let S:=addClosure V
    letI:(coordIdeal S).IsPrime:=coordPrime S (Pivot15.additive_prime sf.1.2.1)
    let A:=CoordRing S
    let v:=physicalMap A ∘ paramPoly w S
    let T:=IntermediateField.adjoin ℂ {v 0}
    ∃c:ℂ,let z:=v 1+algebraMap ℂ (TF A) c*v 2
      let F:=algebraicClosure (IntermediateField.adjoin T {z}) (TF A)
      let arg:Row k→+TF A:=(sliceRow S).comp (rowBlock B)
      HasSystem F (TF A) (v 2) arg:=by
  let S:=addClosure V
  letI:(coordIdeal S).IsPrime:=coordPrime S (Pivot15.additive_prime sf.1.2.1)
  let A:=CoordRing S
  let v:=physicalMap A ∘ paramPoly w S
  let T:=IntermediateField.adjoin ℂ {v 0}
  obtain ⟨c,degree,fr⟩:=first_curve sf w base
  refine ⟨c,?_⟩
  let z:=v 1+algebraMap ℂ (TF A) c*v 2
  let C:=algebraicClosure (IntermediateField.adjoin T {z}) (TF A)
  have ind:AlgebraicIndependent ℂ v:=(physical_parameters_free sf w base).map' (f:=physicalMap A) (physicalMap_inj A)
  have tr:=pencil_parameter (fun i:Fin 2=>v i.succ) (parameters_over_clock v ind) (algebraMap ℂ T c)
  letI:CharZero (TF A):=charZero_of_injective_algebraMap (algebraMap ℂ (TF A)).injective
  apply curve_system (F:=C) (v 2) tr degree.le (relative_closed _ _) ((sliceRow S).comp (rowBlock B))
  intro i nz;exact fr (rowBlock B i) (rowBlock_nz B bi i nz)
end EAC.ResultI.Weighted15.Leaf16.First
end



