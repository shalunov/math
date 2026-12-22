module
public import StrictFirstLeastSupport16
@[expose] public section
noncomputable section
open Set Algebra AddMonoidAlgebra
open scoped Classical
namespace EAC.ResultI.Weighted15.Leaf16.First
open Count.HP.Path.Relative.Slab
variable {F K:Type} [Field F] [Field K] [Algebra F K] {b:ℕ}
theorem twisted_scalar (δ:Derivation F K K)(r:Row b→+K)(a:K):twisted δ r (algebraMap K (LaurentRing K b) a)=algebraMap K _ (δ a):=by
  change twisted δ r (single 0 a)=single 0 (δ a)
  ext i;rw [twisted_coeff];simp only [coeff_single,Finsupp.single_apply];split_ifs with h
  · subst i;simp
  · simp
theorem twisted_single (δ:Derivation F K K)(r:Row b→+K)(a:Row b):twisted δ r (single a 1)=r a • single a 1:=by
  ext i;rw [twisted_coeff];simp only [coeff_single,smul_single,smul_eq_mul,Finsupp.single_apply];split <;> simp_all [Derivation.map_one_eq_zero]
theorem no_new_constants (δ:Derivation F K K)(r:Row b→+K)(sep:Separate δ r)
    (constant:∀x:K,δ x=0→∃c:F,x=algebraMap F K c)
    (D:Derivation F (LF K b) (LF K b))(ext:∀p:LaurentRing K b,D (liftL p)=liftL (twisted δ r p))
    (z:LF K b)(kill:D z=0):∃a:F,z=algebraMap F _ a:=by
  classical
  obtain ⟨p,q,qn,rel,c,dp,dq⟩:=minimal_eigen δ r D ext z kill
  have ex:q.coeff.support.Nonempty:=by
    by_contra! h;apply qn;ext i
    exact Finsupp.notMem_support_iff.mp (fun hi=>by rw [h] at hi;exact Finset.notMem_empty _ hi)
  obtain ⟨j,hj⟩:=ex
  let a:=p.coeff j/q.coeff j
  have repr:p=a • q:=by
    ext i
    change p.coeff i=a*q.coeff i
    by_cases same:i=j
    · subst i;exact (div_mul_cancel₀ _ (Finsupp.mem_support_iff.mp hj)).symm
    have hz:p.coeff i=0:=by
      apply Finsupp.notMem_support_iff.mp
      intro hi;exact same (mono_pair δ r sep c dp dq hi hj)
    have hq:q.coeff i=0:=by
      apply Finsupp.notMem_support_iff.mp
      intro hi;exact same (mono_pair δ r sep c dq dq hi hj)
    rw [hz,hq,mul_zero]
  have inz:liftL q≠0:=(map_ne_zero_iff _ (IsFractionRing.injective (LaurentRing K b) (LF K b))).mpr qn
  have za:z=algebraMap K _ a:=by
    apply mul_right_cancel₀ inz
    rw [rel,repr,Algebra.smul_def]
    change algebraMap (LaurentRing K b) (LF K b) (_*q)=_
    rw [map_mul,←IsScalarTower.algebraMap_apply]
  have correct(x:K):D (algebraMap K (LF K b) x)=algebraMap K _ (δ x):=by
    rw [IsScalarTower.algebraMap_apply K (LaurentRing K b) (LF K b) x,IsScalarTower.algebraMap_apply K (LaurentRing K b) (LF K b) (δ x)]
    change D (liftL _)=liftL _;rw [ext,twisted_scalar]
  have az:=za ▸ kill
  rw [correct] at az
  obtain ⟨c,hc⟩:=constant a ((map_eq_zero_iff _ (algebraMap K (LF K b)).injective).mp az)
  refine ⟨c,?_⟩;rw [za,hc,←IsScalarTower.algebraMap_apply]
end EAC.ResultI.Weighted15.Leaf16.First
end

