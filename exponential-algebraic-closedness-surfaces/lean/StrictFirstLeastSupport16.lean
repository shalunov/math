module
public import StrictFirstLaurentDer16
public import StrictFirstFracDer16
@[expose] public section
noncomputable section
open Set Algebra AddMonoidAlgebra
open scoped Classical
namespace EAC.ResultI.Weighted15.Leaf16.First
open Count.HP.Path.Relative.Slab
variable {F K:Type} [Field F] [Field K] [Algebra F K] {b:ℕ}
abbrev Separate (δ:Derivation F K K)(r:Row b→+K):Prop:=
  ∀i j:Row b,i≠j→∀a:K,a≠0→δ a≠a*(r j-r i)
theorem mono_pair (δ:Derivation F K K)(r:Row b→+K)(sep:Separate δ r)(eigen:K)
    {p q:LaurentRing K b}(dp:twisted δ r p=eigen • p)(dq:twisted δ r q=eigen • q)
    {i j:Row b}(pi:i∈p.coeff.support)(qj:j∈q.coeff.support):i=j:=by
  by_contra ne
  let a:=p.coeff i;let c:=q.coeff j
  have an:a≠0:=Finsupp.mem_support_iff.mp pi
  have cn:c≠0:=Finsupp.mem_support_iff.mp qj
  have da:δ a+r i*a=eigen*a:=by rw [←twisted_coeff,dp];rfl
  have dc:δ c+r j*c=eigen*c:=by rw [←twisted_coeff,dq];rfl
  apply sep i j ne (a/c) (div_ne_zero an cn)
  rw [Derivation.leibniz_div];simp only [smul_eq_mul]
  field_simp [cn]
  linear_combination c*da-a*dc
abbrev LF (K:Type)[Field K](b:ℕ):=FractionRing (LaurentRing K b)
abbrev liftL (x:LaurentRing K b):LF K b:=algebraMap _ _ x
theorem minimal_eigen (δ:Derivation F K K)(r:Row b→+K)(D:Derivation F (LF K b) (LF K b))
    (ext:∀p:LaurentRing K b,D (liftL p)=liftL (twisted δ r p))(z:LF K b)(kill:D z=0):
    ∃p q:LaurentRing K b,q≠0 ∧ z*liftL q=liftL p ∧ ∃c:K, twisted δ r p=c • p ∧twisted δ r q=c • q:=by
  classical
  let R:=LaurentRing K b;let d:=twisted δ r
  have inj:Function.Injective (@liftL K _ b):=IsFractionRing.injective R (LF K b)
  let P(m:ℕ):=∃p q:R,q≠0 ∧ z*liftL q=liftL p ∧ q.coeff.support.card=m
  have ex:∃m,P m:=by
    obtain ⟨p,q,live,rel⟩:=IsFractionRing.div_surjective R z
    have nz:q≠0:=mem_nonZeroDivisors_iff_ne_zero.mp live
    have ins:liftL q≠0:=fun e=>nz (inj (e.trans (map_zero (algebraMap R (LF K b))).symm))
    exact ⟨_,p,q,nz,(eq_div_iff ins).mp rel.symm,rfl⟩
  obtain ⟨p,q,qn,rel,sz⟩:=Nat.find_spec ex
  obtain ⟨a,ha⟩:q.coeff.support.Nonempty:=by
    by_contra! h
    apply qn;ext i
    exact Finsupp.notMem_support_iff.mp (fun hi=>by rw [h] at hi;exact Finset.notMem_empty _ hi)
  let c:K:=(d q).coeff a/q.coeff a
  let clean (p:R):R:=d p-c • p
  have coeff (p:R)(i:Row b):(clean p).coeff i=(δ (p.coeff i)+r i*p.coeff i)-c*p.coeff i:=by
    change (d p).coeff i-c*p.coeff i=_;rw [twisted_coeff]
  have lift (p:R):liftL (clean p)=liftL (d p)-(algebraMap K (LF K b) c)*liftL p:=by
    change algebraMap R (LF K b) (d p-c • p)=_
    rw [map_sub,Algebra.smul_def,map_mul,←IsScalarTower.algebraMap_apply]
  have diff:z*liftL (d q)=liftL (d p):=by
    have compare:=congrArg D rel
    simpa only [Derivation.leibniz,ext,smul_eq_mul,kill,mul_zero,add_zero] using compare
  have new:z*liftL (clean q)=liftL (clean p):=by
    rw [lift,lift,mul_sub,diff,←rel];ring
  have zero:clean q=0:=by
    by_contra bad
    have small:(clean q).coeff.support ⊂ q.coeff.support:=by
      refine ⟨?_,?_⟩
      · intro i h
        by_contra no
        exact (Finsupp.mem_support_iff.mp h) (by rw [coeff,Finsupp.notMem_support_iff.mp no,map_zero];ring)
      · intro le
        apply Finsupp.mem_support_iff.mp (le ha)
        change (d q).coeff a-c*q.coeff a=0
        rw [div_mul_cancel₀ _ (Finsupp.mem_support_iff.mp ha),sub_self]
    exact (Finset.card_lt_card small).not_ge (sz.le.trans (Nat.find_min' ex ⟨_,_,bad,new,rfl⟩))
  have also:clean p=0:=by apply inj;change liftL (clean p)=algebraMap R (LF K b) 0;rw [←new,zero];simp [liftL]
  exact ⟨p,q,qn,rel,c,sub_eq_zero.mp also,sub_eq_zero.mp zero⟩
end EAC.ResultI.Weighted15.Leaf16.First
end

