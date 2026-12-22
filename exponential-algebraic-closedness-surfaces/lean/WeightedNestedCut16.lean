module
public import WeightedNestedSpread16
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
@[expose] public section
noncomputable section
open Set AddMonoidAlgebra
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab
variable {A L:Type} [CommRing A] [IsDomain A] [Field L] [Algebra A L] [IsFractionRing A L] {m:ℕ}
theorem clear_equation (F:LaurentRing L m):∃c:A,c≠0 ∧∃f:LaurentOver A m,
    mapRingHom (RowZ m) (algebraMap A L) f=single 0 (algebraMap A L c)*F ∧f.coeff.support=F.coeff.support:=by
  classical
  let D:=nonZeroDivisors A;let T:=F.coeff.support
  let c:=IsLocalization.commonDenom D T F.coeff
  let v (i:T):=IsLocalization.integerMultiple D T F.coeff i
  let f:LaurentOver A m:=∑i:T,single i.val (v i)
  have eq (i:T):algebraMap A L (v i)=algebraMap A L c.val*F.coeff i.val:=by
    exact (IsLocalization.map_integerMultiple D T F.coeff i).trans (Algebra.smul_def ..)
  have cn:c.val≠0:=mem_nonZeroDivisors_iff_ne_zero.mp c.property
  have nc:algebraMap A L c.val≠0:=fun h=>cn ((IsFractionRing.injective A L) (h.trans (map_zero _).symm))
  have fe:mapRingHom (RowZ m) (algebraMap A L) f=single 0 (algebraMap A L c.val)*F:=by
    change mapRingHom _ _ (∑i:T,_) = _
    rw [map_sum]
    have repr:(∑i:T,single i.val (F.coeff i.val))=F:=(Finset.sum_coe_sort T _).trans (sum_coeff_single F)
    conv_rhs=>rw [←repr,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro i _
    simp only [mapRingHom_single,single_mul_single,zero_add,eq]
  refine ⟨c.val,cn,f,fe,?_⟩
  have coef (i:RowZ m):algebraMap A L (f.coeff i)=algebraMap A L c.val*F.coeff i:=by
    change (mapRingHom (RowZ m) (algebraMap A L) f).coeff i=_
    rw [fe,coeff_single_mul_apply];simp
  ext i;simp only [Finsupp.mem_support_iff]
  constructor
  · intro h eq;apply h;apply IsFractionRing.injective A L;rw [coef,eq,mul_zero,map_zero]
  · intro h eq;exact (mul_ne_zero nc h) ((coef i).symm.trans ((congrArg (algebraMap A L) eq).trans (map_zero _)))

theorem spread_kernel {C:Type} [CommRing C] [Nontrivial C] [IsNoetherianRing (LaurentOver A m)]
    (θ:LaurentRing L m→+*C)(F:LaurentRing L m)(gen:∀P,θ P=0 ↔ F∣P):
    let j:=mapRingHom (RowZ m) (algebraMap A L);let I:=RingHom.ker (θ.comp j)
    ∃f:LaurentOver A m,∃c d:A,c≠0 ∧d≠0 ∧ j f=single 0 (algebraMap A L c)*F ∧
    ∀(E:Type) [Field E](ω:A→+*E),ω d≠0 →
      I.map (mapRingHom (RowZ m) ω)=Ideal.span {mapRingHom _ ω f} ∧ (mapRingHom _ ω f).coeff.support=F.coeff.support:=by
  classical
  intro j I
  obtain ⟨c,nc,f,read,supp⟩:=clear_equation (A:=A) F
  have un:IsUnit (single 0 (algebraMap A L c):LaurentRing L m):=unit_single' _ (fun h=>nc ((IsFractionRing.injective A L) (h.trans (map_zero _).symm)))
  have ass:Associated (j f) F:=read ▸ associated_unit_mul_left _ _ un
  have mem:f∈I:=(gen _).mpr ass.symm.dvd
  obtain ⟨d,nd,equ⟩:=spread_principal_laurent (L:=L) I I.fg_of_isNoetherianRing f mem (fun u hu=>ass.dvd.trans ((gen _).mp hu))
  let prod:=∏a∈f.coeff.support,f.coeff a
  have np:prod≠0:=Finset.prod_ne_zero_iff.mpr (fun a ha=>Finsupp.mem_support_iff.mp ha)
  refine ⟨f,c,d*prod,nc,mul_ne_zero nd np,read,?_⟩
  intro E _ ω nb
  rw [map_mul] at nb;obtain ⟨od,op⟩:=mul_ne_zero_iff.mp nb
  obtain ⟨η,hη⟩:=specialize_on_open d ω od
  have changeMap: (mapRingHom (RowZ m) η).comp (mapRingHom _ (algebraMap A (Localization.Away d)))=mapRingHom _ ω:=by
    apply DFunLike.ext;intro x;apply AddMonoidAlgebra.ext;apply Finsupp.ext;intro i;exact hη _
  refine ⟨?_,?_⟩
  · have hh:=principal_base_change I f _ equ (mapRingHom (RowZ m) η)
    simpa only [←RingHom.comp_apply,changeMap] using hh
  · rw [←supp];ext a;simp only [Finsupp.mem_support_iff];change ω (f.coeff a)≠0 ↔ _
    constructor
    · intro h e;exact h (e ▸ map_zero _)
    · intro h;apply (Finset.prod_ne_zero_iff.mp (show (∏i∈f.coeff.support,ω (f.coeff i))≠0 by simpa only [prod,map_prod] using op)) _ (Finsupp.mem_support_iff.mpr h)
end EAC.ResultI.Weighted15.Block16
end
