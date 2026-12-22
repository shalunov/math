module
public import StrictFractionPlace16
@[expose] public section
noncomputable section
open Set Filter Topology Polynomial
open scoped Classical
namespace EAC.ResultI.Toric16.Kummer
open Normal14 StrictCone Newton EAC.ResultI.Toric16.Cauchy
variable {d n:ℕ} {K:Type} [Field K] [Algebra ℂ K]
  [Algebra (BP d) K] [IsScalarTower ℂ (BP d) K] [FaithfulSMul (BP d) K]

theorem sub_orders (a:Row d) (e:Fin d→ℕ) (t:Vec d) (ht:Torus t):
    chi (fun i=>a i-e i) t=chi a t/monom e t:=by
  simp only [chi,zpow_sub₀ (ht _),zpow_natCast,Finset.prod_div_distrib,monom]

/-- No integrality hypothesis on the input coordinates. Every nonzero
algebraic tuple in a generically finite extension admits actual compatible
complex places, and a joint signed monomial-times-unit chart over one
full-dimensional monomial change of the base. -/
theorem algebraic_places (z:Fin n→K) (nz:∀i,z i≠0) (alg:∀i,IsAlgebraic (BP d) (z i)):
    ∃D:Data d,0<D.2.2.1 ∧ 0<D.2.2.2 ∧ ∃A:Rows n d,∃u:Fin n→Vec d→ℂ,
      (∀i,AnalyticAt ℂ (u i) 0) ∧ (∀i,u i 0≠0) ∧
      ∀ᶠ t in 𝓝 (0:Vec d),Torus t→ ∃T:Subalgebra ℂ K,∃ω:T→ₐ[ℂ]ℂ,
        (∀i,∃h:z i∈T,ω ⟨z i,h⟩=u i t*chi (A i) t) ∧
        (∀P:BP d,∃h:algebraMap (BP d) K P∈T,ω ⟨_,h⟩=MvPolynomial.eval (input D t) P) := by
  classical
  let arg (q:Bool × Fin n):K:=if q.1 then (z q.2)⁻¹ else z q.2
  have al (q:Bool × Fin n):IsAlgebraic (BP d) (arg q):=by rcases q with ⟨k,i⟩;cases k;exact alg i;exact (alg i).inv
  choose c nc integ using fun q=>(al q).exists_integral_multiple
  let v (q:Bool × Fin n):K:=c q • arg q
  let S:=Algebra.adjoin (BP d) (range v)
  letI : Module.Finite (BP d) S:=Algebra.finite_adjoin_of_finite_of_isIntegral (finite_range _) (by rintro _ ⟨q,rfl⟩;exact integ q)
  letI : Algebra.FiniteType ℂ S:=Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType ℂ (BP d)) (inferInstance : Algebra.FiniteType (BP d) S)
  letI : FaithfulSMul (BP d) S:=(faithfulSMul_iff_algebraMap_injective ..).mpr
    (fun _ _ h=>FaithfulSMul.algebraMap_injective (BP d) K (congrArg ((↑):S→K) h))
  let s (q:Bool × Fin n):S:=⟨v q,Algebra.subset_adjoin (mem_range_self q)⟩
  let b (k:Bool) (i:Fin n):BP d:=c (k,i)
  let H (i:Fin n):=b false i*b true i
  have hr (i:Fin n):s (false,i)*s (true,i)=algebraMap (BP d) S (H i):=by
    apply Subtype.ext;change (c (false,i) • z i)*(c (true,i) • (z i)⁻¹)=algebraMap (BP d) K (b false i*b true i)
    rw [Algebra.smul_def,Algebra.smul_def,map_mul];dsimp only [b];field_simp [nz i]
  obtain ⟨D,rp,mp,aux,A,u,au,nu,places⟩:=finite_places (s ∘ Prod.mk false) (s ∘ Prod.mk true) H
    (fun i=>mul_ne_zero (nc _) (nc _)) hr (b false) (fun i=>nc _)
  choose e h ah nh de using aux
  let C:Rows n d:=fun i k=>A i k-(e i k:ℤ)
  let unit (i:Fin n) (t:Vec d):=u i t/h i t
  refine ⟨D,rp,mp,C,unit,fun i=>(au i).div (ah i) (nh i),fun i=>div_ne_zero (nu i) (nh i),?_⟩
  have nden (i:Fin n):∀ᶠ t in 𝓝 (0:Vec d),Torus t→MvPolynomial.eval (input D t) (b false i)≠0:=mon_nonzero _ ⟨e i,h i,ah i,nh i,de i⟩
  filter_upwards [places,eventually_all.mpr de,eventually_all.mpr nden] with t ht eq nd tt
  obtain ⟨τ,o,ev⟩:=ht tt
  let φ:S→ₐ[ℂ]K:=(S.val.restrictScalars ℂ)
  let ii:Function.Injective φ:=Subtype.val_injective
  refine ⟨Place.domain φ τ,Place.lift φ τ ii,?_,?_⟩
  · intro i;apply Place.computed
    let b':=algebraMap (BP d) S (b false i)
    have ab:τ b'=MvPolynomial.eval (input D t) (b false i):=o _
    refine ⟨s (false,i),b',ab ▸ nd i tt,?_,?_⟩
    · change z i*algebraMap (BP d) K (b false i)=c (false,i) • z i;rw [Algebra.smul_def,mul_comm]
    change unit i t*chi (C i) t*τ b'=τ (s (false,i))
    rw [ab,eq i,show τ (s (false,i))=_ from ev i,show chi (C i) t=_ from sub_orders (A i) (e i) t tt]
    have ne:monom (e i) t≠0:=Finset.prod_ne_zero_iff.mpr (fun j _=>pow_ne_zero _ (tt j))
    have nh':h i t≠0:=right_ne_zero_of_mul ((eq i) ▸ nd i tt)
    unfold unit;field_simp
  intro P;apply Place.computed
  have eq':φ (algebraMap (BP d) S P)=algebraMap (BP d) K P:=rfl
  rw [←eq',←show τ (algebraMap (BP d) S P)=MvPolynomial.eval (input D t) P from o P]
  exact Place.rel_orig _ _ _

end EAC.ResultI.Toric16.Kummer
end
