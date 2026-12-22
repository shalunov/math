module
public import WeightedPrescribedAtlas15
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical
namespace EAC.ResultI.Weighted15
open Normal14
variable {S:Type} [CommRing S] [IsDomain S] [Algebra ℂ S] {d:ℕ}
  [Algebra (BP d) S] [IsScalarTower ℂ (BP d) S] [FaithfulSMul (BP d) S]

/-- A primitive polynomial over the *specified* base, and explicit rational
formulae for every generator of an algebraic, not necessarily finite, model.
On the principal open the simple roots and actual complex places are inverse. -/
theorem algebraic_root_coordinates {ι:Type} [Fintype ι] (s:ι→S) (gen:Algebra.adjoin ℂ (range s)=⊤)
    (alg:∀i,IsAlgebraic (BP d) (s i)):
    ∃(w:S) (m:Polynomial (BP d)) (D:BP d) (N:ι→Polynomial (BP d)) (C:ι→BP d),
      m.Monic ∧ 0<m.natDegree ∧ D≠0 ∧ ∀v:Vec d,MvPolynomial.eval v D≠0→
      (∀i,MvPolynomial.eval v (C i)≠0) ∧
      (∀t,(spec m v).eval t=0→(spec m v).derivative.eval t≠0 ∧
        ∃τ:S→ₐ[ℂ]ℂ,overPlace (MvPolynomial.aeval v) τ ∧ τ w=t) ∧
      ∀τ:S→ₐ[ℂ]ℂ,overPlace (MvPolynomial.aeval v) τ→
        (spec m v).eval (τ w)=0 ∧ ∀i,τ (s i)=height (N i) (v,τ w)/MvPolynomial.eval v (C i):=by
  choose c cn integ using fun i=>(alg i).exists_integral_multiple
  let T:=Algebra.adjoin (BP d) (range (fun i=>c i • s i))
  let z (i:ι):T:=⟨c i • s i,Algebra.subset_adjoin (mem_range_self i)⟩
  letI:Module.Finite (BP d) T:=Algebra.finite_adjoin_of_finite_of_isIntegral (finite_range _) (by rintro _ ⟨i,rfl⟩;exact integ i)
  letI:Algebra.FiniteType ℂ T:=Algebra.FiniteType.trans (inferInstance:Algebra.FiniteType ℂ (BP d)) (inferInstance:Algebra.FiniteType (BP d) T)
  letI:FaithfulSMul (BP d) T:=(faithfulSMul_iff_algebraMap_injective ..).mpr fun _ _ e=>FaithfulSMul.algebraMap_injective (BP d) S (congrArg ((↑):T→S) e)
  obtain ⟨w,coord⟩:=primitive_coordinate_form (R:=BP d) (S:=T)
  choose b bn N rel using fun i=>coord (z i)
  let m:=minpoly (BP d) w
  obtain ⟨H,hn,avoid⟩:=avoid_above_nonzero (R:=BP d) (Polynomial.aeval w m.derivative) (primitive_minpoly_simple w)
  let C:=fun i=>b i*c i
  let D:=H*∏i,C i
  refine ⟨(w:S),m,D,N,C,minpoly.monic (Algebra.IsIntegral.isIntegral w),
    minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral w),mul_ne_zero hn (Finset.prod_ne_zero_iff.mpr fun i _=>mul_ne_zero (bn i) (cn i)),?_⟩
  intro v good
  have nz:MvPolynomial.eval v H * ∏i,MvPolynomial.eval v (C i)≠0:=by simpa only [D,map_mul,map_prod] using good
  have nc (i):MvPolynomial.eval v (C i)≠0:=Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul nz) i (Finset.mem_univ _)
  have nci (i):MvPolynomial.eval v (c i)≠0:=right_ne_zero_of_mul (by simpa only [C,map_mul] using nc i)
  refine ⟨nc,?_,?_⟩
  · intro t rt
    obtain ⟨σ,o,eq⟩:=lift_minroot w (MvPolynomial.aeval v) t ((Polynomial.eval₂_eq_eval_map _).trans rt)
    obtain ⟨τ,ot,res,_⟩:=denominator_place s gen c T z (fun _=>rfl) σ v o nci
    refine ⟨?_,τ,ot,(res w).trans eq⟩
    rw [spec,Polynomial.derivative_map,←eq]
    exact fun zero=>(avoid (MvPolynomial.aeval v) (left_ne_zero_of_mul nz) σ o) ((height_place o m.derivative w).trans zero)
  intro τ o
  let σ:T→ₐ[ℂ]ℂ:=τ.comp (T.val.restrictScalars ℂ)
  have os:overPlace (MvPolynomial.aeval v) σ:=fun a=>o a
  refine ⟨(height_place os m w).symm.trans ((congrArg σ (minpoly.aeval (BP d) w)).trans (map_zero _)),?_⟩
  intro i;apply (eq_div_iff (nc i)).mpr
  have hh:=congrArg σ (rel i)
  rw [map_mul,os,height_place os] at hh
  change _=height (N i) (v,σ w)
  rw [←hh];change τ (s i)*MvPolynomial.eval v (b i*c i)=MvPolynomial.eval v (b i)*τ (c i • s i)
  rw [Algebra.smul_def,map_mul,map_mul,o];change _=MvPolynomial.eval v (b i)*(MvPolynomial.eval v (c i)*τ (s i));ring
end EAC.ResultI.Weighted15
end
