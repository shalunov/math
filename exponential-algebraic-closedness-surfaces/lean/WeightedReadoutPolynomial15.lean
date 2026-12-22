module
public import WeightedRealRootGap15
@[expose] public section
noncomputable section
set_option linter.style.haveILetI false
open Set Filter Topology MvPolynomial Cardinal
open scoped Classical
namespace EAC.ResultI.Weighted15
open Normal14 Return14 Count.HP.Path.Relative
variable {n d:ℕ}

/-- One nonzero denominator makes any specified regular readout of the
actual generically finite projection integral over its polynomial base. -/
theorem prescribed_readout_polynomial (S:Set (Vec n)) (pr:ClosedPrime S) (up:¬AtLeast S id (d+1))
    (P:Fin d→BP n) (dom:Dominant S (fun x i=>eval x (P i))) (F:BP n):
    ∃c:BP d,c≠0 ∧ ∃m:Polynomial (BP d),m.Monic ∧ ∀x∈S,
      let u:=fun i=>eval x (P i)
      height m (u,eval u c*eval x F)=0:=by
  let R:=CoordRing S
  letI:(coordIdeal S).IsPrime:=coordPrime S pr
  let z:Fin d→R:=fun i=>Ideal.Quotient.mk _ (P i)
  let π:Vec n→Vec d:=fun x i=>eval x (P i)
  have evalz (x:Vec n) (hx:x∈S) (i):atPoint S x hx (z i)=π x i:=rfl
  have ind:AlgebraicIndependent ℂ z:=algebraicIndependent_iff.mpr fun f h=>by
    apply MvPolynomial.funext;intro u
    have zero (x) (xs:x∈S):eval (π x) f=0:=by
      have e:=congrArg (atPoint S x xs) h;rw [comp_aeval_apply,map_zero] at e
      exact e
    exact (dom _ (poly_eval f) zero u).trans (map_zero _).symm
  letI:Algebra (BP d) R:=(aeval (R:=ℂ) z).toRingHom.toAlgebra
  letI:IsScalarTower ℂ (BP d) R:=IsScalarTower.of_algebraMap_eq fun c=>((aeval (R:=ℂ) z).commutes c).symm
  letI:FaithfulSMul (BP d) R:=(faithfulSMul_iff_algebraMap_injective ..).mpr ind
  let K:=FractionRing R
  have deg:Algebra.trdeg ℂ R=d:=le_antisymm (coordinate_degree S pr up) (by simpa only [Cardinal.mk_fin] using ind.cardinalMk_le_trdeg)
  obtain ⟨b,bas⟩:=exists_isTranscendenceBasis ℂ R
  letI:Algebra.IsAlgebraic R K:=IsLocalization.isAlgebraic K (nonZeroDivisors R)
  have kd:Algebra.trdeg ℂ K=d:=((bas.algebraMap_comp (A:=K)).cardinalMk_eq_trdeg.symm.trans bas.cardinalMk_eq_trdeg).trans deg
  letI:Algebra.IsAlgebraic (BP d) K:=alg_of_equal_finite_degree (by simp [BP,MvPolynomial.trdeg_of_isDomain]) kd
  letI:Algebra.IsAlgebraic (BP d) R:=Algebra.IsAlgebraic.of_injective (IsScalarTower.toAlgHom (BP d) R K) (IsFractionRing.injective R K)
  let v:R:=Ideal.Quotient.mk _ F
  obtain ⟨c,cn,hc⟩:=(Algebra.IsAlgebraic.isAlgebraic (R:=BP d) v).exists_integral_multiple
  obtain ⟨m,mm,ann⟩:=hc
  refine ⟨c,cn,m,mm,?_⟩;intro x xs
  let τ:=atPoint S x xs
  have ov:overPlace (MvPolynomial.aeval (R:=ℂ) (π x)) τ:=by
    have eq:τ.comp (aeval (R:=ℂ) z)=aeval (π x):=MvPolynomial.algHom_ext fun i=>by simp only [AlgHom.comp_apply,aeval_X];rfl
    exact fun f=>DFunLike.congr_fun eq f
  have ev:τ (c • v)=eval (π x) c*eval x F:=by rw [Algebra.smul_def,map_mul,ov];rfl
  have hh:=m.hom_eval₂ (algebraMap (BP d) R) τ.toRingHom (c • v)
  have ho:τ.toRingHom.comp (algebraMap (BP d) R)=eval (π x):=RingHom.ext (fun f=>ov f)
  rw [ann,map_zero,ho,Polynomial.eval₂_eq_eval_map] at hh
  change 0=height m (π x,τ (c • v)) at hh
  rw [ev] at hh;exact hh.symm
end EAC.ResultI.Weighted15
end
