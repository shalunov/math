module
public import StrictLaurentFactor16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Polynomial
open scoped Classical
namespace EAC.ResultI.Toric16.Kummer
open Normal14 StrictCone Newton EAC.ResultI.Toric16.Cauchy
variable {d n:ℕ} {S:Type} [CommRing S] [IsDomain S] [Algebra ℂ S]
  [Algebra (BP d) S] [IsScalarTower ℂ (BP d) S] [FaithfulSMul (BP d) S]
  [Module.Finite (BP d) S] [Algebra.FiniteType ℂ S]

/-- Finite complex domains over a polynomial base admit a genuine
full-dimensional toric-sector chart for simultaneous function-field units.
The chart values are actual complex places on the original algebra. -/
theorem finite_places {I:Type*} [Fintype I] (x y:Fin n→S) (H:Fin n→BP d)
    (hn:∀i,H i≠0) (rel:∀i,x i*y i=algebraMap (BP d) S (H i))
    (Extra:I→BP d) (extra:∀i,Extra i≠0):
    ∃D:Data d,0<D.2.2.1 ∧ 0<D.2.2.2 ∧
      (∀i,IsMonomial (fun t=>MvPolynomial.eval (input D t) (Extra i))) ∧
      ∃A:Rows n d,∃u:Fin n→Vec d→ℂ,(∀i,AnalyticAt ℂ (u i) 0) ∧ (∀i,u i 0≠0) ∧
      ∀ᶠ t in 𝓝 (0:Vec d),Torus t→ ∃ω:S→ₐ[ℂ]ℂ,
        overPlace (MvPolynomial.aeval (R:=ℂ) (input D t)) ω ∧ ∀i,ω (x i)=u i t*chi (A i) t := by
  classical
  let z (q:Bool × Fin n):S:=if q.1 then y q.2 else x q.2
  obtain ⟨w,coord⟩:=primitive_coordinate_form (R:=BP d) (S:=S)
  choose c nc p formula using fun q=>coord (z q)
  let T:(Bool × Fin n) ⊕ (Fin n⊕I)→BP d:=Sum.elim c (Sum.elim H Extra)
  have non (i):T i≠0:=by
    rcases i with i|i
    · exact nc i
    rcases i with i|i
    · exact hn i
    exact extra i
  let P:=minpoly (BP d) w
  have iw:IsIntegral (BP d) w:=Algebra.IsIntegral.isIntegral w
  obtain ⟨D,rp,mp,mT,s,as,root⟩:=primitive_prepared P (minpoly.monic iw) (minpoly.irreducible iw) (minpoly.natDegree_pos iw) T non
  let num (q:Bool × Fin n) (t:Vec d):=height (p q) (input D t,s t)
  let den (q:Bool × Fin n) (t:Vec d):=MvPolynomial.eval (input D t) (c q)
  have N (q):AnalyticAt ℂ (num q) 0:=(analytic_height (p q) _).comp ((input_an D 0).prod as)
  have C (q):IsMonomial (den q):=mT (.inl q)
  have actual:∀ᶠ t in 𝓝 (0:Vec d),∃ω:S→ₐ[ℂ]ℂ,overPlace (MvPolynomial.aeval (R:=ℂ) (input D t)) ω ∧
      ∀q,den q t * ω (z q)=num q t:=by
    filter_upwards [root] with t rt
    obtain ⟨ω,o,eq⟩:=lift_minroot w (MvPolynomial.aeval (R:=ℂ) (input D t)) (s t)
      ((Polynomial.eval₂_eq_eval_map _).trans rt)
    refine ⟨ω,o,?_⟩;intro q
    have e:=congrArg ω (formula q)
    rw [map_mul,o,height_place o,eq] at e;exact e
  have factorN (i:Fin n):IsMonomial (num (false,i)):=by
    let h (t:Vec d):=den (false,i) t*den (true,i) t*MvPolynomial.eval (input D t) (H i)
    have hM:IsMonomial h:=mon_mul (mon_mul (C _) (C _)) (mT (.inr (.inl i)))
    apply mon_factor (N _) (N (true,i)) hM
    filter_upwards [actual] with t ⟨ω,o,eq⟩
    rw [←eq,←eq];unfold h
    have xy:=congrArg ω (rel i)
    rw [map_mul,o] at xy
    change ω (x i)*ω (y i)=MvPolynomial.eval (input D t) (H i) at xy
    change den (false,i) t*ω (x i)*(den (true,i) t*ω (y i))=_
    rw [←xy];ring
  choose A u aU nU repr using fun i=>mon_div (factorN i) (C (false,i))
  refine ⟨D,rp,mp,fun i=>mT (.inr (.inr i)),A,u,aU,nU,?_⟩
  have nonD (i:Fin n):∀ᶠ t in 𝓝 (0:Vec d),Torus t→den (false,i) t≠0:=mon_nonzero _ (C _)
  filter_upwards [actual,eventually_all.mpr repr,eventually_all.mpr nonD] with t ⟨ω,o,eq⟩ er nd ht
  refine ⟨ω,o,?_⟩;intro i
  rw [←er i ht,eq_div_iff (nd i ht),mul_comm]
  exact eq (false,i)

end EAC.ResultI.Toric16.Kummer
end
