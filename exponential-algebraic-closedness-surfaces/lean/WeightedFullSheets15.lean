module
public import WeightedRootCover15
@[expose] public section
noncomputable section
open Set Filter Topology Polynomial
open scoped Classical
namespace EAC.ResultI.Normal14
variable {d:ℕ} {S:Type} [CommRing S] [IsDomain S] [Algebra ℂ S] [Algebra (BP d) S]
  [IsScalarTower ℂ (BP d) S] [FaithfulSMul (BP d) S] [Algebra.IsIntegral (BP d) S]
  [Algebra.FiniteType ℂ S]

/-- Above one principal open in the base, the actual affine points have a
finite, exhaustive bank of disjoint holomorphic inverse sheets in *arbitrary
dimension*. Each root lifts to the original algebra; conversely every place
is accounted for. -/
theorem normalized_full_sheets {ι:Type} [Fintype ι] (z:ι→S) (gen:Algebra.adjoin ℂ (range z)=⊤):
    ∃D:BP d,D≠0 ∧ ∀u:Vec d,MvPolynomial.eval u D≠0→
      ∃(J:Finset ℂ) (g:↥J→Vec d→ι→ℂ),∀ᶠ v in 𝓝 u,
        (∀i,AnalyticAt ℂ (g i) v) ∧ Function.Injective (fun i=>g i v) ∧
        (∀i,∃τ:S→ₐ[ℂ]ℂ,overPlace (MvPolynomial.aeval v) τ ∧ ∀k,τ (z k)=g i v k) ∧
        ∀τ:S→ₐ[ℂ]ℂ,overPlace (MvPolynomial.aeval v) τ→∃i,∀k,τ (z k)=g i v k:=by
  classical
  let _ : Algebra.FiniteType (BP d) S:=.of_restrictScalars_finiteType ℂ _ _
  let _ : Module.Finite (BP d) S:=Algebra.IsIntegral.finite
  obtain ⟨w,coord⟩:=primitive_coordinate_form (R:=BP d) (S:=S)
  choose c cn p rel using fun k=>coord (z k)
  let m:=minpoly (BP d) w
  let h:=aeval w m.derivative
  obtain ⟨H,hn,avoid⟩:=avoid_above_nonzero (R:=BP d) h (primitive_minpoly_simple w)
  let D:=H*∏k,c k
  have dn:D≠0:=mul_ne_zero hn (Finset.prod_ne_zero_iff.mpr fun i _=>cn i)
  refine ⟨D,dn,?_⟩
  intro u good
  have both:MvPolynomial.eval u H * ∏k,MvPolynomial.eval u (c k)≠0:=by simpa [D,map_mul,map_prod] using good
  have hc (i:ι):MvPolynomial.eval u (c i)≠0:=Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul both) i (Finset.mem_univ _)
  have mon:m.Monic:=minpoly.monic (Algebra.IsIntegral.isIntegral (R:=BP d) w)
  have pos:m.natDegree≠0:=(minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (R:=BP d) w)).ne'
  have simpR (t:ℂ) (rt:(spec m u).eval t=0):(spec m u).derivative.eval t≠0:=by
    obtain ⟨τ,o,e⟩:=lift_minroot w (MvPolynomial.aeval u) t ((Polynomial.eval₂_eq_eval_map _).trans rt)
    have h0:=avoid (MvPolynomial.aeval u) (left_ne_zero_of_mul both) τ o
    rw [spec,derivative_map,←e]
    exact fun eq=>h0 ((height_place o m.derivative w).trans eq)
  obtain ⟨J,b,_,localb⟩:=root_bank_any m u pos (mon.natDegree_map _) simpR
  let g (i:J) (v:Vec d) (k:ι):=height (p k) (v,b i v)/MvPolynomial.eval v (c k)
  have den (i):∀ᶠ v in 𝓝 u,MvPolynomial.eval v (c i)≠0:=(StrictCone.polynomial_analytic (c i) u).continuousAt.eventually_ne (hc i)
  refine ⟨J,g,?_⟩
  filter_upwards [localb,eventually_all.mpr den] with v ok nz
  have value (τ:S→ₐ[ℂ]ℂ) (o:overPlace (MvPolynomial.aeval v) τ) (i:J) (e:τ w=b i v) (k:ι):τ (z k)=g i v k:=by
    apply (eq_div_iff (nz k)).mpr
    have hh:=congrArg τ (rel k)
    rw [map_mul,o,height_place o,e] at hh
    exact (mul_comm ..).trans hh
  have lifts (i:J):∃τ:S→ₐ[ℂ]ℂ,overPlace (MvPolynomial.aeval v) τ ∧ τ w=b i v:=
    lift_minroot w (MvPolynomial.aeval v) (b i v) ((Polynomial.eval₂_eq_eval_map _).trans ((ok.2.2 _).mpr ⟨i,rfl⟩))
  choose τ cover root using lifts
  refine ⟨fun i=>AnalyticAt.pi fun k=>?_,?_,fun i=>⟨τ i,cover i,value _ (cover i) i (root i)⟩,?_⟩
  · exact ((analytic_height (p k) _).comp (analyticAt_id.prod (ok.1 i))).div (StrictCone.polynomial_analytic (c k) v) (nz k)
  · intro i j same
    have eq:τ i=τ j:=by
      apply AlgHom.ext_of_adjoin_eq_top gen
      rintro _ ⟨k,rfl⟩
      exact (value _ (cover i) i (root i) k).trans ((congrFun same k).trans (value _ (cover j) j (root j) k).symm)
    exact ok.2.1 ((root i).symm.trans ((congrArg (fun (τ : S →ₐ[ℂ] ℂ) => τ w) eq).trans (root j)))
  · intro ω o
    have rt:(spec m v).eval (ω w)=0:=(height_place o m w).symm.trans ((congrArg ω (minpoly.aeval (BP d) w)).trans (map_zero _))
    obtain ⟨i,hi⟩:=(ok.2.2 _).mp rt
    exact ⟨i,value ω o i hi.symm⟩
end EAC.ResultI.Normal14
end
