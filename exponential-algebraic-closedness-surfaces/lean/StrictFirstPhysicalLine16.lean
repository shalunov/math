module
public import StrictFirstSpreadBasis16
public import WeightedOriginalBranchOrders16
public import WeightedLeafArcGerms16
@[expose] public section
noncomputable section
open Set Filter Topology Algebra Polynomial
open scoped Classical
namespace EAC.ResultI.Weighted15.Leaf16.First
open Phase15 Return14 Normal14 StrictCone StrictCone.Freeze15 StrictCone.Freeze15.Rows
variable {n:ℕ}{V:Set (Point n)}
def line (c:ℂ)(z:Vec 3)(s:ℂ):Vec 3:=![z 0,z 1-c*s,z 2+s]
theorem line_zero (c:ℂ)(z:Vec 3):line c z 0=z:=by ext i;fin_cases i <;> simp [line]
theorem line_analytic (c:ℂ)(z:Vec 3)(a:ℂ):AnalyticAt ℂ (line c z) a:=by
  apply AnalyticAt.pi;intro j;fin_cases j
  · exact analyticAt_const
  · exact analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
  · exact analyticAt_const.add analyticAt_id
abbrev Ring (w:WeightedContact V):Type:=Polynomial (CoordRing (addClosure V))
structure PlaneArc (w:WeightedContact V)(c:ℂ)(z:Vec 3) where
  η:ℂ→(Ring w→ₐ[ℂ]ℂ)
  hol:∀p,AnalyticAt ℂ (fun s=>η s p) 0
  physical:∀ᶠs in 𝓝 (0:ℂ),∃mem:jointPhysical w (line c z s)∈addClosure V,η s=pointTime _ _ mem (z 0)
  read:∀ᶠs in 𝓝 (0:ℂ),∀j,η s (paramPoly w (addClosure V) j)=line c z s j
theorem physical_line_arc (sf:Surface V)(w:WeightedContact V)(base:w.onBase)(v:Fin 2→ℝ)(vi:imagCenter v∈w.O):
    ∃O∈𝓝 (center v),IsOpen O ∧∀z∈O,z 0≠0→∀c:ℂ,Nonempty (PlaneArc w c z):=by
  let S:=addClosure V;let pr:=Pivot15.additive_prime sf.1.2.1
  have hol:∀ᶠz in 𝓝 (center v),AnalyticAt ℂ w.s (unpack z):=by
    exact (unpack_an _).continuousAt.tendsto.eventually (unpack_center v ▸ (w.hol (imagCenter v) vi).eventually_analyticAt)
  obtain ⟨O,sub,op,ctr⟩:=_root_.mem_nhds_iff.mp ((joint_complex_onBase pr w base v vi).and ((joint_parameters w v vi).and hol))
  refine ⟨O,op.mem_nhds ctr,op,?_⟩
  intro z zo nz c
  let j:=line c z
  let ψ:=jointPhysical w ∘ j
  have near:∀ᶠs in 𝓝 (0:ℂ),j s∈O:=(line_analytic c z 0).continuousAt.tendsto.eventually (op.mem_nhds (by simpa only [line_zero] using zo))
  have at0:ψ 0∈S:=by change jointPhysical w (line c z 0)∈S;rw [line_zero];exact (sub zo).1 nz
  have reg:AnalyticAt ℂ ψ 0:=(Divisor16.joint_hol w z nz (sub zo).2.2).comp_of_eq (line_analytic c z 0) (line_zero c z)
  let η(s:ℂ):Ring w→ₐ[ℂ]ℂ:=if h:ψ s∈S then pointTime S (ψ s) h (z 0) else pointTime S (ψ 0) at0 (z 0)
  have pick:∀ᶠs in 𝓝 (0:ℂ),∃h:ψ s∈S,η s=pointTime S _ h (z 0):=by
    apply near.mono;intro s hs;have h:ψ s∈S:=(sub hs).1 nz
    exact ⟨h,dif_pos h⟩
  refine ⟨⟨η,?_,pick,?_⟩⟩
  · intro p;induction p using Polynomial.induction_on' with
    | add p q hp hq=>simpa only [map_add,Pi.add_def] using hp.add hq
    | monomial d f=>
      obtain ⟨P,rfl⟩:=Ideal.Quotient.mk_surjective f
      apply ((analytic_eval_family (analyticAt_pi_iff.mp reg) P).mul (analyticAt_const (v:=(z 0)^d))).congr
      filter_upwards [pick] with s ht
      obtain ⟨mem,eq⟩:=ht
      rw [eq,←C_mul_X_pow_eq_monomial,map_mul,map_pow,pointTime_C,pointTime_X]
      change _=MvPolynomial.aeval (ψ s) P*(z 0)^d
      rw [MvPolynomial.aeval_eq_eval];rfl
  · filter_upwards [pick,near] with s h oh
    obtain ⟨mem,e⟩:=h;rw [e];intro i
    have seen(k:Fin n):pointTime S _ mem (z 0) (chartPoly w S k)=w.s (unpack (j s)) k:=seen_chart w _ _ nz _ mem k
    cases i using Fin.cases with
    | zero=>exact pointTime_X ..
    | succ i=>
      change (pointTime S _ mem (z 0)) (∑k,algebraMap ℂ _ ((rowRead w i k):ℂ)*chartPoly w S k)=_
      simp only [map_sum,map_mul,AlgHom.commutes,seen,Algebra.algebraMap_self_apply];exact (sub oh).2.1 i
end EAC.ResultI.Weighted15.Leaf16.First
end

