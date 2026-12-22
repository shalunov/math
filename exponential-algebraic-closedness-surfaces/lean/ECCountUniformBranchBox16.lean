module
public import ECCountParametricLevel16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Matrix Module
namespace EAC.ResultI.Phase15
open Count.HP StrictCone Return14 Toric16 Toric16.General16 Toric16.FiniteAtlas Normal14
variable {n d:ℕ}
def liftedLog (p y:Vec n):Vec n:=fun i=>Complex.log ((p i)⁻¹*y i)
theorem uniform_branch_box (N:Matrix (Fin d) (Fin n) ℝ) (g:Vec d→Vec n)(t:Vec d)
    (an:AnalyticAt ℂ g t)(ht:Torus (g t))(wed:invariantForm (N.map (algebraMap ℝ ℂ)) (fun i z=>g z i) t axis≠0)
    (S:Set (Vec n)) (near:∀ᶠz in 𝓝 t,g z∈S):
    ∃ε:ℝ,0<ε ∧∀ᶠ M:Fin d→Fin n→ℂ in 𝓝 (fun j i=>(N j i:ℂ)),∀w:Vec d,‖w‖<ε→
       ∃y∈S,Torus y∧(Matrix.of M).mulVec (liftedLog (g t) y)=w:=by
  obtain ⟨h,ah,zero,inv⟩:=full_logarithmic_chart N g t an ht wed
  let φ(z:Vec d):=g (h z)
  have at0:φ 0=g t:=congrArg g zero
  have ag:AnalyticAt ℂ φ 0:=by exact (zero ▸ an : AnalyticAt ℂ g (h 0)).comp ah
  have tor:∀ᶠz in 𝓝 (0:Vec d),Torus (φ z):=eventually_all.mpr fun i=>(analyticAt_pi_iff.mp ag i).continuousAt.eventually_ne (by simpa only [zero] using ht i)
  let A:Fin d→Vec n:=fun j i=>(N j i:ℂ)
  let H(w:(Fin d→Vec n) ×Vec d):Vec d:=(Matrix.of w.1).mulVec (liftedLog (g t) (φ w.2))
  have alg(i):AnalyticAt ℂ (fun z=>Complex.log ((g t i)⁻¹*φ z i)) 0:=by
    apply (analyticAt_const.mul (analyticAt_pi_iff.mp ag i)).clog
    change (g t i)⁻¹ * φ 0 i∈Complex.slitPlane
    rw [at0,inv_mul_cancel₀ (ht i)];exact Complex.one_mem_slitPlane
  have analytic:AnalyticAt ℂ H (A,0):=by
    apply analyticAt_pi_iff.mpr;intro j
    change AnalyticAt ℂ (fun w : (Fin d→Vec n) ×Vec d=>∑i,w.1 j i * Complex.log ((g t i)⁻¹*φ w.2 i)) (A,0)
    apply Finset.analyticAt_fun_sum;intro i _
    have c:AnalyticAt ℂ (Prod.snd : ((Fin d→Vec n)×Vec d)→Vec d) (A,0):=analyticAt_snd
    have cf:AnalyticAt ℂ (Prod.fst : ((Fin d→Vec n)×Vec d)→(Fin d→Vec n)) (A,0):=analyticAt_fst
    have bf:AnalyticAt ℂ (fun x : (Fin d→Vec n)×Vec d=>x.1 j) (A,0):=analyticAt_pi_iff.mp cf j
    have b:AnalyticAt ℂ (fun x : (Fin d→Vec n)×Vec d=>x.1 j i) (A,0):=analyticAt_pi_iff.mp bf i
    have r:AnalyticAt ℂ (fun z=>Complex.log ((g t i)⁻¹*φ z i)) ((A,0):((Fin d→Vec n)×Vec d)).2:=alg i
    exact b.mul (r.comp c)
  have idn:(fun z=>H (A,z))=ᶠ[𝓝 (0:Vec d)] id:=inv
  have inj:Function.Injective (fderiv ℂ (fun z=>H (A,z)) 0):=by rw [idn.fderiv_eq,fderiv_id];exact Function.injective_id
  have ok:∀ᶠz in 𝓝 (0:Vec d),φ z∈S∧Torus (φ z):=( (zero ▸ ah.continuousAt.tendsto).eventually near).and tor
  obtain ⟨U,un,V,vn,all⟩:=parameter_open H A 0 analytic inj _ ok
  rw [show H (A,0)=0 from idn.self_of_nhds] at vn
  obtain ⟨ε,ep,ball⟩:=Metric.mem_nhds_iff.mp vn
  refine ⟨ε,ep,?_⟩
  filter_upwards [un] with M m
  intro w hw
  obtain ⟨z,⟨zs,zt⟩,eq⟩:=all _ m w (ball (by simpa using hw))
  exact ⟨φ z,zs,zt,eq⟩
end EAC.ResultI.Phase15
end
