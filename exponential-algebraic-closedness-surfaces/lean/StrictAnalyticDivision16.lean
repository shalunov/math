module
public import StrictRemovableCube16
public import StrictDivisorBound15
public import WeightedCrossingPair15
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace EAC.ResultI.Toric16.Cauchy
open Kummer StrictCone
variable {d:ℕ}

theorem scale_an (c:ℂ) (x:Vec d):AnalyticAt ℂ (fun z:Vec d=>c • z) x:=
  (show AnalyticAt ℂ (fun _:Vec d=>c) x from analyticAt_const).fun_smul (show AnalyticAt ℂ (id:Vec d→Vec d) x from analyticAt_id)

theorem germ_extends (f:Vec d→ℂ) (M:ℝ)
    (good:∀ᶠ x in 𝓝 (0:Vec d),Torus x→AnalyticAt ℂ f x ∧ ‖f x‖≤M):
    ∃g:Vec d→ℂ,AnalyticAt ℂ g 0 ∧ ∀ᶠ x in 𝓝 (0:Vec d),Torus x→g x=f x := by
  obtain ⟨r,rp,inside⟩:=Metric.mem_nhds_iff.mp good
  let c:ℂ:=r
  have nz:c≠0:=Complex.ofReal_ne_zero.mpr rp.ne'
  let F (x:Vec d):=f (c • x)
  have valid (x:Vec d) (hx:x∈punctured d):AnalyticAt ℂ f (c • x) ∧ ‖f (c • x)‖≤M:=by
    apply inside
    · rw [mem_ball_zero_iff,norm_smul,show ‖c‖=r by simp [c,abs_of_pos rp]]
      have h:=mem_ball_zero_iff.mp (punctured_ball hx);nlinarith
    exact fun i=>mul_ne_zero nz (hx i).2
  obtain ⟨G,gA,agree⟩:=bounded_extends F M
    (fun z hz=>(valid z hz).1.comp (scale_an c z)) (fun z hz=>(valid z hz).2)
  let g (x:Vec d):=G (c⁻¹ • x)
  refine ⟨g,(show AnalyticAt ℂ G (c⁻¹ • (0:Vec d)) by simpa using gA 0 (fun _=>by norm_num [rad])).comp (scale_an _ _),?_⟩
  have small:∀ᶠ x in 𝓝 (0:Vec d), c⁻¹ • x∈ball 0 rad:=
    (scale_an c⁻¹ (0:Vec d)).continuousAt.tendsto.eventually (by rw [smul_zero];exact ball_mem_nhds (0:Vec d) (show 0<rad by norm_num [rad]))
  filter_upwards [small] with x sm t
  have rad':= (pi_norm_lt_iff (show 0<rad by norm_num [rad])).mp (mem_ball_zero_iff.mp sm)
  have h: c⁻¹ • x∈punctured d:=fun i=>⟨mem_ball_zero_iff.mpr ((rad' i).trans (by norm_num [rad])),
    mul_ne_zero (inv_ne_zero nz) (t i)⟩
  simpa [g,F,smul_smul,nz] using agree _ h rad'

theorem torus_uniqueness {f g:Vec d→ℂ} (af:AnalyticAt ℂ f 0) (ag:AnalyticAt ℂ g 0)
    (eq:∀ᶠ x in 𝓝 (0:Vec d),Torus x→f x=g x):f=ᶠ[𝓝 0]g := by
  obtain ⟨r,rp,inside⟩:=Metric.mem_nhds_iff.mp (af.eventually_analyticAt.and (ag.eventually_analyticAt.and eq))
  filter_upwards [ball_mem_nhds (0:Vec d) rp] with x hx
  let T:Set (Vec d):={z|Torus z}
  letI : (𝓝[T] x).NeBot:=mem_closure_iff_nhdsWithin_neBot.mp (Weighted15.dense_full_torus d x)
  have near: f=ᶠ[𝓝[T] x]g:=by
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy;exact (inside hy).2.2
  exact tendsto_nhds_unique_of_eventuallyEq ((inside hx).1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((inside hx).2.1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) near

/-- True holomorphic coordinate division at a normal hyperplane: if f
vanishes on xᵢ=0 as a germ, its quotient is again a jointly analytic germ. -/
theorem divide_axis {f:Vec d→ℂ} (af:AnalyticAt ℂ f 0) (j:Fin d)
    (van:∀ᶠ x in 𝓝 (0:Vec d),x j=0→f x=0) :
    ∃g:Vec d→ℂ,AnalyticAt ℂ g 0 ∧ f=ᶠ[𝓝 0]fun x=>x j*g x := by
  let M:=‖f 0‖+1
  have hb:∀ᶠ x in 𝓝 0,‖f x‖≤M:=af.continuousAt.norm.eventually_le_const (by dsimp [M];linarith)
  obtain ⟨r,rp,inside⟩:=Metric.mem_nhds_iff.mp (af.eventually_analyticAt.and (hb.and van))
  have prop {x:Vec d} (hx:x∈polyDisc r): AnalyticAt ℂ f x ∧ ‖f x‖≤M ∧ (x j=0→f x=0):=
    inside (polyDisc_eq_ball rp ▸ hx)
  have non:=bounded_after_divisors rp f (fun x hx=>(prop hx).1.differentiableWithinAt) (fun x hx=>(prop hx).2.1)
    {j} (by simp only [Finset.mem_singleton];rintro _ rfl z hz;exact (prop hz).2.2)
  let q (x:Vec d):=f x/x j
  obtain ⟨g,ag,eq⟩:=germ_extends q (M/r) (by
    filter_upwards [ball_mem_nhds (0:Vec d) rp] with z hz t
    have hd:z∈polyDisc r:=polyDisc_eq_ball rp ▸ hz
    refine ⟨(prop hd).1.div (analyticAt_pi_iff.mp (show AnalyticAt ℂ (id:Vec d→Vec d) z from analyticAt_id) j) (t j),?_⟩
    simpa [q] using non z hd (fun k _=>t k))
  refine ⟨g,ag,torus_uniqueness af
    ((analyticAt_pi_iff.mp (show AnalyticAt ℂ (id:Vec d→Vec d) 0 from analyticAt_id) j).mul ag) ?_⟩
  filter_upwards [eq] with x hx t
  change f x=x j*g x;rw [hx t];change f x=x j*(f x/x j);field_simp [t j]

end EAC.ResultI.Toric16.Cauchy
end
