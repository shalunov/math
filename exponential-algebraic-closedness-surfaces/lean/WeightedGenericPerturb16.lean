module
public import WeightedRamifiedZero16
@[expose] public section
noncomputable section
open Filter MeromorphicAt MeasureTheory MeromorphicOn Metric Real Set Topology
open scoped Classical
namespace EACJensen16
variable {c:ℂ} {f:ℂ→ℂ} {r R:ℝ}

theorem split_zero {c:ℂ}{f:ℂ→ℂ}(hf:AnalyticAt ℂ f c){n:ℕ}(pos:0<n)
    (ord:analyticOrderAt f c=(n:ℕ∞)){U:Set ℂ}(op:U∈𝓝 c):
    ∀ᶠv in 𝓝[≠] (0:ℂ),∃s:Fin n ↪ ℂ,∀i,s i∈U ∧ f (s i)=v ∧ deriv f (s i)≠0:=by
  obtain ⟨a,h,an,ah,hc,dh,fac⟩:=local_monomial hf pos ord
  let S:={z | z∈U ∧ f z=a*(h z)^n ∧ (h z≠0 → deriv f z≠0)}
  have hs:S∈𝓝 c:=by
    filter_upwards [op,fac,fac.deriv,ah.eventually_analyticAt,ah.deriv.continuousAt.eventually_ne (dh.trans_ne one_ne_zero)] with z zu ez ed az nd
    refine ⟨zu,ez,fun nz=>?_⟩
    rw [ed];have dd:=((az.differentiableAt.hasDerivAt.pow n).const_mul a).deriv
    simp only [Pi.pow_apply] at dd;rw [dd]
    exact mul_ne_zero an (mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr pos.ne') (pow_ne_zero _ nz)) nd)
  have hi:h '' S∈𝓝 (0:ℂ):=by
    rw [←hc,←ah.hasStrictDerivAt.map_nhds_eq (dh.trans_ne one_ne_zero)]
    exact image_mem_map hs
  obtain ⟨ε,ep,ball⟩:=Metric.mem_nhds_iff.mp hi
  have van:Tendsto (fun v:ℂ=>v/a) (𝓝[≠] 0) (𝓝 0):=by simpa using ((continuous_id.div_const a).continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,van.eventually (Metric.ball_mem_nhds (0:ℂ) (pow_pos ep n))] with v vn sm
  have vn':v≠0:=vn
  have nz:v/a≠0:=div_ne_zero vn' an
  obtain ⟨p,hp⟩:=near_powers pos ε ep nz (by simpa using sm)
  have choose' (i:Fin n):∃z,z∈S ∧ h z=p i:=ball (by simpa using (hp i).1)
  choose s ss hh using choose'
  refine ⟨⟨s,fun i j eq=>p.injective ((hh i).symm.trans ((congrArg h eq).trans (hh j)))⟩,?_⟩
  intro i
  have x:=ss i
  refine ⟨x.1,?_,x.2.2 ?_⟩
  · change f (s i)=v;rw [x.2.1,hh i,(hp i).2];field_simp
  · intro ez;apply nz;rw [←(hp i).2,←hh i,ez,zero_pow pos.ne']
end EACJensen16
end
