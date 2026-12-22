module
public import StrictWeightCharts15
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory
namespace EAC.ResultI.StrictCone.Atlas15
variable {d:ℕ} {M:Type} [TopologicalSpace M] [T2Space M]
def cubeBump (a:E d) (r:ℝ) (x:E d):ℝ := ∏j, (1-radialCut r (x j-a j))
theorem cubeBump_c1 (a:E d) (r:ℝ): ContDiff ℝ 1 (cubeBump a r):=by
  unfold cubeBump;apply contDiff_prod;intro j _
  exact contDiff_const.sub ((radialCut_c1 r).comp
    ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin (d+1)=>ℂ) j).contDiff.sub contDiff_const))
theorem cubeBump_nonneg (a:E d) (r:ℝ) (x:E d):0≤cubeBump a r x:=
  Finset.prod_nonneg fun j _=>sub_nonneg.mpr (radialCut_bounds _ _).2
theorem cubeBump_self (a:E d) {r:ℝ} (hr:0<r):cubeBump a r a=1:=by
  simp [cubeBump,radialCut_low hr 0 (by simpa using hr.le)]
theorem cubeBump_support (a:E d) {r:ℝ} (hr:0<r):tsupport (cubeBump a r)⊆closedBall a (2*r):=by
  apply closure_minimal _ isClosed_closedBall
  intro x hx;apply (dist_pi_le_iff (by positivity)).mpr;intro j
  by_contra! bad
  have z:=radialCut_high hr (x j-a j) (by simpa [dist_eq_norm] using bad.le)
  exact hx (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [z]))

def extendChart (e:Chart M d) (f:E d→ℝ) :M→ℝ:=e.source.indicator (f ∘ e)
theorem extend_inside (e:Chart M d) (f:E d→ℝ) {m} (hm:m∈e.source):
    extendChart e f=ᶠ[𝓝 m]f ∘ e:=by
  filter_upwards [e.open_source.mem_nhds hm] with x hx; exact indicator_of_mem hx _
theorem extend_support (e:Chart M d) (f:E d→ℝ) (cs:HasCompactSupport f) (sub:tsupport f ⊆e.target):
    tsupport (extendChart e f) ⊆ e.symm '' tsupport f := by
  have hk:=cs.image_of_continuousOn (e.continuousOn_symm.mono sub)
  apply closure_minimal _ hk.isClosed
  intro x hx
  by_cases hm:x∈e.source
  · refine ⟨e x,subset_tsupport f ?_,e.left_inv hm⟩;simpa [extendChart,hm,Function.mem_support] using hx
  exact False.elim (hx (indicator_of_notMem hm _))
theorem extend_cont (e:Chart M d) (f:E d→ℝ) (hc:Continuous f) (cs:HasCompactSupport f)
    (sub:tsupport f⊆e.target):Continuous (extendChart e f):=by
  rw [continuous_iff_continuousAt];intro x;by_cases hx:x∈e.source
  · exact (hc.continuousAt.comp (e.continuousAt hx)).congr (extend_inside e f hx).symm
  have h:x∉tsupport (extendChart e f):=by
    intro p;obtain ⟨y,hy,rfl⟩:=extend_support e f cs sub p;exact hx (e.map_target (sub hy))
  have z:extendChart e f=ᶠ[𝓝 x] fun _=>0:=by
    filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds h] with y hy
    exact Function.notMem_support.mp (mt (fun q:y∈Function.support _=>subset_tsupport _ q) hy)
  exact continuousAt_const.congr z.symm
theorem extend_c1 (e e':Chart M d) (f:E d→ℝ) (hf:ContDiff ℝ 1 f) (cs:HasCompactSupport f)
    (sub:tsupport f⊆e.target) (tr:∀x∈e'.target,e'.symm x∈e.source→ContDiffAt ℝ 1 (e ∘ e'.symm) x)
    (x:E d) (hx:x∈e'.target):ContDiffAt ℝ 1 (extendChart e f ∘ e'.symm) x:=by
  by_cases he:e'.symm x∈e.source
  · exact (hf.contDiffAt.comp x (tr x hx he)).congr_of_eventuallyEq
      ((extend_inside e f he).comp_tendsto (e'.continuousAt_symm hx))
  have h:e'.symm x∉tsupport (extendChart e f):=by
    intro p;obtain ⟨y,hy,hxy⟩:=extend_support e f cs sub p;exact he (hxy ▸ e.map_target (sub hy))
  apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
  filter_upwards [(e'.continuousAt_symm hx) ((isClosed_tsupport _).isOpen_compl.mem_nhds h)] with y hy
  exact Function.notMem_support.mp (mt (fun q:e'.symm y∈Function.support _=>subset_tsupport _ q) hy)
end EAC.ResultI.StrictCone.Atlas15
end
