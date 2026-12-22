module
public import OrdinaryWeightedHinges16
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace EAC.ResultI.StrictCone.Newton16
variable {d n:ℕ}
def direction (r:Fin d→ℕ):WeightCone d:=fun i=>(r i:ℝ)
theorem slide_rate (v:WeightCone d) (r:Fin d→ℕ)(t:ℝ):slide v (direction r) t=baseRate v r t:=by
  funext i;simp [slide,direction,baseRate,mul_comm]
def mobile (o u:WeightCone d):Prop:=∀a:Row d,a≠0→wt a o=0→wt a u≠0
theorem wt_slide (a:Row d)(o u:WeightCone d)(t:ℝ):wt a (slide o u t)=wt a o+t*wt a u:=by
  simpa only [slide,←realRows_coord (fun _:Fin 1=>a) _ 0,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
theorem generic_times (o u:WeightCone d) (move:mobile o u) (ε:ℝ)(ep:0<ε):
    ∃t:ℝ,0<t ∧ t<ε ∧ ∀i:ℤ,i≠0→slide o u ((i:ℝ)*t)∈genericRates d:=by
  let θ:=fun ai:Row d×ℤ=> -wt ai.1 o/((ai.2:ℝ)*wt ai.1 u)
  have thin:(range θ).Countable:=countable_range θ
  have den:Dense (range θ)ᶜ:=thin.dense_compl ℝ
  obtain ⟨t,⟨lo,hi⟩,out⟩:=den.inter_open_nonempty (Ioo 0 ε) isOpen_Ioo (nonempty_Ioo.mpr ep)
  refine ⟨t,lo,hi,fun i iz a an dead=>?_⟩
  rw [wt_slide] at dead
  have vn:wt a u≠0:=by intro z;rw [z,mul_zero,add_zero] at dead;exact move a an dead z
  have inn:(i:ℝ)≠0:=by exact_mod_cast iz
  apply out;refine ⟨(a,i),?_⟩;change -wt a o/_=t
  apply (div_eq_iff (mul_ne_zero inn vn)).mpr;linarith only [dead,show t*((i:ℝ)*wt a u)=(i*t)*wt a u by ring]

/-- A finite list of test thresholds all missing at the central base point
continues to miss every candidate (not just active branches) on an open
interval in a selected real direction. -/
theorem clear_interval (J:Finset (Branch d n)) (o v:WeightCone d) (a:Fin n→ℕ)(s:ℝ)
    (clear:∀j∈J,probe a (j o)≠s):
    ∃ε:ℝ,0<ε ∧ ∀t,|t|≤ε→∀j∈J,probe a (j (slide o v t))≠s:=by
  have each (j)(jf:j∈J):∀ᶠt:ℝ in 𝓝 0,probe a (j (slide o v t))≠s:=by
    simp_rw [scalar_slide]
    have ct:Continuous (fun t:ℝ=>probe a (j o)+t*probe a (j v)):=by fun_prop
    apply ct.continuousAt.eventually_ne;simpa using clear j jf
  obtain ⟨ε,ep,fit⟩:=Metric.mem_nhds_iff.mp (J.eventually_all.mpr each)
  refine ⟨ε/2,by positivity,fun t ht=>fit ?_⟩
  change dist t 0<ε;rw [Real.dist_eq,sub_zero];linarith

end EAC.ResultI.StrictCone.Newton16
end
