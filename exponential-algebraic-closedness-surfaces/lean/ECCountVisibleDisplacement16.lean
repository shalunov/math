module
public import StrictTangentReachClosure16
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.Tropical
variable {E F:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
def visibleLocus (G:Set E) (N:E→L[ℝ]F):Set E:=
  {x|∀ε:ℝ,0<ε→(interior (N '' (G∩ball x ε))).Nonempty}

omit [FiniteDimensional ℝ E] in
theorem visible_closed (G:Set E) (N:E→L[ℝ]F):IsClosed (visibleLocus G N):=by
  apply isClosed_of_closure_subset
  intro x h ε ep
  obtain ⟨y,hy,near⟩:=Metric.mem_closure_iff.mp h (ε/2) (by positivity)
  apply (hy (ε/2) (by positivity)).mono
  apply interior_mono (image_mono (inter_subset_inter_right _ ?_))
  intro w hw;change dist w x<ε
  have d:=dist_triangle w y x;rw [dist_comm y x] at d
  linarith [mem_ball.mp hw]

omit [FiniteDimensional ℝ E] in
theorem visible_subset {G:Set E} (cl:IsClosed G) (N:E→L[ℝ]F):visibleLocus G N⊆G:=by
  intro x h;apply cl.closure_subset;apply Metric.mem_closure_iff.mpr
  intro ε ep;obtain ⟨v,hv⟩:=h ε ep;obtain ⟨z,⟨zg,zb⟩,_⟩:=interior_subset hv
  refine ⟨z,zg,?_⟩;simpa only [dist_comm] using mem_ball.mp zb

def controlled (N:E→L[ℝ]F) (C:ℝ) (R:Set E):Prop:=
  ∀x∈R,∀v:F,∃y∈R,N (y-x)=v ∧ ‖y-x‖≤C*‖v‖

theorem local_visibility (N:E→L[ℝ]F) {C:ℝ} (cp:0<C) {R G:Set E} (all:controlled N C R)
    {z r:E} (mem:r∈R) {δ:ℝ} (near:∀x∈ball z δ,x-z∈R→x∈G) (small:z+r∈ball z δ):
    z+r∈visibleLocus G N:=by
  intro ε ep
  have gap:0<δ-dist (z+r) z:=sub_pos.mpr (mem_ball.mp small)
  let b:=min ε (δ-dist (z+r) z)
  have bp:0<b:=lt_min ep gap
  suffices sub:ball (N (z+r)) (b/C)⊆ N '' (G∩ball (z+r) ε) from
    (nonempty_ball.mpr (div_pos bp cp)).mono (interior_maximal sub isOpen_ball)
  intro v hv
  obtain ⟨u,ur,ident,bd⟩:=all r mem (v-N (z+r))
  have vlt:‖v-N (z+r)‖<b/C:=by simpa only [dist_eq_norm] using mem_ball.mp hv
  have lt:‖u-r‖<b:=lt_of_le_of_lt bd (by simpa only [mul_comm] using (lt_div_iff₀ cp).mp vlt)
  have close:dist (z+u) (z+r)<b:=by simpa only [dist_eq_norm,add_sub_add_left_eq_sub] using lt
  have wide:z+u∈ball z δ:=by
    change dist (z+u) z<δ
    linarith [dist_triangle (z+u) (z+r) z,min_le_right ε (δ-dist (z+r) z)]
  exact ⟨z+u,⟨near _ wide (by simpa using ur), close.trans_le (min_le_left ..)⟩,by rw [map_sub,map_add] at ident;rw [map_add];linear_combination (norm := abel) ident⟩

theorem full_rich_displacement (N:E→L[ℝ]F) (G:Set E) {C:ℝ} (cp:0<C)
    (star:∀z∈visibleLocus G N,∃R:Set E,0∈R∧controlled N C R∧∀ᶠx in 𝓝 z,x-z∈R→x∈G):
    controlled N C (visibleLocus G N):=by
  apply displacement_of_local (visible_closed _ _) _ _ cp.le
  intro z hz v
  obtain ⟨R,zero,A,nh⟩:=star z hz
  obtain ⟨δ,dp,sub⟩:=Metric.mem_nhds_iff.mp nh
  have sm:∀ᶠt:ℝ in 𝓝[>] 0,C*t*‖v‖<δ:=by
    have ct:Continuous (fun t:ℝ=>C*t*‖v‖):=by fun_prop
    exact eventually_nhdsWithin_of_eventually_nhds (ct.continuousAt.eventually_lt_const (by simpa using dp))
  filter_upwards [sm,self_mem_nhdsWithin] with t ht (tp:0<t)
  obtain ⟨y,yr,eq,bd⟩:=A 0 zero (t • v)
  rw [sub_zero] at eq bd
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos tp,←mul_assoc] at bd
  have dist:dist (z+y) z=‖y‖:=by simp [dist_eq_norm]
  have mem:z+y∈ball z δ:=by rw [mem_ball,dist];exact bd.trans_lt ht
  refine ⟨z+y,local_visibility N cp A yr (fun x xh=>sub xh) mem,?_,?_⟩
  · simpa using eq
  simpa using bd
end EAC.Tropical
end

