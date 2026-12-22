module
public import ECCountGridMass16
@[expose] public section
noncomputable section
open scoped ENNReal
open Set Filter Topology Metric MeasureTheory
namespace EAC.ResultI.Phase15
open EAC.ResultI.Count HP StrictCone Return14 Normal14
variable {d:ℕ}
def gridTail (l:ℕ→ℕ)(s:ℕ→Finset (Row d))(j:ℕ):Set (Space d):=
  closure (⋃i≥j,pixelUnion (l i) (s i))
def gridCluster (l:ℕ→ℕ)(s:ℕ→Finset (Row d)):Set (Space d):=⋂j,gridTail l s j

theorem cluster_mass {D K:ℕ}(dp:0<D)(kp:0<K)(l:ℕ→ℕ)(ltop:Tendsto l atTop atTop)
    (s:ℕ→Finset (Row d))(bd:∃R:ℝ,∀ᶠ i:ℕ in atTop,∀a∈s i,‖gridCenter (l i) a‖≤R)
    (occ:∀ᶠ i:ℕ in atTop,((l i)/D)^d≤K*(s i).card):
    0<volume (gridCluster l s):=by
  obtain ⟨R,b⟩:=bd
  obtain ⟨j,hj⟩:=eventually_atTop.mp (b.and (ltop.eventually_ge_atTop 1))
  have sub:gridTail l s j⊆closedBall 0 (R+1):=by
    apply closure_minimal _ isClosed_closedBall
    intro w hw;obtain ⟨i,ij,hi⟩:=mem_iUnion₂.mp hw
    obtain ⟨a,am,pa⟩:=mem_iUnion₂.mp hi
    have h:=hj i ij
    have le:=pixel_near (show 0<l i by omega) pa
    have one:1/(l i:ℝ)≤1:=by apply (div_le_iff₀ (by exact_mod_cast (show 0<l i by omega))).mpr;simpa using (show (1:ℝ)≤l i by exact_mod_cast h.2)
    rw [mem_closedBall,dist_zero_right]
    have tri:=dist_triangle w (gridCenter (l i) a) 0
    simp only [dist_zero_right] at tri
    linarith [h.1 a am]
  have ant:Antitone (gridTail l s):=by
    intro a b ab;apply closure_mono;exact iUnion₂_mono' (fun i h=>⟨i,ab.trans h,Subset.rfl⟩)
  rw [gridCluster,ant.measure_iInter (fun i=>isClosed_closure.measurableSet.nullMeasurableSet)
    ⟨j,ne_top_of_le_ne_top (isCompact_closedBall _ _).measure_lt_top.ne (measure_mono sub)⟩]
  have pos:0<ENNReal.ofReal (1/((2*(D:ℝ))^d*K)):=ENNReal.ofReal_pos.mpr (by positivity)
  apply pos.trans_le;apply le_iInf;intro j
  obtain ⟨i,oi,ge,ij⟩:=(occ.and ((ltop.eventually_ge_atTop (2*D)).and (eventually_ge_atTop j))).exists
  exact (uniform_grid_mass dp kp ge _ oi).trans (measure_mono (fun w hw=>subset_closure (mem_iUnion₂.mpr ⟨i,ij,hw⟩)))

theorem cluster_sequence {l:ℕ→ℕ}(ltop:Tendsto l atTop atTop)(s:ℕ→Finset (Row d)){z:Space d}
    (mem:z∈gridCluster l s):∃φ:ℕ→ℕ, Tendsto φ atTop atTop ∧∃a:ℕ→Row d,
      (∀j,a j∈s (φ j)) ∧Tendsto (fun j=>gridCenter (l (φ j)) (a j)) atTop (𝓝 z):=by
  have go(j:ℕ):∃i≥j,∃a∈s i,∃w∈gridPixel (l i) a,dist z w<(1/((j:ℝ)+1)):=by
    obtain ⟨w,hw,di⟩:=Metric.mem_closure_iff.mp (mem_iInter.mp mem j) _ (by positivity : 0<1/((j:ℝ)+1))
    obtain ⟨i,ij,hi⟩:=mem_iUnion₂.mp hw
    obtain ⟨a,ai,ha⟩:=mem_iUnion₂.mp hi
    exact ⟨i,ij,a,ai,w,ha,di⟩
  choose φ ge a use w pw di using go
  have ft:Tendsto φ atTop atTop:=tendsto_atTop_mono ge tendsto_id
  have den:Tendsto (fun j=>(1:ℝ)/(l (φ j):ℝ)) atTop (𝓝 0):=
    tendsto_one_div_atTop_nhds_zero_nat.comp (ltop.comp ft)
  have eps:Tendsto (fun j:ℕ=>(1:ℝ)/((j:ℝ)+1)) atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨φ,ft,a,use,?_⟩
  rw [Metric.tendsto_nhds];intro e ep
  have sum:=den.add eps
  have near:=sum.eventually_lt_const (show (0:ℝ)+0<e by simpa using ep)
  filter_upwards [near,(ltop.comp ft).eventually_gt_atTop 0] with i small ip
  calc dist (gridCenter (l (φ i)) (a i)) z ≤ dist (w i) (gridCenter (l (φ i)) (a i)) + dist z (w i) := by
         rw [dist_comm (w i),dist_comm z];exact dist_triangle _ _ _
       _ < e := lt_trans (add_lt_add_of_le_of_lt (pixel_near ip (pw i)) (di i)) small
end EAC.ResultI.Phase15
end

