module
public import PfaffCompactLimits14
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Many14
variable {ι Y:Type} [PseudoMetricSpace Y] {l:Filter ι} {F:ι→Set Y} {Z C:Set Y}

/-- Uniform finite-radius separation of two *closed* conditions on a compact
core. It is essential that no transversality of the slicing set is required. -/
theorem tube_control (cp:IsCompact Z) (cl:IsClosed C) {ε:ℝ} (he:0<ε) :
    ∃η>0, thickening η Z ∩ thickening η C ⊆ thickening ε (Z∩C) := by
  let R:=ε/2
  have hr:0<R:=half_pos he
  let A:=Z \ thickening R (Z∩C)
  have sep:Disjoint A C := by
    apply Set.disjoint_left.mpr; rintro x ⟨hx,hn⟩ hc
    exact hn (self_subset_thickening hr _ ⟨hx,hc⟩)
  obtain ⟨t,pt,apart⟩:=sep.exists_thickenings (cp.diff isOpen_thickening) cl
  refine ⟨min t R,lt_min pt hr,?_⟩
  rintro x ⟨xn,xc⟩
  obtain ⟨z,hz,near⟩:=mem_thickening_iff.mp xn
  have good:z∈thickening R (Z∩C) := by
    by_contra bad
    exact Set.disjoint_left.mp apart (mem_thickening_iff.mpr ⟨z,⟨hz,bad⟩,near.trans_le (min_le_left ..)⟩)
      (thickening_mono (min_le_left ..) _ xc)
  obtain ⟨w,hw,zw⟩:=mem_thickening_iff.mp good
  apply mem_thickening_iff.mpr
  exact ⟨w,hw,(dist_triangle x z w).trans_lt ((add_lt_add (near.trans_le (min_le_right ..)) zw).trans_eq (add_halves ε))⟩

/-- Slicing need not preserve a Hausdorff limit at fixed thickness zero.
It does preserve it if the approximants are cut by shrinking positive tubes
whose radius exceeds their Hausdorff error. -/
theorem tube_hausdorff {r:ι→ℝ} (cp:IsCompact Z) (cl:IsClosed C)
    (small:Tendsto r l (𝓝 0)) (err:∀ᶠ i in l,hausdorffEDist (F i) Z < ENNReal.ofReal (r i)) :
    Tendsto (fun i=>hausdorffEDist (F i∩thickening (r i) C) (Z∩C)) l (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε pe
  by_cases top:ε=⊤
  · subst ε;exact Eventually.of_forall (fun _=>le_top)
  let E:=ε.toReal
  have epos:0<E:=ENNReal.toReal_pos pe.ne' top
  have ecode:ENNReal.ofReal E=ε:=ENNReal.ofReal_toReal top
  obtain ⟨η,ph,cut⟩:=tube_control cp cl epos
  filter_upwards [err,small.eventually (eventually_lt_nhds (lt_min epos ph))] with i hi ri
  have re:r i<E:=ri.trans_le (min_le_left ..)
  have rh:r i<η:=ri.trans_le (min_le_right ..)
  apply hausdorffEDist_le_of_mem_edist
  · rintro x ⟨hx,hc⟩
    have xz:x∈thickening (r i) Z := (mem_thickening_iff_exists_edist_lt Z x).mpr (exists_edist_lt_of_hausdorffEDist_lt hx hi)
    obtain ⟨z,hz,near⟩:= (mem_thickening_iff_exists_edist_lt (Z∩C) x).mp
      (cut ⟨thickening_mono rh.le _ xz,thickening_mono rh.le _ hc⟩)
    exact ⟨z,hz,ecode ▸ near.le⟩
  · rintro z ⟨hz,hc⟩
    obtain ⟨x,hx,near⟩:=exists_edist_lt_of_hausdorffEDist_lt hz (s:=Z) (t:=F i) (by rwa [hausdorffEDist_comm])
    have mem:x∈thickening (r i) C := (mem_thickening_iff_exists_edist_lt C x).mpr ⟨z,hc,(edist_comm x z) ▸ near⟩
    exact ⟨x,⟨hx,mem⟩,ecode ▸ (near.le.trans (ENNReal.ofReal_le_ofReal re.le))⟩

def tubeRadius (n:ℕ):ℝ := 1/(n+1:ℝ)
theorem radius_pos (n:ℕ):0<tubeRadius n:=by unfold tubeRadius;positivity
theorem radius_zero:Tendsto tubeRadius atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

/-- One strictly increasing subsequence for *every* closed slice simultaneously.
The subscript and radii do not depend on the slicing set. -/
theorem tube_subsequence {A:ℕ→Set Y} (cp:IsCompact Z)
    (lim:Tendsto (fun n=>hausdorffEDist (A n) Z) atTop (𝓝 0)) :
    ∃g:ℕ→ℕ,StrictMono g ∧ ∀C:Set Y,IsClosed C→
      Tendsto (fun n=>hausdorffEDist (A (g n)∩thickening (tubeRadius n) C) (Z∩C)) atTop (𝓝 0) := by
  choose N hn using fun n=>eventually_atTop.mp (lim.eventually (eventually_lt_nhds (ENNReal.ofReal_pos.mpr (radius_pos n))))
  let g:ℕ→ℕ:=Nat.rec (N 0) (fun n prev=>max (N (n+1)) (prev+1))
  have ge (n):N n≤g n := by cases n with | zero=>exact le_rfl | succ n=>exact le_max_left .. 
  refine ⟨g,strictMono_nat_of_lt_succ (fun n=>(Nat.lt_succ_self (g n)).trans_le (le_max_right ..)),fun C cl=>?_⟩
  exact tube_hausdorff cp cl radius_zero (Eventually.of_forall (fun n=>hn n (g n) (ge n)))

end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Many14
end
