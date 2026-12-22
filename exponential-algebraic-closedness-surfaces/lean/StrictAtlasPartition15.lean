module
public import StrictAtlasBump15
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory
namespace EAC.ResultI.StrictCone.Atlas15
variable {M:Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] {d:ℕ}
def interiorPatch (e:Chart M d) (U:Set (E d)):Set M:=e.source ∩ e ⁻¹' U
theorem local_weight (e:Chart M d) (m:M) (hm:m∈e.source) (U:Set (E d)) (hU:U∈𝓝 (e m)):
    ∃f:M→ℝ,Continuous f ∧ f m=1 ∧ (∀x,0≤f x) ∧ tsupport f⊆interiorPatch e U ∧
      ∀(e':Chart M d),(∀x∈e'.target,e'.symm x∈e.source→ContDiffAt ℝ 1 (e ∘ e'.symm) x)→
        ∀x∈e'.target, ContDiffAt ℝ 1 (f ∘ e'.symm) x := by
  obtain ⟨s,sp,hs⟩:=Metric.mem_nhds_iff.mp (inter_mem (e.open_target.mem_nhds (e.map_source hm)) hU)
  let r:=s/4
  have rp:0<r:=by dsimp [r];positivity
  let f:=cubeBump (e m) r
  have bf:tsupport f⊆closedBall (e m) (2*r):=cubeBump_support _ rp
  have su:tsupport f⊆ e.target∩U:=bf.trans ((closedBall_subset_ball (by dsimp [r];linarith)).trans hs)
  have fc:HasCompactSupport f:=(isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) bf
  refine ⟨extendChart e f,extend_cont e _ (cubeBump_c1 ..).continuous fc (su.trans inter_subset_left),?_,?_,?_,?_⟩
  · simpa [extendChart,hm,f] using cubeBump_self (e m) rp
  · intro x;by_cases hx:x∈e.source <;> simp [extendChart,hx,f,cubeBump_nonneg]
  · intro x hx;obtain ⟨z,hz,rfl⟩:=extend_support e f fc (su.trans inter_subset_left) hx
    exact ⟨e.map_target (su hz).1,by simpa [e.right_inv (su hz).1] using (su hz).2⟩
  · exact fun e' tr x hx=>extend_c1 e e' f (cubeBump_c1 ..) fc (su.trans inter_subset_left) tr x hx

/-- A compact Hausdorff atlas with genuine C¹ transitions has a finite
nonnegative partition subordinate even to the prescribed (arbitrarily small)
weak-Stokes neighborhoods. No partition of unity is part of the input. -/
theorem finite_weights (e:M→Chart M d) (src:∀m,m∈(e m).source)
    (U:M→Set (E d)) (op:∀m,U m∈𝓝 (e m m))
    (tr:∀i j x,x∈(e j).target→(e j).symm x∈(e i).source→ContDiffAt ℝ 1 ((e i) ∘ (e j).symm) x):
    ∃s:Finset M,∃ρ:s→M→ℝ,(∀i,Continuous (ρ i)) ∧ (∀i x,0≤ρ i x ∧ ρ i x≤1) ∧
      (∀x,∑i,ρ i x=1) ∧ (∀i,tsupport (ρ i)⊆interiorPatch (e i) (U i)) ∧
      ∀i j x,x∈(e j).target→ContDiffAt ℝ 1 (ρ i ∘ (e j).symm) x:=by
  classical
  choose f hc val nn sub diff using fun m=>local_weight (e m) m (src m) (U m) (op m)
  let V (i:M):Set M:={x|0<f i x}
  obtain ⟨s,cover⟩:=isCompact_univ.elim_finite_subcover V (fun i=>isOpen_lt continuous_const (hc i))
    (by intro x _;exact mem_iUnion.mpr ⟨x,by change 0<f x x;rw [val];simp⟩)
  let D (x:M):ℝ:=∑i:s,f i x
  have bound (i:s) (x:M):f i x≤D x:=
    Finset.single_le_sum (f:=fun j:s=>f j x) (fun _ _=>nn _ _) (Finset.mem_univ i)
  have dp (x:M):0<D x:=by
    obtain ⟨i,xh⟩:=mem_iUnion.mp (cover (mem_univ x))
    obtain ⟨hi,hv⟩:=mem_iUnion.mp xh
    exact lt_of_lt_of_le hv (bound ⟨i,hi⟩ x)
  let ρ (i:s) (x:M):=f i x/D x
  have Dc:Continuous D:=continuous_finsetSum _ fun i _=>hc i
  refine ⟨s,ρ,fun i=>(hc i).div Dc (fun x=>(dp x).ne'),fun i x=>⟨div_nonneg (nn i x) (dp x).le,
    (div_le_one (dp x)).mpr (bound i x)⟩,?_,?_,?_⟩
  · intro x;change (∑i:s,f i x/D x)=1;rw [←Finset.sum_div];exact div_self (dp x).ne'
  · intro i;apply Set.Subset.trans _ (sub i);apply closure_mono
    intro x hx;change f i x≠0;intro hz;exact hx (by simp [ρ,hz])
  · intro i j x hx
    have den:ContDiffAt ℝ 1 (fun y=>∑k:s,(f k ∘ (e j).symm) y) x:=
      ContDiffAt.sum fun k _=>diff k (e j) (tr k j) x hx
    exact (diff i (e j) (tr i j) x hx).div den (dp ((e j).symm x)).ne'
end EAC.ResultI.StrictCone.Atlas15
end
