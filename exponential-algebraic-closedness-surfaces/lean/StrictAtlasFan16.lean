module
public import StrictAtlasOrderSpan16
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.Phase15
open Count.HP StrictCone Return14 Toric16 Toric16.General16 Toric16.FiniteAtlas
variable {n d:ℕ} {J:Type} [Fintype J] {W:Set (Point n)} {f:J→Vec n→ℂ}
theorem realized_dir (fib:Model W d) (w:Space n) (hw:w∈Trop W):
    ∃p:ℕ→Point n,(∀i,p i∈W) ∧ ∃b:ℕ→ℝ,(∀j,0<b j) ∧ Tendsto b atTop (𝓝 0) ∧Tendsto (fun j=>b j • logvec (p j).2) atTop (𝓝 w):=by
  have hc:=fib.closed
  have bound:=trop_subset_boxLimits hc fib.irred hw
  have step (j:ℕ):∃t:ℝ,((j:ℝ)+1≤t) ∧ ∃p∈W,∀i,|logvec p.2 i/t-w i|≤1/((j:ℝ)+1):=by
    have rpos:0<(1/((j:ℝ)+1)):=by positivity
    have eps:∀ᶠ ε:ℝ in 𝓝[>] 0, ε < 1/((j:ℝ)+1):=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds rpos)
    obtain ⟨ε,hε,ok⟩:=(eps.and bound).exists
    obtain ⟨t,b,ht⟩:=((eventually_ge_atTop ((j:ℝ)+1)).and ok).exists
    obtain ⟨p,pp,dist⟩:=(box_iff hc w ε t (lt_of_lt_of_le (by positivity) b)).mp ht
    exact ⟨t,b,p,pp,fun i=>(dist i).trans hε.le⟩
  choose t grow p mem dist using step
  have pos (j):0<t j:=lt_of_lt_of_le (by positivity) (grow j)
  let b (j:ℕ):=(t j)⁻¹
  have top:Tendsto t atTop atTop:=tendsto_atTop_mono (fun j=>show (j:ℝ)≤t j from by linarith [grow j]) tendsto_natCast_atTop_atTop
  refine ⟨p,mem,b,fun j=>inv_pos.mpr (pos j),tendsto_inv_atTop_zero.comp top,?_⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _=>dist_nonneg) (fun j=>?_ ) tendsto_one_div_add_atTop_nhds_zero_nat
  apply (dist_pi_le_iff (by positivity)).mpr;intro i
  simpa [Real.dist_eq,b,smul_eq_mul,div_eq_inv_mul] using dist j i
theorem span_cover (fib:Model W d) (B:Finset (SignedChart W (marks f) d))
    (cov:compactify (Prod.snd '' W)⊆⋃c∈B,c.draw '' closedBall 0 c.rad):
    ∀w∈Trop W,∃c∈B,w∈(realRows (atlasOrder c)).range:=by
  classical
  intro w hw
  obtain ⟨p,mem,b,pos,zero,lim⟩:=realized_dir fib w hw
  have pick(l:ℕ):∃c∈B,Toric16.embed (p l).2∈c.draw '' closedBall 0 c.rad:=
    by obtain ⟨c,hc,hit⟩:=mem_iUnion₂.mp (cov (subset_closure ⟨_,⟨p l,mem l,rfl⟩,rfl⟩)); exact ⟨c,hc,hit⟩
  obtain ⟨c,inB,fr⟩:=((B.finite_toSet).frequently_exists).mp (show ∃ᶠ l:ℕ in atTop,∃c∈(↑B:Set (SignedChart W (marks f) d)),Toric16.embed (p l).2∈c.draw '' closedBall 0 c.rad from (Frequently.of_forall pick))
  choose j large enters using fun l:ℕ=>frequently_atTop.mp fr l
  have jt:Tendsto j atTop atTop:=tendsto_atTop_mono large tendsto_id
  obtain ⟨M,est⟩:=chart_log_uniform c
  choose v inside near using fun l=>est _ (mem _) (enters l) (fib.closed.1 _ (mem _))
  refine ⟨c,inB,(realRows (atlasOrder c)).range.closed_of_finiteDimensional.mem_of_tendsto (b:=atTop (α:=ℕ)) (f:=fun l=>b (j l) • v l) ?_ (.of_forall (fun l=>(realRows (atlasOrder c)).range.smul_mem _ (inside l)))⟩
  have little:Tendsto (fun l=>b (j l) • (logvec (p (j l)).2-v l)) atTop (𝓝 0):=by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _=>norm_nonneg _) (fun l=>?_) (show Tendsto (fun l=>b (j l)*M) atTop (𝓝 0) by simpa using (zero.comp jt).mul_const M)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (pos _)];exact mul_le_mul_of_nonneg_left (near l) (pos _).le
  simpa only [Function.comp_apply,Pi.sub_apply,smul_sub,sub_sub_cancel,sub_zero] using (lim.comp jt).sub little
end EAC.ResultI.Phase15
end
