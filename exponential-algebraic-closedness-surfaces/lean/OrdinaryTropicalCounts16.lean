module
public import OrdinaryFullCluster16
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace EAC.ResultI.StrictCone.Newton16
open Normal14 Ordinary16 Toric16.General16
variable {n d e:ℕ} {W:Set (Point n)} {B:Rows d n}

theorem tropical_sequence (hc:ClosedG W) (hi:Irred W) {w:WeightCone n} (hw:w∈Trop W):
    ∃(p:ℕ→Point n)(b:ℕ→ℝ),(∀j,p j∈W) ∧ (∀j,0<b j) ∧ Tendsto b atTop (𝓝 0) ∧
     Tendsto (fun j=>b j • logvec (p j).2) atTop (𝓝 w):=by
  have bound:=trop_subset_boxLimits hc hi hw
  have step (j:ℕ):∃t:ℝ,((j:ℝ)+1≤t) ∧ ∃p∈W,∀i,|logvec p.2 i/t-w i|≤1/((j:ℝ)+1):=by
    have rpos:0<(1/((j:ℝ)+1)):=by positivity
    have eps:∀ᶠ ε:ℝ in 𝓝[>] 0, ε < 1/((j:ℝ)+1):=mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds rpos)
    obtain ⟨ε,hε,ok⟩:=(eps.and bound).exists
    obtain ⟨t,b,ht⟩:=((eventually_ge_atTop ((j:ℝ)+1)).and ok).exists
    obtain ⟨p,pp,dist⟩:=(box_iff hc w ε t (lt_of_lt_of_le (by positivity) b)).mp ht
    exact ⟨t,b,p,pp,fun i=>(dist i).trans hε.le⟩
  choose t grow p mem dist using step
  have pos (j):0<t j:=lt_of_lt_of_le (by positivity) (grow j)
  let b (j:ℕ):=(t j)⁻¹
  have top:Tendsto t atTop atTop:=tendsto_atTop_mono (fun j=>show (j:ℝ)≤t j from by linarith [grow j]) tendsto_natCast_atTop_atTop
  refine ⟨p,b,mem,fun j=>inv_pos.mpr (pos j),tendsto_inv_atTop_zero.comp top,?_⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _=>dist_nonneg) (fun j=>?_ ) tendsto_one_div_add_atTop_nhds_zero_nat
  apply (dist_pi_le_iff (by positivity)).mpr;intro i
  simpa [Real.dist_eq,b,smul_eq_mul,div_eq_inv_mul] using dist j i

theorem physical_match (m:Model W e) (pos:∀i j,0<B i j) (ih:Fin d)
    (h:Weighted15.RootChart (chart0 W) (plain B)) (C:ℝ) (cp:0<C)
    (proper:∀p∈W,‖logvec p.2‖≤C*(1+‖logvec (monMap B p.2)‖))
    (z:WeightCone n) (zt:z∈Trop W) (gen:realRows B z∈genericRates d):
    ∃U,Matching h (realRows B z) U ∧ z∈range U:=by
  obtain ⟨p,b,pW,bp,sm,lim⟩:=tropical_sequence m.closed m.irred zt
  let v:=fun k=>monMap B (p k).2
  have t0 (k):Torus (p k).2:=m.closed.1 _ (pW k)
  have t1 (k):Torus (v k):=mon_torus B (t0 k)
  have base:Tendsto (fun k=>b k • logvec (v k)) atTop (𝓝 (realRows B z)):=by
    have t:=(realRows B).continuous_of_finiteDimensional.continuousAt.tendsto.comp lim
    simpa only [v,log_mon _ (t0 _),Function.comp_def,map_smul] using t
  obtain ⟨N,cut⟩:=eventually_atTop.mp ((log_evaluation v t1 b bp sm _ gen base h.D h.nz).2)
  let ι:=fun j:ℕ=>j+N
  have top:Tendsto ι atTop atTop:=tendsto_add_atTop_nat N
  obtain ⟨Y,dat,U,matchU,φ,mono,each⟩:=full_cluster m pos ih h C cp proper (v∘ι) (fun j=>t1 _) (fun j=>cut (ι j) (Nat.le_add_left ..)) (b∘ι) (fun _=>bp _) (sm.comp top) _ gen (base.comp top)
  have mem (j): (p (ι j)).2∈range (Y j):=by
    rw [(dat j).2.1];exact ⟨include_chart0 (pW _),funext fun i=>eval_plain B pos _ i⟩
  have often:∃ᶠ t in atTop,∃j,Y (φ t) j=(p (ι (φ t))).2:=(Eventually.of_forall (fun t=>mem (φ t))).frequently
  obtain ⟨i,hit⟩:=frequently_exists.mp often
  refine ⟨U,matchU,i,tendsto_nhds_unique_of_frequently_eq (each i) ((lim.comp top).comp mono.tendsto_atTop) ?_⟩
  exact hit.mono fun t eq=>congrArg (fun y=>b (ι (φ t)) • logvec y) eq

theorem universal_support (m:Model W e) (pos:∀i j,0<B i j) (ih:Fin d)
    (h:Weighted15.RootChart (chart0 W) (plain B)) (C:ℝ) (cp:0<C)
    (proper:∀p∈W,‖logvec p.2‖≤C*(1+‖logvec (monMap B p.2)‖))
    (w:WeightCone d) (gen:w∈genericRates d) (U:Fin h.m.natDegree→WeightCone n) (hU:Matching h w U):
    range U=Trop W∩(realRows B) ⁻¹' {w}:=by
  ext z
  constructor
  · rintro ⟨i,rfl⟩;exact hU.2 i
  rintro ⟨zt,(eq:realRows B z=w)⟩
  obtain ⟨V,mV,j,zj⟩:=physical_match m pos ih h C cp proper z zt (eq ▸ gen)
  rw [eq] at mV
  have c:=profile_uniqueness h w U V hU.1 mV.1 z
  have nz:0<(Finset.univ.filter (fun i=>U i=z)).card:=by rw [c];exact Finset.card_pos.mpr ⟨j,by simpa using zj⟩
  obtain ⟨i,hit⟩:=Finset.card_pos.mp nz
  exact ⟨i,(Finset.mem_filter.mp hit).2⟩
end EAC.ResultI.StrictCone.Newton16
end
